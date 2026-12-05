module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Rong Chen, "Congruence modulo
   4 for Andrews' integer partition with even parts below odd parts", arXiv:2110.12682,
   https://arxiv.org/abs/2110.12682. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal

/-!
# Asymptotic Count of $m^2 p^{4a+1}$ Values in Coprime Arithmetic Progressions

Asymptotic evaluation (under standard Lean axioms) of the counting function
$$\gamma_{A,B}(N) = \sum_{\substack{0 \le n \le N \\ A n + B = m^2 p^{4a+1} \\
  p \text{ prime},\, p \nmid m}} 1
  = \frac{\pi^2}{6} \prod_{p \mid A} (1 + p^{-1}) \frac{N}{\log N}
    + O\!\left(\frac{N}{(\log N)^2}\right)$$
for positive coprime integers $0 < B < A$, together with its specialization to $(A, B) = (6, 1)$.

## Main declarations

- `Papers.arxiv_2110_12682.apPrimePowerCount`, `Papers.arxiv_2110_12682.apPrimePowerCount_def`,
  `Papers.arxiv_2110_12682.apPrimePowerCount_mono`,
  `Papers.arxiv_2110_12682.apPrimePowerCount_le_succ`: progression counting function
  $\gamma_{A,B}(N)$ and basic bounds.
- `Papers.arxiv_2110_12682.prime_pow_four_mul_add_one_unique`,
  `Papers.arxiv_2110_12682.apPrimePowerCount_eq_sum`: uniqueness of the factorization
  $k = m^2 p^{4a+1}$ ($p$ prime, $p \nmid m$) and exact quadruple-sum identity.
- `Papers.arxiv_2110_12682.hasSum_inv_sq_coprime`: coprime Euler-product evaluation
  $\sum_{\gcd(m, A) = 1} m^{-2} = (\pi^2 / 6) \prod_{p \mid A} (1 - p^{-2})$ for $A \ge 1$.
- `Papers.arxiv_2110_12682.exists_abs_apPrimePowerCount_sub_le`,
  `Papers.arxiv_2110_12682.apPrimePowerCount_isBigO`,
  `Papers.arxiv_2110_12682.eventually_apPrimePowerCount_le`: explicit $O(N / (\log N)^2)$ error
  bound, `IsBigO` asymptotic, and eventual upper bound for $0 < B < A$ with $\gcd(A, B) = 1$.
- `Papers.arxiv_2110_12682.pi_sq_div_six_mul_prod_primeFactors_six`,
  `Papers.arxiv_2110_12682.exists_abs_apPrimePowerCount_six_one_sub_le`,
  `Papers.arxiv_2110_12682.apPrimePowerCount_six_one_isBigO`,
  `Papers.arxiv_2110_12682.eventually_apPrimePowerCount_six_one_le`: specialization to the
  progression $6 n + 1$.

## Source correspondence

- `\label{lem-eq-gamma}`: `Papers.arxiv_2110_12682.apPrimePowerCount`,
  `Papers.arxiv_2110_12682.apPrimePowerCount_eq_sum`,
  `Papers.arxiv_2110_12682.exists_abs_apPrimePowerCount_sub_le`,
  `Papers.arxiv_2110_12682.apPrimePowerCount_isBigO`.
- `\label{lem-limit}` (progression input at $(A, B) = (6, 1)$):
  `Papers.arxiv_2110_12682.pi_sq_div_six_mul_prod_primeFactors_six`,
  `Papers.arxiv_2110_12682.exists_abs_apPrimePowerCount_six_one_sub_le`,
  `Papers.arxiv_2110_12682.apPrimePowerCount_six_one_isBigO`,
  `Papers.arxiv_2110_12682.eventually_apPrimePowerCount_six_one_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open Finset Filter Asymptotics

/-! ### Progression prime-power counting function and quadruple-sum representation -/

private lemma bounds_of_eq_sq_mul_prime_pow {X m p a : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m)
    (hle : m ^ 2 * p ^ (4 * a + 1) ≤ X) : 1 ≤ m ∧ m ≤ X ∧ 1 ≤ p ∧ p ≤ X ∧ a ≤ X := by
  have hm0 : m ≠ 0 := fun h ↦ hpm (h ▸ dvd_zero p)
  have hm2 : m ^ 2 ≤ X := (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ p hp.pos)).trans hle
  have hpp : p ^ (4 * a + 1) ≤ X := (Nat.le_mul_of_pos_left _ (pow_pos (by omega) 2)).trans hle
  have := Nat.lt_two_pow_self (n := 4 * a + 1); have := Nat.pow_le_pow_left hp.two_le (4 * a + 1)
  exact ⟨Nat.one_le_iff_ne_zero.mpr hm0, (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans hm2,
    hp.one_le, (Nat.le_self_pow (by omega : 4 * a + 1 ≠ 0) p).trans hpp, by omega⟩

instance instDecidableExistsSqMulPrimePow (k : ℕ) :
    Decidable (∃ (m p a : ℕ), p.Prime ∧ ¬ p ∣ m ∧ k = m ^ 2 * p ^ (4 * a + 1)) :=
  decidable_of_iff
    (∃ m ∈ Icc 1 k, ∃ p ∈ Icc 1 k, ∃ a ∈ Icc 0 k, p.Prime ∧ ¬ p ∣ m ∧ k = m ^ 2 * p ^ (4 * a + 1))
    ⟨fun ⟨m, _, p, _, a, _, hp, hpm, heq⟩ ↦ ⟨m, p, a, hp, hpm, heq⟩,
      fun ⟨m, p, a, hp, hpm, heq⟩ ↦ by
        rcases bounds_of_eq_sq_mul_prime_pow hp hpm heq.symm.le with ⟨hm1, hmk, hp1, hpk, hak⟩
        exact ⟨m, mem_Icc.mpr ⟨hm1, hmk⟩, p, mem_Icc.mpr ⟨hp1, hpk⟩,
          a, mem_Icc.mpr ⟨Nat.zero_le a, hak⟩, hp, hpm, heq⟩⟩

/-- Number of integers $0 \le n \le N$ representable in the form $A n + B = m^2 p^{4 a + 1}$ with
$p$ prime and $p \nmid m$. -/
def apPrimePowerCount (A B N : ℕ) : ℕ :=
  ((Finset.Icc 0 N).filter fun n ↦
    ∃ (m p a : ℕ), p.Prime ∧ ¬ p ∣ m ∧ A * n + B = m ^ 2 * p ^ (4 * a + 1)).card

/-- Definitional equation for `apPrimePowerCount`. -/
theorem apPrimePowerCount_def (A B N : ℕ) :
    apPrimePowerCount A B N =
      ((Finset.Icc 0 N).filter fun n ↦
        ∃ (m p a : ℕ), p.Prime ∧ ¬ p ∣ m ∧ A * n + B = m ^ 2 * p ^ (4 * a + 1)).card := rfl

/-- At $(A, B) = (0, 0)$, `apPrimePowerCount 0 0 N` vanishes. -/
@[simp, grind =]
theorem apPrimePowerCount_zero_zero (N : ℕ) : apPrimePowerCount 0 0 N = 0 := by
  rw [apPrimePowerCount_def, card_eq_zero, filter_eq_empty_iff]
  rintro n _ ⟨m, p, a, hp, hpm, heq⟩
  have hm0 : m ≠ 0 := fun h ↦ hpm (h ▸ dvd_zero p)
  have hpos := Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hm0) 2) (pow_pos hp.pos (4 * a + 1)); omega

/-- Monotonicity of `apPrimePowerCount` in the upper cutoff $N$. -/
theorem apPrimePowerCount_mono (A B : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    apPrimePowerCount A B N₁ ≤ apPrimePowerCount A B N₂ :=
  card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))

/-- Trivial cardinality bound $\gamma_{A,B}(N) \le N + 1$. -/
theorem apPrimePowerCount_le_succ (A B N : ℕ) : apPrimePowerCount A B N ≤ N + 1 :=
  (card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)

/-- Uniqueness of $(m, p, a)$ in $m^2 p^{4 a + 1}$ when $p$ is prime and $p \nmid m$. -/
theorem prime_pow_four_mul_add_one_unique {m₁ p₁ a₁ m₂ p₂ a₂ : ℕ}
    (hp₁ : p₁.Prime) (hpm₁ : ¬ p₁ ∣ m₁) (hp₂ : p₂.Prime) (hpm₂ : ¬ p₂ ∣ m₂)
    (heq : m₁ ^ 2 * p₁ ^ (4 * a₁ + 1) = m₂ ^ 2 * p₂ ^ (4 * a₂ + 1)) :
    m₁ = m₂ ∧ p₁ = p₂ ∧ a₁ = a₂ := by
  have hm₁ : m₁ ≠ 0 := fun h ↦ hpm₁ (h ▸ dvd_zero p₁)
  have hm₂ : m₂ ≠ 0 := fun h ↦ hpm₂ (h ▸ dvd_zero p₂)
  have hf := congr_arg (fun k : ℕ ↦ k.factorization p₁) heq
  simp only [Nat.factorization_mul (pow_ne_zero 2 hm₁) (pow_ne_zero _ hp₁.ne_zero),
    Nat.factorization_mul (pow_ne_zero 2 hm₂) (pow_ne_zero _ hp₂.ne_zero),
    Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hpm₁, hp₁.factorization_self, mul_one] at hf
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    have hndvd : ¬ p₁ ∣ p₂ := fun hd ↦ hne (((Nat.dvd_prime hp₂).mp hd).resolve_left hp₁.ne_one)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd] at hf; omega
  subst hp_eq; rw [Nat.factorization_eq_zero_of_not_dvd hpm₂, hp₁.factorization_self] at hf
  have ha_eq : a₁ = a₂ := by omega
  subst ha_eq; exact ⟨Nat.pow_left_injective (by decide : 2 ≠ 0)
    (Nat.eq_of_mul_eq_mul_right (pow_pos hp₁.pos _) heq), rfl, rfl⟩

/-- Quadruple-sum representation of `apPrimePowerCount` matching
$\sum_{0 \le n \le N,\, A n + B = m^2 p^{4a+1},\, p\text{ prime},\, p \nmid m} 1$. -/
theorem apPrimePowerCount_eq_sum (A B N : ℕ) :
    apPrimePowerCount A B N =
      ∑ _q ∈ (Icc 0 N ×ˢ Icc 1 (A * N + B) ×ˢ Icc 1 (A * N + B) ×ˢ Icc 0 (A * N + B)).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.2.1.Prime ∧ ¬ q.2.2.1 ∣ q.2.1 ∧
          A * q.1 + B = q.2.1 ^ 2 * q.2.2.1 ^ (4 * q.2.2.2 + 1)), 1 := by
  rw [apPrimePowerCount_def, sum_const, smul_eq_mul, mul_one]
  refine (Finset.card_bij (fun (q : ℕ × ℕ × ℕ × ℕ) _ ↦ q.1) ?_ ?_ ?_).symm
  · intro q hq; rcases mem_filter.mp hq with ⟨hmem, hp, hpm, heq⟩
    exact mem_filter.mpr ⟨(mem_product.mp hmem).1, q.2.1, q.2.2.1, q.2.2.2, hp, hpm, heq⟩
  · intro q₁ hq₁ q₂ hq₂ hn
    rcases mem_filter.mp hq₁ with ⟨_, hp₁, hpm₁, heq₁⟩
    rcases mem_filter.mp hq₂ with ⟨_, hp₂, hpm₂, heq₂⟩
    rcases prime_pow_four_mul_add_one_unique hp₁ hpm₁ hp₂ hpm₂
      (by rw [← heq₁, ← heq₂, hn]) with ⟨hm, hp, ha⟩
    rcases q₁ with ⟨n₁, m₁, p₁, a₁⟩; rcases q₂ with ⟨n₂, m₂, p₂, a₂⟩
    dsimp at hn hm hp ha; subst hn hm hp ha; rfl
  · intro n hn; rcases mem_filter.mp hn with ⟨hnI, m, p, a, hp, hpm, heq⟩
    have hnN : n ≤ N := (mem_Icc.mp hnI).2; have hle : m ^ 2 * p ^ (4 * a + 1) ≤ A * N + B := by
      rw [← heq]; exact Nat.add_le_add_right (Nat.mul_le_mul_left A hnN) B
    rcases bounds_of_eq_sq_mul_prime_pow hp hpm hle with ⟨hm1, hmX, hp1, hpX, haX⟩
    refine ⟨(n, m, p, a), mem_filter.mpr ⟨?_, hp, hpm, heq⟩, rfl⟩
    simp only [mem_product, mem_Icc]
    exact ⟨⟨Nat.zero_le n, hnN⟩, ⟨hm1, hmX⟩, ⟨hp1, hpX⟩, ⟨Nat.zero_le a, haX⟩⟩

/-! ### Fixed-modulus Prime Number Theorem in arithmetic progressions -/

private lemma abs_sub_le_of_three {x y z w e₁ e₂ e₃ : ℝ}
    (h1 : |x - y| ≤ e₁) (h2 : |y - z| ≤ e₂) (h3 : |z - w| ≤ e₃) : |x - w| ≤ e₁ + e₂ + e₃ := by
  have h12 := (abs_add_le (x - y) (y - z)).trans (add_le_add h1 h2)
  simpa [sub_add_sub_cancel] using
    (abs_add_le ((x - y) + (y - z)) (z - w)).trans (add_le_add h12 h3)

private lemma log_one_le_of_three_le (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x :=
  (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)

private lemma log_add_one_div_self_le {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hx1 : 0 < x + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx)
  rw [Real.log_div hx1.ne' hx.ne'] at h
  linarith [show (x + 1) / x - 1 = 1 / x by field_simp [hx.ne']; ring]

private lemma linear_prog_bounds {A B N : ℕ} (hB : 0 < B) (hBA : B < A) (hN : 2 ≤ N) :
    (0 : ℝ) < N ∧ 0 < Real.log (N : ℝ) ∧
      (N : ℝ) ≤ ((A * N + B : ℕ) : ℝ) ∧ ((A * N + B : ℕ) : ℝ) ≤ 2 * (A : ℝ) * (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨hNp, Real.log_pos (by exact_mod_cast (by omega : 1 < N)), ?_, ?_⟩ <;>
    (push_cast; nlinarith [show (1 : ℝ) ≤ A by exact_mod_cast (by omega : 1 ≤ A),
      show (B : ℝ) ≤ A by exact_mod_cast hBA.le,
      show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)])

private lemma sqrt_mul_log_sq_le_sixteen_mul {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x * (Real.log x) ^ 2 ≤ 16 * x := by
  let u := Real.sqrt (Real.sqrt x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hu2 : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hu4 : u ^ 4 = x := by calc u ^ 4 = (u ^ 2) ^ 2 := by ring
    _ = x := by rw [hu2, Real.sq_sqrt (by linarith)]
  have hlog : Real.log x ≤ 4 * u := by
    rw [← hu4, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hsq : (Real.log x) ^ 2 ≤ 16 * Real.sqrt x :=
    (pow_le_pow_left₀ (Real.log_nonneg hx) hlog 2).trans_eq (by rw [← hu2]; ring)
  calc Real.sqrt x * (Real.log x) ^ 2 ≤ Real.sqrt x * (16 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg x)
    _ = 16 * x := by linear_combination 16 * Real.sq_sqrt (by linarith : 0 ≤ x)

private lemma sum_Ico_inv_log_sq_le {N : ℕ} (hN : 2 ≤ N) :
    (∑ k ∈ Ico 2 N, 1 / (Real.log (k : ℝ)) ^ 2) ≤
      (16 / (Real.log 2) ^ 2 + 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [← sum_filter_add_sum_filter_not (Ico 2 N) (fun k ↦ k ^ 2 ≤ N)]
  have h1 : (∑ k ∈ (Ico 2 N).filter (fun k ↦ k ^ 2 ≤ N), 1 / (Real.log (k : ℝ)) ^ 2) ≤
      (16 / (Real.log 2) ^ 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hsub : (Ico 2 N).filter (fun k ↦ k ^ 2 ≤ N) ⊆ Icc 1 (Nat.sqrt N) := fun k hk ↦ by
      rcases mem_filter.mp hk with ⟨hkI, hsq⟩
      exact mem_Icc.mpr ⟨by have := (mem_Ico.mp hkI).1; omega, Nat.le_sqrt'.mpr hsq⟩
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ 16 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hlogN 2)]; exact (mul_le_mul_of_nonneg_right
        (Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)) (by positivity)).trans
        (sqrt_mul_log_sq_le_sixteen_mul (by exact_mod_cast (by omega : 1 ≤ N)))
    calc _ ≤ ∑ _k ∈ (Ico 2 N).filter (fun k ↦ k ^ 2 ≤ N), 1 / (Real.log 2) ^ 2 :=
          sum_le_sum fun k hk ↦ one_div_le_one_div_of_le (pow_pos hlog2 2)
            (pow_le_pow_left₀ hlog2.le (Real.log_le_log zero_lt_two
              (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hk).1).1)) 2)
      _ ≤ (Nat.sqrt N : ℝ) * (1 / (Real.log 2) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
      _ ≤ (16 / (Real.log 2) ^ 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hsqrt_le (by positivity : 0 ≤ 1 / (Real.log 2) ^ 2)
          linarith [show (16 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (1 / (Real.log 2) ^ 2) =
            (16 / (Real.log 2) ^ 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring]
  have h2 : (∑ k ∈ (Ico 2 N).filter (fun k ↦ ¬ k ^ 2 ≤ N), 1 / (Real.log (k : ℝ)) ^ 2) ≤
      4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    calc _ ≤ ∑ _k ∈ (Ico 2 N).filter (fun k ↦ ¬ k ^ 2 ≤ N), 4 / (Real.log (N : ℝ)) ^ 2 :=
          sum_le_sum fun k hk ↦ by
            rcases mem_filter.mp hk with ⟨hkI, hnsq⟩
            have hk2 : 2 ≤ k := (mem_Ico.mp hkI).1
            have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
            have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.log (k : ℝ) := by
              simpa [Real.log_pow] using Real.log_le_log hNp
                (by exact_mod_cast (not_le.mp hnsq).le : (N : ℝ) ≤ (k : ℝ) ^ 2)
            rw [div_le_div_iff₀ (pow_pos hlk 2) (pow_pos hlogN 2)]
            nlinarith [pow_le_pow_left₀ hlogN.le hlog_le 2]
      _ ≤ 4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
          have hc : (((Ico 2 N).filter (fun k ↦ ¬ k ^ 2 ≤ N)).card : ℝ) ≤ N := by
            exact_mod_cast (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
          have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4 / (Real.log (N : ℝ)) ^ 2)
          linarith [show (N : ℝ) * (4 / (Real.log (N : ℝ)) ^ 2) =
            4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring]
  linarith [show (16 / (Real.log 2) ^ 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
    4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
    (16 / (Real.log 2) ^ 2 + 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring]

private lemma exists_thetaIntMod_sub_le_all {q : ℕ} (hq : 1 ≤ q) :
    ∃ C₁ > 0, ∀ (x : ℝ), 2 ≤ x → ∀ (a : ℤ), IsCoprime a (q : ℤ) →
      |Chebyshev.thetaIntMod x q a - x / (q.totient : ℝ)| ≤ C₁ * x / (Real.log x) ^ 2 := by
  obtain ⟨C₀, hC₀, hSW⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 2 zero_lt_one
  let X₀ : ℝ := max 3 (Real.exp (q : ℝ))
  have hX₀3 : 3 ≤ X₀ := le_max_left _ _; have hlX₀ : 0 < Real.log X₀ := Real.log_pos (by linarith)
  refine ⟨C₀ + (Real.log X₀ + 1) * (Real.log X₀) ^ 2, by positivity, fun x hx a hc ↦ ?_⟩
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxX : X₀ ≤ x
  · have hqx : (q : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
      rw [Real.rpow_one, ← Real.log_exp (q : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right 3 _).trans hxX)
    have hbd := hSW x (hX₀3.trans hxX) q hq hqx a hc; rw [Real.rpow_two] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ (Real.log X₀ + 1) * (Real.log X₀) ^ 2 by positivity])
      (by linarith)) (by positivity))
  · push Not at hxX
    have hθ_nn : 0 ≤ Chebyshev.thetaIntMod x q a := by
      rw [Chebyshev.thetaIntMod_def]; exact sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
    have hθ_le : Chebyshev.thetaIntMod x q a ≤ x * Real.log X₀ := by
      rw [Chebyshev.thetaIntMod_def]
      calc _ ≤ ∑ _p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]),
              Real.log X₀ := sum_le_sum fun p hp ↦ Real.log_le_log
            (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1)
            ((Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
              ((Nat.floor_le (by linarith)).trans hxX.le))
        _ ≤ x * Real.log X₀ := by
            rw [sum_const, nsmul_eq_mul]; have hc : (((Ioc 0 ⌊x⌋₊).filter
                (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q])).card : ℝ) ≤ x :=
              le_trans (by exact_mod_cast (card_filter_le _ _).trans_eq (Nat.card_Ioc 0 ⌊x⌋₊))
                (Nat.floor_le (by linarith))
            exact mul_le_mul_of_nonneg_right hc hlX₀.le
    have hdiv_le : x / (q.totient : ℝ) ≤ x :=
      div_le_self (by linarith) (by exact_mod_cast Nat.totient_pos.mpr hq)
    have hdiv_nn : 0 ≤ x / (q.totient : ℝ) := by positivity
    have habs : |Chebyshev.thetaIntMod x q a - x / (q.totient : ℝ)| ≤ x * (Real.log X₀ + 1) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [le_div_iff₀ (pow_pos hlx 2)]
    calc _ ≤ (x * (Real.log X₀ + 1)) * (Real.log X₀) ^ 2 := mul_le_mul habs
          (pow_le_pow_left₀ hlx.le (Real.log_le_log (by linarith) hxX.le) 2)
          (by positivity) (by positivity)
      _ ≤ (C₀ + (Real.log X₀ + 1) * (Real.log X₀) ^ 2) * x := by nlinarith

private lemma exists_abs_primeCountingMod_nat_sub_le {q : ℕ} (hq : 1 ≤ q) :
    ∃ C > 0, ∀ (N : ℕ), 2 ≤ N → ∀ (a : ℤ), IsCoprime a (q : ℤ) →
      |(Nat.primeCountingMod (N : ℝ) q a : ℝ) - (N : ℝ) / ((q.totient : ℝ) * Real.log (N : ℝ))| ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C₁, hC₁, hθ⟩ := exists_thetaIntMod_sub_le_all hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; let M₁ : ℝ := 1 + C₁ / (Real.log 2) ^ 2
  refine ⟨C₁ / Real.log 2 + M₁ * (16 / (Real.log 2) ^ 2 + 4), by positivity, fun N hN a hc ↦ ?_⟩
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlN2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two (by exact_mod_cast hN)
  have hθ1 : Chebyshev.thetaIntMod (1 : ℝ) q a = 0 := by
    rw [Chebyshev.thetaIntMod_def, Nat.floor_one, filter_eq_empty_iff.mpr (fun p hp hpr ↦
      absurd hpr.1.two_le (by have := (mem_Ioc.mp hp).2; omega)), sum_empty]
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (if n.Prime ∧ (n : ℤ) ≡ a [ZMOD q] then (1 : ℝ) else 0) =
        (Chebyshev.thetaIntMod (n : ℝ) q a -
          Chebyshev.thetaIntMod ((n - 1 : ℕ) : ℝ) q a) * (Real.log (n : ℝ))⁻¹ := fun n hn ↦ by
    have hθ_step : Chebyshev.thetaIntMod (n : ℝ) q a -
        Chebyshev.thetaIntMod ((n - 1 : ℕ) : ℝ) q a =
          if n.Prime ∧ (n : ℤ) ≡ a [ZMOD q] then Real.log (n : ℝ) else 0 := by
      rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def, Nat.floor_natCast,
        Nat.floor_natCast, show Ioc 0 n = Ioc 0 (n - 1) ∪ {n} by
          ext m; simp only [mem_Ioc, mem_union, mem_singleton]; omega,
        filter_union, sum_union (disjoint_left.mpr fun m h1 h2 ↦ by
          have := (mem_Ioc.mp (mem_filter.mp h1).1).2
          have := mem_singleton.mp (mem_filter.mp h2).1; omega)]
      simp only [filter_singleton]; split_ifs <;> simp
    have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    rw [hθ_step]; split_ifs <;> simp [hln]
  have hpi : (Nat.primeCountingMod (N : ℝ) q a : ℝ) =
      ∑ n ∈ Icc 2 N, (if n.Prime ∧ (n : ℤ) ≡ a [ZMOD q] then (1 : ℝ) else 0) := by
    rw [Nat.primeCountingMod_def, Nat.floor_natCast,
      show (Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]) =
        (Icc 2 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]) by
        ext p; simp only [mem_filter, mem_Icc]
        exact ⟨fun ⟨⟨_, hpN⟩, hpr, hm⟩ ↦ ⟨⟨hpr.two_le, hpN⟩, hpr, hm⟩,
          fun ⟨⟨hp2, hpN⟩, hpr, hm⟩ ↦ ⟨⟨by omega, hpN⟩, hpr, hm⟩⟩, ← sum_filter]; simp
  have habel : ∀ M : ℕ, 2 ≤ M →
      (∑ n ∈ Icc 2 M, (if n.Prime ∧ (n : ℤ) ≡ a [ZMOD q] then (1 : ℝ) else 0)) =
        Chebyshev.thetaIntMod (M : ℝ) q a * (Real.log (M : ℝ))⁻¹ +
          ∑ k ∈ Ico 2 M, Chebyshev.thetaIntMod (k : ℝ) q a *
            ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
    intro M hM; induction M, hM using Nat.le_induction with
    | base => simp only [Icc_self, sum_singleton, Ico_self, sum_empty, add_zero]
              rw [hstep 2 le_rfl]; simp only [Nat.reduceSub, Nat.cast_one, hθ1, sub_zero]
    | succ k hk ih => rw [sum_Icc_succ_top (Nat.le_succ_of_le hk), ih, sum_Ico_succ_top hk,
        hstep (k + 1) (by omega), Nat.add_sub_cancel]; ring
  rw [hpi.trans (habel N hN),
    show Chebyshev.thetaIntMod (N : ℝ) q a * (Real.log (N : ℝ))⁻¹ +
      (∑ k ∈ Ico 2 N, Chebyshev.thetaIntMod (k : ℝ) q a *
        ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) -
      (N : ℝ) / ((q.totient : ℝ) * Real.log (N : ℝ)) =
      (Chebyshev.thetaIntMod (N : ℝ) q a - (N : ℝ) / (q.totient : ℝ)) / Real.log (N : ℝ) +
        ∑ k ∈ Ico 2 N, Chebyshev.thetaIntMod (k : ℝ) q a *
          ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) by
      field_simp [hlN.ne']; ring]
  have hmain : |(Chebyshev.thetaIntMod (N : ℝ) q a - (N : ℝ) / (q.totient : ℝ)) /
      Real.log (N : ℝ)| ≤ (C₁ / Real.log 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [abs_div, abs_of_pos hlN]
    calc _ ≤ (C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (hθ N (by exact_mod_cast hN) a hc) hlN.le
      _ = (C₁ / Real.log (N : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ (C₁ / Real.log 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hC₁.le hlog2 hlN2) (Nat.cast_nonneg N)) (by positivity)
  have hsum_nn : 0 ≤ ∑ k ∈ Ico 2 N, Chebyshev.thetaIntMod (k : ℝ) q a *
      ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) :=
    sum_nonneg fun k hk ↦ mul_nonneg (by
      rw [Chebyshev.thetaIntMod_def]; exact sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _)
      (sub_nonneg.mpr (inv_anti₀
        (Real.log_pos (by exact_mod_cast (by have := (mem_Ico.mp hk).1; omega : 1 < k)))
        (Real.log_le_log (by exact_mod_cast (by have := (mem_Ico.mp hk).1; omega : 0 < k))
          (by exact_mod_cast Nat.le_succ k))))
  have hsum_le : ∑ k ∈ Ico 2 N, Chebyshev.thetaIntMod (k : ℝ) q a *
      ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) ≤
        (M₁ * (16 / (Real.log 2) ^ 2 + 4)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    calc _ ≤ ∑ k ∈ Ico 2 N, M₁ * (1 / (Real.log (k : ℝ)) ^ 2) := sum_le_sum fun k hk ↦ by
          have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
          have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_le_log hkp (by exact_mod_cast Nat.le_succ k)
          have hθk_le : Chebyshev.thetaIntMod (k : ℝ) q a ≤ M₁ * (k : ℝ) := by
            have hbd := (le_abs_self _).trans (hθ k (by exact_mod_cast hk2) a hc)
            have h1 : (k : ℝ) / (q.totient : ℝ) ≤ k :=
              div_le_self hkp.le (by exact_mod_cast Nat.totient_pos.mpr hq)
            have h2 : C₁ * (k : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤
                (C₁ / (Real.log 2) ^ 2) * (k : ℝ) := by
              rw [div_mul_eq_mul_div, mul_comm C₁]
              exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlog2 2)
                (pow_le_pow_left₀ hlog2.le (Real.log_le_log zero_lt_two (by exact_mod_cast hk2)) 2)
            dsimp [M₁]; linarith
          have hd_le : (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ ≤
              (1 / (k : ℝ)) / (Real.log (k : ℝ)) ^ 2 := by
            have hdiff : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
              simpa [Nat.cast_add] using log_add_one_div_self_le hkp
            rw [inv_sub_inv hlk.ne' (lt_of_lt_of_le hlk hlk1).ne']
            exact (div_le_div_of_nonneg_right hdiff (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (pow_pos hlk 2)
                (by rw [sq]; exact mul_le_mul_of_nonneg_left hlk1 hlk.le))
          calc _ ≤ (M₁ * (k : ℝ)) * ((1 / (k : ℝ)) / (Real.log (k : ℝ)) ^ 2) :=
                mul_le_mul hθk_le hd_le (sub_nonneg.mpr (inv_anti₀ hlk hlk1)) (by positivity)
            _ = M₁ * (1 / (Real.log (k : ℝ)) ^ 2) := by field_simp [hkp.ne']
      _ = M₁ * ∑ k ∈ Ico 2 N, 1 / (Real.log (k : ℝ)) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ M₁ * ((16 / (Real.log 2) ^ 2 + 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_log_sq_le hN) (by positivity)
      _ = (M₁ * (16 / (Real.log 2) ^ 2 + 4)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg hsum_nn]
  linarith [show (C₁ / Real.log 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
    (M₁ * (16 / (Real.log 2) ^ 2 + 4)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
    (C₁ / Real.log 2 + M₁ * (16 / (Real.log 2) ^ 2 + 4)) * (N : ℝ) /
      (Real.log (N : ℝ)) ^ 2 by ring]

/-! ### Coprime Euler-product identity for $\zeta(2)$ and tail estimates -/

private lemma hasSum_inv_sq_forall_not_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    HasSum (fun m : ℕ ↦ if ∀ p ∈ s, ¬ p ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
      ((Real.pi ^ 2 / 6) * ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasSum_zeta_two
  | cons q s hqs ih =>
    have hq : q.Prime := hs q (mem_cons_self q s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (mem_cons.mpr (Or.inr hp)); have ih' := ih hs'
    let gs : ℕ → ℝ := fun m ↦ if ∀ p ∈ s, ¬ p ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0
    let gmul : ℕ → ℝ := fun m ↦ if q ∣ m then gs m else 0
    have hinj : Function.Injective (fun k : ℕ ↦ q * k) := mul_right_injective₀ hq.ne_zero
    have hrange : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ q * k) → gmul m = 0 := fun m hm ↦ by
      have hndvd : ¬ q ∣ m := fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩; simp [gmul, hndvd]
    have hcomp : (gmul ∘ fun k : ℕ ↦ q * k) = fun k : ℕ ↦ (1 / (q : ℝ) ^ 2) * gs k := by
      ext k; simp only [Function.comp_apply, gmul, dvd_mul_right, ↓reduceIte, gs]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hiff : (∀ p ∈ s, ¬ p ∣ q * k) ↔ ∀ p ∈ s, ¬ p ∣ k :=
          forall₂_congr fun p hp ↦ not_congr <| by
            have hp_pr := hs' p hp; have hne : p ≠ q := fun heq ↦ hqs (heq ▸ hp)
            have hndvd : ¬ p ∣ q :=
              fun hd ↦ hne (((Nat.dvd_prime hq).mp hd).resolve_left hp_pr.ne_one)
            exact ⟨fun h ↦ (hp_pr.dvd_mul.mp h).resolve_left hndvd,
              fun h ↦ dvd_mul_of_dvd_right h q⟩
        simp only [hiff]; split_ifs <;> [(push_cast; ring); simp]
    have hgmul : HasSum gmul
        ((1 / (q : ℝ) ^ 2) * ((Real.pi ^ 2 / 6) * ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2))) := by
      rw [← hinj.hasSum_iff hrange, hcomp]; exact ih'.mul_left (1 / (q : ℝ) ^ 2)
    rw [prod_cons]; convert ih'.sub hgmul using 1
    · ext m; dsimp [gs, gmul]; simp only [mem_cons, forall_eq_or_imp]
      by_cases hqm : q ∣ m <;> simp [hqm]
    · ring

/-- Euler-product evaluation $\sum_{\gcd(m, A) = 1} m^{-2} =
\frac{\pi^2}{6} \prod_{p \mid A} (1 - p^{-2})$ for $A \ge 1$. -/
theorem hasSum_inv_sq_coprime {A : ℕ} (hA : 1 ≤ A) :
    HasSum (fun m : ℕ ↦ if Nat.Coprime m A then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
      ((Real.pi ^ 2 / 6) * ∏ p ∈ A.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) := by
  refine (hasSum_inv_sq_forall_not_dvd (s := A.primeFactors)
    fun p hp ↦ Nat.prime_of_mem_primeFactors hp).congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · congr 1; apply propext
    refine ⟨fun h p hp hdvd ↦ (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (h.gcd_eq_one ▸ Nat.dvd_gcd hdvd (Nat.dvd_of_mem_primeFactors hp)), fun h ↦ ?_⟩
    rw [Nat.Coprime]; by_contra hne
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    exact h p (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd.trans (Nat.gcd_dvd_right m A), by omega⟩)
      (hp_dvd.trans (Nat.gcd_dvd_left m A))

private lemma sum_Ioc_inv_sq_le {M K : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Ioc M K, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  by_cases hMK : M ≤ K
  · suffices h : (∑ m ∈ Ioc M K, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (M : ℝ) - 1 / (K : ℝ) by
      linarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]
    induction K, hMK using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ioc_succ_top hk]; have hkp : (0 : ℝ) < k := by exact_mod_cast (hM.trans hk)
      have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hkp.ne' hk1p.ne', one_mul, mul_one,
          show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring]
        exact one_div_le_one_div_of_le (mul_pos hkp hk1p)
          (by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hk1p.le)
      linarith
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity

private lemma abs_sum_Icc_coprime_inv_sq_sub_le {A M : ℕ} (hA : 1 ≤ A) (hM : 1 ≤ M) :
    |(∑ m ∈ Icc 1 M, if Nat.Coprime m A then (1 : ℝ) / (m : ℝ) ^ 2 else 0) -
        (Real.pi ^ 2 / 6) * ∏ p ∈ A.primeFactors, (1 - 1 / (p : ℝ) ^ 2)| ≤ 1 / (M : ℝ) := by
  let f : ℕ → ℝ := fun m ↦ if Nat.Coprime m A then (1 : ℝ) / (m : ℝ) ^ 2 else 0
  have hsum := hasSum_inv_sq_coprime hA
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ by dsimp [f]; split_ifs <;> positivity
  have hsplit := hsum.summable.sum_add_tsum_nat_add (M + 1)
  have hrange : (∑ m ∈ range (M + 1), f m) = ∑ m ∈ Icc 1 M, f m := by
    rw [show range (M + 1) = insert 0 (Icc 1 M) by
        ext m; simp only [mem_range, mem_insert, mem_Icc]; omega,
      sum_insert (by simp), show f 0 = 0 by simp [f], zero_add]
  rw [hsum.tsum_eq, hrange] at hsplit
  have htail_nn : 0 ≤ ∑' k : ℕ, f (k + (M + 1)) := tsum_nonneg fun k ↦ hf_nn _
  have htail_le : (∑' k : ℕ, f (k + (M + 1))) ≤ 1 / (M : ℝ) := by
    refine Real.tsum_le_of_sum_range_le (fun k ↦ hf_nn _) fun K ↦ ?_
    calc _ ≤ ∑ k ∈ range K, (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2 := sum_le_sum fun k _ ↦ by
          dsimp [f]; split_ifs <;> [exact le_rfl; positivity]
      _ = ∑ m ∈ Ioc M (M + K), (1 : ℝ) / (m : ℝ) ^ 2 := by
          refine sum_bij (fun k _ ↦ k + (M + 1))
            (fun k hk ↦ mem_Ioc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun m hm ↦ ⟨m - (M + 1), mem_range.mpr (by have := mem_Ioc.mp hm; omega),
              by have := mem_Ioc.mp hm; omega⟩) (fun _ _ ↦ rfl)
      _ ≤ 1 / (M : ℝ) := sum_Ioc_inv_sq_le hM
  rw [abs_le]; constructor <;> linarith

private lemma div_totient_mul_prod_one_sub_inv_sq {A : ℕ} (hA : 1 ≤ A) :
    ((A : ℝ) / (A.totient : ℝ)) * (∏ p ∈ A.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) =
      ∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹) := by
  have htot_pos : (0 : ℝ) < A.totient := by exact_mod_cast Nat.totient_pos.mpr hA
  have htot_eq : (A.totient : ℝ) = (A : ℝ) * ∏ p ∈ A.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congr_arg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors A)
  have hfac : (∏ p ∈ A.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) =
      (∏ p ∈ A.primeFactors, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹) := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun p _ ↦ ?_; ring
  rw [hfac, div_mul_eq_mul_div, div_eq_iff htot_pos.ne', htot_eq]; ring

private lemma sum_Icc_log_div_sq_le (M : ℕ) :
    (∑ m ∈ Icc 1 M, Real.log (m : ℝ) / (m : ℝ) ^ 2) ≤ 4 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  rw [show Icc 1 M = insert 1 (Icc 2 M) by ext m; simp only [mem_Icc, mem_insert]; omega,
    sum_insert (by simp), Nat.cast_one, Real.log_one, zero_div, zero_add]
  have hterm : ∀ m ∈ Icc 2 M, Real.log (m : ℝ) / (m : ℝ) ^ 2 ≤
      4 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := fun m hm ↦ by
    have hm2 : 2 ≤ m := (mem_Icc.mp hm).1
    have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1p : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    set u := Real.sqrt ((m - 1 : ℕ) : ℝ); set v := Real.sqrt (m : ℝ)
    have hu : 0 < u := Real.sqrt_pos.mpr hm1p; have hv : 0 < v := Real.sqrt_pos.mpr hmp
    have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
    have hu2 : u ^ 2 = (m : ℝ) - 1 := by
      rw [Real.sq_sqrt hm1p.le, Nat.cast_sub (by omega), Nat.cast_one]
    have hv2 : v ^ 2 = (m : ℝ) := Real.sq_sqrt hmp.le; have hlog_v : Real.log (m : ℝ) ≤ 2 * v := by
      rw [← hv2, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hv]
    have hdiff_ge : v ≤ 2 * (m : ℝ) ^ 2 * (1 / u - 1 / v) := by
      have hid : (v - u) * (v + u) = 1 := by
        linarith [show (v - u) * (v + u) = v ^ 2 - u ^ 2 by ring]
      rw [show 1 / u - 1 / v = (v - u) / (u * v) by field_simp [hu.ne', hv.ne'],
        ← mul_div_assoc, le_div_iff₀ (mul_pos hu hv)]
      have h2 : 1 ≤ 2 * (v - u) * v := by nlinarith
      calc v * (u * v) = u * v ^ 2 := by ring
        _ = u * (m : ℝ) := by rw [hv2]
        _ ≤ (v * (m : ℝ)) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right huv hmp.le
        _ ≤ (v * (m : ℝ)) * (2 * (v - u) * v) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hv.le hmp.le)
        _ = 2 * (m : ℝ) * v ^ 2 * (v - u) := by ring
        _ = 2 * (m : ℝ) ^ 2 * (v - u) := by rw [hv2]; ring
    calc Real.log (m : ℝ) / (m : ℝ) ^ 2
        ≤ (2 * v) / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right hlog_v (by positivity)
      _ ≤ (2 * (2 * (m : ℝ) ^ 2 * (1 / u - 1 / v))) / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * (1 / u - 1 / v) := by field_simp [hmp.ne']; ring
  have htel : ∀ K : ℕ, 1 ≤ K →
      (∑ m ∈ Icc 2 K, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) =
        1 - 1 / Real.sqrt (K : ℝ) := by
    intro K hK; induction K, hK using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
  calc _ ≤ ∑ m ∈ Icc 2 M, 4 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
        sum_le_sum hterm
    _ = 4 * (1 - 1 / Real.sqrt (M : ℝ)) := by rw [← mul_sum, htel M hM]
    _ ≤ 4 := by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (M : ℝ) by positivity]

private lemma sum_Icc_inv_sq_le_four (M : ℕ) : (∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 4 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h1 := (abs_le.mp (abs_sum_Icc_coprime_inv_sq_sub_le (A := 1) le_rfl hM)).2
  simp only [Nat.primeFactors_one, prod_empty, mul_one, Nat.coprime_one_right_eq_true,
    ↓reduceIte] at h1
  have hpi4 := Real.pi_lt_four
  have hM1 : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM) (by positivity)
  nlinarith [Real.pi_pos]

/-! ### Sieve decomposition and proof of Lemma 2.3 -/

private def tripleFinset (A B X : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 X ×ˢ Icc 1 X ×ˢ Icc 0 X).filter fun t : ℕ × ℕ × ℕ ↦
    t.2.1.Prime ∧ ¬ t.2.1 ∣ t.1 ∧ t.1 ^ 2 * t.2.1 ^ (4 * t.2.2 + 1) ≤ X ∧
      ((t.1 ^ 2 * t.2.1 ^ (4 * t.2.2 + 1) : ℕ) : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)]

private def pairFinset (A B X : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 X ×ˢ Icc 1 X).filter fun mp : ℕ × ℕ ↦
    mp.2.Prime ∧ mp.1 ^ 2 * mp.2 ≤ X ∧
      ((mp.1 ^ 2 * mp.2 : ℕ) : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)]

private lemma apPrimePowerCount_eq_card_tripleFinset {A B : ℕ} (hB : 0 < B) (hBA : B < A) (N : ℕ) :
    apPrimePowerCount A B N = (tripleFinset A B (A * N + B)).card := by
  rw [apPrimePowerCount_eq_sum, sum_const, smul_eq_mul, mul_one]
  refine Finset.card_bij (fun q _ ↦ (q.2.1, q.2.2.1, q.2.2.2)) ?_ ?_ ?_
  · intro q hq; rcases mem_filter.mp hq with ⟨hmem, hp, hpm, heq⟩
    rcases mem_product.mp hmem with ⟨hnI, h234⟩
    rcases mem_product.mp h234 with ⟨hm, h34⟩; rcases mem_product.mp h34 with ⟨hpI, ha⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hm, mem_product.mpr ⟨hpI, ha⟩⟩, hp, hpm, ?_, ?_⟩
    · rw [← heq]; exact Nat.add_le_add_right (Nat.mul_le_mul_left A (mem_Icc.mp hnI).2) B
    · have heqZ : ((q.2.1 ^ 2 * q.2.2.1 ^ (4 * q.2.2.2 + 1) : ℕ) : ℤ) =
          (B : ℤ) + (A : ℤ) * q.1 := by
        have := congr_arg (Nat.cast : ℕ → ℤ) heq.symm; push_cast at this ⊢; linarith
      rw [heqZ, Int.ModEq, Int.add_mul_emod_self_left]
  · intro q₁ hq₁ q₂ hq₂ ht
    rcases mem_filter.mp hq₁ with ⟨_, _, _, heq₁⟩
    rcases mem_filter.mp hq₂ with ⟨_, _, _, heq₂⟩
    have hm : q₁.2.1 = q₂.2.1 := congr_arg Prod.fst ht
    have hp : q₁.2.2.1 = q₂.2.2.1 := congr_arg (fun t : ℕ × ℕ × ℕ ↦ t.2.1) ht
    have ha : q₁.2.2.2 = q₂.2.2.2 := congr_arg (fun t : ℕ × ℕ × ℕ ↦ t.2.2) ht
    have hAn : A * q₁.1 + B = A * q₂.1 + B := by rw [heq₁, heq₂, hm, hp, ha]
    have hn : q₁.1 = q₂.1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) (by omega)
    rcases q₁ with ⟨n₁, m₁, p₁, a₁⟩; rcases q₂ with ⟨n₂, m₂, p₂, a₂⟩
    dsimp at hn hm hp ha; subst hn hm hp ha; rfl
  · intro t ht; rcases mem_filter.mp ht with ⟨hmem, hp, hpm, hle, hmod⟩
    set k := t.1 ^ 2 * t.2.1 ^ (4 * t.2.2 + 1)
    have hdvdZ : (A : ℤ) ∣ (k : ℤ) - (B : ℤ) := Int.ModEq.dvd hmod.symm
    have hBk : B ≤ k := by
      by_contra hlt; rcases hdvdZ with ⟨c, hc⟩
      have hAZ : (0 : ℤ) < A := by exact_mod_cast (by omega : 0 < A)
      have hc_neg : c < 0 := by nlinarith
      have : (k : ℤ) - (B : ℤ) ≤ -(A : ℤ) := by nlinarith [show c ≤ -1 by omega]
      omega
    obtain ⟨n, hn⟩ : A ∣ k - B := by rw [← Int.natCast_dvd_natCast, Nat.cast_sub hBk]; exact hdvdZ
    have heq : A * n + B = k := by omega
    have hnN : n ≤ N := Nat.le_of_mul_le_mul_left (by omega : A * n ≤ A * N) (by omega : 0 < A)
    rcases mem_product.mp hmem with ⟨hmI, hpaI⟩; rcases mem_product.mp hpaI with ⟨hpI, haI⟩
    refine ⟨(n, t.1, t.2.1, t.2.2), mem_filter.mpr ⟨?_, hp, hpm, heq⟩, rfl⟩
    simp only [mem_product, mem_Icc]
    exact ⟨⟨Nat.zero_le n, hnN⟩, mem_Icc.mp hmI, mem_Icc.mp hpI, mem_Icc.mp haI⟩

private lemma card_primeFactors_le_log_two {k : ℕ} (hk : 1 ≤ k) :
    k.primeFactors.card ≤ Nat.log 2 k := by
  refine Nat.le_log_of_pow_le one_lt_two ?_
  calc 2 ^ k.primeFactors.card = ∏ _p ∈ k.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ k.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ k := Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)

private lemma card_tripleFinset_high_le (A B X : ℕ) :
    ((tripleFinset A B X).filter (fun t ↦ 1 ≤ t.2.2)).card ≤
      Nat.sqrt X * (Nat.log 2 X * Nat.log 2 X) := by
  let S := (Icc 1 (Nat.sqrt X)).biUnion fun k ↦
    (k.primeFactors ×ˢ Icc 1 (Nat.log 2 X)).image fun pa ↦ (k, pa.1, pa.2)
  have hsub : ((tripleFinset A B X).filter (fun t ↦ 1 ≤ t.2.2)).image
      (fun t ↦ (t.1 * t.2.1 ^ (2 * t.2.2), t.2.1, t.2.2)) ⊆ S := by
    intro u hu; rcases mem_image.mp hu with ⟨t, ht, rfl⟩
    rcases mem_filter.mp ht with ⟨ht0, ha1⟩; rcases mem_filter.mp ht0 with ⟨_, hp, hpm, hle, _⟩
    have hm1 : 1 ≤ t.1 := Nat.one_le_iff_ne_zero.mpr fun h ↦ hpm (h ▸ dvd_zero _)
    have hk_pos : 0 < t.1 * t.2.1 ^ (2 * t.2.2) := Nat.mul_pos hm1 (pow_pos hp.pos _)
    have hksq : (t.1 * t.2.1 ^ (2 * t.2.2)) ^ 2 ≤ X := by
      calc _ = t.1 ^ 2 * t.2.1 ^ (4 * t.2.2) := by ring
        _ ≤ t.1 ^ 2 * t.2.1 ^ (4 * t.2.2 + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
        _ ≤ X := hle
    have ha_log : t.2.2 ≤ Nat.log 2 X := Nat.le_log_of_pow_le one_lt_two <| by
      calc 2 ^ t.2.2 ≤ 2 ^ (4 * t.2.2 + 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
        _ ≤ t.2.1 ^ (4 * t.2.2 + 1) := Nat.pow_le_pow_left hp.two_le _
        _ ≤ t.1 ^ 2 * t.2.1 ^ (4 * t.2.2 + 1) := Nat.le_mul_of_pos_left _ (pow_pos hm1 2)
        _ ≤ X := hle
    refine mem_biUnion.mpr ⟨t.1 * t.2.1 ^ (2 * t.2.2),
      mem_Icc.mpr ⟨hk_pos, Nat.le_sqrt'.mpr hksq⟩,
      mem_image.mpr ⟨(t.2.1, t.2.2), mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
        dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _, hk_pos.ne'⟩,
        mem_Icc.mpr ⟨ha1, ha_log⟩⟩, rfl⟩⟩
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ (t.1 * t.2.1 ^ (2 * t.2.2), t.2.1, t.2.2))
      ↑((tripleFinset A B X).filter (fun t ↦ 1 ≤ t.2.2)) := by
    intro t₁ ht₁ t₂ ht₂ heq; have hp1 : t₁.2.1.Prime := (mem_filter.mp (mem_filter.mp ht₁).1).2.1
    have hp : t₁.2.1 = t₂.2.1 := congr_arg (fun u ↦ u.2.1) heq
    have ha : t₁.2.2 = t₂.2.2 := congr_arg (fun u ↦ u.2.2) heq
    have hm : t₁.1 = t₂.1 := Nat.eq_of_mul_eq_mul_right (pow_pos hp1.pos _)
      (by have h1 := congr_arg Prod.fst heq; dsimp at h1; simpa [hp, ha] using h1)
    rcases t₁ with ⟨m₁, p₁, a₁⟩; rcases t₂ with ⟨m₂, p₂, a₂⟩
    dsimp at hm hp ha; subst hm hp ha; rfl
  rw [← card_image_of_injOn hinj]
  calc _ ≤ S.card := card_le_card hsub
    _ ≤ ∑ k ∈ Icc 1 (Nat.sqrt X), ((k.primeFactors ×ˢ Icc 1 (Nat.log 2 X)).image
          fun pa ↦ (k, pa.1, pa.2)).card := card_biUnion_le
    _ ≤ ∑ _k ∈ Icc 1 (Nat.sqrt X), (Nat.log 2 X * Nat.log 2 X) := sum_le_sum fun k hk ↦ by
        refine card_image_le.trans ?_; rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.mul_le_mul_right _ ((card_primeFactors_le_log_two (mem_Icc.mp hk).1).trans
          (Nat.log_mono_right ((mem_Icc.mp hk).2.trans (Nat.sqrt_le_self X))))
    _ = Nat.sqrt X * (Nat.log 2 X * Nat.log 2 X) := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

private lemma card_tripleFinset_zero_eq (A B X : ℕ) :
    ((tripleFinset A B X).filter (fun t ↦ t.2.2 = 0)).card =
      ((pairFinset A B X).filter (fun mp ↦ ¬ mp.2 ∣ mp.1)).card := by
  refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1)) ?_ ?_ ?_
  · intro t ht; rcases mem_filter.mp ht with ⟨ht0, ha0⟩
    rcases mem_filter.mp ht0 with ⟨hmem, hp, hpm, hle, hmod⟩
    rcases mem_product.mp hmem with ⟨hmI, hpaI⟩; rcases mem_product.mp hpaI with ⟨hpI, _⟩
    rw [ha0, mul_zero, zero_add, pow_one] at hle hmod
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hmI, hpI⟩, hp, hle, hmod⟩, hpm⟩
  · intro t₁ ht₁ t₂ ht₂ hmp
    have ha1 : t₁.2.2 = 0 := (mem_filter.mp ht₁).2; have ha2 : t₂.2.2 = 0 := (mem_filter.mp ht₂).2
    rcases Prod.mk.inj hmp with ⟨hm, hp⟩
    rcases t₁ with ⟨m₁, p₁, a₁⟩; rcases t₂ with ⟨m₂, p₂, a₂⟩
    dsimp at hm hp ha1 ha2; subst hm hp ha1 ha2; rfl
  · intro mp hmp; rcases mem_filter.mp hmp with ⟨hmp0, hpm⟩
    rcases mem_filter.mp hmp0 with ⟨hmem, hp, hle, hmod⟩; rcases mem_product.mp hmem with ⟨hmI, hpI⟩
    refine ⟨(mp.1, mp.2, 0), mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hp, hpm, ?_, ?_⟩, rfl⟩, rfl⟩
    · exact mem_product.mpr ⟨hmI, mem_product.mpr ⟨hpI, mem_Icc.mpr ⟨le_rfl, Nat.zero_le X⟩⟩⟩
    · simpa using hle
    · simpa using hmod

private lemma card_pairFinset_dvd_le (A B X : ℕ) :
    ((pairFinset A B X).filter (fun mp ↦ mp.2 ∣ mp.1)).card ≤ Nat.sqrt X * Nat.log 2 X := by
  let S := (Icc 1 (Nat.sqrt X)).biUnion fun m ↦ m.primeFactors.image fun p ↦ (m, p)
  have hsub : (pairFinset A B X).filter (fun mp ↦ mp.2 ∣ mp.1) ⊆ S := by
    intro mp hmp; rcases mem_filter.mp hmp with ⟨hmp0, hdvd⟩
    rcases mem_filter.mp hmp0 with ⟨hmem, hp, hle, _⟩
    have hm1 : 1 ≤ mp.1 := (mem_Icc.mp (mem_product.mp hmem).1).1
    have hmsq : mp.1 ^ 2 ≤ X := (Nat.le_mul_of_pos_right _ hp.pos).trans hle
    refine mem_biUnion.mpr ⟨mp.1, mem_Icc.mpr ⟨hm1, Nat.le_sqrt'.mpr hmsq⟩,
      mem_image.mpr ⟨mp.2, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩, rfl⟩⟩
  calc _ ≤ S.card := card_le_card hsub
    _ ≤ ∑ m ∈ Icc 1 (Nat.sqrt X), (m.primeFactors.image fun p ↦ (m, p)).card := card_biUnion_le
    _ ≤ ∑ _m ∈ Icc 1 (Nat.sqrt X), Nat.log 2 X := sum_le_sum fun m hm ↦ card_image_le.trans <|
        (card_primeFactors_le_log_two (mem_Icc.mp hm).1).trans
          (Nat.log_mono_right ((mem_Icc.mp hm).2.trans (Nat.sqrt_le_self X)))
    _ = Nat.sqrt X * Nat.log 2 X := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

private lemma card_pairFinset_gt_le (A B X M : ℕ) (hM : 1 ≤ M) :
    (((pairFinset A B X).filter (fun mp ↦ M < mp.1)).card : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
  let S := (Ioc M (Nat.sqrt X)).biUnion fun m ↦ (Icc 1 (X / m ^ 2)).image fun p ↦ (m, p)
  have hsub : (pairFinset A B X).filter (fun mp ↦ M < mp.1) ⊆ S := by
    intro mp hmp; rcases mem_filter.mp hmp with ⟨hmp0, hmgt⟩
    rcases mem_filter.mp hmp0 with ⟨_, hp, hle, _⟩
    have hmsq : mp.1 ^ 2 ≤ X := (Nat.le_mul_of_pos_right _ hp.pos).trans hle
    refine mem_biUnion.mpr ⟨mp.1, mem_Ioc.mpr ⟨hmgt, Nat.le_sqrt'.mpr hmsq⟩,
      mem_image.mpr ⟨mp.2, mem_Icc.mpr ⟨hp.one_le,
        (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < mp.1) 2)).mpr (by rwa [mul_comm])⟩, rfl⟩⟩
  have hcard : ((pairFinset A B X).filter (fun mp ↦ M < mp.1)).card ≤
      ∑ m ∈ Ioc M (Nat.sqrt X), X / m ^ 2 := by
    calc _ ≤ S.card := card_le_card hsub
      _ ≤ ∑ m ∈ Ioc M (Nat.sqrt X), ((Icc 1 (X / m ^ 2)).image fun p ↦ (m, p)).card :=
          card_biUnion_le
      _ ≤ ∑ m ∈ Ioc M (Nat.sqrt X), X / m ^ 2 := sum_le_sum fun m _ ↦
          card_image_le.trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  calc _ ≤ ∑ m ∈ Ioc M (Nat.sqrt X), ((X / m ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ m ∈ Ioc M (Nat.sqrt X), (X : ℝ) / (m : ℝ) ^ 2 := sum_le_sum fun m _ ↦ by
        exact_mod_cast Nat.cast_div_le (m := X) (n := m ^ 2)
    _ = (X : ℝ) * ∑ m ∈ Ioc M (Nat.sqrt X), (1 : ℝ) / (m : ℝ) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (X : ℝ) * (1 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hM) (Nat.cast_nonneg X)
    _ = (X : ℝ) / (M : ℝ) := by ring

private lemma card_pairFinset_le_eq_sum {A B : ℕ} (hAB : Nat.Coprime A B) (X M : ℕ) :
    ∃ a : ℕ → ℤ, (∀ m : ℕ, Nat.Coprime m A → IsCoprime (a m) (A : ℤ)) ∧
      ((pairFinset A B X).filter (fun mp ↦ mp.1 ≤ M)).card =
        ∑ m ∈ Icc 1 M, if Nat.Coprime m A then
          Nat.primeCountingMod ((X : ℝ) / (m : ℝ) ^ 2) A (a m) else 0 := by
  have hinv : ∀ m : ℕ, Nat.Coprime m A →
      ∃ u : ℤ, IsCoprime (u * (B : ℤ)) (A : ℤ) ∧
        ∀ p : ℕ, ((m ^ 2 * p : ℕ) : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)] ↔
          (p : ℤ) ≡ u * (B : ℤ) [ZMOD (A : ℤ)] := fun m hm ↦ by
    rcases Nat.isCoprime_iff_coprime.mpr (hm.pow_left 2) with ⟨u, v, huv⟩
    have huA : IsCoprime u (A : ℤ) := ⟨((m ^ 2 : ℕ) : ℤ), v, by linarith⟩
    have hum : u * ((m ^ 2 : ℕ) : ℤ) ≡ 1 [ZMOD (A : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨v, by linarith⟩
    refine ⟨u, huA.mul_left (Nat.isCoprime_iff_coprime.mpr hAB.symm), fun p ↦ ⟨fun hmod ↦ ?_,
      fun hmod ↦ ?_⟩⟩
    · have h1 := hmod.mul_left u; have h2 := hum.mul_right (p : ℤ); rw [one_mul] at h2
      rw [show u * ((m ^ 2 * p : ℕ) : ℤ) = u * ((m ^ 2 : ℕ) : ℤ) * (p : ℤ) by push_cast; ring]
        at h1
      exact h2.symm.trans h1
    · have h1 := hmod.mul_left ((m ^ 2 : ℕ) : ℤ); have h2 := hum.mul_right (B : ℤ)
      rw [one_mul] at h2
      rw [show ((m ^ 2 : ℕ) : ℤ) * (u * (B : ℤ)) = u * ((m ^ 2 : ℕ) : ℤ) * (B : ℤ) by ring]
        at h1
      simpa [Nat.cast_mul] using h1.trans h2
  choose u hu_cop hu_iff using fun (m : ℕ) (hm : Nat.Coprime m A) ↦ hinv m hm
  let a : ℕ → ℤ := fun m ↦ if hm : Nat.Coprime m A then u m hm * (B : ℤ) else 0
  have ha_eq : ∀ m (hm : Nat.Coprime m A), a m = u m hm * (B : ℤ) := fun m hm ↦ by
    dsimp [a]; split_ifs; rfl
  refine ⟨a, fun m hm ↦ by rw [ha_eq m hm]; exact hu_cop m hm, ?_⟩
  have hpart : (pairFinset A B X).filter (fun mp ↦ mp.1 ≤ M) =
      (Icc 1 M).biUnion fun m ↦ ((Icc 1 X).filter (fun p ↦ p.Prime ∧ m ^ 2 * p ≤ X ∧
        ((m ^ 2 * p : ℕ) : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)])).image fun p ↦ (m, p) := by
    ext mp; simp only [pairFinset, mem_filter, mem_product, mem_Icc, mem_biUnion, mem_image]
    refine ⟨fun ⟨⟨⟨⟨hm1, _⟩, hpI⟩, hp, hle, hmod⟩, hmM⟩ ↦
      ⟨mp.1, ⟨hm1, hmM⟩, mp.2, ⟨hpI, hp, hle, hmod⟩, rfl⟩, ?_⟩
    rintro ⟨m, ⟨hm1, hmM⟩, p, ⟨hpI, hp, hle, hmod⟩, rfl⟩
    exact ⟨⟨⟨⟨hm1, (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans
      ((Nat.le_mul_of_pos_right _ hp.pos).trans hle)⟩, hpI⟩, hp, hle, hmod⟩, hmM⟩
  have hdisj : ((Icc 1 M : Finset ℕ) : Set ℕ).PairwiseDisjoint fun m ↦
      ((Icc 1 X).filter (fun p ↦ p.Prime ∧ m ^ 2 * p ≤ X ∧
        ((m ^ 2 * p : ℕ) : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)])).image fun p ↦ (m, p) := by
    intro m₁ _ m₂ _ hne; refine disjoint_left.mpr fun mp h1 h2 ↦ ?_
    rcases mem_image.mp h1 with ⟨p₁, _, rfl⟩; rcases mem_image.mp h2 with ⟨p₂, _, heq⟩
    exact hne (congr_arg Prod.fst heq).symm
  rw [hpart, card_biUnion hdisj]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [card_image_of_injective _ fun p₁ p₂ h ↦ congr_arg Prod.snd h]
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  by_cases hcop : Nat.Coprime m A
  · split_ifs; rw [ha_eq m hcop, Nat.primeCountingMod_def]; congr 1; ext p
    simp only [mem_filter, mem_Icc]
    refine ⟨fun ⟨⟨hp1, _⟩, hp, hle, hmod⟩ ↦ ⟨⟨hp1, ?_⟩, hp, (hu_iff m hcop p).mp hmod⟩,
      fun ⟨⟨hp1, hpfl⟩, hp, hmod⟩ ↦ ⟨⟨hp1, ?_⟩, hp, ?_, (hu_iff m hcop p).mpr hmod⟩⟩
    · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
      exact_mod_cast (by rwa [mul_comm] : p * m ^ 2 ≤ X)
    · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)] at hpfl
      have hpm : m ^ 2 * p ≤ X := by exact_mod_cast (by linarith : (m : ℝ) ^ 2 * (p : ℝ) ≤ X)
      exact (Nat.le_mul_of_pos_left _ (pow_pos hm1 2)).trans hpm
    · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)] at hpfl
      exact_mod_cast (by linarith : (m : ℝ) ^ 2 * (p : ℝ) ≤ X)
  · split_ifs; rw [card_eq_zero, filter_eq_empty_iff]
    rintro p _ ⟨_, _, hmod⟩
    set g := Nat.gcd m A
    rcases (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m A)).trans (Int.ModEq.dvd hmod.symm)
      with ⟨c₁, hc₁⟩
    rcases Int.natCast_dvd_natCast.mpr ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left m A) 2).mul_right p)
      with ⟨c₂, hc₂⟩
    have hg_dvd_B : g ∣ B := Int.natCast_dvd_natCast.mp
      ⟨(g : ℤ) * c₂ - c₁, by push_cast at hc₁ hc₂; linarith⟩
    exact hcop (Nat.dvd_one.mp
      (hAB.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_right m A) hg_dvd_B))

private lemma exists_nat_threshold_log_pow_eight :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → (Real.log (N : ℝ)) ^ 8 ≤ (N : ℝ) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.mp
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero)).2 1 zero_lt_one)
  refine ⟨max 16 (⌈R⌉₊ + 1), le_max_left _ _, fun N hN ↦ ?_⟩
  have hNp : (0 : ℝ) < N := by
    exact_mod_cast (by have := (le_max_left 16 _).trans hN; omega : 0 < N)
  have hlt := hR (N : ℝ) ((Nat.le_ceil R).trans
    (by exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN))))
  simp only [one_mul, add_zero] at hlt; exact (div_lt_one hNp).mp hlt |>.le

private lemma abs_apPrimePowerCount_sub_pairFinset_le {A B N : ℕ} (hB : 0 < B) (hBA : B < A)
    (hN16 : 16 ≤ N) (hlog8 : ∀ K : ℕ, N ≤ K → (Real.log (K : ℝ)) ^ 8 ≤ (K : ℝ)) :
    |(apPrimePowerCount A B N : ℝ) - ((pairFinset A B (A * N + B)).card : ℝ)| ≤
      (2 * (A : ℝ) * (1 / (Real.log 2) ^ 2 + 1 / Real.log 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases linear_prog_bounds hB hBA (by omega : 2 ≤ N) with ⟨hNp, hlogN, hX_ge_N, hX_le_2AN⟩
  set X : ℕ := A * N + B; have hXp : (0 : ℝ) < X := lt_of_lt_of_le hNp hX_ge_N
  have hlogX_ge : Real.log (N : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hNp hX_ge_N
  have hlogX1 : 1 ≤ Real.log (X : ℝ) :=
    (log_one_le_of_three_le (N : ℝ) (by exact_mod_cast (by omega : 3 ≤ N))).trans hlogX_ge
  have hid : (apPrimePowerCount A B N : ℝ) - ((pairFinset A B X).card : ℝ) =
      (((tripleFinset A B X).filter (fun t ↦ 1 ≤ t.2.2)).card : ℝ) -
      (((pairFinset A B X).filter (fun mp ↦ mp.2 ∣ mp.1)).card : ℝ) := by
    have hpart_t : (tripleFinset A B X).card =
        ((tripleFinset A B X).filter (fun t ↦ 1 ≤ t.2.2)).card +
        ((tripleFinset A B X).filter (fun t ↦ t.2.2 = 0)).card := by
      rw [← card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.2.2)]; congr 2; ext t; simp
    have hpart_p : (pairFinset A B X).card =
        ((pairFinset A B X).filter (fun mp ↦ ¬ mp.2 ∣ mp.1)).card +
        ((pairFinset A B X).filter (fun mp ↦ mp.2 ∣ mp.1)).card := by
      simpa using (card_filter_add_card_filter_not (fun mp : ℕ × ℕ ↦ ¬ mp.2 ∣ mp.1)).symm
    have hnat : apPrimePowerCount A B N +
        ((pairFinset A B X).filter (fun mp ↦ mp.2 ∣ mp.1)).card =
        ((tripleFinset A B X).filter (fun t ↦ 1 ≤ t.2.2)).card + (pairFinset A B X).card := by
      rw [apPrimePowerCount_eq_card_tripleFinset hB hBA N, hpart_t,
        card_tripleFinset_zero_eq, hpart_p]; omega
    have hc := congr_arg (Nat.cast : ℕ → ℝ) hnat; push_cast at hc; linarith
  have hlog2_X : ((Nat.log 2 X : ℕ) : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2, ← Real.log_pow]; exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0))
  have hsqrt_X : ((Nat.sqrt X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
  have hhi : (((tripleFinset A B X).filter (fun t ↦ 1 ≤ t.2.2)).card : ℝ) ≤
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) ^ 2 := by
    calc _ ≤ ((Nat.sqrt X * (Nat.log 2 X * Nat.log 2 X) : ℕ) : ℝ) :=
          by exact_mod_cast card_tripleFinset_high_le A B X
      _ = ((Nat.sqrt X : ℕ) : ℝ) * (((Nat.log 2 X : ℕ) : ℝ) * ((Nat.log 2 X : ℕ) : ℝ)) := by
          push_cast; ring
      _ ≤ Real.sqrt (X : ℝ) * ((Real.log (X : ℝ) / Real.log 2) *
            (Real.log (X : ℝ) / Real.log 2)) :=
          mul_le_mul hsqrt_X (mul_le_mul hlog2_X hlog2_X (Nat.cast_nonneg _) (by positivity))
            (by positivity) (Real.sqrt_nonneg _)
      _ = Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) ^ 2 := by ring
  have hdvd_bd : (((pairFinset A B X).filter (fun mp ↦ mp.2 ∣ mp.1)).card : ℝ) ≤
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) := by
    calc _ ≤ ((Nat.sqrt X * Nat.log 2 X : ℕ) : ℝ) :=
          by exact_mod_cast card_pairFinset_dvd_le A B X
      _ = ((Nat.sqrt X : ℕ) : ℝ) * ((Nat.log 2 X : ℕ) : ℝ) := by push_cast; ring
      _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) :=
          mul_le_mul hsqrt_X hlog2_X (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hsqrt_log4 : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 ≤ 2 * (A : ℝ) * (N : ℝ) := by
    have hlogX8 : (Real.log (X : ℝ)) ^ 8 ≤ (X : ℝ) := hlog8 X (by dsimp [X]; nlinarith)
    have hlogX4_le : (Real.log (X : ℝ)) ^ 4 ≤ Real.sqrt (X : ℝ) := by
      have hsq : ((Real.log (X : ℝ)) ^ 4) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hXp.le]
        linarith [show ((Real.log (X : ℝ)) ^ 4) ^ 2 = (Real.log (X : ℝ)) ^ 8 by ring]
      nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log (X : ℝ)) 4, Real.sqrt_nonneg (X : ℝ)]
    calc _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hlogX4_le (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt hXp.le
      _ ≤ 2 * (A : ℝ) * (N : ℝ) := hX_le_2AN
  have hcomb : Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) ^ 2 +
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) ≤
      (2 * (A : ℝ) * (1 / (Real.log 2) ^ 2 + 1 / Real.log 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlogN 2)]
    have hlogX_le2 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
    have hsum_le : Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) ^ 2 +
        Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) ≤
        Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          (1 / (Real.log 2) ^ 2 + 1 / Real.log 2) := by
      have h2 : Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) ≤
          Real.sqrt (X : ℝ) * ((Real.log (X : ℝ)) ^ 2 / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogX_le2 hlog2.le)
          (Real.sqrt_nonneg _)
      linarith [show Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) ^ 2 +
        Real.sqrt (X : ℝ) * ((Real.log (X : ℝ)) ^ 2 / Real.log 2) =
        Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          (1 / (Real.log 2) ^ 2 + 1 / Real.log 2) by ring]
    calc _ ≤ (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
            (1 / (Real.log 2) ^ 2 + 1 / Real.log 2)) * (Real.log (X : ℝ)) ^ 2 :=
          mul_le_mul hsum_le (pow_le_pow_left₀ hlogN.le hlogX_ge 2) (sq_nonneg _) (by positivity)
      _ = (1 / (Real.log 2) ^ 2 + 1 / Real.log 2) *
            (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) := by ring
      _ ≤ (1 / (Real.log 2) ^ 2 + 1 / Real.log 2) * (2 * (A : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_log4 (by positivity)
      _ = (2 * (A : ℝ) * (1 / (Real.log 2) ^ 2 + 1 / Real.log 2)) * (N : ℝ) := by ring
  rw [hid, abs_le]; constructor <;>
    linarith [show (0 : ℝ) ≤ (((tripleFinset A B X).filter (fun t ↦ 1 ≤ t.2.2)).card : ℝ) by
      positivity,
      show (0 : ℝ) ≤ (((pairFinset A B X).filter (fun mp ↦ mp.2 ∣ mp.1)).card : ℝ) by
      positivity]

private lemma small_m_params_bounds {A B N : ℕ} (hB : 0 < B) (hBA : B < A) (hN16 : 16 ≤ N)
    (hlog8 : (Real.log (N : ℝ)) ^ 8 ≤ (N : ℝ)) :
    let X : ℕ := A * N + B; let M : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    1 ≤ M ∧ (M : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 ∧ (Real.log (N : ℝ)) ^ 2 ≤ 2 * (M : ℝ) ∧
      ∀ m ∈ Icc 1 M, 3 ≤ X / m ^ 2 ∧
        ((X / m ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) ^ 2 ∧
        (X : ℝ) / (m : ℝ) ^ 2 < ((X / m ^ 2 : ℕ) : ℝ) + 1 ∧
        Real.sqrt (N : ℝ) ≤ (X : ℝ) / (m : ℝ) ^ 2 := by
  intro X M
  rcases linear_prog_bounds hB hBA (by omega : 2 ≤ N) with ⟨hNp, _, hXN, _⟩
  have hexp2 : Real.exp 2 ≤ 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) :=
    ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN16))
  have hM_le : (M : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hM_gt : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hM1 : 1 ≤ M := by dsimp [M]; exact Nat.le_floor (by norm_cast; nlinarith)
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM1
  have hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ) := by
    calc _ ≤ ((Real.log (N : ℝ)) ^ 2) ^ 4 := pow_le_pow_left₀ hMp.le hM_le 4
      _ = (Real.log (N : ℝ)) ^ 8 := by ring
      _ ≤ (N : ℝ) := hlog8
  have hsqrtN_ge4 : 4 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hNp.le]; exact_mod_cast hN16
  refine ⟨hM1, hM_le, by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM1], fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1; have hmp : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmM : (m : ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hm).2
  have hm2_le : (m : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    have h1 : ((m : ℝ) ^ 2) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hNp.le]
      calc _ = (m : ℝ) ^ 4 := by ring
        _ ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ hmp.le hmM 4
        _ ≤ (N : ℝ) := hM4
    nlinarith [sq_nonneg (m : ℝ), Real.sqrt_nonneg (N : ℝ)]
  have hsqrt_div : Real.sqrt (N : ℝ) ≤ (X : ℝ) / (m : ℝ) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hmp 2)]
    calc _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left hm2_le (Real.sqrt_nonneg _)
      _ = (N : ℝ) := Real.mul_self_sqrt hNp.le
      _ ≤ (X : ℝ) := hXN
  have hK_le : ((X / m ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) ^ 2 := by exact_mod_cast Nat.cast_div_le
  have hm2p : 0 < m ^ 2 := by positivity
  have hK_lt : (X : ℝ) / (m : ℝ) ^ 2 < ((X / m ^ 2 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast (by linarith [Nat.div_add_mod X (m ^ 2), Nat.mod_lt X hm2p] :
      X < (X / m ^ 2 + 1) * m ^ 2)
  exact ⟨by exact_mod_cast (by linarith : (3 : ℝ) ≤ ((X / m ^ 2 : ℕ) : ℝ)), hK_le, hK_lt, hsqrt_div⟩

private lemma abs_small_m_sw_and_round_err_le {A B N : ℕ} (hB : 0 < B) (hBA : B < A)
    (hAB : Nat.Coprime A B) {C_pi : ℝ} (hC_pi : 0 < C_pi)
    (hSW : ∀ (K : ℕ), 2 ≤ K → ∀ (a : ℤ), IsCoprime a (A : ℤ) →
      |(Nat.primeCountingMod (K : ℝ) A a : ℝ) - (K : ℝ) / ((A.totient : ℝ) * Real.log (K : ℝ))| ≤
        C_pi * (K : ℝ) / (Real.log (K : ℝ)) ^ 2)
    (hN16 : 16 ≤ N) (hlog8 : (Real.log (N : ℝ)) ^ 8 ≤ (N : ℝ)) :
    |(((pairFinset A B (A * N + B)).filter (fun mp ↦ mp.1 ≤ ⌊(Real.log (N : ℝ)) ^ 2⌋₊)).card : ℝ) -
        ∑ m ∈ Icc 1 ⌊(Real.log (N : ℝ)) ^ 2⌋₊,
          (if Nat.Coprime m A then (1 : ℝ) else 0) *
            (((A * N + B : ℕ) : ℝ) / (m : ℝ) ^ 2 /
              ((A.totient : ℝ) * Real.log (((A * N + B : ℕ) : ℝ) / (m : ℝ) ^ 2)))| ≤
      (128 * C_pi * (A : ℝ) + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  set X : ℕ := A * N + B; set M : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊; have hA1 : 1 ≤ A := by omega
  have htot_pos : (0 : ℝ) < A.totient := by exact_mod_cast Nat.totient_pos.mpr hA1
  have htot1 : (1 : ℝ) ≤ A.totient := by exact_mod_cast Nat.totient_pos.mpr hA1
  rcases linear_prog_bounds hB hBA (by omega : 2 ≤ N) with ⟨hNp, hlogN, _, hX_le_2AN⟩
  have hsqrtN_ge4 : 4 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hNp.le]; exact_mod_cast hN16
  rcases small_m_params_bounds hB hBA hN16 hlog8 with ⟨_, hM_le, _, hKm⟩
  obtain ⟨a, ha_cop, hsum_eq⟩ := card_pairFinset_le_eq_sum hAB X M
  let S0 : ℝ := ∑ m ∈ Icc 1 M, (if Nat.Coprime m A then (1 : ℝ) else 0) *
    (((X / m ^ 2 : ℕ) : ℝ) / ((A.totient : ℝ) * Real.log ((X / m ^ 2 : ℕ) : ℝ)))
  have hsw : |(((pairFinset A B X).filter (fun mp ↦ mp.1 ≤ M)).card : ℝ) - S0| ≤
      (128 * C_pi * (A : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [hsum_eq, Nat.cast_sum]; dsimp [S0]; rw [← sum_sub_distrib]
    calc _ ≤ ∑ m ∈ Icc 1 M, |_| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Icc 1 M, (32 * C_pi * (A : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            ((1 : ℝ) / (m : ℝ) ^ 2) := sum_le_sum fun m hm ↦ by
          by_cases hcop : Nat.Coprime m A
          · split_ifs; rw [one_mul]
            rcases hKm m hm with ⟨hK3, hK_le, hK_lt, hsqrt_div⟩
            set K := X / m ^ 2; have hKp : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
            have hK_ge : Real.sqrt (N : ℝ) / 2 ≤ (K : ℝ) := by linarith
            have hlogK_ge : Real.log (N : ℝ) / 4 ≤ Real.log (K : ℝ) := by
              have h1 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) / 2 := by
                have hsq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ (Real.sqrt (N : ℝ) / 2) ^ 2 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
                  norm_num; rw [← Real.sqrt_eq_rpow]; nlinarith
                nlinarith [Real.rpow_nonneg hNp.le (1 / 4 : ℝ), Real.sqrt_nonneg (N : ℝ)]
              have h2 := Real.log_le_log (Real.rpow_pos_of_pos hNp _) (h1.trans hK_ge)
              rw [Real.log_rpow hNp] at h2; linarith
            have hden : (Real.log (N : ℝ)) ^ 2 / 16 ≤ (Real.log (K : ℝ)) ^ 2 := by
              calc _ = (Real.log (N : ℝ) / 4) ^ 2 := by ring
                _ ≤ (Real.log (K : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hlogK_ge 2
            have hfl : ⌊(X : ℝ) / (m : ℝ) ^ 2⌋₊ = K :=
              (Nat.floor_eq_iff (by positivity)).mpr ⟨hK_le, hK_lt⟩
            have hpi_eq : Nat.primeCountingMod ((X : ℝ) / (m : ℝ) ^ 2) A (a m) =
                Nat.primeCountingMod (K : ℝ) A (a m) := by
              rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def, Nat.floor_natCast, hfl]
            rw [hpi_eq]
            refine (hSW K (by omega) (a m) (ha_cop m hcop)).trans ?_
            calc _ ≤ C_pi * ((2 * (A : ℝ) * (N : ℝ)) / (m : ℝ) ^ 2) /
                    ((Real.log (N : ℝ)) ^ 2 / 16) :=
                  div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
                    (hK_le.trans (div_le_div_of_nonneg_right hX_le_2AN (sq_nonneg _))) hC_pi.le)
                    (by positivity) hden
              _ = (32 * C_pi * (A : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
                    ((1 : ℝ) / (m : ℝ) ^ 2) := by ring
          · split_ifs; norm_num; positivity
      _ ≤ (128 * C_pi * (A : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_four M) (by positivity)).trans_eq
            (by ring)
  have hround : |S0 - ∑ m ∈ Icc 1 M, (if Nat.Coprime m A then (1 : ℝ) else 0) *
      (((X : ℝ) / (m : ℝ) ^ 2) / ((A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)))| ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    dsimp [S0]; rw [← sum_sub_distrib]
    calc _ ≤ ∑ m ∈ Icc 1 M, |_| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Icc 1 M, (1 : ℝ) := sum_le_sum fun m hm ↦ by
          rw [← mul_sub, abs_mul]
          refine mul_le_of_le_one_left (abs_nonneg _) (by split_ifs <;> norm_num) |>.trans ?_
          rcases hKm m hm with ⟨hK3, hK_le, hK_lt, _⟩
          set K := X / m ^ 2; have hKp : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
          have hlogK1 := log_one_le_of_three_le (K : ℝ) (by exact_mod_cast hK3)
          have hlogK_le : Real.log (K : ℝ) ≤ Real.log ((X : ℝ) / (m : ℝ) ^ 2) :=
            Real.log_le_log hKp hK_le
          have hlogXm_pos : 0 < Real.log ((X : ℝ) / (m : ℝ) ^ 2) := by linarith
          have hlog_hi : Real.log ((X : ℝ) / (m : ℝ) ^ 2) ≤ Real.log (K : ℝ) + 1 / (K : ℝ) := by
            have := Real.log_le_log (lt_of_lt_of_le hKp hK_le) hK_lt.le
            linarith [log_add_one_div_self_le hKp]
          have hub : ((X : ℝ) / (m : ℝ) ^ 2) /
                ((A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)) -
              (K : ℝ) / ((A.totient : ℝ) * Real.log (K : ℝ)) ≤ 1 := by
            have h1 := div_le_div₀ (by positivity) hK_lt.le
              (mul_pos htot_pos (by linarith)) (mul_le_mul_of_nonneg_left hlogK_le htot_pos.le)
            have h2 : ((K : ℝ) + 1) / ((A.totient : ℝ) * Real.log (K : ℝ)) -
                (K : ℝ) / ((A.totient : ℝ) * Real.log (K : ℝ)) =
                1 / ((A.totient : ℝ) * Real.log (K : ℝ)) := by ring
            have h3 : 1 / ((A.totient : ℝ) * Real.log (K : ℝ)) ≤ 1 :=
              div_le_one_of_le₀ (by nlinarith) (by positivity)
            linarith
          have hlb : (K : ℝ) / ((A.totient : ℝ) * Real.log (K : ℝ)) -
              ((X : ℝ) / (m : ℝ) ^ 2) /
                ((A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)) ≤ 1 := by
            have h1 := div_le_div_of_nonneg_right hK_le (mul_nonneg htot_pos.le hlogXm_pos.le)
            have h2 : (K : ℝ) / ((A.totient : ℝ) * Real.log (K : ℝ)) -
                (K : ℝ) / ((A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)) =
                ((K : ℝ) * (Real.log ((X : ℝ) / (m : ℝ) ^ 2) - Real.log (K : ℝ))) /
                  ((A.totient : ℝ) * Real.log (K : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)) := by
              field_simp [htot_pos.ne', (by linarith : Real.log (K : ℝ) ≠ 0), hlogXm_pos.ne']
            have hnum : (K : ℝ) * (Real.log ((X : ℝ) / (m : ℝ) ^ 2) - Real.log (K : ℝ)) ≤ 1 :=
              (mul_le_mul_of_nonneg_left (by linarith) hKp.le).trans_eq (mul_one_div_cancel hKp.ne')
            have hden1 : 1 ≤ (A.totient : ℝ) * Real.log (K : ℝ) *
                Real.log ((X : ℝ) / (m : ℝ) ^ 2) :=
              one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le htot1 hlogK1) (hlogK1.trans hlogK_le)
            have h3 : ((K : ℝ) * (Real.log ((X : ℝ) / (m : ℝ) ^ 2) - Real.log (K : ℝ))) /
                ((A.totient : ℝ) * Real.log (K : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)) ≤ 1 := by
              rw [div_le_one (mul_pos (mul_pos htot_pos (by linarith)) hlogXm_pos)]; linarith
            linarith
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
      _ = (M : ℝ) := by simp
      _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          rw [le_div_iff₀ (pow_pos hlogN 2)]
          have hlog1 := log_one_le_of_three_le (N : ℝ) (by exact_mod_cast (by omega : 3 ≤ N))
          calc _ ≤ (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right hM_le (sq_nonneg _)
            _ = (Real.log (N : ℝ)) ^ 4 := by ring
            _ ≤ (Real.log (N : ℝ)) ^ 8 := by
                have h4 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ hlog1
                nlinarith [sq_nonneg ((Real.log (N : ℝ)) ^ 4),
                  show ((Real.log (N : ℝ)) ^ 4) ^ 2 = (Real.log (N : ℝ)) ^ 8 by ring]
            _ ≤ (N : ℝ) := hlog8
  have htri : |(((pairFinset A B X).filter (fun mp ↦ mp.1 ≤ M)).card : ℝ) -
      ∑ m ∈ Icc 1 M, (if Nat.Coprime m A then (1 : ℝ) else 0) *
        (((X : ℝ) / (m : ℝ) ^ 2) / ((A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)))| ≤
      (128 * C_pi * (A : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    simpa [sub_add_sub_cancel] using (abs_add_le _ _).trans (add_le_add hsw hround)
  exact htri.trans_eq (by ring)

private lemma abs_small_m_main_sub_euler_le {A B N : ℕ} (hB : 0 < B) (hBA : B < A)
    (hN16 : 16 ≤ N) (hlog8 : (Real.log (N : ℝ)) ^ 8 ≤ (N : ℝ)) :
    |(∑ m ∈ Icc 1 ⌊(Real.log (N : ℝ)) ^ 2⌋₊,
        (if Nat.Coprime m A then (1 : ℝ) else 0) *
          (((A * N + B : ℕ) : ℝ) / (m : ℝ) ^ 2 /
            ((A.totient : ℝ) * Real.log (((A * N + B : ℕ) : ℝ) / (m : ℝ) ^ 2)))) -
      ((Real.pi ^ 2 / 6) * ∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹)) *
        ((N : ℝ) / Real.log (N : ℝ))| ≤
      (16 * (A : ℝ) * (Real.log (2 * (A : ℝ)) + 2) + 4 * (A : ℝ) +
        2 * (A : ℝ) * (Real.pi ^ 2 / 6)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  set X : ℕ := A * N + B; set M : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  set c_A : ℝ := (Real.pi ^ 2 / 6) * ∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹)
  have hA1 : 1 ≤ A := by omega
  have htot_pos : (0 : ℝ) < A.totient := by exact_mod_cast Nat.totient_pos.mpr hA1
  have htot1 : (1 : ℝ) ≤ A.totient := by exact_mod_cast Nat.totient_pos.mpr hA1
  rcases linear_prog_bounds hB hBA (by omega : 2 ≤ N) with ⟨hNp, hlogN, hX_ge_N, hX_le_2AN⟩
  have hXp : (0 : ℝ) < X := lt_of_lt_of_le hNp hX_ge_N
  rcases small_m_params_bounds hB hBA hN16 hlog8 with ⟨hM1, _, hlog2_le_2M, hKm⟩
  let S1 : ℝ := ∑ m ∈ Icc 1 M, (if Nat.Coprime m A then (1 : ℝ) else 0) *
    (((X : ℝ) / (m : ℝ) ^ 2) / ((A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)))
  let S2 : ℝ := ∑ m ∈ Icc 1 M, (if Nat.Coprime m A then (1 : ℝ) else 0) *
    (((X : ℝ) / (m : ℝ) ^ 2) / ((A.totient : ℝ) * Real.log (N : ℝ)))
  let S3 : ℝ := ∑ m ∈ Icc 1 M, (if Nat.Coprime m A then (1 : ℝ) else 0) *
    (((A : ℝ) * (N : ℝ) / (m : ℝ) ^ 2) / ((A.totient : ℝ) * Real.log (N : ℝ)))
  have hlog2A_nn : 0 ≤ Real.log (2 * (A : ℝ)) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ A by exact_mod_cast hA1])
  have h12 : |S1 - S2| ≤
      (16 * (A : ℝ) * (Real.log (2 * (A : ℝ)) + 2)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    dsimp [S1, S2]; rw [← sum_sub_distrib]
    calc _ ≤ ∑ m ∈ Icc 1 M, |_| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Icc 1 M, (4 * (A : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            (Real.log (2 * (A : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2) +
              2 * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) := sum_le_sum fun m hm ↦ by
          rw [← mul_sub, abs_mul]
          refine mul_le_of_le_one_left (abs_nonneg _) (by split_ifs <;> norm_num) |>.trans ?_
          have hmp : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.mp hm).1
          have hlog_xm_ge : Real.log (N : ℝ) / 2 ≤ Real.log ((X : ℝ) / (m : ℝ) ^ 2) := by
            rw [← Real.log_sqrt hNp.le]; exact Real.log_le_log (by positivity) (hKm m hm).2.2.2
          have hlog_xm_pos : 0 < Real.log ((X : ℝ) / (m : ℝ) ^ 2) := by linarith
          have hdiff_log : |Real.log (N : ℝ) - Real.log ((X : ℝ) / (m : ℝ) ^ 2)| ≤
              Real.log (2 * (A : ℝ)) + 2 * Real.log (m : ℝ) := by
            rw [Real.log_div hXp.ne' (pow_ne_zero 2 hmp.ne'), Real.log_pow]; push_cast
            have hX_lo := Real.log_le_log hNp hX_ge_N; have hX_hi := Real.log_le_log hXp hX_le_2AN
            rw [Real.log_mul (by positivity) hNp.ne'] at hX_hi; have := Real.log_natCast_nonneg m
            rw [abs_le]; constructor <;> linarith
          have hrew : ((X : ℝ) / (m : ℝ) ^ 2) /
                ((A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)) -
              ((X : ℝ) / (m : ℝ) ^ 2) / ((A.totient : ℝ) * Real.log (N : ℝ)) =
              ((X : ℝ) / (m : ℝ) ^ 2) * (Real.log (N : ℝ) - Real.log ((X : ℝ) / (m : ℝ) ^ 2)) /
                ((A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2) * Real.log (N : ℝ)) := by
            field_simp [htot_pos.ne', hlog_xm_pos.ne', hlogN.ne']
          rw [hrew, abs_div, abs_mul, abs_of_nonneg (div_nonneg hXp.le (sq_nonneg _)),
            abs_of_pos (mul_pos (mul_pos htot_pos hlog_xm_pos) hlogN)]
          have hden_ge : (Real.log (N : ℝ)) ^ 2 / 2 ≤
              (A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2) * Real.log (N : ℝ) := by
            calc _ = 1 * (Real.log (N : ℝ) / 2) * Real.log (N : ℝ) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right
                  (mul_le_mul htot1 hlog_xm_ge (by positivity) htot_pos.le) hlogN.le
          calc _ ≤ ((2 * (A : ℝ) * (N : ℝ)) / (m : ℝ) ^ 2) *
                  (Real.log (2 * (A : ℝ)) + 2 * Real.log (m : ℝ)) /
                  ((Real.log (N : ℝ)) ^ 2 / 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (div_le_div_of_nonneg_right hX_le_2AN (sq_nonneg _))
                    hdiff_log (abs_nonneg _) (by positivity)) (by positivity) hden_ge
            _ = (4 * (A : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
                  (Real.log (2 * (A : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2) +
                    2 * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) := by ring
      _ = (4 * (A : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            (Real.log (2 * (A : ℝ)) * (∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) +
              2 * ∑ m ∈ Icc 1 M, Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ (4 * (A : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            (Real.log (2 * (A : ℝ)) * 4 + 2 * 4) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_four M) hlog2A_nn)
            (mul_le_mul_of_nonneg_left (sum_Icc_log_div_sq_le M) (by norm_num))) (by positivity)
      _ = (16 * (A : ℝ) * (Real.log (2 * (A : ℝ)) + 2)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          ring
  have h23 : |S2 - S3| ≤ (4 * (A : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hid : S2 - S3 = ((B : ℝ) / ((A.totient : ℝ) * Real.log (N : ℝ))) *
        ∑ m ∈ Icc 1 M, (if Nat.Coprime m A then (1 : ℝ) else 0) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
      dsimp [S2, S3, X]; rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun m _ ↦ ?_; push_cast; ring
    have hsum_le4 : (∑ m ∈ Icc 1 M,
        (if Nat.Coprime m A then (1 : ℝ) else 0) * ((1 : ℝ) / (m : ℝ) ^ 2)) ≤ 4 :=
      (sum_le_sum fun m _ ↦ mul_le_of_le_one_left (by positivity)
        (by split_ifs <;> norm_num)).trans (sum_Icc_inv_sq_le_four M)
    rw [hid, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (sum_nonneg fun m _ ↦ by split_ifs <;> positivity)]
    calc ((B : ℝ) / ((A.totient : ℝ) * Real.log (N : ℝ))) * _
        ≤ ((A : ℝ) / (1 * Real.log (N : ℝ))) * 4 :=
          mul_le_mul (div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hBA.le)
            (by positivity) (mul_le_mul_of_nonneg_right htot1 hlogN.le)) hsum_le4
            (sum_nonneg fun m _ ↦ by split_ifs <;> positivity) (by positivity)
      _ = (4 * (A : ℝ) * Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ 2 := by field_simp [hlogN.ne']
      _ ≤ (4 * (A : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_sub_one_of_pos hNp]) (by positivity)) (sq_nonneg _)
  have h3e : |S3 - c_A * ((N : ℝ) / Real.log (N : ℝ))| ≤
      (2 * (A : ℝ) * (Real.pi ^ 2 / 6)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hcA_eq : c_A = ((A : ℝ) / (A.totient : ℝ)) *
        ((Real.pi ^ 2 / 6) * ∏ p ∈ A.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) := by
      dsimp [c_A]; rw [← div_totient_mul_prod_one_sub_inv_sq hA1]; ring
    have hid : S3 - c_A * ((N : ℝ) / Real.log (N : ℝ)) =
        (((A : ℝ) * (N : ℝ)) / ((A.totient : ℝ) * Real.log (N : ℝ))) *
          ((∑ m ∈ Icc 1 M, if Nat.Coprime m A then (1 : ℝ) / (m : ℝ) ^ 2 else 0) -
            (Real.pi ^ 2 / 6) * ∏ p ∈ A.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) := by
      rw [hcA_eq]; dsimp [S3]
      have hsum_rew : (∑ m ∈ Icc 1 M, (if Nat.Coprime m A then (1 : ℝ) else 0) *
            (((A : ℝ) * (N : ℝ) / (m : ℝ) ^ 2) / ((A.totient : ℝ) * Real.log (N : ℝ)))) =
          (((A : ℝ) * (N : ℝ)) / ((A.totient : ℝ) * Real.log (N : ℝ))) *
            ∑ m ∈ Icc 1 M, if Nat.Coprime m A then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
        rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp; ring
      rw [hsum_rew]; ring
    rw [hid, abs_mul, abs_of_nonneg (by positivity)]
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have hpi_ge : 1 ≤ Real.pi ^ 2 / 6 := by nlinarith
    have hlogN1 := log_one_le_of_three_le (N : ℝ) (by exact_mod_cast (by omega : 3 ≤ N))
    have hM_den : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (M : ℝ) := by linarith
    calc _ ≤ (((A : ℝ) * (N : ℝ)) / (1 * Real.log (N : ℝ))) * (1 / (M : ℝ)) :=
          mul_le_mul (div_le_div₀ (by positivity) le_rfl (by positivity)
            (mul_le_mul_of_nonneg_right htot1 hlogN.le))
            (abs_sum_Icc_coprime_inv_sq_sub_le hA1 hM1) (abs_nonneg _) (by positivity)
      _ = (((A : ℝ) * (N : ℝ)) / Real.log (N : ℝ)) * (1 / (M : ℝ)) := by rw [one_mul]
      _ ≤ (((A : ℝ) * (N : ℝ)) / Real.log (N : ℝ)) * (1 / ((Real.log (N : ℝ)) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (div_pos (pow_pos hlogN 2) two_pos) hM_den)
            (by positivity)
      _ = (2 * (A : ℝ) / Real.log (N : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ (2 * (A : ℝ) * (Real.pi ^ 2 / 6)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNp.le) (sq_nonneg _)
          rw [div_le_iff₀ hlogN]
          calc 2 * (A : ℝ) = (2 * (A : ℝ)) * 1 := by ring
            _ ≤ (2 * (A : ℝ)) * ((Real.pi ^ 2 / 6) * Real.log (N : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (one_le_mul_of_one_le_of_one_le hpi_ge hlogN1) (by positivity)
            _ = 2 * (A : ℝ) * (Real.pi ^ 2 / 6) * Real.log (N : ℝ) := by ring
  calc |S1 - c_A * ((N : ℝ) / Real.log (N : ℝ))|
      ≤ (16 * (A : ℝ) * (Real.log (2 * (A : ℝ)) + 2)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
          (4 * (A : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
          (2 * (A : ℝ) * (Real.pi ^ 2 / 6)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
        abs_sub_le_of_three h12 h23 h3e
    _ = (16 * (A : ℝ) * (Real.log (2 * (A : ℝ)) + 2) + 4 * (A : ℝ) +
          2 * (A : ℝ) * (Real.pi ^ 2 / 6)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring

/-- Explicit error bound for Lemma 2.3: for $0 < B < A$ with
$\gcd(A, B) = 1$, there exists $C > 0$ such that for all $N \ge 2$,
$$\left|\gamma_{A,B}(N) - \frac{\pi^2}{6} \prod_{p \mid A} (1 + p^{-1}) \frac{N}{\log N}\right|
  \le \frac{C N}{(\log N)^2}.$$ -/
theorem exists_abs_apPrimePowerCount_sub_le {A B : ℕ} (hB : 0 < B) (hBA : B < A)
    (hAB : Nat.Coprime A B) :
    ∃ C > 0, ∀ (N : ℕ), 2 ≤ N →
      |(apPrimePowerCount A B N : ℝ) -
        (Real.pi ^ 2 / 6) * (∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹)) *
          ((N : ℝ) / Real.log (N : ℝ))| ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hA1 : 1 ≤ A := by omega
  obtain ⟨C_pi, hC_pi, hSW⟩ := exists_abs_primeCountingMod_nat_sub_le hA1
  obtain ⟨N₀, hN₀16, hlog8⟩ := exists_nat_threshold_log_pow_eight
  set c_A : ℝ := (Real.pi ^ 2 / 6) * ∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹)
  have hcA_nn : 0 ≤ c_A := mul_nonneg (by positivity) (prod_nonneg fun p _ ↦ by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN0 : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
  have hlog2A_nn : 0 ≤ Real.log (2 * (A : ℝ)) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ A by exact_mod_cast hA1])
  let C_small : ℝ := ((N₀ : ℝ) + 1 + c_A * (N₀ : ℝ) / Real.log 2) * (Real.log (N₀ : ℝ)) ^ 2 / 2
  let C_big : ℝ := 2 * (A : ℝ) * (1 / (Real.log 2) ^ 2 + 1 / Real.log 2) + 4 * (A : ℝ) +
    128 * C_pi * (A : ℝ) + 1 + 16 * (A : ℝ) * (Real.log (2 * (A : ℝ)) + 2) + 4 * (A : ℝ) +
    2 * (A : ℝ) * (Real.pi ^ 2 / 6) + 1
  let C : ℝ := max C_small C_big; have hC_pos : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  rcases linear_prog_bounds hB hBA hN with ⟨hNp, hlogN, _, hX_le_2AN⟩
  have hlogN_ge2 : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hN)
  by_cases hN_big : N₀ ≤ N
  · set X : ℕ := A * N + B; set M : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    have hlogN_ge1 := log_one_le_of_three_le (N : ℝ) (by exact_mod_cast (by omega : 3 ≤ N))
    have hM1 : 1 ≤ M := by dsimp [M]; exact Nat.le_floor (by norm_cast; exact one_le_pow₀ hlogN_ge1)
    have hlog2_le_2M : (Real.log (N : ℝ)) ^ 2 ≤ 2 * (M : ℝ) := by
      have := (Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ 2)).le
      linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM1]
    have hm_gt_bd : |((pairFinset A B X).card : ℝ) -
        (((pairFinset A B X).filter (fun mp ↦ mp.1 ≤ M)).card : ℝ)| ≤
        (4 * (A : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have hpart_m : (pairFinset A B X).card =
          ((pairFinset A B X).filter (fun mp ↦ mp.1 ≤ M)).card +
          ((pairFinset A B X).filter (fun mp ↦ M < mp.1)).card := by
        rw [← card_filter_add_card_filter_not (fun mp : ℕ × ℕ ↦ mp.1 ≤ M)]; congr 2; ext mp; simp
      have hid : ((pairFinset A B X).card : ℝ) -
          (((pairFinset A B X).filter (fun mp ↦ mp.1 ≤ M)).card : ℝ) =
          (((pairFinset A B X).filter (fun mp ↦ M < mp.1)).card : ℝ) := by
        have hc := congr_arg (Nat.cast : ℕ → ℝ) hpart_m; push_cast at hc; linarith
      rw [hid, abs_of_nonneg (Nat.cast_nonneg _)]
      calc _ ≤ (X : ℝ) / (M : ℝ) := card_pairFinset_gt_le A B X M hM1
        _ ≤ (2 * (A : ℝ) * (N : ℝ)) / ((Real.log (N : ℝ)) ^ 2 / 2) :=
            div_le_div₀ (by positivity) hX_le_2AN (by positivity) (by linarith)
        _ = (4 * (A : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    have h1 := abs_apPrimePowerCount_sub_pairFinset_le hB hBA (hN₀16.trans hN_big)
      fun K hNK ↦ hlog8 K (hN_big.trans hNK)
    have h2 := abs_small_m_sw_and_round_err_le hB hBA hAB hC_pi hSW
      (hN₀16.trans hN_big) (hlog8 N hN_big)
    have h3 := abs_small_m_main_sub_euler_le hB hBA (hN₀16.trans hN_big) (hlog8 N hN_big)
    let S1 : ℝ := ∑ m ∈ Icc 1 M, (if Nat.Coprime m A then (1 : ℝ) else 0) *
      (((X : ℝ) / (m : ℝ) ^ 2) / ((A.totient : ℝ) * Real.log ((X : ℝ) / (m : ℝ) ^ 2)))
    have h13 := abs_sub_le_of_three h1 hm_gt_bd h2
    calc |(apPrimePowerCount A B N : ℝ) - c_A * ((N : ℝ) / Real.log (N : ℝ))|
        ≤ |(apPrimePowerCount A B N : ℝ) - S1| + |S1 - c_A * ((N : ℝ) / Real.log (N : ℝ))| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            ((apPrimePowerCount A B N : ℝ) - S1) (S1 - c_A * ((N : ℝ) / Real.log (N : ℝ)))
      _ ≤ C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          have hnum : 2 * (A : ℝ) * (1 / (Real.log 2) ^ 2 + 1 / Real.log 2) + 4 * (A : ℝ) +
              (128 * C_pi * (A : ℝ) + 1) + (16 * (A : ℝ) * (Real.log (2 * (A : ℝ)) + 2) +
              4 * (A : ℝ) + 2 * (A : ℝ) * (Real.pi ^ 2 / 6)) ≤ C_big := by dsimp [C_big]; linarith
          calc _ ≤ ((2 * (A : ℝ) * (1 / (Real.log 2) ^ 2 + 1 / Real.log 2)) *
                  (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
                (4 * (A : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
                (128 * C_pi * (A : ℝ) + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) +
                (16 * (A : ℝ) * (Real.log (2 * (A : ℝ)) + 2) + 4 * (A : ℝ) +
                  2 * (A : ℝ) * (Real.pi ^ 2 / 6)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
                add_le_add h13 h3
            _ = (2 * (A : ℝ) * (1 / (Real.log 2) ^ 2 + 1 / Real.log 2) + 4 * (A : ℝ) +
                  (128 * C_pi * (A : ℝ) + 1) + (16 * (A : ℝ) * (Real.log (2 * (A : ℝ)) + 2) +
                  4 * (A : ℝ) + 2 * (A : ℝ) * (Real.pi ^ 2 / 6))) *
                (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
            _ ≤ C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hNp.le) (sq_nonneg _)
      _ ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hNp.le) (sq_nonneg _)
  · push Not at hN_big
    have hN_le_N0 : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN_big.le
    have hcnt_le : (apPrimePowerCount A B N : ℝ) ≤ (N₀ : ℝ) + 1 := by
      have := (Nat.cast_le.mpr (apPrimePowerCount_le_succ A B N) :
        (apPrimePowerCount A B N : ℝ) ≤ ((N + 1 : ℕ) : ℝ))
      push_cast at this; linarith
    have hmain_le : c_A * ((N : ℝ) / Real.log (N : ℝ)) ≤ c_A * (N₀ : ℝ) / Real.log 2 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
        (div_le_div₀ (Nat.cast_nonneg N₀) hN_le_N0 hlog2 hlogN_ge2) hcA_nn
    have habs : |(apPrimePowerCount A B N : ℝ) - c_A * ((N : ℝ) / Real.log (N : ℝ))| ≤
        (N₀ : ℝ) + 1 + c_A * (N₀ : ℝ) / Real.log 2 := by
      rw [abs_le]; have h1 : 0 ≤ (apPrimePowerCount A B N : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ c_A * ((N : ℝ) / Real.log (N : ℝ)) := by positivity
      exact ⟨by linarith, by linarith⟩
    rw [le_div_iff₀ (pow_pos hlogN 2)]
    calc _ ≤ ((N₀ : ℝ) + 1 + c_A * (N₀ : ℝ) / Real.log 2) * (Real.log (N₀ : ℝ)) ^ 2 :=
          mul_le_mul habs (pow_le_pow_left₀ hlogN.le (Real.log_le_log hNp hN_le_N0) 2)
            (sq_nonneg _) (by positivity)
      _ = C_small * 2 := by dsimp [C_small]; ring
      _ ≤ C * (N : ℝ) := mul_le_mul (le_max_left _ _) (by exact_mod_cast hN) (by norm_num) hC_pos.le

/-- `IsBigO` form of Lemma 2.3: for $0 < B < A$ with $\gcd(A, B) = 1$,
$$\gamma_{A,B}(N) - \frac{\pi^2}{6} \prod_{p \mid A} (1 + p^{-1}) \frac{N}{\log N}
  = O\!\left(\frac{N}{(\log N)^2}\right).$$ -/
theorem apPrimePowerCount_isBigO {A B : ℕ} (hB : 0 < B) (hBA : B < A) (hAB : Nat.Coprime A B) :
    (fun N : ℕ ↦ (apPrimePowerCount A B N : ℝ) -
      (Real.pi ^ 2 / 6) * (∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹)) *
        ((N : ℝ) / Real.log (N : ℝ))) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C, _, hbd⟩ := exists_abs_apPrimePowerCount_sub_le hB hBA hAB
  rw [isBigO_iff]; refine ⟨C, eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hNp.le (sq_nonneg _))]
  exact (hbd N hN).trans_eq (mul_div_assoc C (N : ℝ) ((Real.log (N : ℝ)) ^ 2))

/-- Eventual upper bound for $\gamma_{A,B}(N)$: for $0 < B < A$ with $\gcd(A, B) = 1$ and any
$c > 1$, $\gamma_{A,B}(N) \le c \frac{\pi^2}{6} \prod_{p \mid A} (1 + p^{-1}) \frac{N}{\log N}$
for all sufficiently large $N$. -/
theorem eventually_apPrimePowerCount_le {A B : ℕ} (hB : 0 < B) (hBA : B < A)
    (hAB : Nat.Coprime A B) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ N : ℕ in atTop,
      (apPrimePowerCount A B N : ℝ) ≤
        c * (Real.pi ^ 2 / 6) * (∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹)) *
          ((N : ℝ) / Real.log (N : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_apPrimePowerCount_sub_le hB hBA hAB
  set c_A : ℝ := (Real.pi ^ 2 / 6) * ∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹)
  have hcA_pos : 0 < c_A := mul_pos (by positivity) (prod_pos fun p _ ↦ by positivity)
  refine eventually_atTop.mpr ⟨max 2 (⌈Real.exp (C / ((c - 1) * c_A))⌉₊ + 1), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_ge : C / ((c - 1) * c_A) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (C / ((c - 1) * c_A))]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans
      (by exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN))))
  have herr_le : C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      (c - 1) * c_A * ((N : ℝ) / Real.log (N : ℝ)) := by
    have h1 : C ≤ (c - 1) * c_A * Real.log (N : ℝ) :=
      (div_le_iff₀' (mul_pos (by linarith) hcA_pos)).mp hlog_ge
    calc _ ≤ ((c - 1) * c_A * Real.log (N : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hNp.le) (sq_nonneg _)
      _ = (c - 1) * c_A * ((N : ℝ) / Real.log (N : ℝ)) := by field_simp [hlogN.ne']
  have hsub := (abs_le.mp (hbd N hN2)).2
  linarith [show c * (Real.pi ^ 2 / 6) * (∏ p ∈ A.primeFactors, (1 + (p : ℝ)⁻¹)) *
      ((N : ℝ) / Real.log (N : ℝ)) =
      c_A * ((N : ℝ) / Real.log (N : ℝ)) + (c - 1) * c_A * ((N : ℝ) / Real.log (N : ℝ)) by
    dsimp [c_A]; ring]

/-! ### Specialization to the progression $6 n + 1$ -/

/-- Evaluation of the Euler-product constant at $A = 6$:
$\frac{\pi^2}{6} \prod_{p \mid 6} (1 + p^{-1}) = \frac{\pi^2}{3}$. -/
theorem pi_sq_div_six_mul_prod_primeFactors_six :
    (Real.pi ^ 2 / 6) * ∏ p ∈ (6 : ℕ).primeFactors, (1 + (p : ℝ)⁻¹) = Real.pi ^ 2 / 3 := by
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    ext p; rw [Nat.mem_primeFactors, mem_insert, mem_singleton]
    refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      interval_cases p <;>
        first | exact absurd hdvd (by decide) | exact absurd hp (by decide) |
          exact Or.inl rfl | exact Or.inr rfl
    · rcases h with rfl | rfl <;> decide
  rw [hpf, prod_pair (by decide : (2 : ℕ) ≠ 3)]; norm_num; ring

/-- Explicit $O(N / (\log N)^2)$ error bound for $(A, B) = (6, 1)$. -/
theorem exists_abs_apPrimePowerCount_six_one_sub_le :
    ∃ C > 0, ∀ (N : ℕ), 2 ≤ N →
      |(apPrimePowerCount 6 1 N : ℝ) - (Real.pi ^ 2 / 3) * ((N : ℝ) / Real.log (N : ℝ))| ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  simpa [pi_sq_div_six_mul_prod_primeFactors_six] using
    exists_abs_apPrimePowerCount_sub_le (by omega : 0 < 1) (by omega : 1 < 6)
      (by decide : Nat.Coprime 6 1)

/-- `IsBigO` asymptotic for $(A, B) = (6, 1)$:
$\gamma_{6,1}(N) - \frac{\pi^2}{3} \frac{N}{\log N} = O\!\left(\frac{N}{(\log N)^2}\right)$. -/
theorem apPrimePowerCount_six_one_isBigO :
    (fun N : ℕ ↦ (apPrimePowerCount 6 1 N : ℝ) -
      (Real.pi ^ 2 / 3) * ((N : ℝ) / Real.log (N : ℝ))) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  simpa [pi_sq_div_six_mul_prod_primeFactors_six] using
    apPrimePowerCount_isBigO (by omega : 0 < 1) (by omega : 1 < 6) (by decide : Nat.Coprime 6 1)

/-- Eventual upper bound at $(A, B) = (6, 1)$ for Lemma 2.4:
for any $c > 1$, $\gamma_{6,1}(N) \le \frac{c \pi^2}{3} \frac{N}{\log N}$ for all sufficiently
large $N$. -/
theorem eventually_apPrimePowerCount_six_one_le {c : ℝ} (hc : 1 < c) :
    ∀ᶠ N : ℕ in atTop,
      (apPrimePowerCount 6 1 N : ℝ) ≤ c * Real.pi ^ 2 / 3 * ((N : ℝ) / Real.log (N : ℝ)) := by
  refine (eventually_apPrimePowerCount_le (by omega : 0 < 1) (by omega : 1 < 6)
    (by decide : Nat.Coprime 6 1) hc).mono fun N hN ↦ ?_
  calc (apPrimePowerCount 6 1 N : ℝ)
      ≤ c * ((Real.pi ^ 2 / 6) * ∏ p ∈ (6 : ℕ).primeFactors, (1 + (p : ℝ)⁻¹)) *
          ((N : ℝ) / Real.log (N : ℝ)) := by linarith
    _ = c * Real.pi ^ 2 / 3 * ((N : ℝ) / Real.log (N : ℝ)) := by
        rw [pi_sq_div_six_mul_prod_primeFactors_six]; ring

end Papers.arxiv_2110_12682

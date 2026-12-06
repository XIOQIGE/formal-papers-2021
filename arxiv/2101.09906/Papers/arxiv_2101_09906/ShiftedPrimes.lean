module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl Pomerance, "A note on Carmichael
   numbers in residue classes", arXiv:2101.09906 (v1), https://arxiv.org/abs/2101.09906.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
public import Mathlib.Data.Nat.MaxPrimeFac

import PaperLib.NumberTheory.Sieve.TwoStepPrime
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Smooth Shifted Primes in Progressions and Auxiliary Modulus Construction

This module formalizes the smooth shifted-prime set $\mathcal{Q}_0$, the scale parameter $x$, the
Brun two-step sieve upper bound on rough shifted primes, the Siegel--Walfisz asymptotic and
reciprocal estimates for $\mathcal{Q}_0$ and its pruned subsets $\mathcal{Q}$, and the Carmichael
exponent upper bound for squarefree products $L = \prod_{q \in \mathcal{Q}} q$, following Section 2
of Carl Pomerance, *"A note on Carmichael numbers in residue classes"*, `arXiv:2101.09906v1`, in
standard Lean axioms.

Given a modulus $M \ge 2$ and real parameter $y$, Pomerance sets $\mu := \varphi(4 M)$ (so
$4 \mid \mu$) and defines
$$\mathcal{Q}_0 := \{q \text{ prime} : y < q \le y (\log y)^2,\; q \equiv -1 \pmod{\mu},\;
  P(q - 1) \le y\},$$
where $P(m)$ denotes the greatest prime factor of $m$. Primes $q \in (y, y (\log y)^2]$ with
$P(q - 1) > y$ take the two-step prime form $q = m r + 1$ with $r$ prime and $m < (\log y)^2$, and
are bounded unconditionally via the Brun--Selberg two-step linear-form sieve and the second moment
of $\tau(d)\sqrt{d}/\varphi(d)$. Combining this sieve estimate with the polynomial-logarithmic
Siegel--Walfisz theorem and Abel summation yields the cardinality, logarithmic-product, and
reciprocal bounds for $\mathcal{Q}_0$ and for punctured subsets
$\mathcal{Q} \subseteq \mathcal{Q}_0$ removing at most $D$ exceptional primes.

## Main declarations

- `Papers.arxiv_2101_09906.auxModulus`, `Papers.arxiv_2101_09906.auxModulus_def`,
  `Papers.arxiv_2101_09906.auxModulus_pos`,
  `Papers.arxiv_2101_09906.totient_auxModulus_pos`,
  `Papers.arxiv_2101_09906.totient_dvd_auxModulus`,
  `Papers.arxiv_2101_09906.four_dvd_auxModulus`.
- `Papers.arxiv_2101_09906.even_carmichael_and_coprime_half_totient`: oddness of $L$,
  evenness of $\lambda(L)$, and coprimality $\gcd(\lambda(L) / 2, \varphi(M)) = 1$ when every
  prime factor of squarefree $L > 1$ is congruent to $-1 \pmod{\varphi(4 M)}$.
- `Papers.arxiv_2101_09906.shiftedPrimesQ0`, `Papers.arxiv_2101_09906.shiftedPrimesQ0_def`,
  `Papers.arxiv_2101_09906.mem_shiftedPrimesQ0_iff`,
  `Papers.arxiv_2101_09906.carmichael_prod_le_rpow_primeCounting`,
  `Papers.arxiv_2101_09906.carmichael_prod_le_rpow_primeCounting_of_nonempty`.
- `Papers.arxiv_2101_09906.pomeranceScaleX`, `Papers.arxiv_2101_09906.pomeranceScaleX_def`,
  `Papers.arxiv_2101_09906.pomeranceScaleX_pos`,
  `Papers.arxiv_2101_09906.rpow_pomeranceScaleX`,
  `Papers.arxiv_2101_09906.mul_prod_le_rpow_pomeranceScaleX`,
  `Papers.arxiv_2101_09906.log_pomeranceScaleX`.
- `Papers.arxiv_2101_09906.card_primes_maxPrimeFac_gt_le`: unconditional Brun--Selberg
  $O(y (\log\log y)^4)$ upper bound on primes $q \in (y, y (\log y)^2]$ with
  $P(q - 1) > \lfloor y \rfloor_+$.
- `Papers.arxiv_2101_09906.exists_shiftedPrimesQ0_and_pruned_bounds`: quantitative asymptotics
  and structural bounds for $\mathcal{Q}_0$ and punctured products
  $L = \prod_{q \in \mathcal{Q}} q$.

## Source correspondence

`main.tex` (`arXiv:2101.09906v1`, Section 2):
- Line 130 ($\mu = \varphi(4 M)$, $4 \mid \mu$): `Papers.arxiv_2101_09906.auxModulus`,
  `Papers.arxiv_2101_09906.four_dvd_auxModulus`.
- Lines 137--144 ($\mathcal{Q}_0$ and Brun sieve estimate on $P(q - 1) > y$):
  `Papers.arxiv_2101_09906.shiftedPrimesQ0`,
  `Papers.arxiv_2101_09906.card_primes_maxPrimeFac_gt_le`.
- Lines 145--159, Equations (1) and (2):
  first three conclusions of
  `Papers.arxiv_2101_09906.exists_shiftedPrimesQ0_and_pruned_bounds`.
- Lines 163--165 and 186, Equation (3) ($M L \le x^B$):
  `Papers.arxiv_2101_09906.pomeranceScaleX`, `Papers.arxiv_2101_09906.rpow_pomeranceScaleX`,
  `Papers.arxiv_2101_09906.mul_prod_le_rpow_pomeranceScaleX`.
- Lines 175--186, Equation (4): pruned-subset conclusions of
  `Papers.arxiv_2101_09906.exists_shiftedPrimesQ0_and_pruned_bounds`.
- Line 266 ($\lambda(L) \le (y \log^2 y)^{\pi(y)}$):
  `Papers.arxiv_2101_09906.carmichael_prod_le_rpow_primeCounting`.
- Line 298 ($\gcd(\lambda(L) / 2, \varphi(M)) = 1$):
  `Papers.arxiv_2101_09906.even_carmichael_and_coprime_half_totient`.

## Formalization notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2101_09906

/-! ### Auxiliary modulus $\mu = \varphi(4 M)$ and Carmichael coprimality -/

/-- Pomerance's auxiliary progression modulus $\mu := \varphi(4 M)$. -/
def auxModulus (M : ℕ) : ℕ :=
  (4 * M).totient

/-- Definitional unfolding of `Papers.arxiv_2101_09906.auxModulus`. -/
theorem auxModulus_def (M : ℕ) : auxModulus M = (4 * M).totient := by rfl

/-- For $M \ge 1$, `Papers.arxiv_2101_09906.auxModulus M` is strictly positive. -/
theorem auxModulus_pos {M : ℕ} (hM : 1 ≤ M) : 0 < auxModulus M := by
  rw [auxModulus_def]
  exact Nat.totient_pos.mpr (by omega)

/-- For $M \ge 1$, Euler's totient $\varphi(\mu)$ of `Papers.arxiv_2101_09906.auxModulus M` is
strictly positive. -/
theorem totient_auxModulus_pos {M : ℕ} (hM : 1 ≤ M) : 0 < (auxModulus M).totient :=
  Nat.totient_pos.mpr (auxModulus_pos hM)

/-- Euler's totient $\varphi(M)$ divides `Papers.arxiv_2101_09906.auxModulus M`. -/
theorem totient_dvd_auxModulus (M : ℕ) : M.totient ∣ auxModulus M := by
  rw [auxModulus_def]
  exact Nat.totient_dvd_of_dvd (dvd_mul_left M 4)

/-- For every integer $M \ge 2$, $4$ divides $\mu = \varphi(4 M)$. -/
theorem four_dvd_auxModulus {M : ℕ} (hM : 2 ≤ M) : 4 ∣ auxModulus M := by
  rw [auxModulus_def]
  by_cases h2 : 2 ∣ M
  · rcases h2 with ⟨k, rfl⟩
    have h8 : 8 ∣ 4 * (2 * k) := ⟨k, by ring⟩
    have htot8 : (8 : ℕ).totient = 4 := by decide
    rw [← htot8]
    exact Nat.totient_dvd_of_dvd h8
  · have hcop2 : Nat.Coprime 2 M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2
    have hcop4 : Nat.Coprime 4 M := by simpa using hcop2.pow_left 2
    rw [Nat.totient_mul hcop4, show (4 : ℕ).totient = 2 by decide]
    rcases Nat.totient_even (by omega : 2 < M) with ⟨t, ht⟩
    exact ⟨t, by omega⟩

private lemma odd_finsetProd {α : Type*} {s : Finset α} {f : α → ℕ} (h : ∀ x ∈ s, Odd (f x)) :
    Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact odd_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun x hx ↦ h x (mem_insert_of_mem hx))

private lemma exists_mem_dvd_of_prime_dvd_prod {α : Type*} {s : Finset α} {f : α → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, mem_insert_self a s, hpa⟩
    · obtain ⟨x, hxs, hpx⟩ := ih hps; exact ⟨x, mem_insert_of_mem hxs, hpx⟩

private lemma carmichael_eq_lcm_sub_one_of_primes {S : Finset ℕ} (hprime : ∀ q ∈ S, q.Prime) :
    ArithmeticFunction.carmichael (∏ q ∈ S, q) = S.lcm (· - 1) := by
  have hcop : Set.Pairwise (S : Set ℕ) (Nat.Coprime.onFun id) := fun p hp q hq hpq ↦
    (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  simpa only [id_eq, Function.comp_def] using
    (ArithmeticFunction.carmichael_finsetProd (s := S) (f := id) hcop).trans
      (Finset.lcm_congr rfl fun q hq ↦ ArithmeticFunction.carmichael_of_prime (hprime q hq))

/-- If $M \ge 2$ and $L > 1$ is squarefree with every prime factor $q \mid L$ satisfying
$q \equiv -1 \pmod{\varphi(4 M)}$, then $L$ is odd, $2 \mid \lambda(L)$, and
$\gcd(\lambda(L) / 2, \varphi(M)) = 1$. -/
theorem even_carmichael_and_coprime_half_totient {M L : ℕ} (hM : 2 ≤ M) (hsq : Squarefree L)
    (hL : 1 < L) (hq_mod : ∀ q ∈ L.primeFactors, (q : ℤ) ≡ -1 [ZMOD (auxModulus M : ℤ)]) :
    Odd L ∧ 2 ∣ ArithmeticFunction.carmichael L ∧
      Nat.Coprime (ArithmeticFunction.carmichael L / 2) M.totient := by
  have hL_ne : L ≠ 0 := by omega
  have hprod : ∏ q ∈ L.primeFactors, q = L := Nat.prod_primeFactors_of_squarefree hsq
  have hlam : ArithmeticFunction.carmichael L = L.primeFactors.lcm (· - 1) := by
    nth_rw 1 [← hprod]
    exact carmichael_eq_lcm_sub_one_of_primes fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hq_mod4 : ∀ q ∈ L.primeFactors, q % 4 = 3 := fun q hq ↦ by
    rcases ((hq_mod q hq).of_dvd (Int.natCast_dvd_natCast.mpr (four_dvd_auxModulus hM))).dvd with
      ⟨c, hc⟩
    omega
  have hodd_L : Odd L := by
    rw [← hprod]; exact odd_finsetProd fun q hq ↦ ⟨q / 2, by have := hq_mod4 q hq; omega⟩
  obtain ⟨q₀, hq₀_pr, hq₀_dvd⟩ := Nat.exists_prime_and_dvd hL.ne'
  have hq₀_mem : q₀ ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨hq₀_pr, hq₀_dvd, hL_ne⟩
  have h2_dvd : 2 ∣ ArithmeticFunction.carmichael L := by
    rw [hlam]
    exact dvd_trans ⟨(q₀ - 1) / 2, by have := hq_mod4 q₀ hq₀_mem; omega⟩ (Finset.dvd_lcm hq₀_mem)
  let P : ℕ := ∏ q ∈ L.primeFactors, ((q - 1) / 2)
  have hP_odd : Odd P :=
    odd_finsetProd fun q hq ↦ ⟨(q - 3) / 4, by have := hq_mod4 q hq; omega⟩
  have hlam_dvd_2P : ArithmeticFunction.carmichael L ∣ 2 * P := by
    rw [hlam]; refine Finset.lcm_dvd fun q hq ↦ ?_
    rw [show q - 1 = 2 * ((q - 1) / 2) by have := hq_mod4 q hq; omega]
    exact mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem (fun x ↦ (x - 1) / 2) hq)
  have hhalf_dvd_P : ArithmeticFunction.carmichael L / 2 ∣ P := by
    rcases h2_dvd with ⟨u, hu⟩; rw [hu, Nat.mul_div_right u (by decide : 0 < 2)]
    exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp (hu ▸ hlam_dvd_2P)
  refine ⟨hodd_L, h2_dvd, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
  by_contra hne1
  obtain ⟨r, hr_pr, hr_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
  have hr_P : r ∣ P := (hr_dvd_gcd.trans (Nat.gcd_dvd_left _ _)).trans hhalf_dvd_P
  have hr_tot : r ∣ M.totient := hr_dvd_gcd.trans (Nat.gcd_dvd_right _ _)
  have hr_ne2 : r ≠ 2 := fun hr2 ↦ by
    rcases hP_odd with ⟨k, hk⟩; rcases hr2 ▸ hr_P with ⟨m, hm⟩; omega
  obtain ⟨q, hq_mem, hr_div⟩ := exists_mem_dvd_of_prime_dvd_prod hr_pr hr_P
  have hr_qm1 : (r : ℤ) ∣ (q : ℤ) - 1 := by
    have hq_eq : q - 1 = 2 * ((q - 1) / 2) := by have := hq_mod4 q hq_mem; omega
    have hnat : r ∣ q - 1 := dvd_trans hr_div ⟨2, by omega⟩
    rcases hnat with ⟨c, hc⟩
    have hq1 : 1 ≤ q := (Nat.prime_of_mem_primeFactors hq_mem).one_le
    exact ⟨c, by zify [hq1] at hc ⊢; linarith⟩
  have hr_qp1 : (r : ℤ) ∣ (q : ℤ) + 1 := by
    have hr_aux := Int.natCast_dvd_natCast.mpr (hr_tot.trans (totient_dvd_auxModulus M))
    rcases ((hq_mod q hq_mem).of_dvd hr_aux).dvd with ⟨c, hc⟩
    exact ⟨-c, by linarith⟩
  have hr_two : r ∣ 2 := by
    have hsub := dvd_sub hr_qp1 hr_qm1
    rw [show ((q : ℤ) + 1) - ((q : ℤ) - 1) = (2 : ℤ) by ring] at hsub
    exact Int.natCast_dvd_natCast.mp hsub
  exact hr_ne2 ((Nat.dvd_prime Nat.prime_two).mp hr_two |>.resolve_left hr_pr.ne_one)

/-! ### Smooth shifted-prime finset $\mathcal{Q}_0$ and Carmichael exponent bound -/

/-- Pomerance's smooth shifted-prime set
$\mathcal{Q}_0(M, y) = \{q \text{ prime} : y < q \le y (\log y)^2,\; q \equiv -1 \pmod{\mu},\;
P(q - 1) \le \lfloor y \rfloor_+\}$. -/
noncomputable def shiftedPrimesQ0 (M : ℕ) (y : ℝ) : Finset ℕ :=
  (Nat.primesMod (auxModulus M) (-1) (y * (Real.log y) ^ 2)).filter fun q : ℕ ↦
    y < (q : ℝ) ∧ (q - 1).maxPrimeFac ≤ ⌊y⌋₊

/-- Definitional unfolding of `Papers.arxiv_2101_09906.shiftedPrimesQ0`. -/
theorem shiftedPrimesQ0_def (M : ℕ) (y : ℝ) :
    shiftedPrimesQ0 M y =
      (Nat.primesMod (auxModulus M) (-1) (y * (Real.log y) ^ 2)).filter fun q : ℕ ↦
        y < (q : ℝ) ∧ (q - 1).maxPrimeFac ≤ ⌊y⌋₊ := by rfl

/-- Membership characterization for `Papers.arxiv_2101_09906.shiftedPrimesQ0`. -/
@[simp, grind =]
theorem mem_shiftedPrimesQ0_iff {M : ℕ} {y : ℝ} {q : ℕ} :
    q ∈ shiftedPrimesQ0 M y ↔
      q.Prime ∧ y < (q : ℝ) ∧ (q : ℝ) ≤ y * (Real.log y) ^ 2 ∧
        (q : ℤ) ≡ -1 [ZMOD (auxModulus M : ℤ)] ∧ (q - 1).maxPrimeFac ≤ ⌊y⌋₊ := by
  rw [shiftedPrimesQ0_def, mem_filter, Nat.mem_primesMod_iff]
  tauto

private lemma finset_lcm_ne_zero {S : Finset ℕ} {f : ℕ → ℕ} (h : ∀ q ∈ S, f q ≠ 0) :
    S.lcm f ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert, lcm_eq_nat_lcm]
    exact Nat.lcm_ne_zero (h a (mem_insert_self a s))
      (ih fun q hq ↦ h q (mem_insert_of_mem hq))

private lemma exists_mem_prime_pow_dvd_of_dvd_lcm {S : Finset ℕ} {f : ℕ → ℕ} {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hdvd : p ^ k ∣ S.lcm f) : ∃ q ∈ S, p ^ k ∣ f q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at hdvd
    have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    have hle : p ^ k ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
    omega
  | insert a s ha ih =>
    rw [Finset.lcm_insert, lcm_eq_nat_lcm] at hdvd
    have hdisj : p ^ k ∣ f a ∨ p ^ k ∣ s.lcm f := by
      rcases eq_or_ne (f a) 0 with hfa | hfa
      · exact Or.inl (hfa ▸ dvd_zero _)
      rcases eq_or_ne (s.lcm f) 0 with hsl | hsl
      · exact Or.inr (hsl ▸ dvd_zero _)
      rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hfa hsl),
        Nat.factorization_lcm hfa hsl, Finsupp.sup_apply, le_sup_iff,
        ← hp.pow_dvd_iff_le_factorization hfa, ← hp.pow_dvd_iff_le_factorization hsl] at hdvd
      exact hdvd
    rcases hdisj with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨q, hqs, hq⟩ := ih h2
      exact ⟨q, mem_insert_of_mem hqs, hq⟩

private lemma carmichael_prod_le_rpow_primeCounting_aux {M : ℕ} {y : ℝ}
    (hy_base : 1 ≤ y * (Real.log y) ^ 2) {calQ : Finset ℕ}
    (hcalQ : calQ ⊆ shiftedPrimesQ0 M y) :
    (ArithmeticFunction.carmichael (∏ q ∈ calQ, q) : ℝ) ≤
      (y * (Real.log y) ^ 2) ^ (Nat.primeCounting ⌊y⌋₊) := by
  have hpr : ∀ q ∈ calQ, q.Prime := fun q hq ↦ (mem_shiftedPrimesQ0_iff.mp (hcalQ hq)).1
  rw [carmichael_eq_lcm_sub_one_of_primes hpr]
  let Λ : ℕ := calQ.lcm (· - 1)
  have hΛ_ne : Λ ≠ 0 := finset_lcm_ne_zero fun q hq ↦ by
    have := (hpr q hq).two_le; omega
  have hfact : ∏ p ∈ Λ.primeFactors, p ^ Λ.factorization p = Λ :=
    Nat.prod_factorization_pow_eq_self hΛ_ne
  have hsub : Λ.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_dvd, _⟩
    have hp1 : p ^ 1 ∣ Λ := by simpa using hp_dvd
    obtain ⟨q, hqQ, hpq⟩ := exists_mem_prime_pow_dvd_of_dvd_lcm hp_pr le_rfl hp1
    rw [pow_one] at hpq
    rcases mem_shiftedPrimesQ0_iff.mp (hcalQ hqQ) with ⟨hq_pr, _, _, _, hmax⟩
    have hqm1_ne : q - 1 ≠ 0 := by have := hq_pr.two_le; omega
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_maxPrimeFac hqm1_ne hp_pr hpq).trans hmax, hp_pr⟩
  have hterm : ∀ p ∈ Λ.primeFactors,
      ((p ^ Λ.factorization p : ℕ) : ℝ) ≤ y * (Real.log y) ^ 2 := fun p hp ↦ by
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hk_pos : 1 ≤ Λ.factorization p :=
      (hp_pr.dvd_iff_one_le_factorization hΛ_ne).mp (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨q, hqQ, hpq⟩ :=
      exists_mem_prime_pow_dvd_of_dvd_lcm hp_pr hk_pos (Nat.ordProj_dvd Λ p)
    rcases mem_shiftedPrimesQ0_iff.mp (hcalQ hqQ) with ⟨hq_pr, _, hq_le, _, _⟩
    have hqm1_pos : 0 < q - 1 := by have := hq_pr.two_le; omega
    have hle_nat : p ^ Λ.factorization p ≤ q :=
      (Nat.le_of_dvd hqm1_pos hpq).trans (Nat.sub_le q 1)
    exact (by exact_mod_cast hle_nat : ((p ^ Λ.factorization p : ℕ) : ℝ) ≤ q).trans hq_le
  have hcast_Λ : ((calQ.lcm (· - 1) : ℕ) : ℝ) =
      ∏ p ∈ Λ.primeFactors, ((p ^ Λ.factorization p : ℕ) : ℝ) := by
    change (Λ : ℝ) = _; nth_rw 1 [← hfact]; rw [Nat.cast_prod]
  calc ((calQ.lcm (· - 1) : ℕ) : ℝ)
      = ∏ p ∈ Λ.primeFactors, ((p ^ Λ.factorization p : ℕ) : ℝ) := hcast_Λ
    _ ≤ ∏ _p ∈ Λ.primeFactors, (y * (Real.log y) ^ 2) := by gcongr with p hp; exact hterm p hp
    _ = (y * (Real.log y) ^ 2) ^ Λ.primeFactors.card := Finset.prod_const (y * (Real.log y) ^ 2)
    _ ≤ (y * (Real.log y) ^ 2) ^ (Nat.primesLE ⌊y⌋₊).card :=
          pow_le_pow_right₀ hy_base (Finset.card_le_card hsub)
    _ = (y * (Real.log y) ^ 2) ^ (Nat.primeCounting ⌊y⌋₊) := by
          rw [Nat.primesLE_card_eq_primeCounting]

/-- Upper bound $\lambda(L) \le (y (\log y)^2)^{\pi(y)}$ on Carmichael's universal exponent for
any subset $\mathcal{Q} \subseteq \mathcal{Q}_0(M, y)$ when $y \ge e$ (where $y (\log y)^2 \ge 1$
also covers the empty product $\mathcal{Q} = \emptyset$). -/
theorem carmichael_prod_le_rpow_primeCounting {M : ℕ} {y : ℝ} (hy : Real.exp 1 ≤ y)
    {calQ : Finset ℕ} (hcalQ : calQ ⊆ shiftedPrimesQ0 M y) :
    (ArithmeticFunction.carmichael (∏ q ∈ calQ, q) : ℝ) ≤
      (y * (Real.log y) ^ 2) ^ (Nat.primeCounting ⌊y⌋₊) := by
  have hy1 : 1 ≤ y := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hy
  have hlog1 : 1 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hy
  exact carmichael_prod_le_rpow_primeCounting_aux (by nlinarith) hcalQ

/-- Upper bound $\lambda(L) \le (y (\log y)^2)^{\pi(y)}$ for every nonempty subset
$\mathcal{Q} \subseteq \mathcal{Q}_0(M, y)$ without any side condition on $y$. -/
theorem carmichael_prod_le_rpow_primeCounting_of_nonempty {M : ℕ} {y : ℝ} {calQ : Finset ℕ}
    (hne : calQ.Nonempty) (hcalQ : calQ ⊆ shiftedPrimesQ0 M y) :
    (ArithmeticFunction.carmichael (∏ q ∈ calQ, q) : ℝ) ≤
      (y * (Real.log y) ^ 2) ^ (Nat.primeCounting ⌊y⌋₊) := by
  obtain ⟨q₀, hq₀⟩ := hne
  rcases mem_shiftedPrimesQ0_iff.mp (hcalQ hq₀) with ⟨hq₀_pr, _, hq₀_le, _, _⟩
  have h1 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀_pr.one_le
  exact carmichael_prod_le_rpow_primeCounting_aux (h1.trans hq₀_le) hcalQ

/-! ### Scale parameter $x = (M \prod_{q \in \mathcal{Q}_0} q)^{1 / B}$ -/

/-- Pomerance's scale parameter $x := \bigl(M \prod_{q \in \mathcal{Q}_0(M, y)} q\bigr)^{1 / B}$. -/
noncomputable def pomeranceScaleX (M : ℕ) (B y : ℝ) : ℝ :=
  ((M : ℝ) * ∏ q ∈ shiftedPrimesQ0 M y, (q : ℝ)) ^ (1 / B)

/-- Definitional unfolding of `Papers.arxiv_2101_09906.pomeranceScaleX`. -/
theorem pomeranceScaleX_def (M : ℕ) (B y : ℝ) :
    pomeranceScaleX M B y = ((M : ℝ) * ∏ q ∈ shiftedPrimesQ0 M y, (q : ℝ)) ^ (1 / B) := by rfl

private lemma mul_prod_shiftedPrimesQ0_pos {M : ℕ} (hM : 1 ≤ M) (y : ℝ) :
    0 < (M : ℝ) * ∏ q ∈ shiftedPrimesQ0 M y, (q : ℝ) := by
  refine mul_pos (by exact_mod_cast hM) (Finset.prod_pos fun q hq ↦ ?_)
  exact_mod_cast (mem_shiftedPrimesQ0_iff.mp hq).1.pos

/-- Strict positivity of `Papers.arxiv_2101_09906.pomeranceScaleX` for $M \ge 1$. -/
theorem pomeranceScaleX_pos {M : ℕ} (hM : 1 ≤ M) (B y : ℝ) : 0 < pomeranceScaleX M B y := by
  rw [pomeranceScaleX_def]
  exact Real.rpow_pos_of_pos (mul_prod_shiftedPrimesQ0_pos hM y) (1 / B)

/-- Raising `Papers.arxiv_2101_09906.pomeranceScaleX M B y` to the power $B > 0$ recovers
$M \prod_{q \in \mathcal{Q}_0(M, y)} q$ (Equation `(3)` in `arXiv:2101.09906v1`). -/
theorem rpow_pomeranceScaleX {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 0 < B) (y : ℝ) :
    (pomeranceScaleX M B y) ^ B = (M : ℝ) * ∏ q ∈ shiftedPrimesQ0 M y, (q : ℝ) := by
  rw [pomeranceScaleX_def, ← Real.rpow_mul (mul_prod_shiftedPrimesQ0_pos hM y).le,
    one_div_mul_cancel hB.ne', Real.rpow_one]

/-- For any subset $\mathcal{Q} \subseteq \mathcal{Q}_0(M, y)$, one has
$M \prod_{q \in \mathcal{Q}} q \le x^B$. -/
theorem mul_prod_le_rpow_pomeranceScaleX {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 0 < B) {y : ℝ}
    {calQ : Finset ℕ} (hcalQ : calQ ⊆ shiftedPrimesQ0 M y) :
    ((M * ∏ q ∈ calQ, q : ℕ) : ℝ) ≤ (pomeranceScaleX M B y) ^ B := by
  rw [rpow_pomeranceScaleX hM hB y, Nat.cast_mul, ← Nat.cast_prod]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
  exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le hcalQ fun q hq _ ↦
    (mem_shiftedPrimesQ0_iff.mp hq).1.one_le

/-- Exact logarithm identity for `Papers.arxiv_2101_09906.pomeranceScaleX`. -/
theorem log_pomeranceScaleX {M : ℕ} (hM : 1 ≤ M) (B y : ℝ) :
    Real.log (pomeranceScaleX M B y) =
      (Real.log (M : ℝ) + Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ)) / B := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hP_pos : (0 : ℝ) < ∏ q ∈ shiftedPrimesQ0 M y, (q : ℝ) :=
    Finset.prod_pos fun q hq ↦ by exact_mod_cast (mem_shiftedPrimesQ0_iff.mp hq).1.pos
  rw [pomeranceScaleX_def, Real.log_rpow (mul_pos hM_pos hP_pos),
    Real.log_mul hM_pos.ne' hP_pos.ne', Nat.cast_prod, one_div_mul_eq_div]

/-! ### Brun--Selberg two-step sieve bound on rough shifted primes -/

private lemma sixteen_le_exp_four : (16 : ℝ) ≤ Real.exp 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  exact hpow

/-- Unconditional Brun--Selberg upper bound on primes $q \in (y, y (\log y)^2]$ whose shifted
predecessor $q - 1$ has a prime factor exceeding $\lfloor y \rfloor_+$: there exists an absolute
constant $C_B > 0$ such that for all $y \ge e^4$, the count is at most
$C_B \, y \, (\log\log y + 2)^4$. -/
theorem card_primes_maxPrimeFac_gt_le :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ y : ℝ, Real.exp 4 ≤ y →
      (((Nat.primesLE ⌊y * (Real.log y) ^ 2⌋₊).filter fun q : ℕ ↦
          y < (q : ℝ) ∧ ⌊y⌋₊ < (q - 1).maxPrimeFac).card : ℝ) ≤
        C_B * y * (Real.log (Real.log y) + 2) ^ 4 := by
  let C₀ : ℝ := Nat.divisorRpowBoundConst (1 / 10)
  have hC₀_pos : 0 < C₀ := Nat.divisorRpowBoundConst_pos (by norm_num)
  refine ⟨(2 : ℝ) ^ 21 * 3 * C₀ ^ 5, by positivity, fun y hy ↦ ?_⟩
  have hy16 : 16 ≤ y := sixteen_le_exp_four.trans hy
  have hy_pos : 0 < y := by linarith
  have hlog4 : 4 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hy
  have hlog_pos : 0 < Real.log y := by linarith
  let z : ℝ := y * (Real.log y) ^ 2
  let M_top : ℕ := ⌊(Real.log y) ^ 2⌋₊
  have hM_top1 : 1 ≤ M_top :=
    Nat.le_floor (by exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (Real.log y) ^ 2))
  let R_set := (Nat.primesLE ⌊z⌋₊).filter fun q : ℕ ↦ y < (q : ℝ) ∧ ⌊y⌋₊ < (q - 1).maxPrimeFac
  let S_pairs := (Icc 1 M_top).sigma fun m ↦
    (Ioc 0 ⌊z / (m : ℝ)⌋₊).filter (Nat.IsTwoStepPrime m 1)
  have hcov : R_set ⊆ S_pairs.image (fun mr ↦ mr.1 * mr.2 + 1) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hq_prLE, hy_lt_q, hfloor_lt_r⟩
    rcases Nat.mem_primesLE.mp hq_prLE with ⟨hq_le_fz, hq_pr⟩
    have hq_le_z : (q : ℝ) ≤ z := (by exact_mod_cast hq_le_fz : (q : ℝ) ≤ ⌊z⌋₊).trans
      (Nat.floor_le (by positivity))
    have hq16 : 16 < q := by exact_mod_cast hy16.trans_lt hy_lt_q
    let r : ℕ := (q - 1).maxPrimeFac
    have hr_pr : r.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega : 1 < q - 1)
    have hr_dvd : r ∣ q - 1 := Nat.maxPrimeFac_dvd
    have hy_lt_r : y < (r : ℝ) :=
      (Nat.lt_floor_add_one y).trans_le (by exact_mod_cast Nat.succ_le_of_lt hfloor_lt_r)
    let m : ℕ := (q - 1) / r
    have hmr_eq : m * r = q - 1 := Nat.div_mul_cancel hr_dvd
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < q - 1) hr_dvd) hr_pr.pos
    have hm_lt : (m : ℝ) < (Real.log y) ^ 2 := by
      have h1 : (m : ℝ) * y < (m : ℝ) * (r : ℝ) :=
        mul_lt_mul_of_pos_left hy_lt_r (by exact_mod_cast hm_pos)
      have hmr_nat : m * r ≤ q := hmr_eq ▸ Nat.sub_le q 1
      have hmr_real : ((m * r : ℕ) : ℝ) ≤ q := by exact_mod_cast hmr_nat
      have hmr_prod : (m : ℝ) * (r : ℝ) ≤ q := by simpa only [Nat.cast_mul] using hmr_real
      have h2 : (m : ℝ) * (r : ℝ) ≤ z := hmr_prod.trans hq_le_z
      have h3 : (m : ℝ) * y < (Real.log y) ^ 2 * y := (h1.trans_le h2).trans_eq (mul_comm y _)
      exact lt_of_mul_lt_mul_right h3 hy_pos.le
    have hm_le : m ≤ M_top := Nat.le_floor hm_lt.le
    have hr_le : r ≤ ⌊z / (m : ℝ)⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀ (by exact_mod_cast hm_pos)).mpr ?_)
      have hmr_nat : m * r ≤ q := hmr_eq ▸ Nat.sub_le q 1
      have hmr_real : ((m * r : ℕ) : ℝ) ≤ q := by exact_mod_cast hmr_nat
      linarith [show (r : ℝ) * (m : ℝ) = ((m * r : ℕ) : ℝ) by push_cast; ring, hmr_real, hq_le_z]
    have h2step : Nat.IsTwoStepPrime m 1 r := by
      rw [Nat.isTwoStepPrime_iff]
      have hposZ : 0 < (m : ℤ) * r + 1 := by positivity
      have habs : ((m : ℤ) * r + 1).natAbs = q := by omega
      exact ⟨hr_pr, hposZ, habs ▸ hq_pr⟩
    exact mem_image.mpr ⟨⟨m, r⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm_pos, hm_le⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr_pr.pos, hr_le⟩, h2step⟩⟩, by dsimp; omega⟩
  have hcard_sum : (R_set.card : ℝ) ≤
      ∑ m ∈ Icc 1 M_top, (Nat.twoStepPrimeCount m 1 (z / (m : ℝ)) : ℝ) := by
    have hnat : R_set.card ≤ ∑ m ∈ Icc 1 M_top, Nat.twoStepPrimeCount m 1 (z / (m : ℝ)) :=
      (card_le_card hcov).trans ((card_image_le).trans_eq (by
        rw [card_sigma]
        exact sum_congr rfl fun m _ ↦ (Nat.twoStepPrimeCount_def m 1 (z / (m : ℝ))).symm))
    exact_mod_cast hnat
  have hterm_bd : ∀ m ∈ Icc 1 M_top,
      (Nat.twoStepPrimeCount m 1 (z / (m : ℝ)) : ℝ) ≤
        (2 : ℝ) ^ 17 * y *
          ((((2 * m).divisors.card : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ)) /
            ((2 * m).totient : ℝ) ^ 2) := fun m hm ↦ by
    rcases mem_Icc.mp hm with ⟨hm1, hm_le⟩
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hm_r : (m : ℝ) ≤ (Real.log y) ^ 2 :=
      (by exact_mod_cast hm_le : (m : ℝ) ≤ M_top).trans (Nat.floor_le (by positivity))
    have hy_le_zm : y ≤ z / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      dsimp [z]
      exact mul_le_mul_of_nonneg_left hm_r hy_pos.le
    have hzm3 : 3 ≤ z / (m : ℝ) := (by linarith : (3 : ℝ) ≤ y).trans hy_le_zm
    have hlog_zm : (Real.log y) ^ 2 ≤ (Real.log (z / (m : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le (Real.log_le_log hy_pos hy_le_zm) 2
    have hdiv_zm : (z / (m : ℝ)) / (Real.log (z / (m : ℝ))) ^ 2 ≤ y / (m : ℝ) := by
      calc (z / (m : ℝ)) / (Real.log (z / (m : ℝ))) ^ 2
          ≤ (z / (m : ℝ)) / (Real.log y) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_zm
        _ = y / (m : ℝ) := by dsimp [z]; field_simp [hm_pos.ne', hlog_pos.ne']
    have hts := Nat.twoStepPrimeCount_le hm1 (r := 1) one_ne_zero hzm3
    simp only [Int.natAbs_one, mul_one] at hts
    have htot_pos : (0 : ℝ) < (2 * m).totient := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hdiv1 : (1 : ℝ) ≤ ((2 * m).divisors.card : ℝ) ^ 2 := by
      have h1_mem : 1 ∈ (2 * m).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
      have h1_card : 1 ≤ (2 * m).divisors.card := Finset.card_pos.mpr ⟨1, h1_mem⟩
      exact one_le_pow₀ (by exact_mod_cast h1_card)
    have hmul_div := le_mul_of_one_le_left (Nat.cast_nonneg (2 * m)) hdiv1
    calc (Nat.twoStepPrimeCount m 1 (z / (m : ℝ)) : ℝ)
        ≤ (2 : ℝ) ^ 16 * (((2 * m : ℕ) : ℝ) / ((2 * m).totient : ℝ)) ^ 2 * (y / (m : ℝ)) :=
          hts.trans (mul_le_mul_of_nonneg_left hdiv_zm (by positivity))
      _ = (2 : ℝ) ^ 17 * y * (((2 * m : ℕ) : ℝ) / ((2 * m).totient : ℝ) ^ 2) := by
          push_cast; field_simp [hm_pos.ne', htot_pos.ne']
      _ ≤ (2 : ℝ) ^ 17 * y * ((((2 * m).divisors.card : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ)) /
            ((2 * m).totient : ℝ) ^ 2) := by gcongr
  let w : ℕ → ℝ := fun d ↦ ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2
  have hsum_even : (∑ m ∈ Icc 1 M_top, w (2 * m)) ≤ ∑ d ∈ Icc 1 (2 * M_top), w d := by
    let emb : ℕ ↪ ℕ := ⟨fun m ↦ 2 * m, mul_right_injective₀ two_ne_zero⟩
    have hmap_sub : (Icc 1 M_top).map emb ⊆ Icc 1 (2 * M_top) := fun d hd ↦ by
      rcases mem_map.mp hd with ⟨m, hm, rfl⟩; rcases mem_Icc.mp hm with ⟨_, _⟩
      exact mem_Icc.mpr ⟨by dsimp [emb]; omega, by dsimp [emb]; omega⟩
    have hmap_eq : (∑ m ∈ Icc 1 M_top, w (2 * m)) = ∑ d ∈ (Icc 1 M_top).map emb, w d := by
      rw [sum_map]; rfl
    rw [hmap_eq]; exact sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ by dsimp [w]; positivity
  have hmom := Nat.sum_Icc_card_divisors_sq_mul_div_totient_sq_le_of_nat (by omega : 1 ≤ 2 * M_top)
  have hlog_2M : Real.log ((2 * M_top : ℕ) : ℝ) + 1 ≤ 2 * (Real.log (Real.log y) + 2) := by
    have h2M_le : ((2 * M_top : ℕ) : ℝ) ≤ 2 * (Real.log y) ^ 2 := by
      push_cast; exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two
    have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * M_top)) h2M_le
    rw [Real.log_mul two_ne_zero (pow_ne_zero 2 hlog_pos.ne'), Real.log_pow] at hlog_le
    have hll_nn : 0 ≤ Real.log (Real.log y) := Real.log_nonneg (by linarith)
    push_cast at hlog_le ⊢; linarith [Real.log_two_lt_d9]
  have hpow4 : (Real.log ((2 * M_top : ℕ) : ℝ) + 1) ^ 4 ≤ 16 * (Real.log (Real.log y) + 2) ^ 4 :=
    (pow_le_pow_left₀ (add_nonneg (Real.log_natCast_nonneg _) zero_le_one) hlog_2M 4).trans_eq
      (by ring)
  calc (R_set.card : ℝ)
      ≤ ∑ m ∈ Icc 1 M_top, (2 : ℝ) ^ 17 * y * w (2 * m) := hcard_sum.trans (sum_le_sum hterm_bd)
    _ = (2 : ℝ) ^ 17 * y * ∑ m ∈ Icc 1 M_top, w (2 * m) := (mul_sum ..).symm
    _ ≤ (2 : ℝ) ^ 17 * y * (3 * C₀ ^ 5 * (Real.log ((2 * M_top : ℕ) : ℝ) + 1) ^ 4) :=
        mul_le_mul_of_nonneg_left (hsum_even.trans hmom) (by positivity)
    _ ≤ (2 : ℝ) ^ 17 * y * (3 * C₀ ^ 5 * (16 * (Real.log (Real.log y) + 2) ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow4 (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ 21 * 3 * C₀ ^ 5) * y * (Real.log (Real.log y) + 2) ^ 4 := by ring

/-! ### Asymptotics and reciprocal bounds for $\mathcal{Q}_0$ and pruned products $L$ -/

private lemma thetaIntMod_eq_sum_primesMod (z : ℝ) (n : ℕ) (b : ℤ) :
    Chebyshev.thetaIntMod z n b = ∑ p ∈ Nat.primesMod n b z, Real.log (p : ℝ) := by
  rw [Chebyshev.thetaIntMod_def]
  refine sum_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
  rw [mem_filter, mem_Ioc, Nat.mem_primesMod_iff_le_floor]
  exact ⟨fun ⟨⟨_, hle⟩, hp, hm⟩ ↦ ⟨hp, hle, hm⟩, fun ⟨hp, hle, hm⟩ ↦ ⟨⟨hp.pos, hle⟩, hp, hm⟩⟩

private lemma log_log_add_two_pow_four_div_log_le {y : ℝ} (hy : Real.exp 4 ≤ y) :
    (Real.log (Real.log y) + 2) ^ 4 / Real.log y ≤ 9720 / Real.log (Real.log y) ∧
      Real.log (Real.log y) / Real.log y ≤ 2 / Real.log (Real.log y) := by
  have hlog4 : 4 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hy
  have hlog_pos : 0 < Real.log y := by linarith
  set s : ℝ := Real.log (Real.log y)
  have hs1 : 1 ≤ s := by
    have h2 : (Real.exp 1 : ℝ) ≤ 4 := by linarith [Real.exp_one_lt_three]
    simpa [s, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (h2.trans hlog4)
  have hs_pos : 0 < s := by linarith
  have hexp_s : Real.exp s = Real.log y := Real.exp_log hlog_pos
  have hp5 := Real.pow_div_factorial_le_exp s hs_pos.le 5
  rw [hexp_s, show (5 : ℕ).factorial = 120 by decide, Nat.cast_ofNat] at hp5
  have hp2 := Real.pow_div_factorial_le_exp s hs_pos.le 2
  rw [hexp_s, show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat] at hp2
  have hs_add : (s + 2) ^ 4 ≤ 81 * s ^ 4 := by
    calc (s + 2) ^ 4 ≤ (3 * s) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = 81 * s ^ 4 := by ring
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hlog_pos hs_pos]
    have h120 : s ^ 5 ≤ 120 * Real.log y := by
      linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 120)).mp hp5]
    calc (s + 2) ^ 4 * s ≤ (81 * s ^ 4) * s := mul_le_mul_of_nonneg_right hs_add hs_pos.le
      _ = 81 * s ^ 5 := by ring
      _ ≤ 81 * (120 * Real.log y) := mul_le_mul_of_nonneg_left h120 (by norm_num)
      _ = 9720 * Real.log y := by ring
  · rw [div_le_div_iff₀ hlog_pos hs_pos]
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hp2]

private lemma shiftedPrimesQ0_asymptotic_at {M : ℕ} (hM : 2 ≤ M) {ε C_sw C_B C_inv y : ℝ}
    (hε0 : 0 < ε) (hC_sw : 0 < C_sw) (hC_B : 0 < C_B) (hC_inv : 0 < C_inv)
    (hy_exp4 : Real.exp 4 ≤ y)
    (hSW : ∀ x : ℝ, 3 ≤ x → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (Real.log x) ^ (1 : ℝ) →
      ∀ a : ℤ, IsCoprime a (d : ℤ) →
        |Chebyshev.thetaIntMod x d a - x / (d.totient : ℝ)| ≤ C_sw * x / (Real.log x) ^ (2 : ℝ))
    (hBrun : (((Nat.primesLE ⌊y * (Real.log y) ^ 2⌋₊).filter fun q : ℕ ↦
        y < (q : ℝ) ∧ ⌊y⌋₊ < (q - 1).maxPrimeFac).card : ℝ) ≤
      C_B * y * (Real.log (Real.log y) + 2) ^ 4)
    (hInv : ∀ d : ℕ, 1 ≤ d → ∀ a : ℤ, IsCoprime a (d : ℤ) → ∀ u x : ℝ, 3 ≤ u → u ≤ x →
      (d : ℝ) ≤ (Real.log u) ^ (1 : ℝ) →
        |(∑ p ∈ (Nat.primesMod d a x).filter (fun p : ℕ ↦ u < (p : ℝ)), (1 / (p : ℝ))) -
            (Real.log (Real.log x) - Real.log (Real.log u)) / (d.totient : ℝ)| ≤
          C_inv / ((d.totient : ℝ) * (Real.log u) ^ (1 : ℝ)))
    (h_sw_cond : (12 * (1 + 2 * C_sw * ((auxModulus M).totient : ℝ))) / ε +
      (auxModulus M : ℝ) ≤ Real.log y)
    (h_brun_cond : (36 * C_B * ((auxModulus M).totient : ℝ) * 9720 + 48) / ε ≤
      Real.log (Real.log y))
    (h_inv_cond : (8 + 2 * C_inv) / (ε * ((auxModulus M).totient : ℝ)) ≤
      Real.log (Real.log y)) :
    (((1 - ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ≤
        ((shiftedPrimesQ0 M y).card : ℝ) ∧
      ((shiftedPrimesQ0 M y).card : ℝ) ≤
        ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y) ∧
    (((1 - ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
        Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) ∧
      Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) ≤
        ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2) ∧
    (∑ q ∈ shiftedPrimesQ0 M y, (1 / (q : ℝ))) ≤ ε := by
  set μ : ℕ := auxModulus M; set Φ : ℝ := (μ.totient : ℝ); set z : ℝ := y * (Real.log y) ^ 2
  have hμ1 : 1 ≤ μ := auxModulus_pos (by omega : 1 ≤ M)
  have hΦ_pos : 0 < Φ := Nat.cast_pos.mpr (totient_auxModulus_pos (by omega : 1 ≤ M))
  have hcop_neg1 : IsCoprime (-1 : ℤ) (μ : ℤ) := ⟨-1, 0, by ring⟩
  have hy16 : 16 ≤ y := sixteen_le_exp_four.trans hy_exp4
  have hy_pos : 0 < y := by linarith only [hy16]
  have hlog4 : 4 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hy_exp4
  have hlog_pos : 0 < Real.log y := by linarith only [hlog4]
  have hll_pos : 0 < Real.log (Real.log y) := Real.log_pos (by linarith only [hlog4])
  have hll_le_log : Real.log (Real.log y) ≤ Real.log y := by
    linarith only [Real.log_le_sub_one_of_pos hlog_pos]
  have hz_pos : 0 < z := by positivity
  have hy_le_z : y ≤ z := le_mul_of_one_le_right hy_pos.le (by nlinarith only [hlog4])
  have hz3 : 3 ≤ z := (by linarith only [hy16] : (3 : ℝ) ≤ y).trans hy_le_z
  have hlogz_eq : Real.log z = Real.log y + 2 * Real.log (Real.log y) := by
    rw [Real.log_mul hy_pos.ne' (pow_ne_zero 2 hlog_pos.ne'), Real.log_pow]; ring
  have hlog_le_logz : Real.log y ≤ Real.log z := by linarith only [hlogz_eq, hll_pos]
  have hlogz_le_3log : Real.log z ≤ 3 * Real.log y := by linarith only [hlogz_eq, hll_le_log]
  have hμ_le_logy : (μ : ℝ) ≤ (Real.log y) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hnn : (0 : ℝ) ≤ (12 * (1 + 2 * C_sw * Φ)) / ε := by positivity
    linarith only [h_sw_cond, hnn]
  have hμ_le_logz : (μ : ℝ) ≤ (Real.log z) ^ (1 : ℝ) := by
    rw [Real.rpow_one] at hμ_le_logy ⊢; exact hμ_le_logy.trans hlog_le_logz
  set P_all := (Nat.primesMod μ (-1) z).filter fun q : ℕ ↦ y < (q : ℝ)
  set P_rough := P_all.filter fun q : ℕ ↦ ¬ ((q - 1).maxPrimeFac ≤ ⌊y⌋₊)
  have hQ0_eq : shiftedPrimesQ0 M y = P_all.filter fun q : ℕ ↦ (q - 1).maxPrimeFac ≤ ⌊y⌋₊ := by
    ext q; simp [P_all, μ, z, shiftedPrimesQ0_def, and_assoc]
  have hsum_P_all : (∑ q ∈ P_all, Real.log (q : ℝ)) =
      Chebyshev.thetaIntMod z μ (-1) - Chebyshev.thetaIntMod y μ (-1) := by
    rw [thetaIntMod_eq_sum_primesMod, thetaIntMod_eq_sum_primesMod]
    have hlow : Nat.primesMod μ (-1) y =
        (Nat.primesMod μ (-1) z).filter fun q : ℕ ↦ ¬ (y < (q : ℝ)) := by
      ext q; simp only [Nat.mem_primesMod_iff, mem_filter, not_lt]
      exact ⟨fun ⟨hp, hqy, hm⟩ ↦ ⟨⟨hp, hqy.trans hy_le_z, hm⟩, hqy⟩,
        fun ⟨⟨hp, _, hm⟩, hqy⟩ ↦ ⟨hp, hqy, hm⟩⟩
    rw [hlow]
    exact eq_sub_iff_add_eq.mpr (sum_filter_add_sum_filter_not (Nat.primesMod μ (-1) z)
      (fun q : ℕ ↦ y < (q : ℝ)) (fun q : ℕ ↦ Real.log (q : ℝ)))
  have hsw_z := hSW z hz3 μ hμ1 hμ_le_logz (-1) hcop_neg1
  have hsw_y := hSW y (by linarith only [hy16]) μ hμ1 hμ_le_logy (-1) hcop_neg1
  rw [Real.rpow_two] at hsw_z hsw_y
  have herr_z : C_sw * z / (Real.log z) ^ 2 ≤ C_sw * y :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hlog_pos.le hlog_le_logz 2)).trans_eq
      (by dsimp [z]; field_simp [hlog_pos.ne'])
  have herr_y : C_sw * y / (Real.log y) ^ 2 ≤ C_sw * y :=
    _root_.div_le_self (by positivity) (by nlinarith only [hlog4])
  have hP_all_lo : z / Φ - (1 / Φ + 2 * C_sw) * y ≤ ∑ q ∈ P_all, Real.log (q : ℝ) := by
    have hring : (z / Φ - C_sw * y) - (y / Φ + C_sw * y) = z / Φ - (1 / Φ + 2 * C_sw) * y := by
      field_simp [hΦ_pos.ne']; ring
    linarith only [hsum_P_all, (abs_le.mp hsw_z).1, (abs_le.mp hsw_y).2, herr_z, herr_y, hring]
  have hP_all_hi : (∑ q ∈ P_all, Real.log (q : ℝ)) ≤ z / Φ + C_sw * y := by
    have hy_nn : 0 ≤ Chebyshev.thetaIntMod y μ (-1) := by
      rw [thetaIntMod_eq_sum_primesMod]; exact sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
    linarith only [hsum_P_all, (abs_le.mp hsw_z).2, herr_z, hy_nn]
  have hrough_sub : P_rough ⊆ (Nat.primesLE ⌊z⌋₊).filter
      (fun q : ℕ ↦ y < (q : ℝ) ∧ ⌊y⌋₊ < (q - 1).maxPrimeFac) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqP, hnot⟩
    rcases mem_filter.mp hqP with ⟨hqM, hyq⟩
    rcases Nat.mem_primesMod_iff_le_floor.mp hqM with ⟨hq_pr, hq_fl, _⟩
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq_fl, hq_pr⟩, hyq, not_le.mp hnot⟩
  have hrough_card : (P_rough.card : ℝ) ≤ C_B * y * (Real.log (Real.log y) + 2) ^ 4 :=
    (by exact_mod_cast card_le_card hrough_sub : (P_rough.card : ℝ) ≤ _).trans hBrun
  have hrough_sum : (∑ q ∈ P_rough, Real.log (q : ℝ)) ≤
      3 * C_B * y * Real.log y * (Real.log (Real.log y) + 2) ^ 4 := by
    have h1 : (∑ q ∈ P_rough, Real.log (q : ℝ)) ≤ (P_rough.card : ℝ) * (3 * Real.log y) := by
      refine (sum_le_sum (g := fun _ ↦ 3 * Real.log y) fun q hq ↦ ?_).trans_eq (by simp)
      rcases Nat.mem_primesMod_iff.mp (mem_filter.mp (mem_filter.mp hq).1).1 with ⟨hp, hqz, _⟩
      exact (Real.log_le_log (by exact_mod_cast hp.pos) hqz).trans hlogz_le_3log
    exact h1.trans ((mul_le_mul_of_nonneg_right hrough_card (by positivity)).trans_eq (by ring))
  have hll_bounds := log_log_add_two_pow_four_div_log_le hy_exp4
  have hrough_err : 3 * C_B * y * Real.log y * (Real.log (Real.log y) + 2) ^ 4 ≤
      (ε / (12 * Φ)) * z := by
    have h1 := (div_le_iff₀ hlog_pos).mp hll_bounds.1
    have hdiv : (36 * C_B * Φ * 9720) / ε ≤ Real.log (Real.log y) :=
      (div_le_div_of_nonneg_right (by linarith only) hε0.le).trans h_brun_cond
    have h2 : 36 * C_B * Φ * 9720 ≤ ε * Real.log (Real.log y) := by
      linarith only [(div_le_iff₀ hε0).mp hdiv]
    have h3 : 3 * C_B * (9720 / Real.log (Real.log y)) ≤ ε / (12 * Φ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hll_pos (by positivity)]; linarith only [h2]
    calc 3 * C_B * y * Real.log y * (Real.log (Real.log y) + 2) ^ 4
        ≤ 3 * C_B * y * Real.log y * ((9720 / Real.log (Real.log y)) * Real.log y) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (3 * C_B * (9720 / Real.log (Real.log y))) * z := by dsimp [z]; ring
      _ ≤ (ε / (12 * Φ)) * z := mul_le_mul_of_nonneg_right h3 hz_pos.le
  have hsw_err : (1 / Φ + 2 * C_sw) * y ≤ (ε / (12 * Φ)) * z := by
    have hnn : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg _
    have hdiv : (12 * (1 + 2 * C_sw * Φ)) / ε ≤ Real.log y := by linarith only [h_sw_cond, hnn]
    have h1 : 12 * (1 + 2 * C_sw * Φ) ≤ ε * Real.log y := by
      linarith only [(div_le_iff₀ hε0).mp hdiv]
    have h2 : 12 * (1 + 2 * C_sw * Φ) ≤ ε * (Real.log y) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hlog4]) hε0.le)
    have h3 : 1 / Φ + 2 * C_sw ≤ (ε / (12 * Φ)) * (Real.log y) ^ 2 := by
      rw [show 1 / Φ + 2 * C_sw = (1 + 2 * C_sw * Φ) / Φ by field_simp [hΦ_pos.ne'],
        div_mul_eq_mul_div, div_le_div_iff₀ hΦ_pos (by positivity)]
      nlinarith only [h2, hΦ_pos]
    exact (mul_le_mul_of_nonneg_right h3 hy_pos.le).trans_eq (by dsimp [z]; ring)
  have hQ0_split : (∑ q ∈ shiftedPrimesQ0 M y, Real.log (q : ℝ)) +
      (∑ q ∈ P_rough, Real.log (q : ℝ)) = ∑ q ∈ P_all, Real.log (q : ℝ) := by
    rw [hQ0_eq]
    exact sum_filter_add_sum_filter_not P_all (fun q : ℕ ↦ (q - 1).maxPrimeFac ≤ ⌊y⌋₊)
      (fun q : ℕ ↦ Real.log (q : ℝ))
  have hsum_Q0_lo_tight : ((1 - ε / 6) / Φ) * z ≤ ∑ q ∈ shiftedPrimesQ0 M y, Real.log (q : ℝ) := by
    have hring : z / Φ - (ε / (12 * Φ)) * z - (ε / (12 * Φ)) * z = ((1 - ε / 6) / Φ) * z := by
      field_simp [hΦ_pos.ne']; ring
    linarith only [hQ0_split, hP_all_lo, hsw_err, hrough_sum, hrough_err, hring]
  have hsum_Q0_hi : (∑ q ∈ shiftedPrimesQ0 M y, Real.log (q : ℝ)) ≤
      ((1 + ε) / Φ) * y * (Real.log y) ^ 2 := by
    have hrough_nn : 0 ≤ ∑ q ∈ P_rough, Real.log (q : ℝ) :=
      sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
    have hpos_inv : (0 : ℝ) < 1 / Φ := by positivity
    have hc_le : C_sw * y ≤ (1 / Φ + 2 * C_sw) * y :=
      mul_le_mul_of_nonneg_right (by linarith only [hpos_inv, hC_sw]) hy_pos.le
    have hring : z / Φ + (ε / (12 * Φ)) * z ≤ ((1 + ε) / Φ) * y * (Real.log y) ^ 2 := by
      have h1 : (1 + ε / 12) / Φ ≤ (1 + ε) / Φ :=
        div_le_div_of_nonneg_right (by linarith only [hε0]) hΦ_pos.le
      calc z / Φ + (ε / (12 * Φ)) * z = ((1 + ε / 12) / Φ) * z := by field_simp [hΦ_pos.ne']
        _ ≤ ((1 + ε) / Φ) * z := mul_le_mul_of_nonneg_right h1 hz_pos.le
        _ = ((1 + ε) / Φ) * y * (Real.log y) ^ 2 := by dsimp [z]; ring
    linarith only [hQ0_split, hrough_nn, hP_all_hi, hc_le, hsw_err, hring]
  have hsum_Q0_lo : ((1 - ε) / Φ) * y * (Real.log y) ^ 2 ≤
      ∑ q ∈ shiftedPrimesQ0 M y, Real.log (q : ℝ) := by
    have h1 : ((1 - ε) / Φ) * z ≤ ((1 - ε / 6) / Φ) * z :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hε0]) hΦ_pos.le)
        hz_pos.le
    have hassoc : ((1 - ε) / Φ) * y * (Real.log y) ^ 2 = ((1 - ε) / Φ) * z := by dsimp [z]; ring
    linarith only [hsum_Q0_lo_tight, h1, hassoc]
  have hlog_prod_Q0 : Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) =
      ∑ q ∈ shiftedPrimesQ0 M y, Real.log (q : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun q hq ↦ by
      exact_mod_cast (mem_shiftedPrimesQ0_iff.mp hq).1.ne_zero]
  have hcard_Q0_hi : ((shiftedPrimesQ0 M y).card : ℝ) ≤ ((1 + ε) / Φ) * y * Real.log y := by
    have h1 : ((shiftedPrimesQ0 M y).card : ℝ) * Real.log y ≤
        ∑ q ∈ shiftedPrimesQ0 M y, Real.log (q : ℝ) :=
      (by simp : ((shiftedPrimesQ0 M y).card : ℝ) * Real.log y =
        ∑ _q ∈ shiftedPrimesQ0 M y, Real.log y).trans_le
        (sum_le_sum fun q hq ↦ Real.log_le_log hy_pos (mem_shiftedPrimesQ0_iff.mp hq).2.1.le)
    exact le_of_mul_le_mul_right (h1.trans (hsum_Q0_hi.trans_eq (by ring))) hlog_pos
  have hcard_Q0_lo : ((1 - ε) / Φ) * y * Real.log y ≤ ((shiftedPrimesQ0 M y).card : ℝ) := by
    have h2ll : 2 * Real.log (Real.log y) ≤ (ε / 3) * Real.log y := by
      have hnn36 : (0 : ℝ) ≤ 36 * C_B * Φ * 9720 := by positivity
      have h48 : 48 / ε ≤ Real.log (Real.log y) :=
        (div_le_div_of_nonneg_right (by linarith only [hnn36]) hε0.le).trans h_brun_cond
      have h4_ll : 4 / Real.log (Real.log y) ≤ ε / 12 := by
        rw [div_le_div_iff₀ hll_pos (by norm_num)]; linarith only [(div_le_iff₀ hε0).mp h48]
      have h2_4 : (4 : ℝ) / Real.log (Real.log y) = 2 * (2 / Real.log (Real.log y)) := by ring
      have hdiv : 2 * (Real.log (Real.log y) / Real.log y) ≤ ε / 3 := by
        linarith only [hll_bounds.2, h4_ll, h2_4, hε0]
      have hmul := mul_le_mul_of_nonneg_right hdiv hlog_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hlog_pos.ne'] at hmul
    have hlogz_eps : Real.log z ≤ (1 + ε / 3) * Real.log y := by linarith only [hlogz_eq, h2ll]
    have h1 : (∑ q ∈ shiftedPrimesQ0 M y, Real.log (q : ℝ)) ≤
        ((shiftedPrimesQ0 M y).card : ℝ) * ((1 + ε / 3) * Real.log y) := by
      refine (sum_le_sum (g := fun _ ↦ (1 + ε / 3) * Real.log y) fun q hq ↦ ?_).trans_eq (by simp)
      rcases mem_shiftedPrimesQ0_iff.mp hq with ⟨hq_pr, _, hq_le, _, _⟩
      exact (Real.log_le_log (by exact_mod_cast hq_pr.pos) hq_le).trans hlogz_eps
    have hquad : (1 - ε) * (1 + ε / 3) ≤ 1 - ε / 6 := by nlinarith only [hε0]
    have hmul : (((1 - ε) / Φ) * y * Real.log y) * ((1 + ε / 3) * Real.log y) ≤
        ((1 - ε / 6) / Φ) * z := by
      calc (((1 - ε) / Φ) * y * Real.log y) * ((1 + ε / 3) * Real.log y)
          = ((1 - ε) * (1 + ε / 3)) * (z / Φ) := by dsimp [z]; ring
        _ ≤ (1 - ε / 6) * (z / Φ) := mul_le_mul_of_nonneg_right hquad (by positivity)
        _ = ((1 - ε / 6) / Φ) * z := by ring
    exact le_of_mul_le_mul_right (hmul.trans (hsum_Q0_lo_tight.trans h1)) (by positivity)
  have hrecip_Q0 : (∑ q ∈ shiftedPrimesQ0 M y, (1 / (q : ℝ))) ≤ ε := by
    have hsub_all : shiftedPrimesQ0 M y ⊆ P_all := by rw [hQ0_eq]; exact filter_subset _ _
    have hle_all : (∑ q ∈ shiftedPrimesQ0 M y, (1 / (q : ℝ))) ≤ ∑ q ∈ P_all, (1 / (q : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ ↦ by positivity
    have hinv_bd := hInv μ hμ1 (-1) hcop_neg1 y z (by linarith only [hy16]) hy_le_z hμ_le_logy
    rw [Real.rpow_one] at hinv_bd
    have hll_diff : Real.log (Real.log z) - Real.log (Real.log y) ≤ 4 / Real.log (Real.log y) := by
      have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlog_pos hlog_le_logz
      have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos hlogz_pos hlog_pos)
      rw [Real.log_div hlogz_pos.ne' hlog_pos.ne'] at h1
      have h2 : Real.log z / Real.log y - 1 = 2 * (Real.log (Real.log y) / Real.log y) := by
        rw [hlogz_eq]; field_simp [hlog_pos.ne']; ring
      have h2_4 : (4 : ℝ) / Real.log (Real.log y) = 2 * (2 / Real.log (Real.log y)) := by ring
      linarith only [h1, h2, hll_bounds.2, h2_4]
    have h8 : 8 + 2 * C_inv ≤ (ε * Φ) * Real.log (Real.log y) := by
      linarith only [(div_le_iff₀ (by positivity)).mp h_inv_cond]
    have hterm1 : (Real.log (Real.log z) - Real.log (Real.log y)) / Φ ≤ ε / 2 := by
      calc (Real.log (Real.log z) - Real.log (Real.log y)) / Φ
          ≤ (4 / Real.log (Real.log y)) / Φ := div_le_div_of_nonneg_right hll_diff hΦ_pos.le
        _ = 4 / (Φ * Real.log (Real.log y)) := by rw [div_div, mul_comm]
        _ ≤ ε / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hC_inv, h8]
    have hterm2 : C_inv / (Φ * Real.log y) ≤ ε / 2 := by
      have h8' : 2 * C_inv ≤ (ε * Φ) * Real.log y :=
        (by linarith only : 2 * C_inv ≤ 8 + 2 * C_inv).trans
          (h8.trans (mul_le_mul_of_nonneg_left hll_le_log (by positivity)))
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h8']
    linarith only [hle_all, (abs_le.mp hinv_bd).2, hterm1, hterm2]
  exact ⟨⟨hcard_Q0_lo, hcard_Q0_hi⟩,
    ⟨hlog_prod_Q0.symm ▸ hsum_Q0_lo, hlog_prod_Q0.symm ▸ hsum_Q0_hi⟩, hrecip_Q0⟩

private lemma pruned_prod_bounds_at {M D : ℕ} (hM : 2 ≤ M) {ε y : ℝ}
    (hy_exp4 : Real.exp 4 ≤ y) (hM_lt_y : (M : ℝ) < y)
    (hD_le_eps : 3 * (D : ℝ) ≤ (ε / ((auxModulus M).totient : ℝ)) * y * Real.log y)
    (htwo_le_main : 2 ≤ ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y)
    (hcard_Q0_lo : ((1 - ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ≤
      ((shiftedPrimesQ0 M y).card : ℝ))
    (hcard_Q0_hi : ((shiftedPrimesQ0 M y).card : ℝ) ≤
      ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y)
    (hlog_Q0_lo : ((1 - ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
      Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ))
    (hrecip_Q0 : (∑ q ∈ shiftedPrimesQ0 M y, (1 / (q : ℝ))) ≤ ε)
    {calQ : Finset ℕ} (hcalQ : calQ ⊆ shiftedPrimesQ0 M y)
    (hcard_sub : (shiftedPrimesQ0 M y).card - D ≤ calQ.card) :
    let L : ℕ := ∏ q ∈ calQ, q
    Squarefree L ∧ 3 ≤ L ∧ Odd L ∧ L.Coprime M ∧ L.primeFactors = calQ ∧
      L ≤ ∏ q ∈ shiftedPrimesQ0 M y, q ∧
      ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ≤
        (L.primeFactors.card : ℝ) ∧
      (L.primeFactors.card : ℝ) ≤
        ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ∧
      ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
        Real.log (L : ℝ) ∧
      (∑ q ∈ L.primeFactors, (1 / (q : ℝ))) ≤ ε := by
  intro L; set Φ : ℝ := ((auxModulus M).totient : ℝ)
  have hΦ_pos : 0 < Φ := Nat.cast_pos.mpr (totient_auxModulus_pos (by omega : 1 ≤ M))
  have hy16 : 16 ≤ y := sixteen_le_exp_four.trans hy_exp4
  have hy_pos : 0 < y := by linarith only [hy16]
  have hlog4 : 4 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hy_exp4
  have hlog_pos : 0 < Real.log y := by linarith only [hlog4]
  have hll_le_log : Real.log (Real.log y) ≤ Real.log y := by
    linarith only [Real.log_le_sub_one_of_pos hlog_pos]
  have hlogz_le_3log : Real.log (y * (Real.log y) ^ 2) ≤ 3 * Real.log y := by
    rw [Real.log_mul hy_pos.ne' (pow_ne_zero 2 hlog_pos.ne'), Real.log_pow]
    push_cast; linarith only [hll_le_log]
  have hpr_Q : ∀ q ∈ calQ, q.Prime := fun q hq ↦ (mem_shiftedPrimesQ0_iff.mp (hcalQ hq)).1
  have hsq_L : Squarefree L :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hpr_Q p hp) (hpr_Q q hq)).mpr hpq))
      (fun q hq ↦ (hpr_Q q hq).squarefree)
  have hpf_L : L.primeFactors = calQ := Nat.primeFactors_prod hpr_Q
  have hcard_L_lo : ((1 - 2 * ε) / Φ) * y * Real.log y ≤ (calQ.card : ℝ) := by
    have hnat : (shiftedPrimesQ0 M y).card ≤ calQ.card + D := by omega
    have hreal : ((shiftedPrimesQ0 M y).card : ℝ) - (D : ℝ) ≤ (calQ.card : ℝ) := by
      have hcast : ((shiftedPrimesQ0 M y).card : ℝ) ≤ (calQ.card : ℝ) + (D : ℝ) := by
        exact_mod_cast hnat
      linarith only [hcast]
    have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hD1 : (D : ℝ) ≤ (ε / Φ) * y * Real.log y := by linarith only [hD_nn, hD_le_eps]
    have hring : ((1 - ε) / Φ) * y * Real.log y - (ε / Φ) * y * Real.log y =
        ((1 - 2 * ε) / Φ) * y * Real.log y := by field_simp [hΦ_pos.ne']; ring
    linarith only [hcard_Q0_lo, hD1, hreal, hring]
  have hcard_L_hi : (calQ.card : ℝ) ≤ ((1 + ε) / Φ) * y * Real.log y :=
    (by exact_mod_cast card_le_card hcalQ : (calQ.card : ℝ) ≤ _).trans hcard_Q0_hi
  have hcalQ_ne : calQ.Nonempty := by
    have hpos_card : (0 : ℝ) < calQ.card :=
      lt_of_lt_of_le two_pos (htwo_le_main.trans hcard_L_lo)
    exact card_pos.mp (by exact_mod_cast hpos_card)
  have h3_le_L : 3 ≤ L := by
    obtain ⟨q₀, hq₀⟩ := hcalQ_ne
    have hq₀_gt : y < (q₀ : ℝ) := (mem_shiftedPrimesQ0_iff.mp (hcalQ hq₀)).2.1
    have hq₀_ge3 : 3 ≤ q₀ := by exact_mod_cast (by linarith only [hy16, hq₀_gt] : (3 : ℝ) ≤ q₀)
    have hL_pos : 0 < L := Finset.prod_pos fun q hq ↦ (hpr_Q q hq).pos
    exact hq₀_ge3.trans (Nat.le_of_dvd hL_pos (Finset.dvd_prod_of_mem _ hq₀))
  have hodd_L : Odd L :=
    (even_carmichael_and_coprime_half_totient hM hsq_L (by omega : 1 < L) fun q hq ↦
      (mem_shiftedPrimesQ0_iff.mp (hcalQ (hpf_L ▸ hq))).2.2.2.1).1
  have hcop_LM : L.Coprime M := by
    dsimp [L]; rw [Nat.coprime_prod_left_iff]; intro q hq
    have hM_lt_q : M < q := by
      exact_mod_cast hM_lt_y.trans (mem_shiftedPrimesQ0_iff.mp (hcalQ hq)).2.1
    exact ((hpr_Q q hq).coprime_iff_not_dvd).mpr fun hdvd ↦
      not_le_of_gt hM_lt_q (Nat.le_of_dvd (by omega) hdvd)
  have hL_le_prod : L ≤ ∏ q ∈ shiftedPrimesQ0 M y, q :=
    Finset.prod_le_prod_of_subset_of_one_le hcalQ fun q hq _ ↦
      (mem_shiftedPrimesQ0_iff.mp hq).1.one_le
  have hlog_L_lo : ((1 - 2 * ε) / Φ) * y * (Real.log y) ^ 2 ≤ Real.log (L : ℝ) := by
    have hlog_Q0 : Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) =
        ∑ q ∈ shiftedPrimesQ0 M y, Real.log (q : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod fun q hq ↦ by
        exact_mod_cast (mem_shiftedPrimesQ0_iff.mp hq).1.ne_zero]
    have hlog_L : Real.log (L : ℝ) = ∑ q ∈ calQ, Real.log (q : ℝ) := by
      dsimp [L]; rw [Nat.cast_prod, Real.log_prod fun q hq ↦ by exact_mod_cast (hpr_Q q hq).ne_zero]
    have hsum_sdiff : (∑ q ∈ shiftedPrimesQ0 M y \ calQ, Real.log (q : ℝ)) +
        (∑ q ∈ calQ, Real.log (q : ℝ)) = ∑ q ∈ shiftedPrimesQ0 M y, Real.log (q : ℝ) :=
      sum_sdiff hcalQ
    have hsdiff_card : (shiftedPrimesQ0 M y \ calQ).card ≤ D := by
      rw [card_sdiff_of_subset hcalQ]; omega
    have hsdiff_ub : (∑ q ∈ shiftedPrimesQ0 M y \ calQ, Real.log (q : ℝ)) ≤
        (ε / Φ) * y * (Real.log y) ^ 2 := by
      have h1 : (∑ q ∈ shiftedPrimesQ0 M y \ calQ, Real.log (q : ℝ)) ≤
          ((shiftedPrimesQ0 M y \ calQ).card : ℝ) * (3 * Real.log y) := by
        refine (sum_le_sum (g := fun _ ↦ 3 * Real.log y) fun q hq ↦ ?_).trans_eq (by simp)
        rcases mem_shiftedPrimesQ0_iff.mp (sdiff_subset hq) with ⟨hp, _, hqz, _, _⟩
        exact (Real.log_le_log (by exact_mod_cast hp.pos) hqz).trans hlogz_le_3log
      calc (∑ q ∈ shiftedPrimesQ0 M y \ calQ, Real.log (q : ℝ))
          ≤ (D : ℝ) * (3 * Real.log y) :=
            h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsdiff_card) (by positivity))
        _ = (3 * (D : ℝ)) * Real.log y := by ring
        _ ≤ ((ε / Φ) * y * Real.log y) * Real.log y :=
            mul_le_mul_of_nonneg_right hD_le_eps hlog_pos.le
        _ = (ε / Φ) * y * (Real.log y) ^ 2 := by ring
    have hring : ((1 - ε) / Φ) * y * (Real.log y) ^ 2 - (ε / Φ) * y * (Real.log y) ^ 2 =
        ((1 - 2 * ε) / Φ) * y * (Real.log y) ^ 2 := by field_simp [hΦ_pos.ne']; ring
    linarith only [hlog_Q0, hlog_L, hsum_sdiff, hlog_Q0_lo, hsdiff_ub, hring]
  have hrecip_L : (∑ q ∈ L.primeFactors, (1 / (q : ℝ))) ≤ ε := by
    rw [hpf_L]
    exact (sum_le_sum_of_subset_of_nonneg hcalQ fun _ _ _ ↦ by positivity).trans hrecip_Q0
  exact ⟨hsq_L, h3_le_L, hodd_L, hcop_LM, hpf_L, hL_le_prod,
    hpf_L.symm ▸ hcard_L_lo, hpf_L.symm ▸ hcard_L_hi, hlog_L_lo, hrecip_L⟩

/-- Quantitative asymptotic, reciprocal, and structural bounds for $\mathcal{Q}_0(M, y)$ and
punctured products $L = \prod_{q \in \mathcal{Q}} q$ (`arXiv:2101.09906v1`, Equations `(1)`, `(2)`,
and `(4)`). -/
theorem exists_shiftedPrimesQ0_and_pruned_bounds {M : ℕ} (hM : 2 ≤ M) (D : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    ∃ y₀ : ℝ, Real.exp 4 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      (((1 - ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ≤
          ((shiftedPrimesQ0 M y).card : ℝ) ∧
        ((shiftedPrimesQ0 M y).card : ℝ) ≤
          ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y) ∧
      (((1 - ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
          Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) ∧
        Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) ≤
          ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2) ∧
      (∑ q ∈ shiftedPrimesQ0 M y, (1 / (q : ℝ))) ≤ ε ∧
      ∀ calQ : Finset ℕ, calQ ⊆ shiftedPrimesQ0 M y →
        (shiftedPrimesQ0 M y).card - D ≤ calQ.card →
        let L : ℕ := ∏ q ∈ calQ, q
        Squarefree L ∧ 3 ≤ L ∧ Odd L ∧ L.Coprime M ∧ L.primeFactors = calQ ∧
          L ≤ ∏ q ∈ shiftedPrimesQ0 M y, q ∧
          ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ≤
            (L.primeFactors.card : ℝ) ∧
          (L.primeFactors.card : ℝ) ≤
            ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ∧
          ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
            Real.log (L : ℝ) ∧
          (∑ q ∈ L.primeFactors, (1 / (q : ℝ))) ≤ ε := by
  set Φ : ℝ := ((auxModulus M).totient : ℝ)
  have hΦ_pos : 0 < Φ := Nat.cast_pos.mpr (totient_auxModulus_pos (by omega : 1 ≤ M))
  have hδ_pos : 0 < min ε (1 - 2 * ε) := lt_min hε0 (by linarith only [hε_half])
  obtain ⟨C_sw, hC_sw, hSW⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 2 zero_lt_one
  obtain ⟨C_B, hC_B, hBrun⟩ := card_primes_maxPrimeFac_gt_le
  obtain ⟨C_inv, hC_inv, hInv⟩ := Nat.exists_abs_sum_inv_primesMod_filter_gt_sub_le 1 1 zero_lt_one
  let A₁ : ℝ := (12 * (1 + 2 * C_sw * Φ)) / ε + (auxModulus M : ℝ) + (M : ℝ) + 1
  let A₂ : ℝ := (36 * C_B * Φ * 9720 + 48) / ε
  let A₃ : ℝ := (8 + 2 * C_inv) / (ε * Φ)
  let A₄ : ℝ := ((3 * (D : ℝ) + 2) * Φ) / min ε (1 - 2 * ε)
  let S₀ : ℝ := max 4 (max A₁ (max A₂ (max A₃ A₄)))
  refine ⟨Real.exp (Real.exp S₀), ?_, fun y hy ↦ ?_⟩
  · exact Real.exp_le_exp.mpr ((le_max_left _ _).trans (by linarith only [Real.add_one_le_exp S₀]))
  have hS₀_4 : (4 : ℝ) ≤ S₀ := le_max_left _ _
  have hA₁ : A₁ ≤ S₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hA₂ : A₂ ≤ S₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA₃ : A₃ ≤ S₀ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hA₄ : A₄ ≤ S₀ := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hy_exp4 : Real.exp 4 ≤ y :=
    (Real.exp_le_exp.mpr (hS₀_4.trans (by linarith only [Real.add_one_le_exp S₀]))).trans hy
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) hy_exp4
  have hlog_ge_expS : Real.exp S₀ ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy
  have hlog_ge_S : S₀ ≤ Real.log y :=
    (by linarith only [Real.add_one_le_exp S₀] : S₀ ≤ Real.exp S₀).trans hlog_ge_expS
  have hll_ge_S : S₀ ≤ Real.log (Real.log y) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos S₀) hlog_ge_expS
  have hy_ge_log : Real.log y ≤ y := by linarith only [Real.log_le_sub_one_of_pos hy_pos]
  have hsw_cond : (12 * (1 + 2 * C_sw * Φ)) / ε + (auxModulus M : ℝ) ≤ Real.log y := by
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M; dsimp [A₁] at hA₁
    linarith only [hA₁, hlog_ge_S, hM_nn]
  obtain ⟨⟨hc_lo, hc_hi⟩, ⟨hl_lo, hl_hi⟩, hrec⟩ :=
    shiftedPrimesQ0_asymptotic_at hM hε0 hC_sw hC_B hC_inv hy_exp4 hSW (hBrun y hy_exp4) hInv
      hsw_cond (hA₂.trans hll_ge_S) (hA₃.trans hll_ge_S)
  refine ⟨⟨hc_lo, hc_hi⟩, ⟨hl_lo, hl_hi⟩, hrec, fun calQ hcalQ hcard_sub ↦ ?_⟩
  have hM_lt_y : (M : ℝ) < y := by
    have hc1 : (0 : ℝ) ≤ (12 * (1 + 2 * C_sw * Φ)) / ε := by positivity
    have hc2 : (0 : ℝ) ≤ (auxModulus M : ℝ) := Nat.cast_nonneg _
    dsimp [A₁] at hA₁; linarith only [hA₁, hlog_ge_S, hy_ge_log, hc1, hc2]
  have hlog_pos : 0 < Real.log y := by linarith only [hS₀_4, hlog_ge_S]
  have hD_small : (3 * (D : ℝ) + 2) * Φ ≤ min ε (1 - 2 * ε) * (y * Real.log y) := by
    have h1 : (3 * (D : ℝ) + 2) * Φ ≤ min ε (1 - 2 * ε) * S₀ := by
      dsimp [A₄] at hA₄; linarith only [(div_le_iff₀ hδ_pos).mp hA₄]
    have hlog1 : 1 ≤ Real.log y := by linarith only [hS₀_4, hlog_ge_S]
    have h2 : S₀ ≤ y * Real.log y :=
      hlog_ge_S.trans (hy_ge_log.trans (le_mul_of_one_le_right hy_pos.le hlog1))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hδ_pos.le)
  have hD_le_eps : 3 * (D : ℝ) ≤ (ε / Φ) * y * Real.log y := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hΦ_pos]
    exact (mul_le_mul_of_nonneg_right (by linarith only : 3 * (D : ℝ) ≤ 3 * (D : ℝ) + 2)
      hΦ_pos.le).trans (hD_small.trans
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq (by ring)))
  have htwo_le_main : 2 ≤ ((1 - 2 * ε) / Φ) * y * Real.log y := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hΦ_pos]
    have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    exact (mul_le_mul_of_nonneg_right (by linarith only [hD_nn] : (2 : ℝ) ≤ 3 * (D : ℝ) + 2)
      hΦ_pos.le).trans (hD_small.trans
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by ring)))
  exact pruned_prod_bounds_at hM hy_exp4 hM_lt_y hD_le_eps htwo_le_main
    hc_lo hc_hi hl_lo hrec hcalQ hcard_sub

end Papers.arxiv_2101_09906

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragos Ghioca, Alina Ostafe, Sina Saleh,
   and Igor E. Shparlinski, "On sparsity of representations of polynomials as linear
   combinations of exponential functions", arXiv:2102.01949v1, https://arxiv.org/abs/2102.01949
   (Journal of the London Mathematical Society, 2022, https://doi.org/10.1112/jlms.12554).
   Original paper copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.ShiftedPrimeFactors

import PaperLib.NumberTheory.Sieve.BakerHarman
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Construction and Properties of the Sieving Set of Primes

This module formalizes Section 3 of Ghioca, Ostafe, Saleh, and Shparlinski, *On sparsity of
representations of polynomials as linear combinations of exponential functions*
(`arXiv:2102.01949v1`):

1. **Large multiplicative orders modulo primes**: given an exponent $\alpha \ge 1 / 2$ satisfying
   `Nat.HasShiftedPrimeLargeFactor α` and an integer base $g \ge 2$, a positive proportion of
   primes $\ell \le z$ satisfy both $P^+(\ell - 1) \ge \ell^\alpha$ and
   $P^+(\ell - 1) \mid \tau_\ell(g)$ (and hence $\tau_\ell(g) \ge \ell^\alpha$), where
   $\tau_\ell(g) = \mathrm{orderOf}\,(g : \mathrm{ZMod}\,\ell)$. We also record sharpness
   counterexamples at $g = 1$, where $\tau_\ell(1) = 1 < \ell^\alpha$ for all primes $\ell$.
2. **Dense sieving sets with uniform $2$-adic order**: for every sufficiently large $z$, there
   exist $u_0 \in \mathbb{N}$ and a set $\mathcal{L}_z \subseteq [z, C_1 z]$ of primes of size
   $\ge C_2 z / (\log z \log \log z)$ satisfying `IsSievingPrimeSet g α C₁ z u₀ L`. Specializing
   to $\alpha = 677 / 1000$ via `Nat.bakerHarman_hasShiftedPrimeLargeFactor` yields the
   Baker--Harman sieving sets used in the square-sparsity sieve.
3. **Arithmetic sums over sieving primes**:
   - The divisor-count average over exponential-form values $F(\mathbf{k}) = \sum_i c_i g^{k_i}$
     for $\mathbf{k} \in \{0, \dots, K\}^m$ is bounded by
     $O((K^m z^{-\alpha} + K^{m - 1}) \#\mathcal{L}_z)$.
   - The off-diagonal greatest-common-divisor power sum
     $D_\kappa(\mathcal{L}_z) = \sum_{\ell, r \in \mathcal{L}_z,\, P^+(\ell - 1) \ne P^+(r - 1)}
     \gcd(\ell - 1, r - 1)^\kappa$ satisfies explicit and asymptotic upper bounds
     $D_\kappa(\mathcal{L}_z) \le z^{\kappa + \alpha - \alpha \kappa + 1 + o(1)}$ ($\kappa \ge 1$).

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_01949`:

- **Multiplicative-order counting and $g = 1$ counterexamples**:
  - `counterexample_multOrder_ge_rpow_g_eq_one`,
    `counterexample_maxPrimeFac_dvd_multOrder_g_eq_one`
  - `exists_card_primes_maxPrimeFac_dvd_multOrder`, `exists_card_primes_multOrder_ge_rpow`
- **Sieving prime sets**:
  - `IsSievingPrimeSet`, `isSievingPrimeSet_iff`, `IsSievingPrimeSet.rpow_le_orderOf`
  - `exists_sievingPrimeSet`, `bakerHarmanAlpha`, `bakerHarmanAlpha_def`,
    `exists_sievingPrimeSet_bakerHarman`
- **Exponential-form divisor sum and shifted-prime gcd sum**:
  - `expBox`, `expBox_def`, `mem_expBox_iff`, `card_expBox`
  - `omegaIn`, `omegaIn_def`, `sum_omegaIn_expForm_le`, `sum_omegaIn_expForm_sieving_le`
  - `sumGcdPow`, `sumGcdPow_def`, `sumGcdPow_le`, `sumGcdPow_eventually_le`

## Source correspondence

- Lemma 3.1: `exists_card_primes_multOrder_ge_rpow`,
  `exists_card_primes_maxPrimeFac_dvd_multOrder`, `counterexample_multOrder_ge_rpow_g_eq_one`.
- Lemma 3.2: `IsSievingPrimeSet`, `exists_sievingPrimeSet`,
  `counterexample_maxPrimeFac_dvd_multOrder_g_eq_one`.
- Section 3.2, equation (3.2): `bakerHarmanAlpha`,
  `exists_sievingPrimeSet_bakerHarman`.
- equation (3.4), Lemma 3.3: `expBox`, `omegaIn`, `sum_omegaIn_expForm_le`,
  `sum_omegaIn_expForm_sieving_le`.
- Lemma 3.5: `sumGcdPow`, `sumGcdPow_le`, `sumGcdPow_eventually_le`.

## Formalization Notes

- Section 3.1 introduces the multiplicative order $\tau_\ell(g)$ for an integer $g \ge 2$, but the
  statements of Lemma 3.1 and Lemma 3.2 write "any fixed integer
  $g \ge 1$". At $g = 1$ we have $\tau_\ell(1) = 1 < \ell^\alpha$ for every prime $\ell$ and every
  $\alpha \ge 1 / 2$, so both statements fail at $g = 1$ (proved in
  `counterexample_multOrder_ge_rpow_g_eq_one` and
  `counterexample_maxPrimeFac_dvd_multOrder_g_eq_one`). We state the repaired theorems for
  $2 \le g$.
- In Lemma 3.2, the constants $C_1, C_2$ depend on $\alpha$ (and in the proof,
  $C_1$ depends on the implied constant of equation (3.1)), rather than being absolute.
- In the proof of Lemma 3.5, the inequality $\gcd(\ell - 1, r - 1) \le
  (\ell - 1) / P^+(\ell - 1)$ holds when $P^+(\ell - 1) > P^+(r - 1)$, while by symmetry
  $\gcd(\ell - 1, r - 1) \le (r - 1) / P^+(r - 1)$ holds when $P^+(r - 1) > P^+(\ell - 1)$; in
  both cases $\gcd(\ell - 1, r - 1) \le C_1 z^{1 - \alpha}$.
-/

public section

namespace Papers.arxiv_2102_01949

/-! ### 1. Sharpness Counterexamples at $g = 1$ -/

/-- Counterexample at $g = 1$: for every $\alpha \ge 1 / 2$ and every $z \in \mathbb{R}$,
no prime $\ell \le \lfloor z \rfloor_+$ satisfies $\ell^\alpha \le \tau_\ell(1)$, because
$\tau_\ell(1) = 1 < 2^{1 / 2} \le \ell^\alpha$. -/
theorem counterexample_multOrder_ge_rpow_g_eq_one {α : ℝ} (hα : 1 / 2 ≤ α) (z : ℝ) :
    ((Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
      l.Prime ∧ (l : ℝ) ^ α ≤ (orderOf ((1 : ℕ) : ZMod l) : ℝ)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro l hl
  rcases Finset.mem_filter.mp hl with ⟨_, hprime, hle⟩
  have hord : orderOf ((1 : ℕ) : ZMod l) = 1 := by simp
  rw [hord, Nat.cast_one] at hle
  have h1lt : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hprime.one_lt
  have hlt : (1 : ℝ) < (l : ℝ) ^ α := Real.one_lt_rpow h1lt (by linarith)
  linarith

/-- Counterexample at $g = 1$: for every $\alpha \ge 1 / 2$ and every $z > 1$, no
natural number $\ell$ satisfies both $z^\alpha \le P^+(\ell - 1)$ and
$P^+(\ell - 1) \mid \tau_\ell(1)$. -/
theorem counterexample_maxPrimeFac_dvd_multOrder_g_eq_one {α z : ℝ} (hα : 1 / 2 ≤ α) (hz : 1 < z)
    (l : ℕ) :
    ¬ (z ^ α ≤ ((l - 1).maxPrimeFac : ℝ) ∧ (l - 1).maxPrimeFac ∣ orderOf ((1 : ℕ) : ZMod l)) := by
  rintro ⟨hge, hdvd⟩
  have hord : orderOf ((1 : ℕ) : ZMod l) = 1 := by simp
  rw [hord, Nat.dvd_one] at hdvd
  rw [hdvd, Nat.cast_one] at hge
  have hlt : (1 : ℝ) < z ^ α := Real.one_lt_rpow hz (by linarith)
  linarith

/-! ### 2. Elementary Helpers for Multiplicative Orders and Prime Sums -/

private lemma card_eq_sum_fiber_card {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hmaps : ∀ a ∈ s, f a ∈ t) :
    s.card = ∑ b ∈ t, (s.filter fun a ↦ f a = b).card := by
  have h := Finset.sum_fiberwise_of_maps_to hmaps (fun _ : α ↦ (1 : ℕ))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h.symm

private lemma tendsto_div_log_atTop :
    Filter.Tendsto (fun z : ℝ ↦ z / Real.log z) Filter.atTop Filter.atTop := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have hpos : ∀ᶠ z : ℝ in Filter.atTop, 0 < Real.log z / z := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with z hz
    exact div_pos (Real.log_pos hz) (by linarith)
  have h0 : Filter.Tendsto (fun z : ℝ ↦ Real.log z / z) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ hpos
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with z _
    rw [Real.rpow_one]
  refine (Filter.Tendsto.inv_tendsto_nhdsGT_zero h0).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with z _
  simp

private lemma one_lt_log_of_four_le {z : ℝ} (hz : 4 ≤ z) : 1 < Real.log z :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr
    (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hz)

private lemma orderOf_natCast_dvd_prime_sub_one {l g : ℕ} (hl : l.Prime) (hndvd : ¬ l ∣ g) :
    orderOf (g : ZMod l) ∣ l - 1 := by
  have : Fact l.Prime := ⟨hl⟩
  have hne : (g : ZMod l) ≠ 0 := fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff g l).mp h0)
  exact ZMod.orderOf_dvd_card_sub_one hne

private lemma orderOf_natCast_pos_of_prime {l g : ℕ} (hl : l.Prime) (hndvd : ¬ l ∣ g) :
    0 < orderOf (g : ZMod l) :=
  Nat.pos_of_dvd_of_pos (orderOf_natCast_dvd_prime_sub_one hl hndvd)
    (Nat.sub_pos_of_lt hl.one_lt)

private lemma prime_dvd_pow_sub_one_of_orderOf {l g : ℕ} (hg : 2 ≤ g) :
    l ∣ g ^ orderOf (g : ZMod l) - 1 := by
  have hpow : ((g ^ orderOf (g : ZMod l) : ℕ) : ZMod l) = 1 := by
    rw [Nat.cast_pow]; exact pow_orderOf_eq_one (g : ZMod l)
  have h1le : 1 ≤ g ^ orderOf (g : ZMod l) := Nat.one_le_pow _ _ (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1le, Nat.cast_one, hpow, sub_self]

private lemma card_prime_dvd_ge_le {n : ℕ} (hn : 1 ≤ n) {U : ℝ} (hU : 1 < U) :
    (((Finset.Icc 2 n).filter fun l : ℕ ↦ l.Prime ∧ U ≤ (l : ℝ) ∧ l ∣ n).card : ℝ) ≤
      Real.log (n : ℝ) / Real.log U := by
  set S := (Finset.Icc 2 n).filter fun l : ℕ ↦ l.Prime ∧ U ≤ (l : ℝ) ∧ l ∣ n
  have hsub : S ⊆ n.primeFactors := fun l hl ↦ by
    rcases Finset.mem_filter.mp hl with ⟨_, hpr, _, hdvd⟩
    exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
  have hprod_dvd : (∏ l ∈ S, l) ∣ n :=
    (Finset.prod_dvd_prod_of_subset S n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hprod_le : (∏ l ∈ S, (l : ℝ)) ≤ (n : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
  have hpow_le : U ^ S.card ≤ ∏ l ∈ S, (l : ℝ) := by
    calc U ^ S.card = ∏ _l ∈ S, U := by rw [Finset.prod_const]
      _ ≤ ∏ l ∈ S, (l : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun l hl ↦ (Finset.mem_filter.mp hl).2.2.1
  have hlog := Real.log_le_log (pow_pos (by linarith) S.card) (hpow_le.trans hprod_le)
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos hU)).mpr hlog

private lemma card_primes_gt_orderOf_le_bound {g : ℕ} (hg : 2 ≤ g) {z U Y : ℝ}
    (hU : 1 < U) (hY : 0 ≤ Y) :
    (((Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
      l.Prime ∧ U ≤ (l : ℝ) ∧ ¬ l ∣ g ∧ (orderOf (g : ZMod l) : ℝ) ≤ Y).card : ℝ) ≤
      (Real.log (g : ℝ) / Real.log U) * ((⌊Y⌋₊ : ℝ) * ((⌊Y⌋₊ : ℝ) + 1) / 2) := by
  classical
  set S := (Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
    l.Prime ∧ U ≤ (l : ℝ) ∧ ¬ l ∣ g ∧ (orderOf (g : ZMod l) : ℝ) ≤ Y
  have hmaps : ∀ l ∈ S, orderOf (g : ZMod l) ∈ Finset.Icc 1 ⌊Y⌋₊ := fun l hl ↦ by
    rcases Finset.mem_filter.mp hl with ⟨_, hpr, _, hndvd, hord⟩
    exact Finset.mem_Icc.mpr ⟨orderOf_natCast_pos_of_prime hpr hndvd,
      (Nat.le_floor_iff hY).mpr hord⟩
  have hcard_eq : (S.card : ℝ) =
      ∑ t ∈ Finset.Icc 1 ⌊Y⌋₊, ((S.filter fun l ↦ orderOf (g : ZMod l) = t).card : ℝ) := by
    exact_mod_cast card_eq_sum_fiber_card hmaps
  rw [hcard_eq]
  have hfiber : ∀ t ∈ Finset.Icc 1 ⌊Y⌋₊,
      ((S.filter fun l ↦ orderOf (g : ZMod l) = t).card : ℝ) ≤
        (Real.log (g : ℝ) / Real.log U) * (t : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hgt1 : 1 ≤ g ^ t - 1 := by
      have : 2 ≤ g ^ t := le_trans hg (Nat.le_self_pow (by omega) g); omega
    have hsub : S.filter (fun l ↦ orderOf (g : ZMod l) = t) ⊆
        (Finset.Icc 2 (g ^ t - 1)).filter fun l ↦ l.Prime ∧ U ≤ (l : ℝ) ∧ l ∣ g ^ t - 1 := by
      intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlS, hord_eq⟩
      rcases Finset.mem_filter.mp hlS with ⟨_, hpr, hUl, _, _⟩
      have hdvd : l ∣ g ^ t - 1 := hord_eq ▸ prime_dvd_pow_sub_one_of_orderOf hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpr.two_le, Nat.le_of_dvd (by omega) hdvd⟩, hpr, hUl, hdvd⟩
    have hle1 : ((S.filter fun l ↦ orderOf (g : ZMod l) = t).card : ℝ) ≤
        Real.log ((g ^ t - 1 : ℕ) : ℝ) / Real.log U :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_prime_dvd_ge_le hgt1 hU)
    have hlog_le : Real.log ((g ^ t - 1 : ℕ) : ℝ) ≤ (t : ℝ) * Real.log (g : ℝ) := by
      have hle_gt : ((g ^ t - 1 : ℕ) : ℝ) ≤ (g : ℝ) ^ t := by
        exact_mod_cast Nat.sub_le (g ^ t) 1
      calc Real.log ((g ^ t - 1 : ℕ) : ℝ) ≤ Real.log ((g : ℝ) ^ t) :=
            Real.log_le_log (by exact_mod_cast hgt1) hle_gt
        _ = (t : ℝ) * Real.log (g : ℝ) := Real.log_pow (g : ℝ) t
    calc ((S.filter fun l ↦ orderOf (g : ZMod l) = t).card : ℝ)
        ≤ Real.log ((g ^ t - 1 : ℕ) : ℝ) / Real.log U := hle1
      _ ≤ ((t : ℝ) * Real.log (g : ℝ)) / Real.log U :=
          div_le_div_of_nonneg_right hlog_le (Real.log_pos hU).le
      _ = (Real.log (g : ℝ) / Real.log U) * (t : ℝ) := by ring
  have hsum_nat : ∑ t ∈ Finset.Icc 1 ⌊Y⌋₊, (t : ℝ) =
      (⌊Y⌋₊ : ℝ) * ((⌊Y⌋₊ : ℝ) + 1) / 2 := by
    have hnat : 2 * ∑ t ∈ Finset.Icc 1 ⌊Y⌋₊, t = ⌊Y⌋₊ * (⌊Y⌋₊ + 1) := by
      induction ⌊Y⌋₊ with
      | zero => simp
      | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), mul_add, ih]; ring
    have hcast : ((2 * ∑ t ∈ Finset.Icc 1 ⌊Y⌋₊, t : ℕ) : ℝ) =
        ((⌊Y⌋₊ * (⌊Y⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  calc ∑ t ∈ Finset.Icc 1 ⌊Y⌋₊, ((S.filter fun l ↦ orderOf (g : ZMod l) = t).card : ℝ)
      ≤ ∑ t ∈ Finset.Icc 1 ⌊Y⌋₊, (Real.log (g : ℝ) / Real.log U) * (t : ℝ) :=
        Finset.sum_le_sum hfiber
    _ = (Real.log (g : ℝ) / Real.log U) * ∑ t ∈ Finset.Icc 1 ⌊Y⌋₊, (t : ℝ) := by
        rw [← Finset.mul_sum]
    _ = (Real.log (g : ℝ) / Real.log U) * ((⌊Y⌋₊ : ℝ) * ((⌊Y⌋₊ : ℝ) + 1) / 2) := by
        rw [hsum_nat]

private lemma card_sub_one_dvd_Icc_le {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    {s : Finset ℕ} (hs : ∀ l ∈ s, l.Prime ∧ (l : ℝ) ≤ B ∧ d ∣ l - 1) :
    (s.card : ℝ) ≤ B / (d : ℝ) := by
  have hcard : s.card ≤ ((Finset.Icc 1 ⌊B⌋₊).filter fun m ↦ d ∣ m).card := by
    refine Finset.card_le_card_of_injOn (fun l ↦ l - 1) (fun l hl ↦ ?_)
      (fun l₁ hl₁ l₂ hl₂ heq ↦ ?_)
    · rw [Finset.mem_coe] at hl ⊢
      obtain ⟨hpr, hlB, hdvd⟩ := hs l hl
      have hl2 := hpr.two_le
      have hlfl : l ≤ ⌊B⌋₊ := (Nat.le_floor_iff hB).mpr hlB
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, hdvd⟩
    · rw [Finset.mem_coe] at hl₁ hl₂
      have h1 := (hs l₁ hl₁).1.two_le
      have h2 := (hs l₂ hl₂).1.two_le
      dsimp only at heq; omega
  exact (Nat.cast_le.mpr hcard).trans (Nat.card_filter_dvd_Icc_le hd hB)

private lemma sum_inv_primes_band_dyadic_le {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      36 * (Real.log (B / A) + 1) / Real.log A := by
  classical
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K := ⌊Real.log (B / A) / Real.log 2⌋₊ + 1
  have hlogBA_nn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div hA_pos).mpr hAB)
  have hK_le : (K : ℝ) ≤ 2 * Real.log (B / A) + 1 := by
    have hfl : (⌊Real.log (B / A) / Real.log 2⌋₊ : ℝ) ≤ Real.log (B / A) / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogBA_nn hlog2_pos.le)
    have hdiv : Real.log (B / A) / Real.log 2 ≤ 2 * Real.log (B / A) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith [Real.half_le_log_two]
    push_cast [K]; linarith
  set P := (Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime
  set shell : ℕ → Finset ℕ := fun j ↦
    P.filter fun p ↦ (2 : ℝ) ^ j * A ≤ (p : ℝ) ∧ (p : ℝ) < (2 : ℝ) ^ (j + 1) * A
  have hmaps : ∀ p ∈ P, ⌊Real.log ((p : ℝ) / A) / Real.log 2⌋₊ ∈ Finset.range K := by
    intro p hp
    have hpB : (p : ℝ) ≤ B :=
      (Nat.le_floor_iff hB_pos.le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    have hle : Real.log ((p : ℝ) / A) / Real.log 2 ≤ Real.log (B / A) / Real.log 2 :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos hp_pos hA_pos)
          (div_le_div_of_nonneg_right hpB hA_pos.le)) hlog2_pos.le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hle))
  have hsub_shell : ∀ j ∈ Finset.range K,
      P.filter (fun p : ℕ ↦ ⌊Real.log ((p : ℝ) / A) / Real.log 2⌋₊ = j) ⊆ shell j := by
    intro j _ p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hj_eq⟩
    have hpA : A ≤ (p : ℝ) :=
      Nat.ceil_le.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1
    have hpA_ge : 1 ≤ (p : ℝ) / A := (one_le_div hA_pos).mpr hpA
    have hlo : (2 : ℝ) ^ j * A ≤ (p : ℝ) := by
      have hfl : (j : ℝ) ≤ Real.log ((p : ℝ) / A) / Real.log 2 := by
        rw [← hj_eq]; exact Nat.floor_le (div_nonneg (Real.log_nonneg hpA_ge) hlog2_pos.le)
      have hmul : (j : ℝ) * Real.log 2 ≤ Real.log ((p : ℝ) / A) := (le_div_iff₀ hlog2_pos).mp hfl
      have hexp : (2 : ℝ) ^ j ≤ (p : ℝ) / A := by
        calc (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
              rw [← Real.log_pow, Real.exp_log (by positivity)]
          _ ≤ Real.exp (Real.log ((p : ℝ) / A)) := Real.exp_le_exp.mpr hmul
          _ = (p : ℝ) / A := Real.exp_log (div_pos (by linarith) hA_pos)
      exact (le_div_iff₀ hA_pos).mp hexp
    have hhi : (p : ℝ) < (2 : ℝ) ^ (j + 1) * A := by
      have hlt : Real.log ((p : ℝ) / A) / Real.log 2 < ((j + 1 : ℕ) : ℝ) := by
        push_cast; rw [← hj_eq]; exact Nat.lt_floor_add_one _
      have hmul : Real.log ((p : ℝ) / A) < ((j + 1 : ℕ) : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hlog2_pos).mp hlt
      have hexp : (p : ℝ) / A < (2 : ℝ) ^ (j + 1) := by
        calc (p : ℝ) / A = Real.exp (Real.log ((p : ℝ) / A)) :=
              (Real.exp_log (div_pos (by linarith) hA_pos)).symm
          _ < Real.exp (((j + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hmul
          _ = (2 : ℝ) ^ (j + 1) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
      exact (div_lt_iff₀ hA_pos).mp hexp
    exact Finset.mem_filter.mpr ⟨hpP, hlo, hhi⟩
  have hshell_le : ∀ j ∈ Finset.range K,
      ∑ p ∈ shell j, (1 : ℝ) / (p : ℝ) ≤ 18 / Real.log A := by
    intro j _
    set U := (2 : ℝ) ^ j * A
    have hU_ge : A ≤ U := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      nlinarith
    have hU_pos : 0 < U := by linarith
    have hsub : shell j ⊆ Nat.primesCongrOne 1 (2 * U) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, _, hlt⟩
      have hle2U : (p : ℝ) ≤ 2 * U := by
        have heq : (2 : ℝ) ^ (j + 1) * A = 2 * U := by rw [pow_succ']; ring
        linarith
      exact Nat.mem_primesCongrOne_iff.mpr ⟨(Finset.mem_filter.mp hpP).2, hle2U, Nat.modEq_one⟩
    have hcard : ((shell j).card : ℝ) ≤ 18 * U / Real.log A := by
      have h1 : ((shell j).card : ℝ) ≤ (Nat.primeCountingMod (2 * U) 1 1 : ℝ) := by
        rw [Nat.primeCountingMod_one_right]
        exact_mod_cast Finset.card_le_card hsub
      have h2 := Nat.primeCountingMod_le_nine_mul_div le_rfl 1
        (by norm_cast; linarith : ((1 : ℕ) : ℝ) < 2 * U)
      simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one] at h2
      have h3 : 9 * (2 * U / Real.log (2 * U)) ≤ 9 * (2 * U / Real.log A) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hlogA_pos
            (Real.log_le_log hA_pos (by linarith))) (by norm_num)
      exact h1.trans (h2.trans (h3.trans_eq (by ring)))
    calc ∑ p ∈ shell j, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ shell j, (1 : ℝ) / U := Finset.sum_le_sum fun p hp ↦
            one_div_le_one_div_of_le hU_pos (Finset.mem_filter.mp hp).2.1
      _ = ((shell j).card : ℝ) / U := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (18 * U / Real.log A) / U := div_le_div_of_nonneg_right hcard hU_pos.le
      _ = 18 / Real.log A := by field_simp [hU_pos.ne']
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ j ∈ Finset.range K,
          ∑ p ∈ P.filter (fun p : ℕ ↦ ⌊Real.log ((p : ℝ) / A) / Real.log 2⌋₊ = j),
            (1 : ℝ) / (p : ℝ)
      ≤ ∑ j ∈ Finset.range K, ∑ p ∈ shell j, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (hsub_shell j hj) fun _ _ _ ↦ by positivity
    _ ≤ ∑ _j ∈ Finset.range K, (18 / Real.log A) := Finset.sum_le_sum hshell_le
    _ = (K : ℝ) * (18 / Real.log A) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * Real.log (B / A) + 1) * (18 / Real.log A) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ ≤ 36 * (Real.log (B / A) + 1) / Real.log A := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hlogA_pos]; linarith

private lemma card_primes_maxPrimeFac_band_le {z A B : ℝ} (hz : 4 ≤ z)
    (hA : 2 ≤ A) (hAB : A ≤ B) (hBz : B ≤ z ^ (3 / 4 : ℝ)) :
    (((Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
      l.Prime ∧ A ≤ ((l - 1).maxPrimeFac : ℝ) ∧ ((l - 1).maxPrimeFac : ℝ) ≤ B).card : ℝ) ≤
      72 * (z / Real.log z) * (36 * (Real.log (B / A) + 1) / Real.log A) := by
  classical
  have hz_pos : 0 < z := by linarith
  have hB_pos : 0 < B := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hBz_lt : B < z :=
    hBz.trans_lt (by simpa [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < z) (by norm_num : (3 / 4 : ℝ) < 1))
  set S := (Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
    l.Prime ∧ A ≤ ((l - 1).maxPrimeFac : ℝ) ∧ ((l - 1).maxPrimeFac : ℝ) ≤ B
  set P := (Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime
  have hmaps : ∀ l ∈ S, (l - 1).maxPrimeFac ∈ P := fun l hl ↦ by
    rcases Finset.mem_filter.mp hl with ⟨_, _, hAge, hBle⟩
    have hlt1 : 1 < l - 1 := by
      have h2n : 2 ≤ (l - 1).maxPrimeFac := by exact_mod_cast hA.trans hAge
      exact lt_of_lt_of_le (by omega) (Nat.maxPrimeFac_le (n := l - 1))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr hAge, (Nat.le_floor_iff hB_pos.le).mpr hBle⟩,
      Nat.prime_maxPrimeFac_of_one_lt hlt1⟩
  have hcard_eq : (S.card : ℝ) =
      ∑ p ∈ P, ((S.filter fun l ↦ (l - 1).maxPrimeFac = p).card : ℝ) := by
    exact_mod_cast card_eq_sum_fiber_card hmaps
  rw [hcard_eq]
  have hfiber : ∀ p ∈ P,
      ((S.filter fun l ↦ (l - 1).maxPrimeFac = p).card : ℝ) ≤
        72 * (z / Real.log z) * (1 / (p : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpr⟩
    have hpB : (p : ℝ) ≤ B := (Nat.le_floor_iff hB_pos.le).mp (Finset.mem_Icc.mp hpIcc).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hsub : S.filter (fun l ↦ (l - 1).maxPrimeFac = p) ⊆ Nat.primesCongrOne p z := by
      intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlS, hmpf⟩
      rcases Finset.mem_filter.mp hlS with ⟨hlIcc, hlpr, _, _⟩
      exact Nat.mem_primesCongrOne_iff_le_floor.mpr ⟨hlpr, (Finset.mem_Icc.mp hlIcc).2,
        (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr
          ⟨hlpr, hmpf ▸ Nat.maxPrimeFac_dvd⟩).modEq⟩
    have hle_bt : ((S.filter fun l ↦ (l - 1).maxPrimeFac = p).card : ℝ) ≤
        9 * (z / ((p.totient : ℝ) * Real.log (z / (p : ℝ)))) := by
      calc ((S.filter fun l ↦ (l - 1).maxPrimeFac = p).card : ℝ)
          ≤ ((Nat.primesCongrOne p z).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (Nat.primeCountingMod z p 1 : ℝ) := by rw [Nat.primeCountingMod_one_right]
        _ ≤ 9 * (z / ((p.totient : ℝ) * Real.log (z / (p : ℝ)))) :=
            Nat.primeCountingMod_le_nine_mul_div hpr.one_le 1 (hpB.trans_lt hBz_lt)
    have htot_ge : (p : ℝ) / 2 ≤ (p.totient : ℝ) := by
      rw [Nat.totient_prime hpr]
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hsub' : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hpr.one_le, Nat.cast_one]
      linarith
    have hlog_ge : (1 / 4 : ℝ) * Real.log z ≤ Real.log (z / (p : ℝ)) := by
      have hdiv : z ^ (1 / 4 : ℝ) ≤ z / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        calc z ^ (1 / 4 : ℝ) * (p : ℝ) ≤ z ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (hpB.trans hBz) (Real.rpow_nonneg hz_pos.le _)
          _ = z ^ ((1 / 4 : ℝ) + 3 / 4) := (Real.rpow_add hz_pos _ _).symm
          _ = z := by norm_num
      have h := Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) hdiv
      rwa [Real.log_rpow hz_pos] at h
    have hdenom : ((p : ℝ) / 2) * ((1 / 4 : ℝ) * Real.log z) ≤
        (p.totient : ℝ) * Real.log (z / (p : ℝ)) :=
      mul_le_mul htot_ge hlog_ge (by positivity)
        (by exact_mod_cast (Nat.totient_pos.mpr hpr.pos).le)
    have h2 : 9 * (z / ((p.totient : ℝ) * Real.log (z / (p : ℝ)))) ≤
        9 * (z / (((p : ℝ) / 2) * ((1 / 4 : ℝ) * Real.log z))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hz_pos.le (by positivity) hdenom) (by norm_num)
    have h3 : 9 * (z / (((p : ℝ) / 2) * ((1 / 4 : ℝ) * Real.log z))) =
        72 * (z / Real.log z) * (1 / (p : ℝ)) := by
      field_simp [hp_pos.ne', hlogz_pos.ne']; ring
    exact hle_bt.trans (h2.trans_eq h3)
  calc ∑ p ∈ P, ((S.filter fun l ↦ (l - 1).maxPrimeFac = p).card : ℝ)
      ≤ ∑ p ∈ P, 72 * (z / Real.log z) * (1 / (p : ℝ)) := Finset.sum_le_sum hfiber
    _ = 72 * (z / Real.log z) * ∑ p ∈ P, (1 / (p : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 72 * (z / Real.log z) * (36 * (Real.log (B / A) + 1) / Real.log A) :=
        mul_le_mul_of_nonneg_left (sum_inv_primes_band_dyadic_le hA hAB) (by positivity)

private lemma primeCounting_Icc_le {z : ℝ} (hz : 2 ≤ z) :
    (((Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime).card : ℝ) ≤ 9 * (z / Real.log z) := by
  have hsub : (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime ⊆ Nat.primesCongrOne 1 z := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpr⟩
    exact Nat.mem_primesCongrOne_iff_le_floor.mpr ⟨hpr, (Finset.mem_Icc.mp hpIcc).2, Nat.modEq_one⟩
  have h1 : (((Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime).card : ℝ) ≤
      (Nat.primeCountingMod z 1 1 : ℝ) := by
    rw [Nat.primeCountingMod_one_right]
    exact_mod_cast Finset.card_le_card hsub
  have h2 := Nat.primeCountingMod_le_nine_mul_div le_rfl 1
    (by norm_cast; linarith : ((1 : ℕ) : ℝ) < z)
  simpa [Nat.totient_one] using h1.trans h2

/-! ### 3. Large Multiplicative Orders Modulo Primes -/

/-- Strong form of the multiplicative-order lower bound: for any exponent $\alpha \ge 1 / 2$
satisfying `Nat.HasShiftedPrimeLargeFactor α` and any integer base $g \ge 2$, there exist $c > 0$
and $Z_0 \ge 2$ such that for all $z \ge Z_0$, at least $c \, z / \log z$ primes $\ell \le z$
satisfy $P^+(\ell - 1) \ge \ell^\alpha$ and $P^+(\ell - 1) \mid \tau_\ell(g)$. -/
theorem exists_card_primes_maxPrimeFac_dvd_multOrder {α : ℝ} (hα : 1 / 2 ≤ α)
    (hshift : Nat.HasShiftedPrimeLargeFactor α) {g : ℕ} (hg : 2 ≤ g) :
    ∃ c > (0 : ℝ), ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z →
      c * (z / Real.log z) ≤
        (((Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
          l.Prime ∧ (l : ℝ) ^ α ≤ ((l - 1).maxPrimeFac : ℝ) ∧
            (l - 1).maxPrimeFac ∣ orderOf (g : ZMod l)).card : ℝ) := by
  classical
  obtain ⟨c₀, hc₀, X₀, _, hcount⟩ := Nat.hasShiftedPrimeLargeFactor_iff.mp hshift
  have hev_small : ∀ᶠ z : ℝ in Filter.atTop,
      4 ≤ z ∧ X₀ ≤ z ∧ (g : ℝ) < z / (Real.log z) ^ 2 ∧
      2 ≤ z ^ (1 / 2 : ℝ) / Real.log z ∧
      z ^ (1 / 2 : ℝ) * Real.log z ≤ z ^ (3 / 4 : ℝ) ∧
      (1 / 4 : ℝ) * Real.log z ≤ Real.log (z ^ (1 / 2 : ℝ) / Real.log z) ∧
      (1 / 2 : ℝ) * Real.log z ≤ Real.log (z / (Real.log z) ^ 2) := by
    have hlog_pow : Filter.Tendsto (fun z : ℝ ↦ (Real.log z) ^ 2 / z ^ (1 / 4 : ℝ))
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun z : ℝ ↦ (Real.log z / z ^ (1 / 8 : ℝ)) ^ 2)
          Filter.atTop (nhds (0 ^ 2)) :=
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero).pow 2
      rw [zero_pow two_ne_zero] at hsq
      refine hsq.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with z hz
      rw [div_pow, ← Real.rpow_natCast (z ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hz.le]; norm_num
    have hlog_z14 : Filter.Tendsto (fun z : ℝ ↦ Real.log z / z ^ (1 / 4 : ℝ))
        Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    filter_upwards [Filter.eventually_ge_atTop (max 4 X₀),
      hlog_z14.eventually (ge_mem_nhds zero_lt_one),
      hlog_pow.eventually (ge_mem_nhds zero_lt_one),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_gt_atTop (g : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop 2]
      with z hz h1z h2z h3z h4z
    have hz4 : 4 ≤ z := le_trans (le_max_left _ _) hz
    have hzX : X₀ ≤ z := le_trans (le_max_right _ _) hz
    have hz_pos : 0 < z := by linarith
    have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
    have hlog_le14 : Real.log z ≤ z ^ (1 / 4 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hz_pos _)).mp h1z
    have hlog2_le14 : (Real.log z) ^ 2 ≤ z ^ (1 / 4 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hz_pos _)).mp h2z
    have hA_ge_14 : z ^ (1 / 4 : ℝ) ≤ z ^ (1 / 2 : ℝ) / Real.log z := by
      rw [le_div_iff₀ hlogz_pos]
      calc z ^ (1 / 4 : ℝ) * Real.log z ≤ z ^ (1 / 4 : ℝ) * z ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le14 (Real.rpow_nonneg hz_pos.le _)
        _ = z ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hz_pos]; norm_num
    have hU_ge_34 : z ^ (3 / 4 : ℝ) ≤ z / (Real.log z) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogz_pos)]
      calc z ^ (3 / 4 : ℝ) * (Real.log z) ^ 2 ≤ z ^ (3 / 4 : ℝ) * z ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog2_le14 (Real.rpow_nonneg hz_pos.le _)
        _ = z := by rw [← Real.rpow_add hz_pos]; norm_num
    refine ⟨hz4, hzX, h3z.trans_le hU_ge_34, h4z.trans hA_ge_14, ?_, ?_, ?_⟩
    · calc z ^ (1 / 2 : ℝ) * Real.log z ≤ z ^ (1 / 2 : ℝ) * z ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le14 (Real.rpow_nonneg hz_pos.le _)
        _ = z ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hz_pos]; norm_num
    · have hlog := Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) hA_ge_14
      rwa [Real.log_rpow hz_pos] at hlog
    · have h12_le_34 : z ^ (1 / 2 : ℝ) ≤ z ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) (h12_le_34.trans hU_ge_34)
      rwa [Real.log_rpow hz_pos] at hlog
  have hev_err : ∀ᶠ z : ℝ in Filter.atTop,
      z / (Real.log z) ^ 2 +
        72 * (z / Real.log z) *
          (36 * (Real.log ((Real.log z) ^ 2) + 1) / ((1 / 4 : ℝ) * Real.log z)) +
        (Real.log (g : ℝ) / ((1 / 2 : ℝ) * Real.log z)) *
          ((z ^ (1 / 2 : ℝ) / Real.log z) * (z ^ (1 / 2 : ℝ) / Real.log z + 1) / 2) ≤
        (c₀ / 2) * (z / Real.log z) := by
    have ht1 : Filter.Tendsto (fun z : ℝ ↦ 1 / Real.log z) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have ht2 : Filter.Tendsto (fun z : ℝ ↦ Real.log (Real.log z) / Real.log z)
        Filter.atTop (nhds 0) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have h' : Filter.Tendsto (fun u : ℝ ↦ Real.log u / u) Filter.atTop (nhds 0) := by
        refine h.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u _
        rw [Real.rpow_one]
      exact h'.comp Real.tendsto_log_atTop
    have ht_inv_sqrt : Filter.Tendsto (fun z : ℝ ↦ 1 / z ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hcoeff : Filter.Tendsto (fun z : ℝ ↦
        1 / Real.log z +
          72 * (36 * (2 * Real.log (Real.log z) + 1) / ((1 / 4 : ℝ) * Real.log z)) +
          Real.log (g : ℝ) * (1 / Real.log z + 1 / z ^ (1 / 2 : ℝ)))
        Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun z : ℝ ↦
          72 * (36 * (2 * Real.log (Real.log z) + 1) / ((1 / 4 : ℝ) * Real.log z)))
          Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun z : ℝ ↦
            20736 * (Real.log (Real.log z) / Real.log z) + 10368 * (1 / Real.log z))
            Filter.atTop (nhds (20736 * 0 + 10368 * 0)) :=
          (ht2.const_mul 20736).add (ht1.const_mul 10368)
        rw [mul_zero, mul_zero, add_zero] at h0
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with z hz
        have hlogz : Real.log z ≠ 0 := (Real.log_pos hz).ne'
        field_simp [hlogz]; ring
      have hb : Filter.Tendsto (fun z : ℝ ↦
          Real.log (g : ℝ) * (1 / Real.log z + 1 / z ^ (1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
        simpa using (ht1.add ht_inv_sqrt).const_mul (Real.log (g : ℝ))
      simpa using (ht1.add ha).add hb
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ),
      hcoeff.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < c₀ / 2))] with z hz hcz
    have hz_pos : 0 < z := by linarith
    have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
    have hlogz_gt1 : 1 < Real.log z := one_lt_log_of_four_le hz
    have hlog2 : Real.log ((Real.log z) ^ 2) = 2 * Real.log (Real.log z) := by
      rw [Real.log_pow]; norm_num
    have hsq : z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := by
      rw [← Real.rpow_add hz_pos]; norm_num
    have hterm3 : (Real.log (g : ℝ) / ((1 / 2 : ℝ) * Real.log z)) *
        ((z ^ (1 / 2 : ℝ) / Real.log z) * (z ^ (1 / 2 : ℝ) / Real.log z + 1) / 2) ≤
        Real.log (g : ℝ) * (1 / Real.log z + 1 / z ^ (1 / 2 : ℝ)) * (z / Real.log z) := by
      have hsqrt_pos : 0 < z ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hz_pos _
      have heq : (Real.log (g : ℝ) / ((1 / 2 : ℝ) * Real.log z)) *
          ((z ^ (1 / 2 : ℝ) / Real.log z) * (z ^ (1 / 2 : ℝ) / Real.log z + 1) / 2) =
          Real.log (g : ℝ) * (1 / (Real.log z) ^ 2 + 1 / (z ^ (1 / 2 : ℝ) * Real.log z)) *
            (z / Real.log z) := by
        have hsqrt_sq : (z ^ (1 / 2 : ℝ)) ^ 2 = z := by rw [sq, hsq]
        field_simp [hsqrt_pos.ne', hlogz_pos.ne']
        rw [hsqrt_sq]
      rw [heq]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ g))))
        (by positivity)
      have h1 : 1 / (Real.log z) ^ 2 ≤ 1 / Real.log z :=
        one_div_le_one_div_of_le hlogz_pos (by nlinarith)
      have h2 : 1 / (z ^ (1 / 2 : ℝ) * Real.log z) ≤ 1 / z ^ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le hsqrt_pos (by nlinarith)
      linarith
    have hmul_z := mul_le_mul_of_nonneg_right hcz (show (0 : ℝ) ≤ z / Real.log z by positivity)
    rw [hlog2]
    have hterm1 : z / (Real.log z) ^ 2 = (1 / Real.log z) * (z / Real.log z) := by ring
    have hterm2 : 72 * (z / Real.log z) *
        (36 * (2 * Real.log (Real.log z) + 1) / ((1 / 4 : ℝ) * Real.log z)) =
        72 * (36 * (2 * Real.log (Real.log z) + 1) / ((1 / 4 : ℝ) * Real.log z)) *
          (z / Real.log z) := by ring
    linarith
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp (hev_small.and hev_err)
  refine ⟨c₀ / 2, by linarith, max 2 Z₀, le_max_left _ _, fun z hz ↦ ?_⟩
  obtain ⟨⟨hz4, hzX, hgU, hAge2, hBle34, hlogAge, hlogUge⟩, herr⟩ :=
    hZ₀ z (le_trans (le_max_right _ _) hz)
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogz_gt1 : 1 < Real.log z := one_lt_log_of_four_le hz4
  set U := z / (Real.log z) ^ 2
  set A := z ^ (1 / 2 : ℝ) / Real.log z
  set B := z ^ (1 / 2 : ℝ) * Real.log z
  set T := Nat.shiftedPrimeLargeFactorFinset z α
  set Good := (Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
    l.Prime ∧ (l : ℝ) ^ α ≤ ((l - 1).maxPrimeFac : ℝ) ∧
      (l - 1).maxPrimeFac ∣ orderOf (g : ZMod l)
  set Bad0 := Finset.Icc 1 ⌊U⌋₊
  set Bad1 := (Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
    l.Prime ∧ A ≤ ((l - 1).maxPrimeFac : ℝ) ∧ ((l - 1).maxPrimeFac : ℝ) ≤ B
  set Bad2 := (Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
    l.Prime ∧ U ≤ (l : ℝ) ∧ ¬ l ∣ g ∧ (orderOf (g : ZMod l) : ℝ) ≤ A
  have hcover : T ⊆ Good ∪ (Bad0 ∪ (Bad1 ∪ Bad2)) := by
    intro l hl
    rw [Nat.mem_shiftedPrimeLargeFactorFinset_iff] at hl
    rcases hl with ⟨hlpr, hlz, hmpf_ge⟩
    have hlIcc : l ∈ Finset.Icc 2 ⌊z⌋₊ :=
      Finset.mem_Icc.mpr ⟨hlpr.two_le, (Nat.le_floor_iff hz_pos.le).mpr hlz⟩
    by_cases hdvd_ord : (l - 1).maxPrimeFac ∣ orderOf (g : ZMod l)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hlIcc, hlpr, hmpf_ge, hdvd_ord⟩)
    · refine Finset.mem_union_right _ ?_
      by_cases hlU : (l : ℝ) < U
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr
          ⟨hlpr.one_le, (Nat.le_floor_iff (by positivity)).mpr hlU.le⟩)
      · push Not at hlU
        refine Finset.mem_union_right _ ?_
        have hndvd_g : ¬ l ∣ g := fun hd ↦ by
          have : (l : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hd
          linarith
        have hmpf_ge_A : A ≤ ((l - 1).maxPrimeFac : ℝ) := by
          have hU_rpow : A = U ^ (1 / 2 : ℝ) := by
            rw [Real.div_rpow hz_pos.le (sq_nonneg _), ← Real.sqrt_eq_rpow ((Real.log z) ^ 2),
              Real.sqrt_sq hlogz_pos.le]
          exact hU_rpow.le.trans ((Real.rpow_le_rpow (by positivity) hlU (by norm_num)).trans
            ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hlpr.one_le) hα).trans hmpf_ge))
        by_cases hmpf_le_B : ((l - 1).maxPrimeFac : ℝ) ≤ B
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hlIcc, hlpr, hmpf_ge_A, hmpf_le_B⟩)
        · push Not at hmpf_le_B
          refine Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hlIcc, hlpr, hlU, hndvd_g, ?_⟩)
          have hlt1 : 1 < l - 1 :=
            lt_of_lt_of_le (by exact_mod_cast hAge2.trans hmpf_ge_A : 2 ≤ (l - 1).maxPrimeFac)
              (Nat.maxPrimeFac_le (n := l - 1))
          have hmul_dvd : (l - 1).maxPrimeFac * orderOf (g : ZMod l) ∣ l - 1 :=
            ((Nat.prime_maxPrimeFac_of_one_lt hlt1).coprime_iff_not_dvd.mpr
              hdvd_ord).mul_dvd_of_dvd_of_dvd Nat.maxPrimeFac_dvd
              (orderOf_natCast_dvd_prime_sub_one hlpr hndvd_g)
          have hmul_leR : ((l - 1).maxPrimeFac : ℝ) * (orderOf (g : ZMod l) : ℝ) ≤ z := by
            have h1 : (((l - 1).maxPrimeFac * orderOf (g : ZMod l) : ℕ) : ℝ) ≤ (l : ℝ) := by
              exact_mod_cast (Nat.le_of_dvd (by omega) hmul_dvd).trans (Nat.sub_le l 1)
            rw [Nat.cast_mul] at h1; exact h1.trans hlz
          have hA_eq : z / B = A := by
            have hsq : z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := by
              rw [← Real.rpow_add hz_pos]; norm_num
            have hsqrt_ne : z ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
            dsimp only [A, B]; field_simp [hsqrt_ne, hlogz_pos.ne']; nlinarith [hsq]
          rw [← hA_eq]
          exact (le_div_iff₀' (show 0 < B by positivity)).mpr
            ((mul_le_mul_of_nonneg_right hmpf_le_B.le (Nat.cast_nonneg _)).trans hmul_leR)
  have hcard_le : (T.card : ℝ) ≤ (Good.card : ℝ) + (Bad0.card : ℝ) +
      (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
    have hnat : T.card ≤ Good.card + (Bad0.card + (Bad1.card + Bad2.card)) :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
    have hcast : (T.card : ℝ) ≤ (Good.card : ℝ) + ((Bad0.card : ℝ) +
        ((Bad1.card : ℝ) + (Bad2.card : ℝ))) := by exact_mod_cast hnat
    linarith
  have hBad0 : (Bad0.card : ℝ) ≤ U := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  have hBad1 : (Bad1.card : ℝ) ≤
      72 * (z / Real.log z) *
        (36 * (Real.log ((Real.log z) ^ 2) + 1) / ((1 / 4 : ℝ) * Real.log z)) := by
    have hA_le_B : A ≤ B := by
      dsimp only [A, B]; rw [div_le_iff₀ hlogz_pos]
      have h1 : 1 ≤ Real.log z * Real.log z := by nlinarith
      nlinarith [Real.rpow_nonneg hz_pos.le (1 / 2 : ℝ)]
    have hBA : B / A = (Real.log z) ^ 2 := by
      dsimp only [A, B]; field_simp [(Real.rpow_pos_of_pos hz_pos _).ne', hlogz_pos.ne']
    have h1 := card_primes_maxPrimeFac_band_le hz4 hAge2 hA_le_B hBle34
    rw [hBA] at h1
    have hnum_nn : 0 ≤ 36 * (Real.log ((Real.log z) ^ 2) + 1) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Real.log z) ^ 2 by nlinarith)]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hnum_nn (by positivity) hlogAge) (by positivity))
  have hBad2 : (Bad2.card : ℝ) ≤
      (Real.log (g : ℝ) / ((1 / 2 : ℝ) * Real.log z)) * (A * (A + 1) / 2) := by
    have hU_gt1 : 1 < U := by
      have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      linarith
    have h1 := card_primes_gt_orderOf_le_bound hg (z := z) (U := U) hU_gt1 (by positivity : 0 ≤ A)
    have hfl_le : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le (by positivity)
    have hdiv_le : Real.log (g : ℝ) / Real.log U ≤
        Real.log (g : ℝ) / ((1 / 2 : ℝ) * Real.log z) :=
      div_le_div_of_nonneg_left
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ g))) (by positivity) hlogUge
    have hprod_le : (⌊A⌋₊ : ℝ) * ((⌊A⌋₊ : ℝ) + 1) / 2 ≤ A * (A + 1) / 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) ⌊A⌋₊]
    exact h1.trans (mul_le_mul hdiv_le hprod_le (by positivity) (by positivity))
  have hT_ge : c₀ * (z / Real.log z) ≤ (T.card : ℝ) := by
    simpa [Nat.shiftedPrimeLargeFactorCount_def] using hcount z hzX
  linarith

/-- Multiplicative-order lower bound (Lemma 3.1, repaired to $g \ge 2$): for any
exponent $\alpha \ge 1 / 2$ satisfying `Nat.HasShiftedPrimeLargeFactor α` and any integer base
$g \ge 2$, there exist $c > 0$ and $Z_0 \ge 2$ such that for all $z \ge Z_0$,
$c \, z / \log z \le \#\{\ell \le z : \ell \text{ prime},\; \tau_\ell(g) \ge \ell^\alpha\}$. -/
theorem exists_card_primes_multOrder_ge_rpow {α : ℝ} (hα : 1 / 2 ≤ α)
    (hshift : Nat.HasShiftedPrimeLargeFactor α) {g : ℕ} (hg : 2 ≤ g) :
    ∃ c > (0 : ℝ), ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z →
      c * (z / Real.log z) ≤
        (((Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
          l.Prime ∧ (l : ℝ) ^ α ≤ (orderOf (g : ZMod l) : ℝ)).card : ℝ) := by
  classical
  obtain ⟨c, hc, Z₀, _, hbound⟩ :=
    exists_card_primes_maxPrimeFac_dvd_multOrder hα hshift hg
  have hev : ∀ᶠ z : ℝ in Filter.atTop, Z₀ ≤ z ∧ (g : ℝ) ≤ (c / 2) * (z / Real.log z) := by
    filter_upwards [Filter.eventually_ge_atTop Z₀,
      tendsto_div_log_atTop.eventually_ge_atTop ((2 * (g : ℝ)) / c)] with z hz hzg
    refine ⟨hz, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hzg (show (0 : ℝ) ≤ c / 2 by linarith)
    have heq : c / 2 * (2 * (g : ℝ) / c) = (g : ℝ) := by field_simp [hc.ne']
    linarith
  obtain ⟨Z₁, hZ₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c / 2, by linarith, max 2 Z₁, le_max_left _ _, fun z hz ↦ ?_⟩
  obtain ⟨hzZ₀, hgz⟩ := hZ₁ z (le_trans (le_max_right _ _) hz)
  set A := (Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
    l.Prime ∧ (l : ℝ) ^ α ≤ ((l - 1).maxPrimeFac : ℝ) ∧
      (l - 1).maxPrimeFac ∣ orderOf (g : ZMod l)
  set B := (Finset.Icc 2 ⌊z⌋₊).filter fun l : ℕ ↦
    l.Prime ∧ (l : ℝ) ^ α ≤ (orderOf (g : ZMod l) : ℝ)
  have hsub : A ⊆ B ∪ Finset.Icc 1 g := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlIcc, hpr, hmpf, hdvd⟩
    by_cases hlg : l ∣ g
    · exact Finset.mem_union_right _
        (Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_of_dvd (by omega) hlg⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hlIcc, hpr, ?_⟩)
      have hpos := orderOf_natCast_pos_of_prime hpr hlg
      exact hmpf.trans (by exact_mod_cast Nat.le_of_dvd hpos hdvd)
  have hcard : (A.card : ℝ) ≤ (B.card : ℝ) + (g : ℝ) := by
    have hnat : A.card ≤ B.card + (Finset.Icc 1 g).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat
  linarith [hbound z hzZ₀]

/-! ### 4. Dense Sieving Prime Sets with Uniform 2-Adic Order -/

/-- Predicate asserting that `L` is a finite set of primes in `[z, C₁ * z]` whose shifted values
satisfy $P^+(\ell - 1) \ge z^\alpha$, $P^+(\ell - 1) \mid \tau_\ell(g)$, and uniform $2$-adic
order $\nu_2(\tau_\ell(g)) = u_0$ (with $\ell \nmid g$). -/
def IsSievingPrimeSet (g : ℕ) (α C₁ z : ℝ) (u₀ : ℕ) (L : Finset ℕ) : Prop :=
  ∀ l ∈ L,
    l.Prime ∧ ¬ l ∣ g ∧ z ≤ (l : ℝ) ∧ (l : ℝ) ≤ C₁ * z ∧
      z ^ α ≤ ((l - 1).maxPrimeFac : ℝ) ∧
      (l - 1).maxPrimeFac ∣ orderOf (g : ZMod l) ∧
      padicValNat 2 (orderOf (g : ZMod l)) = u₀

/-- Unfolding characterization of `IsSievingPrimeSet`. -/
@[grind =]
theorem isSievingPrimeSet_iff {g : ℕ} {α C₁ z : ℝ} {u₀ : ℕ} {L : Finset ℕ} :
    IsSievingPrimeSet g α C₁ z u₀ L ↔
      ∀ l ∈ L,
        l.Prime ∧ ¬ l ∣ g ∧ z ≤ (l : ℝ) ∧ (l : ℝ) ≤ C₁ * z ∧
          z ^ α ≤ ((l - 1).maxPrimeFac : ℝ) ∧
          (l - 1).maxPrimeFac ∣ orderOf (g : ZMod l) ∧
          padicValNat 2 (orderOf (g : ZMod l)) = u₀ :=
  Iff.rfl

/-- Every prime $\ell$ in a sieving set `L` satisfies $z^\alpha \le \tau_\ell(g)$. -/
theorem IsSievingPrimeSet.rpow_le_orderOf {g : ℕ} {α C₁ z : ℝ} {u₀ : ℕ} {L : Finset ℕ}
    (hL : IsSievingPrimeSet g α C₁ z u₀ L) {l : ℕ} (hl : l ∈ L) :
    z ^ α ≤ (orderOf (g : ZMod l) : ℝ) := by
  obtain ⟨hpr, hndvd, _, _, hmpf, hdvd, _⟩ := (isSievingPrimeSet_iff.mp hL) l hl
  have hpos := orderOf_natCast_pos_of_prime hpr hndvd
  exact hmpf.trans (by exact_mod_cast Nat.le_of_dvd hpos hdvd)

/-- Dense sieving prime set existence (Lemma 3.2, repaired to $g \ge 2$): for
any exponent $\alpha \ge 1 / 2$ satisfying `Nat.HasShiftedPrimeLargeFactor α` and any integer base
$g \ge 2$, there exist constants $C_1 > 1$, $C_2 > 0$, and $Z_0 > e$ such that for every
$z \ge Z_0$, there exist $u_0 \in \mathbb{N}$ and a finite set $L$ satisfying
`IsSievingPrimeSet g α C₁ z u₀ L` with $C_2 z / (\log z \log \log z) \le \#L$. -/
theorem exists_sievingPrimeSet {α : ℝ} (hα : 1 / 2 ≤ α)
    (hshift : Nat.HasShiftedPrimeLargeFactor α) {g : ℕ} (hg : 2 ≤ g) :
    ∃ C₁ > (1 : ℝ), ∃ C₂ > (0 : ℝ), ∃ Z₀ > Real.exp 1, ∀ z : ℝ, Z₀ ≤ z →
      ∃ (u₀ : ℕ) (L : Finset ℕ),
        IsSievingPrimeSet g α C₁ z u₀ L ∧
        C₂ * z / (Real.log z * Real.log (Real.log z)) ≤ (L.card : ℝ) := by
  classical
  obtain ⟨c, hc, Z₁, _, hbound⟩ :=
    exists_card_primes_maxPrimeFac_dvd_multOrder hα hshift hg
  set C₁ : ℝ := max 2 (40 / c)
  have hC₁_gt1 : 1 < C₁ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hcC₁ : 40 ≤ c * C₁ := by
    have := (div_le_iff₀ hc).mp (le_max_right 2 (40 / c))
    linarith
  have hev : ∀ᶠ z : ℝ in Filter.atTop,
      Real.exp (Real.exp 1) ≤ z ∧ Z₁ ≤ C₁ * z ∧ C₁ ≤ z ∧ (g : ℝ) + 1 ≤ z ∧
      2 * C₁ / Real.log z ≤ 5 := by
    have ht1 : Filter.Tendsto (fun z : ℝ ↦ 2 * C₁ / Real.log z) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    filter_upwards
      [Filter.eventually_ge_atTop (max (max (Real.exp (Real.exp 1)) (Z₁ / C₁))
          (max C₁ ((g : ℝ) + 1))),
        ht1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 5))]
      with z hz h5
    have hC₁_pos : 0 < C₁ := by linarith
    refine ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz,
      (div_le_iff₀' hC₁_pos).mp (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz, h5⟩
  obtain ⟨Z₂, hZ₂⟩ := Filter.eventually_atTop.mp hev
  set Z₀ := max (Real.exp 1 + 1) Z₂
  refine ⟨C₁, hC₁_gt1, 1, zero_lt_one, Z₀, by linarith [le_max_left (Real.exp 1 + 1) Z₂],
    fun z hz ↦ ?_⟩
  obtain ⟨hee, hZ₁Cz, hC₁z, hgz1, h2C₁⟩ := hZ₂ z (le_trans (le_max_right _ _) hz)
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hee
  have hC₁_pos : 0 < C₁ := by linarith
  have hlogz_ge_e : Real.exp 1 ≤ Real.log z := (Real.le_log_iff_exp_le hz_pos).mpr hee
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le (Real.exp_pos 1) hlogz_ge_e
  have hloglog_ge1 : 1 ≤ Real.log (Real.log z) :=
    (Real.le_log_iff_exp_le hlogz_pos).mpr hlogz_ge_e
  have hloglog_pos : 0 < Real.log (Real.log z) := by linarith
  have hz_ge2 : 2 ≤ z := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hee' : Real.exp 1 ≤ Real.exp (Real.exp 1) :=
      Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  set All := (Finset.Icc 2 ⌊C₁ * z⌋₊).filter fun l : ℕ ↦
    l.Prime ∧ (l : ℝ) ^ α ≤ ((l - 1).maxPrimeFac : ℝ) ∧
      (l - 1).maxPrimeFac ∣ orderOf (g : ZMod l)
  set Bar := All.filter fun l : ℕ ↦ z ≤ (l : ℝ)
  have hAll_ge : 20 * (z / Real.log z) ≤ (All.card : ℝ) := by
    have h1 := hbound (C₁ * z) hZ₁Cz
    have hlogCz : Real.log (C₁ * z) ≤ 2 * Real.log z := by
      rw [Real.log_mul hC₁_pos.ne' hz_pos.ne']
      linarith [Real.log_le_log hC₁_pos hC₁z]
    have hlogCz_pos : 0 < Real.log (C₁ * z) := Real.log_pos (by nlinarith)
    have h2 : c * (C₁ * z / (2 * Real.log z)) ≤ c * (C₁ * z / Real.log (C₁ * z)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hlogCz_pos hlogCz) hc.le
    have h3 : 20 * (z / Real.log z) ≤ c * (C₁ * z / (2 * Real.log z)) := by
      rw [show c * (C₁ * z / (2 * Real.log z)) = (c * C₁ / 2) * (z / Real.log z) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (h3.trans h2).trans h1
  have hBar_ge : 11 * (z / Real.log z) ≤ (Bar.card : ℝ) := by
    have hsub_small : All.filter (fun l : ℕ ↦ ¬ z ≤ (l : ℝ)) ⊆
        (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime := fun l hl ↦ by
      rcases Finset.mem_filter.mp hl with ⟨hlAll, hlt⟩
      push Not at hlt
      have hpr := (Finset.mem_filter.mp hlAll).2.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Nat.le_floor_iff hz_pos.le).mpr hlt.le⟩, hpr⟩
    have hsmall_le : ((All.filter fun l : ℕ ↦ ¬ z ≤ (l : ℝ)).card : ℝ) ≤
        9 * (z / Real.log z) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub_small)).trans (primeCounting_Icc_le hz_ge2)
    have hsplit : (Bar.card : ℝ) + ((All.filter fun l : ℕ ↦ ¬ z ≤ (l : ℝ)).card : ℝ) =
        (All.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := All) (fun l ↦ z ≤ (l : ℝ))
    linarith
  set v₀ : ℕ := ⌊4 * Real.log (Real.log z)⌋₊
  have hv₀_ge4 : 4 ≤ v₀ := Nat.le_floor (by norm_cast; linarith)
  have hv₀_pos : 0 < v₀ := by omega
  have hv₀_le : (v₀ : ℝ) ≤ 4 * Real.log (Real.log z) := Nat.floor_le (by positivity)
  have h2pow_ge : (1 / 2 : ℝ) * (Real.log z) ^ 2 ≤ ((2 ^ v₀ : ℕ) : ℝ) := by
    have hfl : 4 * Real.log (Real.log z) - 1 ≤ (v₀ : ℝ) := (Nat.sub_one_lt_floor _).le
    have hexp_le : 2 * Real.log (Real.log z) ≤ ((v₀ + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; nlinarith [Real.half_le_log_two]
    have h1 : (Real.log z) ^ 2 ≤ (2 : ℝ) ^ (v₀ + 1) := by
      calc (Real.log z) ^ 2 = Real.exp (Real.log ((Real.log z) ^ 2)) :=
            (Real.exp_log (sq_pos_of_pos hlogz_pos)).symm
        _ = Real.exp (2 * Real.log (Real.log z)) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.exp (((v₀ + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
        _ = (2 : ℝ) ^ (v₀ + 1) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have h2 : (Real.log z) ^ 2 ≤ 2 * ((2 ^ v₀ : ℕ) : ℝ) := by
      have hpow : (2 : ℝ) ^ (v₀ + 1) = 2 * ((2 ^ v₀ : ℕ) : ℝ) := by
        rw [pow_succ', Nat.cast_pow, Nat.cast_ofNat]
      linarith
    linarith
  set Tilde := Bar.filter fun l : ℕ ↦ padicValNat 2 (orderOf (g : ZMod l)) < v₀
  have hbad_le : ((Bar.filter fun l : ℕ ↦ ¬ padicValNat 2 (orderOf (g : ZMod l)) < v₀).card : ℝ) ≤
      5 * (z / Real.log z) := by
    have hstep1 : ((Bar.filter fun l : ℕ ↦ ¬ padicValNat 2 (orderOf (g : ZMod l)) < v₀).card : ℝ) ≤
        C₁ * z / ((2 ^ v₀ : ℕ) : ℝ) := by
      refine card_sub_one_dvd_Icc_le (Nat.one_le_pow v₀ 2 (by norm_num)) (by positivity)
        fun l hl ↦ ?_
      rcases Finset.mem_filter.mp hl with ⟨hlBar, hvge⟩
      push Not at hvge
      rcases Finset.mem_filter.mp hlBar with ⟨hlAll, _⟩
      rcases Finset.mem_filter.mp hlAll with ⟨hlIcc, hpr, _, _⟩
      have hndvd : ¬ l ∣ g := fun hd ↦ by
        have : (l : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hd
        linarith
      have hord_pos := orderOf_natCast_pos_of_prime hpr hndvd
      have h2dvd_ord : 2 ^ v₀ ∣ orderOf (g : ZMod l) := by
        rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hord_pos.ne', ← Nat.padicValNat_def]
        exact hvge
      exact ⟨hpr, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hlIcc).2,
        h2dvd_ord.trans (orderOf_natCast_dvd_prime_sub_one hpr hndvd)⟩
    have hstep2 : C₁ * z / ((2 ^ v₀ : ℕ) : ℝ) ≤ C₁ * z / ((1 / 2 : ℝ) * (Real.log z) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow_ge
    have hstep3 : C₁ * z / ((1 / 2 : ℝ) * (Real.log z) ^ 2) =
        (2 * C₁ / Real.log z) * (z / Real.log z) := by field_simp [hlogz_pos.ne']
    exact (hstep1.trans hstep2).trans
      (hstep3.le.trans (mul_le_mul_of_nonneg_right h2C₁ (by positivity)))
  have hTilde_ge : 6 * (z / Real.log z) ≤ (Tilde.card : ℝ) := by
    have hsplit : (Tilde.card : ℝ) +
        ((Bar.filter fun l : ℕ ↦ ¬ padicValNat 2 (orderOf (g : ZMod l)) < v₀).card : ℝ) =
        (Bar.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := Bar)
        (fun l ↦ padicValNat 2 (orderOf (g : ZMod l)) < v₀)
    linarith
  have hmaps : ∀ l ∈ Tilde, padicValNat 2 (orderOf (g : ZMod l)) ∈ Finset.range v₀ := fun l hl ↦
    Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
  have hsum_fib : (Tilde.card : ℝ) =
      ∑ u ∈ Finset.range v₀,
        ((Tilde.filter fun l ↦ padicValNat 2 (orderOf (g : ZMod l)) = u).card : ℝ) := by
    exact_mod_cast card_eq_sum_fiber_card hmaps
  have hex_u : ∃ u₀ ∈ Finset.range v₀,
      (Tilde.card : ℝ) / (v₀ : ℝ) ≤
        ((Tilde.filter fun l ↦ padicValNat 2 (orderOf (g : ZMod l)) = u₀).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ u ∈ Finset.range v₀,
        ((Tilde.filter fun l ↦ padicValNat 2 (orderOf (g : ZMod l)) = u).card : ℝ) <
        ∑ _u ∈ Finset.range v₀, ((Tilde.card : ℝ) / (v₀ : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hv₀_pos.ne') hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hv₀_pos.ne' : (v₀ : ℝ) ≠ 0)] at hlt
    linarith
  obtain ⟨u₀, _, hu₀_card⟩ := hex_u
  refine ⟨u₀, Tilde.filter fun l ↦ padicValNat 2 (orderOf (g : ZMod l)) = u₀, ?_, ?_⟩
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlTilde, hval⟩
    rcases Finset.mem_filter.mp hlTilde with ⟨hlBar, _⟩
    rcases Finset.mem_filter.mp hlBar with ⟨hlAll, hzl⟩
    rcases Finset.mem_filter.mp hlAll with ⟨hlIcc, hpr, hmpf_l, hdvd⟩
    have hndvd : ¬ l ∣ g := fun hd ↦ by
      have : (l : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hd
      linarith
    have hlCz : (l : ℝ) ≤ C₁ * z :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hlIcc).2
    have hmpf_z : z ^ α ≤ ((l - 1).maxPrimeFac : ℝ) :=
      (Real.rpow_le_rpow hz_pos.le hzl (by linarith)).trans hmpf_l
    exact ⟨hpr, hndvd, hzl, hlCz, hmpf_z, hdvd, hval⟩
  · calc 1 * z / (Real.log z * Real.log (Real.log z))
        ≤ 6 * (z / Real.log z) / (4 * Real.log (Real.log z)) := by
          have heq : 6 * (z / Real.log z) / (4 * Real.log (Real.log z)) =
              (6 / 4 : ℝ) * (z / (Real.log z * Real.log (Real.log z))) := by
            field_simp [hlogz_pos.ne', hloglog_pos.ne']
          rw [heq, one_mul]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ (Tilde.card : ℝ) / (v₀ : ℝ) :=
          div_le_div₀ (by positivity) hTilde_ge (by exact_mod_cast hv₀_pos) hv₀_le
      _ ≤ ((Tilde.filter fun l ↦ padicValNat 2 (orderOf (g : ZMod l)) = u₀).card : ℝ) := hu₀_card

/-! ### 5. Baker--Harman Sieving Prime Sets -/

/-- The Baker--Harman shifted-prime exponent $\alpha = 677 / 1000$ (equation (3.2)). -/
noncomputable def bakerHarmanAlpha : ℝ := (677 : ℝ) / 1000

/-- Definitional unfolding of `bakerHarmanAlpha`. -/
theorem bakerHarmanAlpha_def : bakerHarmanAlpha = (677 : ℝ) / 1000 := by
  rfl

/-- Specialization of `exists_sievingPrimeSet` to the Baker--Harman exponent
$\alpha = 677 / 1000$ via `Nat.bakerHarman_hasShiftedPrimeLargeFactor` (Section 3.2). -/
theorem exists_sievingPrimeSet_bakerHarman {g : ℕ} (hg : 2 ≤ g) :
    ∃ C₁ > (1 : ℝ), ∃ C₂ > (0 : ℝ), ∃ Z₀ > Real.exp 1, ∀ z : ℝ, Z₀ ≤ z →
      ∃ (u₀ : ℕ) (L : Finset ℕ),
        IsSievingPrimeSet g bakerHarmanAlpha C₁ z u₀ L ∧
        C₂ * z / (Real.log z * Real.log (Real.log z)) ≤ (L.card : ℝ) :=
  exists_sievingPrimeSet (by rw [bakerHarmanAlpha_def]; norm_num)
    (by rw [bakerHarmanAlpha_def]; exact Nat.bakerHarman_hasShiftedPrimeLargeFactor_of_le le_rfl)
    hg

/-! ### 6. Divisor-Count Sum Over Exponential Forms -/

/-- The discrete cube $\mathcal{K}_m(K) = \{0, \dots, K\}^m$ (equation (3.4)). -/
def expBox (m K : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 K

/-- Definitional unfolding of `expBox`. -/
theorem expBox_def (m K : ℕ) :
    expBox m K = Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 K := by
  rfl

/-- Membership characterization for `expBox`. -/
@[simp, grind =]
theorem mem_expBox_iff {m K : ℕ} {k : Fin m → ℕ} :
    k ∈ expBox m K ↔ ∀ i : Fin m, k i ≤ K := by
  simp [expBox_def]

/-- Cardinality of `expBox m K` is $(K + 1)^m$. -/
@[simp, grind =]
theorem card_expBox (m K : ℕ) : (expBox m K).card = (K + 1) ^ m := by
  simp [expBox_def]

/-- The number of elements $\ell \in L$ dividing an integer $n$. -/
def omegaIn (L : Finset ℕ) (n : ℤ) : ℕ :=
  (L.filter fun l : ℕ ↦ (l : ℤ) ∣ n).card

/-- Definitional unfolding of `omegaIn`. -/
theorem omegaIn_def (L : Finset ℕ) (n : ℤ) :
    omegaIn L n = (L.filter fun l : ℕ ↦ (l : ℤ) ∣ n).card := by
  rfl

private lemma card_sols_congr_pow_le {l g K : ℕ} (hl : l.Prime) (hndvd_g : ¬ l ∣ g)
    (c : ℤ) (hndvd_c : ¬ (l : ℤ) ∣ c) (a : ZMod l) :
    (((Finset.Icc 0 K).filter fun k : ℕ ↦ (c : ZMod l) * (g : ZMod l) ^ k = a).card : ℝ) ≤
      ((K + 1 : ℕ) : ℝ) / (orderOf (g : ZMod l) : ℝ) + 1 := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  set t := orderOf (g : ZMod l)
  have ht_pos : 0 < t := orderOf_natCast_pos_of_prime hl hndvd_g
  have hc_ne : (c : ZMod l) ≠ 0 := fun h0 ↦ hndvd_c ((ZMod.intCast_zmod_eq_zero_iff_dvd c l).mp h0)
  have hg_ne : (g : ZMod l) ≠ 0 := fun h0 ↦ hndvd_g ((ZMod.natCast_eq_zero_iff g l).mp h0)
  set S := (Finset.Icc 0 K).filter fun k : ℕ ↦ (c : ZMod l) * (g : ZMod l) ^ k = a
  have hmod_eq : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ % t = k₂ % t := by
    intro k₁ hk₁ k₂ hk₂
    have heq1 : (c : ZMod l) * (g : ZMod l) ^ k₁ = a := (Finset.mem_filter.mp hk₁).2
    have heq2 : (c : ZMod l) * (g : ZMod l) ^ k₂ = a := (Finset.mem_filter.mp hk₂).2
    have hpow_eq : (g : ZMod l) ^ k₁ = (g : ZMod l) ^ k₂ :=
      mul_left_cancel₀ hc_ne (heq1.trans heq2.symm)
    have hmod_pow : (g : ZMod l) ^ (k₁ % t) = (g : ZMod l) ^ (k₂ % t) := by
      rwa [pow_mod_orderOf, pow_mod_orderOf]
    rcases le_total (k₁ % t) (k₂ % t) with hle | hle
    · have hmul : (g : ZMod l) ^ (k₁ % t) * (g : ZMod l) ^ (k₂ % t - k₁ % t) =
          (g : ZMod l) ^ (k₁ % t) * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hmod_pow]
      have h1 : (g : ZMod l) ^ (k₂ % t - k₁ % t) = 1 :=
        mul_left_cancel₀ (pow_ne_zero _ hg_ne) hmul
      have h0 : k₂ % t - k₁ % t = 0 :=
        Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one h1)
          (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt k₂ ht_pos))
      omega
    · have hmul : (g : ZMod l) ^ (k₂ % t) * (g : ZMod l) ^ (k₁ % t - k₂ % t) =
          (g : ZMod l) ^ (k₂ % t) * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hmod_pow]
      have h1 : (g : ZMod l) ^ (k₁ % t - k₂ % t) = 1 :=
        mul_left_cancel₀ (pow_ne_zero _ hg_ne) hmul
      have h0 : k₁ % t - k₂ % t = 0 :=
        Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one h1)
          (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt k₁ ht_pos))
      omega
  have hcard_le : S.card ≤ (K + 1) / t + 1 := by
    have hinj : S.card ≤ (Finset.range ((K + 1) / t + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun k ↦ k / t) (fun k hk ↦ ?_)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      · rw [Finset.mem_coe] at hk ⊢
        rw [Finset.mem_range]
        have hkK : k ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : k ≤ K + 1))
      · rw [Finset.mem_coe] at hk₁ hk₂
        have hrm := hmod_eq k₁ hk₁ k₂ hk₂
        dsimp only at heq
        have h1 : k₁ = t * (k₁ / t) + k₁ % t := (Nat.div_add_mod k₁ t).symm
        have h2 : k₂ = t * (k₂ / t) + k₂ % t := (Nat.div_add_mod k₂ t).symm
        rw [h1, h2, heq, hrm]
    simpa using hinj
  have hdiv_le : (((K + 1) / t : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) / (t : ℝ) := Nat.cast_div_le
  have hcast : (S.card : ℝ) ≤ (((K + 1) / t : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
  linarith

private lemma card_expBox_dvd_prime_le {m K l g : ℕ} (hm : 1 ≤ m) (hl : l.Prime)
    (hndvd_g : ¬ l ∣ g) {c : Fin m → ℤ} (hndvd_c : ∀ i, ¬ (l : ℤ) ∣ c i) :
    (((expBox m K).filter fun k : Fin m → ℕ ↦
      (l : ℤ) ∣ ∑ i : Fin m, c i * (g : ℤ) ^ (k i)).card : ℝ) ≤
      ((K + 1 : ℕ) : ℝ) ^ (m - 1) * (((K + 1 : ℕ) : ℝ) / (orderOf (g : ZMod l) : ℝ) + 1) := by
  classical
  cases m with
  | zero => omega
  | succ m' =>
    rw [Nat.add_sub_cancel]
    set S := (expBox (m' + 1) K).filter fun k : Fin (m' + 1) → ℕ ↦
      (l : ℤ) ∣ ∑ i : Fin (m' + 1), c i * (g : ℤ) ^ (k i)
    have hmaps : ∀ k ∈ S, Fin.init k ∈ expBox m' K := fun k hk ↦
      mem_expBox_iff.mpr fun i ↦ (mem_expBox_iff.mp (Finset.mem_filter.mp hk).1) i.castSucc
    have hcard_eq : (S.card : ℝ) =
        ∑ k' ∈ expBox m' K, ((S.filter fun k ↦ Fin.init k = k').card : ℝ) := by
      exact_mod_cast card_eq_sum_fiber_card hmaps
    rw [hcard_eq]
    have hfiber : ∀ k' ∈ expBox m' K,
        ((S.filter fun k ↦ Fin.init k = k').card : ℝ) ≤
          ((K + 1 : ℕ) : ℝ) / (orderOf (g : ZMod l) : ℝ) + 1 := by
      intro k' _
      set a : ZMod l := -(∑ i : Fin m', (c i.castSucc : ZMod l) * (g : ZMod l) ^ (k' i))
      have hinj : (S.filter fun k ↦ Fin.init k = k').card ≤
          ((Finset.Icc 0 K).filter fun x : ℕ ↦
            (c (Fin.last m') : ZMod l) * (g : ZMod l) ^ x = a).card := by
        refine Finset.card_le_card_of_injOn (fun k ↦ k (Fin.last m')) (fun k hk ↦ ?_)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        · rw [Finset.mem_coe] at hk ⊢
          rcases Finset.mem_filter.mp hk with ⟨hkS, hinit⟩
          rcases Finset.mem_filter.mp hkS with ⟨hkBox, hdvd⟩
          have hxK : k (Fin.last m') ≤ K := (mem_expBox_iff.mp hkBox) (Fin.last m')
          have hz0 : ((∑ i : Fin (m' + 1), c i * (g : ℤ) ^ (k i) : ℤ) : ZMod l) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hdvd
          rw [Int.cast_sum, Fin.sum_univ_castSucc] at hz0
          have hinit_sum : ∑ i : Fin m', ((c i.castSucc * (g : ℤ) ^ (k i.castSucc) : ℤ) : ZMod l) =
              ∑ i : Fin m', (c i.castSucc : ZMod l) * (g : ZMod l) ^ (k' i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hki : k i.castSucc = k' i := by simpa [Fin.init] using congrFun hinit i
            rw [hki]; push_cast; rfl
          rw [hinit_sum] at hz0
          have hlast : (c (Fin.last m') : ZMod l) * (g : ZMod l) ^ (k (Fin.last m')) = a := by
            dsimp only [a]; push_cast at hz0; exact eq_neg_of_add_eq_zero_right hz0
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hxK⟩, hlast⟩
        · rw [Finset.mem_coe] at hk₁ hk₂
          have hi₁ := (Finset.mem_filter.mp hk₁).2
          have hi₂ := (Finset.mem_filter.mp hk₂).2
          funext i
          refine Fin.lastCases heq (fun j ↦ ?_) i
          simpa [Fin.init] using (congrFun hi₁ j).trans (congrFun hi₂ j).symm
      exact (Nat.cast_le.mpr hinj).trans
        (card_sols_congr_pow_le hl hndvd_g (c (Fin.last m')) (hndvd_c (Fin.last m')) a)
    calc ∑ k' ∈ expBox m' K, ((S.filter fun k ↦ Fin.init k = k').card : ℝ)
        ≤ ∑ _k' ∈ expBox m' K, (((K + 1 : ℕ) : ℝ) / (orderOf (g : ZMod l) : ℝ) + 1) :=
          Finset.sum_le_sum hfiber
      _ = ((K + 1 : ℕ) : ℝ) ^ m' * (((K + 1 : ℕ) : ℝ) / (orderOf (g : ZMod l) : ℝ) + 1) := by
          rw [Finset.sum_const, card_expBox, nsmul_eq_mul, Nat.cast_pow]

/-- Explicit divisor-count average over exponential forms (Lemma 3.3): for $m \ge 1$,
nonzero coefficients $c_i$, base $g \ge 2$, $z \ge 1$, $K \ge 1$, and any finite set $L$ of primes
not dividing $g$ or any $c_i$ with $\tau_\ell(g) \ge z^\alpha$,
$$\sum_{\mathbf{k} \in \mathcal{K}_m(K)} \omega_L\Bigl(\sum_{i} c_i g^{k_i}\Bigr)
  \le 2^m (K^m z^{-\alpha} + K^{m - 1}) \#L.$$ -/
theorem sum_omegaIn_expForm_le {m K g : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) (c : Fin m → ℤ)
    {α z : ℝ} (hz : 1 ≤ z) {L : Finset ℕ}
    (hL : ∀ l ∈ L, l.Prime ∧ ¬ l ∣ g ∧ (∀ i, ¬ (l : ℤ) ∣ c i) ∧
      z ^ α ≤ (orderOf (g : ZMod l) : ℝ)) :
    ∑ k ∈ expBox m K, (omegaIn L (∑ i : Fin m, c i * (g : ℤ) ^ (k i)) : ℝ) ≤
      (2 : ℝ) ^ m * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) * (L.card : ℝ) := by
  classical
  have hz_pos : 0 < z := by linarith
  have hswap : ∑ k ∈ expBox m K, (omegaIn L (∑ i : Fin m, c i * (g : ℤ) ^ (k i)) : ℝ) =
      ∑ l ∈ L, (((expBox m K).filter fun k ↦
        (l : ℤ) ∣ ∑ i : Fin m, c i * (g : ℤ) ^ (k i)).card : ℝ) := by
    have hnat : ∑ k ∈ expBox m K, omegaIn L (∑ i : Fin m, c i * (g : ℤ) ^ (k i)) =
        ∑ l ∈ L, ((expBox m K).filter fun k ↦
          (l : ℤ) ∣ ∑ i : Fin m, c i * (g : ℤ) ^ (k i)).card := by
      simp_rw [omegaIn_def, Finset.card_filter]; exact Finset.sum_comm
    exact_mod_cast hnat
  rw [hswap]
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
    exact_mod_cast (by omega : K + 1 ≤ 2 * K)
  have hterm : ∀ l ∈ L,
      (((expBox m K).filter fun k ↦
        (l : ℤ) ∣ ∑ i : Fin m, c i * (g : ℤ) ^ (k i)).card : ℝ) ≤
      (2 : ℝ) ^ m * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) := by
    intro l hl
    obtain ⟨hpr, hndvd_g, hndvd_c, hord⟩ := hL l hl
    have h1 := card_expBox_dvd_prime_le (K := K) hm hpr hndvd_g hndvd_c
    have hzα_pos : 0 < z ^ α := Real.rpow_pos_of_pos hz_pos α
    have hdiv : ((K + 1 : ℕ) : ℝ) / (orderOf (g : ZMod l) : ℝ) ≤
        2 * (K : ℝ) * z ^ (-α) := by
      calc ((K + 1 : ℕ) : ℝ) / (orderOf (g : ZMod l) : ℝ)
          ≤ ((K + 1 : ℕ) : ℝ) / z ^ α :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hzα_pos hord
        _ ≤ (2 * (K : ℝ)) / z ^ α := div_le_div_of_nonneg_right hK1_le hzα_pos.le
        _ = 2 * (K : ℝ) * z ^ (-α) := by rw [Real.rpow_neg hz_pos.le, div_eq_mul_inv]
    have hpow_le : ((K + 1 : ℕ) : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ (m - 1) * (K : ℝ) ^ (m - 1) := by
      calc ((K + 1 : ℕ) : ℝ) ^ (m - 1) ≤ (2 * (K : ℝ)) ^ (m - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hK1_le (m - 1)
        _ = (2 : ℝ) ^ (m - 1) * (K : ℝ) ^ (m - 1) := mul_pow _ _ _
    have h2m : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hKm : (K : ℝ) ^ (m - 1) * (K : ℝ) = (K : ℝ) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have h2le : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ one_le_two (Nat.sub_le m 1)
    calc (((expBox m K).filter fun k ↦
            (l : ℤ) ∣ ∑ i : Fin m, c i * (g : ℤ) ^ (k i)).card : ℝ)
        ≤ ((K + 1 : ℕ) : ℝ) ^ (m - 1) * (((K + 1 : ℕ) : ℝ) / (orderOf (g : ZMod l) : ℝ) + 1) := h1
      _ ≤ ((2 : ℝ) ^ (m - 1) * (K : ℝ) ^ (m - 1)) * (2 * (K : ℝ) * z ^ (-α) + 1) :=
          mul_le_mul hpow_le (by linarith) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ m * ((K : ℝ) ^ m * z ^ (-α)) + (2 : ℝ) ^ (m - 1) * (K : ℝ) ^ (m - 1) := by
          have : (2 : ℝ) ^ (m - 1) * (K : ℝ) ^ (m - 1) * (2 * (K : ℝ) * z ^ (-α)) =
              ((2 : ℝ) ^ (m - 1) * 2) * ((K : ℝ) ^ (m - 1) * (K : ℝ)) * z ^ (-α) := by ring
          rw [mul_add, mul_one, this, h2m, hKm]; ring
      _ ≤ (2 : ℝ) ^ m * ((K : ℝ) ^ m * z ^ (-α)) + (2 : ℝ) ^ m * (K : ℝ) ^ (m - 1) := by
          have hnn : 0 ≤ (K : ℝ) ^ (m - 1) := by positivity
          nlinarith
      _ = (2 : ℝ) ^ m * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) := by ring
  calc ∑ l ∈ L, (((expBox m K).filter fun k ↦
          (l : ℤ) ∣ ∑ i : Fin m, c i * (g : ℤ) ^ (k i)).card : ℝ)
      ≤ ∑ _l ∈ L, (2 : ℝ) ^ m * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ m * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) * (L.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Specialization of `sum_omegaIn_expForm_le` to a sieving prime set `L` satisfying
`IsSievingPrimeSet g α C₁ z u₀ L` whenever $z$ exceeds $\max_i |c_i|$. -/
theorem sum_omegaIn_expForm_sieving_le {m K g : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (c : Fin m → ℤ) (hc : ∀ i, c i ≠ 0) {α C₁ z : ℝ} (hz : 1 ≤ z)
    (hzc : ∀ i, ((c i).natAbs : ℝ) < z) {u₀ : ℕ} {L : Finset ℕ}
    (hL : IsSievingPrimeSet g α C₁ z u₀ L) :
    ∑ k ∈ expBox m K, (omegaIn L (∑ i : Fin m, c i * (g : ℤ) ^ (k i)) : ℝ) ≤
      (2 : ℝ) ^ m * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) * (L.card : ℝ) := by
  refine sum_omegaIn_expForm_le hm hK c hz fun l hl ↦ ?_
  obtain ⟨hpr, hndvd_g, hzl, _, _, _, _⟩ := (isSievingPrimeSet_iff.mp hL) l hl
  refine ⟨hpr, hndvd_g, fun i hdvd ↦ ?_, hL.rpow_le_orderOf hl⟩
  have hle : l ≤ (c i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (hc i)) (Int.natCast_dvd.mp hdvd)
  have hleR : (l : ℝ) ≤ ((c i).natAbs : ℝ) := by exact_mod_cast hle
  linarith [hzc i]

/-! ### 7. Off-Diagonal Shifted-Prime Greatest Common Divisor Sum -/

/-- The off-diagonal greatest-common-divisor power sum (Lemma 3.5):
$$D_\kappa(L) = \sum_{\substack{\ell, r \in L \\ P^+(\ell - 1) \ne P^+(r - 1)}}
  \gcd(\ell - 1, r - 1)^\kappa.$$ -/
noncomputable def sumGcdPow (L : Finset ℕ) (κ : ℝ) : ℝ :=
  ∑ p ∈ (L ×ˢ L).filter (fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac ≠ (p.2 - 1).maxPrimeFac),
    (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ κ

/-- Definitional unfolding of `sumGcdPow`. -/
theorem sumGcdPow_def (L : Finset ℕ) (κ : ℝ) :
    sumGcdPow L κ =
      ∑ p ∈ (L ×ˢ L).filter (fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac ≠ (p.2 - 1).maxPrimeFac),
        (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ κ := by
  rfl

private lemma gcd_sub_one_le_of_maxPrimeFac_ne {g : ℕ} {α C₁ z : ℝ} {u₀ : ℕ} {L : Finset ℕ}
    (hL : IsSievingPrimeSet g α C₁ z u₀ L) (hz : 2 ≤ z) (hα : 0 < α)
    {l r : ℕ} (hl : l ∈ L) (hr : r ∈ L)
    (hne : (l - 1).maxPrimeFac ≠ (r - 1).maxPrimeFac) :
    (Nat.gcd (l - 1) (r - 1) : ℝ) ≤ C₁ * z ^ (1 - α) := by
  obtain ⟨_, _, _, hlCz, hmpf_l, _, _⟩ := (isSievingPrimeSet_iff.mp hL) l hl
  obtain ⟨_, _, _, hrCz, hmpf_r, _, _⟩ := (isSievingPrimeSet_iff.mp hL) r hr
  have hz_pos : 0 < z := by linarith
  have hzα_pos : 0 < z ^ α := Real.rpow_pos_of_pos hz_pos α
  have h1lt_zα : (1 : ℝ) < z ^ α := Real.one_lt_rpow (by linarith) hα
  have h1lt_l : 1 < l - 1 := by
    have : (1 : ℝ) < ((l - 1).maxPrimeFac : ℝ) := h1lt_zα.trans_le hmpf_l
    have hlt : 1 < (l - 1).maxPrimeFac := by exact_mod_cast this
    exact lt_of_lt_of_le hlt (Nat.maxPrimeFac_le (n := l - 1))
  have h1lt_r : 1 < r - 1 := by
    have : (1 : ℝ) < ((r - 1).maxPrimeFac : ℝ) := h1lt_zα.trans_le hmpf_r
    have hlt : 1 < (r - 1).maxPrimeFac := by exact_mod_cast this
    exact lt_of_lt_of_le hlt (Nat.maxPrimeFac_le (n := r - 1))
  set p := (l - 1).maxPrimeFac
  set q := (r - 1).maxPrimeFac
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt h1lt_l
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt h1lt_r
  have hpow_eq : C₁ * z / z ^ α = C₁ * z ^ (1 - α) := by
    rw [Real.rpow_sub hz_pos, Real.rpow_one, mul_div_assoc]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hndvd : ¬ q ∣ Nat.gcd (l - 1) (r - 1) := fun hd ↦ by
      have hle : q ≤ p := Nat.le_maxPrimeFac (by omega) hq (hd.trans (Nat.gcd_dvd_left _ _))
      omega
    have hmul_dvd : q * Nat.gcd (l - 1) (r - 1) ∣ r - 1 :=
      (hq.coprime_iff_not_dvd.mpr hndvd).mul_dvd_of_dvd_of_dvd
        Nat.maxPrimeFac_dvd (Nat.gcd_dvd_right _ _)
    have hmul_le : (q : ℝ) * (Nat.gcd (l - 1) (r - 1) : ℝ) ≤ C₁ * z := by
      have hcast : ((q * Nat.gcd (l - 1) (r - 1) : ℕ) : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (Nat.le_of_dvd (by omega) hmul_dvd).trans (Nat.sub_le r 1)
      rw [Nat.cast_mul] at hcast
      exact hcast.trans hrCz
    rw [← hpow_eq]
    exact (le_div_iff₀' hzα_pos).mpr
      ((mul_le_mul_of_nonneg_right hmpf_r (Nat.cast_nonneg _)).trans hmul_le)
  · have hndvd : ¬ p ∣ Nat.gcd (l - 1) (r - 1) := fun hd ↦ by
      have hle : p ≤ q := Nat.le_maxPrimeFac (by omega) hp (hd.trans (Nat.gcd_dvd_right _ _))
      omega
    have hmul_dvd : p * Nat.gcd (l - 1) (r - 1) ∣ l - 1 :=
      (hp.coprime_iff_not_dvd.mpr hndvd).mul_dvd_of_dvd_of_dvd
        Nat.maxPrimeFac_dvd (Nat.gcd_dvd_left _ _)
    have hmul_le : (p : ℝ) * (Nat.gcd (l - 1) (r - 1) : ℝ) ≤ C₁ * z := by
      have hcast : ((p * Nat.gcd (l - 1) (r - 1) : ℕ) : ℝ) ≤ (l : ℝ) := by
        exact_mod_cast (Nat.le_of_dvd (by omega) hmul_dvd).trans (Nat.sub_le l 1)
      rw [Nat.cast_mul] at hcast
      exact hcast.trans hlCz
    rw [← hpow_eq]
    exact (le_div_iff₀' hzα_pos).mpr
      ((mul_le_mul_of_nonneg_right hmpf_l (Nat.cast_nonneg _)).trans hmul_le)

/-- Explicit upper bound for the off-diagonal shifted-prime gcd sum (Lemma 3.5): for
any sieving prime set `L` satisfying `IsSievingPrimeSet g α C₁ z u₀ L` with
$0 < \alpha \le 1$, $1 \le C_1$, $2 \le z$, and $\kappa \ge 1$,
$$D_\kappa(L) \le C_1^{\kappa + 1} \, z^{\kappa + \alpha - \alpha \kappa + 1} \,
  (1 + \log(C_1 z)).$$ -/
theorem sumGcdPow_le {g : ℕ} {α C₁ z κ : ℝ} {u₀ : ℕ} {L : Finset ℕ}
    (hL : IsSievingPrimeSet g α C₁ z u₀ L) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hC₁ : 1 ≤ C₁) (hz : 2 ≤ z) (hκ : 1 ≤ κ) :
    sumGcdPow L κ ≤
      C₁ ^ (κ + 1) * z ^ (κ + α - α * κ + 1) * (1 + Real.log (C₁ * z)) := by
  classical
  have hz_pos : 0 < z := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  set B : ℝ := C₁ * z ^ (1 - α)
  have hB_ge1 : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ z ^ (1 - α) := Real.one_le_rpow (by linarith) (by linarith)
    nlinarith
  set H : ℕ := ⌊B⌋₊
  have hH_pos : 0 < H := Nat.floor_pos.mpr hB_ge1
  have hH_le_B : (H : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hB_le_Cz : B ≤ C₁ * z := by
    have h1 : z ^ (1 - α) ≤ z := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ z) (by linarith : 1 - α ≤ 1)
    exact mul_le_mul_of_nonneg_left h1 hC₁_pos.le
  set Pairs := (L ×ˢ L).filter (fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac ≠ (p.2 - 1).maxPrimeFac)
  have hmaps : ∀ p ∈ Pairs, Nat.gcd (p.1 - 1) (p.2 - 1) ∈ Finset.Icc 1 H := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpProd, hne⟩
    rcases Finset.mem_product.mp hpProd with ⟨hl, hr⟩
    have hlpr := ((isSievingPrimeSet_iff.mp hL) p.1 hl).1
    exact Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hlpr.one_lt),
       (Nat.le_floor_iff (by linarith)).mpr (gcd_sub_one_le_of_maxPrimeFac_ne hL hz hα0 hl hr hne)⟩
  rw [sumGcdPow_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ h ∈ Finset.Icc 1 H,
      ∑ p ∈ Pairs.filter (fun p ↦ Nat.gcd (p.1 - 1) (p.2 - 1) = h),
        (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ κ ≤
        (C₁ * z) ^ 2 * (h : ℝ) ^ (κ - 2) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    set F := Pairs.filter (fun p ↦ Nat.gcd (p.1 - 1) (p.2 - 1) = h)
    have hsum_const : ∑ p ∈ F, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ κ =
        (F.card : ℝ) * (h : ℝ) ^ κ := by
      calc ∑ p ∈ F, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ κ
          = ∑ _p ∈ F, (h : ℝ) ^ κ := Finset.sum_congr rfl fun p hp ↦ by
              rw [(Finset.mem_filter.mp hp).2]
        _ = (F.card : ℝ) * (h : ℝ) ^ κ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_const]
    set Lh := L.filter fun l ↦ h ∣ l - 1
    have hF_sub : F ⊆ Lh ×ˢ Lh := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpPairs, hgcd⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hpPairs).1 with ⟨hl, hr⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hl, hgcd ▸ Nat.gcd_dvd_left _ _⟩,
         Finset.mem_filter.mpr ⟨hr, hgcd ▸ Nat.gcd_dvd_right _ _⟩⟩
    have hLh_le : (Lh.card : ℝ) ≤ C₁ * z / (h : ℝ) := by
      refine card_sub_one_dvd_Icc_le hh1 (by positivity) fun l hl ↦ ?_
      rcases Finset.mem_filter.mp hl with ⟨hlL, hdvd⟩
      obtain ⟨hpr, _, _, hlCz, _, _, _⟩ := (isSievingPrimeSet_iff.mp hL) l hlL
      exact ⟨hpr, hlCz, hdvd⟩
    have hF_le : (F.card : ℝ) ≤ (C₁ * z / (h : ℝ)) ^ 2 := by
      have h1 : (F.card : ℝ) ≤ (Lh.card : ℝ) ^ 2 := by
        have hnat : F.card ≤ Lh.card * Lh.card := by
          simpa [Finset.card_product] using Finset.card_le_card hF_sub
        have hcast : (F.card : ℝ) ≤ (Lh.card : ℝ) * (Lh.card : ℝ) := by exact_mod_cast hnat
        linarith [sq (Lh.card : ℝ)]
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hLh_le 2)
    calc (F.card : ℝ) * (h : ℝ) ^ κ
        ≤ (C₁ * z / (h : ℝ)) ^ 2 * (h : ℝ) ^ κ :=
          mul_le_mul_of_nonneg_right hF_le (Real.rpow_nonneg hh_pos.le _)
      _ = (C₁ * z) ^ 2 * (h : ℝ) ^ (κ - 2) := by
          rw [div_pow, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_natCast (h : ℝ) 2,
            ← Real.rpow_sub hh_pos]
          norm_num
  have hsum_h : ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (κ - 2) ≤
      B ^ (κ - 1) * (1 + Real.log (C₁ * z)) := by
    have hpt : ∀ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (κ - 2) ≤ B ^ (κ - 1) * ((h : ℝ)⁻¹) := by
      intro h hh
      rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
      have hh_le_B : (h : ℝ) ≤ B := (by exact_mod_cast hhH : (h : ℝ) ≤ (H : ℝ)).trans hH_le_B
      have hsplit : (h : ℝ) ^ (κ - 2) = (h : ℝ) ^ (κ - 1) * (h : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hh_pos]; congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hh_pos.le hh_le_B (by linarith)) (inv_nonneg.mpr hh_pos.le)
    have hharm : ∑ h ∈ Finset.Icc 1 H, ((h : ℝ)⁻¹) ≤ 1 + Real.log (C₁ * z) := by
      have h1 : (harmonic H : ℝ) = ∑ h ∈ Finset.Icc 1 H, ((h : ℝ)⁻¹) := by
        simp [harmonic_eq_sum_Icc]
      rw [← h1]
      exact (harmonic_le_one_add_log H).trans
        (add_le_add_right (Real.log_le_log (by exact_mod_cast hH_pos)
          (hH_le_B.trans hB_le_Cz)) 1)
    calc ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (κ - 2)
        ≤ ∑ h ∈ Finset.Icc 1 H, B ^ (κ - 1) * ((h : ℝ)⁻¹) := Finset.sum_le_sum hpt
      _ = B ^ (κ - 1) * ∑ h ∈ Finset.Icc 1 H, ((h : ℝ)⁻¹) := by rw [← Finset.mul_sum]
      _ ≤ B ^ (κ - 1) * (1 + Real.log (C₁ * z)) :=
          mul_le_mul_of_nonneg_left hharm (Real.rpow_nonneg (by linarith) _)
  have hpow_simp : (C₁ * z) ^ 2 * B ^ (κ - 1) =
      C₁ ^ (κ + 1) * z ^ (κ + α - α * κ + 1) := by
    dsimp only [B]
    rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hz_pos.le _),
      ← Real.rpow_mul hz_pos.le, mul_pow,
      ← Real.rpow_natCast C₁ 2, ← Real.rpow_natCast z 2]
    have hC : C₁ ^ (2 : ℝ) * C₁ ^ (κ - 1) = C₁ ^ (κ + 1) := by
      rw [← Real.rpow_add hC₁_pos]; congr 1; ring
    have hz' : z ^ (2 : ℝ) * z ^ ((1 - α) * (κ - 1)) = z ^ (κ + α - α * κ + 1) := by
      rw [← Real.rpow_add hz_pos]; congr 1; ring
    calc C₁ ^ (2 : ℝ) * z ^ (2 : ℝ) * (C₁ ^ (κ - 1) * z ^ ((1 - α) * (κ - 1)))
        = (C₁ ^ (2 : ℝ) * C₁ ^ (κ - 1)) * (z ^ (2 : ℝ) * z ^ ((1 - α) * (κ - 1))) := by ring
      _ = C₁ ^ (κ + 1) * z ^ (κ + α - α * κ + 1) := by rw [hC, hz']
  calc ∑ h ∈ Finset.Icc 1 H,
          ∑ p ∈ Pairs.filter (fun p ↦ Nat.gcd (p.1 - 1) (p.2 - 1) = h),
            (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ κ
      ≤ ∑ h ∈ Finset.Icc 1 H, (C₁ * z) ^ 2 * (h : ℝ) ^ (κ - 2) := Finset.sum_le_sum hfiber
    _ = (C₁ * z) ^ 2 * ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (κ - 2) := by rw [← Finset.mul_sum]
    _ ≤ (C₁ * z) ^ 2 * (B ^ (κ - 1) * (1 + Real.log (C₁ * z))) :=
        mul_le_mul_of_nonneg_left hsum_h (sq_nonneg _)
    _ = C₁ ^ (κ + 1) * z ^ (κ + α - α * κ + 1) * (1 + Real.log (C₁ * z)) := by
        rw [← mul_assoc, hpow_simp]

/-- Asymptotic $z^{o(1)}$ form of the shifted-prime gcd sum bound (Lemma 3.5): for
fixed $0 < \alpha \le 1$, $1 \le C_1$, $\kappa \ge 1$, and any $\varepsilon > 0$, there exists
$Z_0 \ge 2$ such that for every $z \ge Z_0$ and every sieving prime set `L` satisfying
`IsSievingPrimeSet g α C₁ z u₀ L`,
$$D_\kappa(L) \le z^{\kappa + \alpha - \alpha \kappa + 1 + \varepsilon}.$$ -/
theorem sumGcdPow_eventually_le {α C₁ κ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hC₁ : 1 ≤ C₁) (hκ : 1 ≤ κ) (hε : 0 < ε) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ (z : ℝ), Z₀ ≤ z → ∀ (g u₀ : ℕ) (L : Finset ℕ),
      IsSievingPrimeSet g α C₁ z u₀ L →
        sumGcdPow L κ ≤ z ^ (κ + α - α * κ + 1 + ε) := by
  have hC₁_pos : 0 < C₁ := by linarith
  have ht_log : Filter.Tendsto (fun z : ℝ ↦ Real.log z / z ^ ε) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have ht_const : Filter.Tendsto (fun z : ℝ ↦ (1 + Real.log C₁) / z ^ ε) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hε)
  have ht_all : Filter.Tendsto
      (fun z : ℝ ↦ C₁ ^ (κ + 1) * ((1 + Real.log C₁) / z ^ ε + Real.log z / z ^ ε))
      Filter.atTop (nhds 0) := by
    simpa using (ht_const.add ht_log).const_mul (C₁ ^ (κ + 1))
  have hev : ∀ᶠ z : ℝ in Filter.atTop,
      2 ≤ z ∧ C₁ ^ (κ + 1) * ((1 + Real.log C₁) / z ^ ε + Real.log z / z ^ ε) ≤ 1 :=
    (Filter.eventually_ge_atTop (2 : ℝ)).and (ht_all.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 2 Z₀, le_max_left _ _, fun z hz g u₀ L hL ↦ ?_⟩
  obtain ⟨hz2, hle1⟩ := hZ₀ z (le_trans (le_max_right _ _) hz)
  have hz_pos : 0 < z := by linarith
  have hzε_pos : 0 < z ^ ε := Real.rpow_pos_of_pos hz_pos ε
  have hfactor : C₁ ^ (κ + 1) * (1 + Real.log (C₁ * z)) ≤ z ^ ε := by
    rw [Real.log_mul hC₁_pos.ne' hz_pos.ne']
    have heq : C₁ ^ (κ + 1) * ((1 + Real.log C₁) / z ^ ε + Real.log z / z ^ ε) =
        C₁ ^ (κ + 1) * (1 + (Real.log C₁ + Real.log z)) / z ^ ε := by ring
    rw [heq] at hle1
    exact (div_le_one hzε_pos).mp hle1
  calc sumGcdPow L κ
      ≤ C₁ ^ (κ + 1) * z ^ (κ + α - α * κ + 1) * (1 + Real.log (C₁ * z)) :=
        sumGcdPow_le hL hα0 hα1 hC₁ hz2 hκ
    _ = z ^ (κ + α - α * κ + 1) * (C₁ ^ (κ + 1) * (1 + Real.log (C₁ * z))) := by ring
    _ ≤ z ^ (κ + α - α * κ + 1) * z ^ ε :=
        mul_le_mul_of_nonneg_left hfactor (Real.rpow_nonneg hz_pos.le _)
    _ = z ^ (κ + α - α * κ + 1 + ε) := (Real.rpow_add hz_pos _ _).symm

end Papers.arxiv_2102_01949

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Winterhof, Zibi Xiao, "Binary
   Sequences Derived From Differences of Consecutive Primitive Roots", arXiv:2105.08003,
   https://arxiv.org/abs/2105.08003, DOI: https://doi.org/10.1109/tit.2021.3088143. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08003.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Totient Asymptotics, Divisor Growth, and Euler Products for Primitive-Root Densities

This module establishes the arithmetic and analytic estimates on $\tau(p - 1)$, $\varphi(p - 1)$,
the period $T = \varphi(p - 1) - 1$, and the primitive-root density $\eta(p) = \varphi(p - 1) / p$
used in the balance and pattern-distribution theory of the binary difference-parity sequence:

* Wigert-type sub-polynomial divisor growth bounds $\tau(n) \le n^{C / \log \log n}$ for
  $n \ge 16$ and $\tau(p - 1) \le p^{C / \log \log p}$ eventually for primes $p$;
* Fermat prime and safe prime characterizations of large $\varphi(p - 1)$ and the corresponding
  quadratic non-residue descriptions of primitive roots modulo $p$;
* Hardy--Wright lower bounds $\varphi(n) \ge c n / \log \log n$, prime corollaries for
  $\varphi(p - 1)$ and $T = \varphi(p - 1) - 1$, divergence $T \to \infty$, primorial optimality,
  and infinitely many primes $p$ with $\eta(p) < \varepsilon$ via Dirichlet's theorem on primes in
  arithmetic progressions;
* Euler product evaluations $\prod_r (1 - r^{-2}) = 6 / \pi^2$,
  $(2 / 3) \prod_r (1 - r^{-2}) = 4 / \pi^2$, and
  $(1 / 2) \prod_{r > 2} (1 - r^{-2}) = 4 / \pi^2$, together with sharp three-decimal enclosures
  for the typical balance densities $1 / (2 - 4 / \pi^2)$ and $(1 - 4 / \pi^2) / (2 - 4 / \pi^2)$.

All proofs in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08003.exists_card_divisors_rpow_log_log_bound`,
  `Papers.arxiv_2105_08003.exists_card_divisors_sub_one_rpow_log_log_bound`:
  divisor growth bounds $\tau(n) \le n^{C / \log \log n}$ and
  $\tau(p - 1) \le p^{C / \log \log p}$.
* `Papers.arxiv_2105_08003.two_mul_totient_sub_one_le`,
  `Papers.arxiv_2105_08003.totient_sub_one_eq_div_two_iff`,
  `Papers.arxiv_2105_08003.isPrimitiveRoot_iff_not_isSquare_of_fermat_prime`,
  `Papers.arxiv_2105_08003.totient_sub_one_eq_of_safe_prime`,
  `Papers.arxiv_2105_08003.isPrimitiveRoot_iff_of_safe_prime`:
  upper bound $2\varphi(p - 1) \le p - 1$ and exact characterizations for Fermat and safe primes.
* `Papers.arxiv_2105_08003.exists_totient_ge_div_log_log`,
  `Papers.arxiv_2105_08003.exists_totient_sub_one_ge_div_log_log`,
  `Papers.arxiv_2105_08003.exists_primRootPeriod_ge_div_log_log`,
  `Papers.arxiv_2105_08003.tendsto_primRootPeriod_atTop`,
  `Papers.arxiv_2105_08003.exists_frequently_totient_le_div_log_log`,
  `Papers.arxiv_2105_08003.infinite_primes_primRootDensity_lt`:
  Hardy--Wright totient bounds, period divergence, primorial optimality, and arbitrarily small
  primitive-root density for infinitely many primes.
* `Papers.arxiv_2105_08003.tprod_primes_one_sub_inv_sq`,
  `Papers.arxiv_2105_08003.two_div_three_mul_tprod_primes_one_sub_inv_sq`,
  `Papers.arxiv_2105_08003.half_mul_tprod_odd_primes_one_sub_inv_sq`,
  `Papers.arxiv_2105_08003.typical_one_density_bounds`,
  `Papers.arxiv_2105_08003.typical_zero_density_bounds`:
  Euler product identities for $6 / \pi^2$ and $4 / \pi^2$ and numerical enclosures for the
  typical symbol densities.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §1 (pp. 1--2) and §2.1
  (proof of Theorem 1, `(\ref{phi})`, and Remarks 1--3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08003

/-! ### Wigert sub-polynomial divisor growth bounds -/

/-- Wigert-type sub-polynomial upper bound on the divisor-counting function: there exists an
absolute constant `C > 0` such that `τ(n) ≤ n ^ (C / log (log n))` for every integer `n ≥ 16`. -/
theorem exists_card_divisors_rpow_log_log_bound :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 16 ≤ n →
      (n.divisors.card : ℝ) ≤ (n : ℝ) ^ (C / Real.log (Real.log (n : ℝ))) := by
  refine ⟨147, by norm_num, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  set L₁ : ℝ := Real.log (n : ℝ)
  have hL₁_ge : 4 * Real.log 2 ≤ L₁ := by
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [← h16]
    exact Real.log_le_log (by norm_num) hn16
  have hL₁_gt2 : 2 < L₁ := by linarith
  have hL₁_pos : 0 < L₁ := by linarith
  set L₂ : ℝ := Real.log L₁
  have hL₂_ge : Real.log 2 ≤ L₂ := Real.log_le_log two_pos hL₁_gt2.le
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le hlog2_pos hL₂_ge
  set ε : ℝ := 3 * Real.log 2 / L₂
  have hε_pos : 0 < ε := by positivity
  have hε_le3 : ε ≤ 3 := by
    rw [div_le_iff₀ hL₂_pos]
    nlinarith
  set t : ℝ := Real.exp (L₂ / 3)
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_ge1 : 1 ≤ t := Real.one_le_exp (by positivity)
  have ht_cubed : t ^ 3 = L₁ := by
    dsimp [t]
    rw [← Real.exp_nat_mul, show (3 : ℕ) * (L₂ / 3) = L₂ by ring]
    exact Real.exp_log hL₁_pos
  have hL₂_le_3t : L₂ ≤ 3 * t := by
    have hlog_t : Real.log t = L₂ / 3 := Real.log_exp (L₂ / 3)
    have hle := Real.log_le_sub_one_of_pos ht_pos
    linarith
  have h2_inv_ε : (2 : ℝ) ^ (1 / ε) = t := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    dsimp [ε]
    field_simp [hlog2_pos.ne', hL₂_pos.ne']
  set A : ℝ := (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)
  have h2ε_gt1 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε_pos
  have h2ε_le8 : (2 : ℝ) ^ ε ≤ 8 := by
    calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hε_le3
      _ = 8 := by norm_num
  have h2ε_sub : 1 / L₂ ≤ (2 : ℝ) ^ ε - 1 := by
    have hexp : 1 + Real.log 2 * ε ≤ (2 : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos two_pos]
      linarith [Real.add_one_le_exp (Real.log 2 * ε)]
    have hprod : Real.log 2 * ε = 3 * (Real.log 2) ^ 2 / L₂ := by
      dsimp [ε]; ring
    have hnum : (1 : ℝ) ≤ 3 * (Real.log 2) ^ 2 := by nlinarith
    have hdiv : 1 / L₂ ≤ 3 * (Real.log 2) ^ 2 / L₂ :=
      div_le_div_of_nonneg_right hnum hL₂_pos.le
    linarith
  have hA_pos : 0 < A := by
    dsimp [A]
    exact div_pos (by positivity) (sub_pos.mpr h2ε_gt1)
  have hA_le : A ≤ 8 * L₂ := by
    dsimp [A]
    have hsub_pos : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr h2ε_gt1
    rw [div_le_iff₀ hsub_pos]
    calc (2 : ℝ) ^ ε ≤ 8 := h2ε_le8
      _ = 8 * L₂ * (1 / L₂) := by field_simp [hL₂_pos.ne']
      _ ≤ 8 * L₂ * ((2 : ℝ) ^ ε - 1) :=
        mul_le_mul_of_nonneg_left h2ε_sub (by positivity)
  have hlogA_le : Real.log A ≤ 8 * L₂ := by
    linarith [Real.log_le_sub_one_of_pos hA_pos, hA_le]
  have hlogA_nonneg : 0 ≤ Real.log A := by
    refine Real.log_nonneg ?_
    dsimp [A]
    rw [le_div_iff₀ (sub_pos.mpr h2ε_gt1)]
    linarith
  set P : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1
  have hP_le : (P : ℝ) ≤ 2 * t := by
    dsimp [P]
    rw [h2_inv_ε, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le ht_pos.le]
  have hC_bound : Nat.divisorRpowBoundConst ε ≤ (n : ℝ) ^ (144 / L₂) := by
    rw [Nat.divisorRpowBoundConst_def]
    change A ^ P ≤ (n : ℝ) ^ (144 / L₂)
    have hAP : A ^ P = Real.exp ((P : ℝ) * Real.log A) := by
      rw [← Real.exp_log hA_pos, ← Real.exp_nat_mul, Real.log_exp]
    rw [hAP, Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul1 : (P : ℝ) * Real.log A ≤ 16 * t * L₂ := by
      calc (P : ℝ) * Real.log A ≤ (2 * t) * (8 * L₂) :=
            mul_le_mul hP_le hlogA_le hlogA_nonneg (by positivity)
        _ = 16 * t * L₂ := by ring
    have hmul2 : 16 * t * L₂ ^ 2 ≤ 144 * L₁ := by
      have hsq : L₂ ^ 2 ≤ 9 * t ^ 2 := by nlinarith
      calc 16 * t * L₂ ^ 2 ≤ 16 * t * (9 * t ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 144 * t ^ 3 := by ring
        _ = 144 * L₁ := by rw [ht_cubed]
    rw [show L₁ * (144 / L₂) = 144 * L₁ / L₂ by ring, le_div_iff₀ hL₂_pos]
    nlinarith
  have hnε_bound : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (3 / L₂) := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    dsimp [ε]
    exact div_le_div_of_nonneg_right (by linarith) hL₂_pos.le
  calc (n.divisors.card : ℝ)
      ≤ Nat.divisorRpowBoundConst ε * (n : ℝ) ^ ε :=
        Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε_pos n
    _ ≤ (n : ℝ) ^ (144 / L₂) * (n : ℝ) ^ (3 / L₂) :=
        mul_le_mul hC_bound hnε_bound (by positivity) (by positivity)
    _ = (n : ℝ) ^ (147 / L₂) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring

/-- Eventual prime `p - 1` divisor growth bound: there exists `C > 0` such that eventually for
all primes `p`, `τ(p - 1) ≤ p ^ (C / log (log p))`. -/
theorem exists_card_divisors_sub_one_rpow_log_log_bound :
    ∃ C > (0 : ℝ), ∀ᶠ (p : ℕ) in Filter.atTop, p.Prime →
      ((p - 1).divisors.card : ℝ) ≤ (p : ℝ) ^ (C / Real.log (Real.log (p : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_card_divisors_rpow_log_log_bound
  refine ⟨2 * C₀, by positivity, Filter.eventually_atTop.mpr ⟨17, fun p hp17 _ ↦ ?_⟩⟩
  have hp1_ge16 : 16 ≤ p - 1 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by positivity
  have hp1_ge1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ p - 1)
  have hp1_le_p : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
  have hp_le_sq : (p : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : p ≤ (p - 1) ^ 2 := calc
      p ≤ 16 * (p - 1) := by omega
      _ ≤ (p - 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hp1_ge16
    exact_mod_cast hnat
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_p1_gt2 : 2 < Real.log ((p - 1 : ℕ) : ℝ) := by
    have h16 : (16 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp1_ge16
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hge := Real.log_le_log (by norm_num) h16
    linarith [Real.log_two_gt_d9]
  have hll_p1_ge : Real.log 2 ≤ Real.log (Real.log ((p - 1 : ℕ) : ℝ)) :=
    Real.log_le_log two_pos hlog_p1_gt2.le
  have hll_p1_pos : 0 < Real.log (Real.log ((p - 1 : ℕ) : ℝ)) :=
    lt_of_lt_of_le hlog2_pos hll_p1_ge
  have hlog_p_le : Real.log (p : ℝ) ≤ 2 * Real.log ((p - 1 : ℕ) : ℝ) := by
    calc Real.log (p : ℝ) ≤ Real.log (((p - 1 : ℕ) : ℝ) ^ 2) :=
          Real.log_le_log hp_pos hp_le_sq
      _ = 2 * Real.log ((p - 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_p_pos : 0 < Real.log (p : ℝ) :=
    lt_of_lt_of_le (by linarith) (Real.log_le_log hp1_pos hp1_le_p)
  have hll_p_pos : 0 < Real.log (Real.log (p : ℝ)) :=
    lt_of_lt_of_le hll_p1_pos (Real.log_le_log (by linarith) (Real.log_le_log hp1_pos hp1_le_p))
  have hll_p_le : Real.log (Real.log (p : ℝ)) ≤
      2 * Real.log (Real.log ((p - 1 : ℕ) : ℝ)) := by
    calc Real.log (Real.log (p : ℝ))
        ≤ Real.log (2 * Real.log ((p - 1 : ℕ) : ℝ)) :=
          Real.log_le_log hlog_p_pos hlog_p_le
      _ = Real.log 2 + Real.log (Real.log ((p - 1 : ℕ) : ℝ)) :=
          Real.log_mul two_pos.ne' (by linarith)
      _ ≤ 2 * Real.log (Real.log ((p - 1 : ℕ) : ℝ)) := by linarith
  have hexp_le : C₀ / Real.log (Real.log ((p - 1 : ℕ) : ℝ)) ≤
      2 * C₀ / Real.log (Real.log (p : ℝ)) := by
    rw [div_le_div_iff₀ hll_p1_pos hll_p_pos]
    nlinarith
  calc ((p - 1).divisors.card : ℝ)
      ≤ ((p - 1 : ℕ) : ℝ) ^ (C₀ / Real.log (Real.log ((p - 1 : ℕ) : ℝ))) :=
        hC₀ (p - 1) hp1_ge16
    _ ≤ ((p - 1 : ℕ) : ℝ) ^ (2 * C₀ / Real.log (Real.log (p : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hp1_ge1 hexp_le
    _ ≤ (p : ℝ) ^ (2 * C₀ / Real.log (Real.log (p : ℝ))) :=
        Real.rpow_le_rpow hp1_pos.le hp1_le_p (by positivity)

/-! ### Fermat primes, safe primes, and Remark 1 -/

/-- For any odd prime `p ≥ 3`, `2 * φ(p - 1) ≤ p - 1`. -/
theorem two_mul_totient_sub_one_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    2 * Nat.totient (p - 1) ≤ p - 1 := by
  have h := totient_sub_one_le_div_two hp3
  omega

private lemma eq_two_pow_of_forall_prime_dvd {n : ℕ} (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q = 2) :
    ∃ s : ℕ, n = 2 ^ s := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨0, rfl⟩
    · have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1
      have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin_eq : n.minFac = 2 := h n.minFac hmin_prime hmin_dvd
      rw [hmin_eq] at hmin_dvd
      rcases hmin_dvd with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := by omega
      have hm_lt : m < 2 * m := by omega
      obtain ⟨s, rfl⟩ := ih m hm_lt hm0 (fun q hq hqm ↦ h q hq (dvd_mul_of_dvd_right hqm 2))
      exact ⟨s + 1, by ring⟩

/-- For an odd prime `p ≥ 3`, `φ(p - 1) = (p - 1) / 2` holds if and only if `p` is a Fermat
prime `p = 2 ^ s + 1` with `s ≥ 1`. -/
theorem totient_sub_one_eq_div_two_iff {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    Nat.totient (p - 1) = (p - 1) / 2 ↔ ∃ s ≥ 1, p = 2 ^ s + 1 := by
  constructor
  · intro heq
    have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨m, rfl⟩ := hp_odd
    have hm1 : 1 ≤ m := by omega
    have hsub : (Finset.range (2 * m)).filter (2 * m).Coprime ⊆
        (Finset.range m).image (fun k ↦ 2 * k + 1) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rcases hx with ⟨hx_lt, hx_cop⟩
      have hx_odd : x % 2 = 1 := by
        by_contra h
        have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
        have h2 : 2 ∣ Nat.gcd (2 * m) x := Nat.dvd_gcd (dvd_mul_right 2 m) h2x
        rw [hx_cop.gcd_eq_one] at h2
        omega
      exact Finset.mem_image.mpr ⟨x / 2, Finset.mem_range.mpr (by omega), by omega⟩
    have hcard_rhs : ((Finset.range m).image (fun k ↦ 2 * k + 1)).card = m := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
    have hcard_lhs : ((Finset.range (2 * m)).filter (2 * m).Coprime).card = m := by
      rw [← Nat.totient_eq_card_coprime]
      change Nat.totient (2 * m + 1 - 1) = m
      rw [heq]
      omega
    have hset_eq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lhs, hcard_rhs])
    obtain ⟨s, hs_eq⟩ := eq_two_pow_of_forall_prime_dvd (n := 2 * m) (by omega) (fun q hq hqd ↦ by
      by_contra hq2
      obtain ⟨k, rfl⟩ := hq.odd_of_ne_two hq2
      have hle : 2 * k + 1 ≤ 2 * m := Nat.le_of_dvd (by omega) hqd
      have hmem_img : 2 * k + 1 ∈ (Finset.range m).image (fun j ↦ 2 * j + 1) :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      rw [← hset_eq, Finset.mem_filter] at hmem_img
      have hcop := hmem_img.2
      have hdvd1 : 2 * k + 1 ∣ (2 * m).gcd (2 * k + 1) := Nat.dvd_gcd hqd dvd_rfl
      rw [hcop.gcd_eq_one] at hdvd1
      have := hq.two_le
      have := Nat.le_of_dvd one_pos hdvd1
      omega)
    have hs1 : 1 ≤ s := by
      rcases eq_or_ne s 0 with rfl | hs0
      · simp at hs_eq
      · omega
    exact ⟨s, hs1, by omega⟩
  · rintro ⟨s, hs1, rfl⟩
    rw [Nat.add_sub_cancel, Nat.totient_prime_pow Nat.prime_two (by omega)]
    have hpow : 2 ^ s = 2 ^ (s - 1) * 2 := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    omega

/-- For an odd Fermat prime `p = 2 ^ s + 1` (`s ≥ 1`), a nonzero residue `x : ZMod p` is a
primitive root modulo `p` if and only if `x` is a quadratic non-residue (`¬ IsSquare x`). -/
theorem isPrimitiveRoot_iff_not_isSquare_of_fermat_prime {p s : ℕ} [Fact p.Prime]
    (hs : 1 ≤ s) (hp : p = 2 ^ s + 1) {x : ZMod p} (hx : x ≠ 0) :
    IsPrimitiveRoot x (p - 1) ↔ ¬ IsSquare x := by
  have hp_ge3 : 3 ≤ p := by
    have : 2 ≤ 2 ^ s := Nat.le_self_pow (by omega) 2
    omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hp_sub : p - 1 = 2 ^ s := by omega
  have hp_div : Fintype.card (ZMod p) / 2 = 2 ^ (s - 1) := by
    rw [ZMod.card, hp]
    have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = 1 + (s - 1) by omega, pow_add, pow_one]
    omega
  rw [FiniteField.isSquare_iff hchar hx, hp_div, hp_sub]
  constructor
  · intro hprim hpow
    have hdvd := hprim.dvd_of_pow_eq_one (2 ^ (s - 1)) hpow
    have hle := Nat.le_of_dvd (by positivity) hdvd
    have hlt : 2 ^ (s - 1) < 2 ^ s :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · intro hpow_ne
    have hfermat : x ^ (2 ^ s) = 1 := hp_sub ▸ ZMod.pow_card_sub_one_eq_one hx
    have hord_dvd : orderOf x ∣ 2 ^ s := orderOf_dvd_iff_pow_eq_one.mpr hfermat
    obtain ⟨k, hk_le, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
    rw [IsPrimitiveRoot.iff_orderOf]
    rcases eq_or_lt_of_le hk_le with rfl | hk_lt
    · exact hord_eq
    · exfalso
      have hdvd_prev : orderOf x ∣ 2 ^ (s - 1) := by
        rw [hord_eq]
        exact Nat.pow_dvd_pow 2 (by omega)
      exact hpow_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd_prev)

/-- For any safe prime `p ≥ 7` (meaning `((p - 1) / 2).Prime`), `φ(p - 1) = (p - 3) / 2`. -/
theorem totient_sub_one_eq_of_safe_prime {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hq : ((p - 1) / 2).Prime) :
    Nat.totient (p - 1) = (p - 3) / 2 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  set q := (p - 1) / 2
  have hp1 : p - 1 = 2 * q := by
    obtain ⟨m, hm⟩ := hp_odd
    omega
  have hq3 : 3 ≤ q := by omega
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (hq.odd_of_ne_two (by omega))
  rw [hp1, Nat.totient_mul hcop, Nat.totient_two, one_mul, Nat.totient_prime hq]
  omega

/-- For any safe prime `p ≥ 7` (`((p - 1) / 2).Prime`), a nonzero residue `x : ZMod p` is a
primitive root modulo `p` if and only if `x` is a quadratic non-residue different from `-1`. -/
theorem isPrimitiveRoot_iff_of_safe_prime {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hq : ((p - 1) / 2).Prime) {x : ZMod p} (hx : x ≠ 0) :
    IsPrimitiveRoot x (p - 1) ↔ ¬ IsSquare x ∧ x ≠ -1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  set q := (p - 1) / 2
  have hp1 : p - 1 = 2 * q := by
    obtain ⟨m, hm⟩ := hp_odd
    omega
  have hq3 : 3 ≤ q := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hp_div : Fintype.card (ZMod p) / 2 = q := by
    rw [ZMod.card]
    dsimp [q]
    obtain ⟨m, hm⟩ := hp_odd
    omega
  rw [FiniteField.isSquare_iff hchar hx, hp_div]
  constructor
  · intro hprim
    refine ⟨fun hpow ↦ ?_, fun hneg ↦ ?_⟩
    · have hle := Nat.le_of_dvd (by omega) (hprim.dvd_of_pow_eq_one q hpow)
      omega
    · subst hneg
      have hle := Nat.le_of_dvd two_pos (hprim.dvd_of_pow_eq_one 2 (by norm_num))
      omega
  · rintro ⟨hq_ne, hneg_ne⟩
    have hx1 : x ≠ 1 := fun h1 ↦ by
      subst h1
      exact hq_ne (one_pow q)
    have hsq_ne : x ^ 2 ≠ 1 := fun hsq ↦ by
      rcases sq_eq_one_iff.mp hsq with h1 | hneg
      · exact hx1 h1
      · exact hneg_ne hneg
    have hfermat : x ^ (2 * q) = 1 := hp1 ▸ ZMod.pow_card_sub_one_eq_one hx
    have hd_dvd : orderOf x ∣ 2 * q := orderOf_dvd_iff_pow_eq_one.mpr hfermat
    have hq_dvd : q ∣ orderOf x := by
      by_contra hndvd
      have hcop_qd : q.Coprime (orderOf x) := hq.coprime_iff_not_dvd.mpr hndvd
      have hd2 : orderOf x ∣ 2 :=
        hcop_qd.symm.dvd_of_dvd_mul_right (mul_comm 2 q ▸ hd_dvd)
      exact hsq_ne (orderOf_dvd_iff_pow_eq_one.mp hd2)
    have h2_dvd : 2 ∣ orderOf x := by
      by_contra hndvd
      have hcop_2d : Nat.Coprime 2 (orderOf x) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr hndvd
      have hdq : orderOf x ∣ q := hcop_2d.symm.dvd_of_dvd_mul_left hd_dvd
      exact hq_ne (orderOf_dvd_iff_pow_eq_one.mp hdq)
    have hcop_2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (hq.odd_of_ne_two (by omega))
    have hmul_dvd : 2 * q ∣ orderOf x := hcop_2q.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd
    rw [IsPrimitiveRoot.iff_orderOf, hp1]
    exact Nat.dvd_antisymm hd_dvd hmul_dvd

/-! ### Hardy--Wright totient lower bound, optimality, and small primitive-root density -/

private lemma log_log_three_ge_inv_twelve : (1 / 12 : ℝ) ≤ Real.log (Real.log 3) := by
  have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have h11_10 : (1 / 11 : ℝ) ≤ Real.log (11 / 10 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := 10 / 11) (by norm_num)
    have hinv : Real.log (10 / 11 : ℝ) = -Real.log (11 / 10 : ℝ) := by
      rw [show (10 / 11 : ℝ) = (11 / 10 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hlog3 : (12 / 11 : ℝ) ≤ Real.log 3 := by
    have hlt : (11 / 10 : ℝ) * Real.exp 1 < 3 := by linarith
    have hlog := Real.log_le_log (by positivity) hlt.le
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hlog
    linarith
  have h12_11 : (1 / 12 : ℝ) ≤ Real.log (12 / 11 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := 11 / 12) (by norm_num)
    have hinv : Real.log (11 / 12 : ℝ) = -Real.log (12 / 11 : ℝ) := by
      rw [show (11 / 12 : ℝ) = (12 / 11 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  exact h12_11.trans (Real.log_le_log (by norm_num) hlog3)

private lemma sum_Icc_two_inv_pred_sub_inv_le_one (n : ℕ) :
    ∑ q ∈ Finset.Icc 2 n, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) ≤ 1 := by
  have hsub : Finset.Icc 2 n ⊆ (Finset.range n).map ⟨(· + 2), add_left_injective 2⟩ := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq2, hqn⟩
    exact Finset.mem_map.mpr ⟨q - 2, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
  have h1 : ∑ q ∈ Finset.Icc 2 n, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) ≤
      ∑ k ∈ Finset.range n, (1 / (((k + 2 : ℕ) : ℝ) - 1) - 1 / ((k + 2 : ℕ) : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦ ?_).trans_eq
      (Finset.sum_map _ _ (fun q : ℕ ↦ 1 / ((q : ℝ) - 1) - 1 / (q : ℝ)))
    rcases Finset.mem_map.mp hq with ⟨k, _, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk]
    have hq_real : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have htele : ∑ k ∈ Finset.range n,
      (1 / (((k + 2 : ℕ) : ℝ) - 1) - 1 / ((k + 2 : ℕ) : ℝ)) =
      1 / ((0 + 1 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
    have hcongr : ∀ k : ℕ, 1 / (((k + 2 : ℕ) : ℝ) - 1) - 1 / ((k + 2 : ℕ) : ℝ) =
        1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ) := fun k ↦ by
      push_cast; ring_nf
    simp_rw [hcongr]
    exact Finset.sum_range_sub' (fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)) n
  rw [htele] at h1
  simp only [zero_add, Nat.cast_one, div_one] at h1
  have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- Hardy--Wright lower bound on Euler's totient function: there exists an absolute constant
`c > 0` such that `c * n / log (log n) ≤ φ(n)` for every integer `n ≥ 3`. -/
theorem exists_totient_ge_div_log_log :
    ∃ c > 0, ∀ n : ℕ, 3 ≤ n →
      c * (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (Nat.totient n : ℝ) := by
  refine ⟨Real.exp (-10), Real.exp_pos (-10), fun n hn3 ↦ ?_⟩
  rcases lt_or_ge n 8 with hn8 | hn8
  · have hll3 : (1 / 12 : ℝ) ≤ Real.log (Real.log 3) := log_log_three_ge_inv_twelve
    have hlln : (1 / 12 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      exact hll3.trans (Real.log_le_log hlog3_pos
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn3)))
    have hexp10 : (1024 : ℝ) ≤ Real.exp 10 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      calc (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_neg : Real.exp (-10) ≤ 1 / 1024 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp10
    have hn_le7 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
    have htot_ge1 : (1 : ℝ) ≤ (Nat.totient n : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    rw [div_le_iff₀ hlln_pos]
    calc Real.exp (-10) * (n : ℝ) ≤ (1 / 1024) * 7 :=
          mul_le_mul hexp_neg hn_le7 (by positivity) (by norm_num)
      _ ≤ 1 * (1 / 12) := by norm_num
      _ ≤ (Nat.totient n : ℝ) * Real.log (Real.log (n : ℝ)) :=
          mul_le_mul htot_ge1 hlln (by norm_num) (by positivity)
  · have hn_ne : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have htot_pos : (0 : ℝ) < (Nat.totient n : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    set z : ℝ := Real.log (n : ℝ)
    have hz_gt2 : 2 < z := by
      have hexp2 : Real.exp 2 < 8 := by
        have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have hlt : Real.exp 2 < (n : ℝ) := lt_of_lt_of_le hexp2 (by exact_mod_cast hn8)
      simpa [z] using Real.log_lt_log (Real.exp_pos 2) hlt
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogz_pos : 0 < Real.log z :=
      lt_trans (by linarith) (Real.log_lt_log two_pos hz_gt2)
    set S₁ := n.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ z)
    set S₂ := n.primeFactors.filter (fun q : ℕ ↦ ¬ (q : ℝ) ≤ z)
    have hsplit : (n : ℝ) / (Nat.totient n : ℝ) =
        (∏ q ∈ S₁, (q : ℝ) / ((q : ℝ) - 1)) * (∏ q ∈ S₂, (q : ℝ) / ((q : ℝ) - 1)) := by
      rw [Nat.div_totient_eq_prod_primeFactors hn_ne,
        ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun q : ℕ ↦ (q : ℝ) ≤ z)]
    have hS₁_bound : (∏ q ∈ S₁, (q : ℝ) / ((q : ℝ) - 1)) ≤ Real.exp 7 * Real.log z := by
      have hterm : ∀ q ∈ S₁, (q : ℝ) / ((q : ℝ) - 1) ≤
          Real.exp ((q : ℝ)⁻¹ + (1 / ((q : ℝ) - 1) - 1 / (q : ℝ))) := by
        intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
        have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        calc (q : ℝ) / ((q : ℝ) - 1) = 1 / ((q : ℝ) - 1) + 1 := by
              field_simp [hq1_pos.ne']; ring
          _ ≤ Real.exp (1 / ((q : ℝ) - 1)) := Real.add_one_le_exp _
          _ = Real.exp ((q : ℝ)⁻¹ + (1 / ((q : ℝ) - 1) - 1 / (q : ℝ))) := by
              congr 1; rw [one_div]; ring
      have hS₁_sub_primes : S₁ ⊆ Nat.primesLE ⌊z⌋₊ := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hpf, hqz⟩
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith)).mpr hqz,
          Nat.prime_of_mem_primeFactors hpf⟩
      have hS₁_sub_Icc : S₁ ⊆ Finset.Icc 2 n := by
        intro q hq
        have hpf := (Finset.mem_filter.mp hq).1
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).two_le,
          Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpf)⟩
      have hsum1 : ∑ q ∈ S₁, (q : ℝ)⁻¹ ≤ Real.log (Real.log z) + 6 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub_primes fun _ _ _ ↦ by positivity).trans
          (Nat.sum_primesLE_floor_inv_le hz_gt2.le)
      have hsum2 : ∑ q ∈ S₁, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub_Icc fun q hq _ ↦ by
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
          exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))).trans
          (sum_Icc_two_inv_pred_sub_inv_le_one n)
      calc ∏ q ∈ S₁, (q : ℝ) / ((q : ℝ) - 1)
          ≤ ∏ q ∈ S₁, Real.exp ((q : ℝ)⁻¹ + (1 / ((q : ℝ) - 1) - 1 / (q : ℝ))) :=
            Finset.prod_le_prod₀ (fun q hq ↦ by
              have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
              have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
              exact div_nonneg (by positivity) (by linarith)) hterm
        _ = Real.exp ((∑ q ∈ S₁, (q : ℝ)⁻¹) +
              (∑ q ∈ S₁, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)))) := by
            rw [← Real.exp_sum, Finset.sum_add_distrib]
        _ ≤ Real.exp (Real.log (Real.log z) + 7) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 7 * Real.log z := by
            rw [Real.exp_add, Real.exp_log hlogz_pos, mul_comm]
    have hS₂_bound : (∏ q ∈ S₂, (q : ℝ) / ((q : ℝ) - 1)) ≤ Real.exp 3 := by
      have hpow_le : 2 ^ S₂.card ≤ n := by
        calc 2 ^ S₂.card = ∏ _q ∈ S₂, 2 := by rw [Finset.prod_const]
          _ ≤ ∏ q ∈ S₂, q := Finset.prod_le_prod fun q hq ↦
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).two_le
          _ ≤ ∏ q ∈ n.primeFactors, q :=
              Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
                fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le
          _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
      have hcard_log : (S₂.card : ℝ) * Real.log 2 ≤ z := by
        have hlog := Real.log_le_log (by positivity)
          (by exact_mod_cast hpow_le : ((2 ^ S₂.card : ℕ) : ℝ) ≤ (n : ℝ))
        simpa [Real.log_pow, z] using hlog
      have hterm : ∀ q ∈ S₂, (q : ℝ) / ((q : ℝ) - 1) ≤ Real.exp (2 / z) := by
        intro q hq
        have hqz : z < (q : ℝ) := not_le.mp (Finset.mem_filter.mp hq).2
        have hq1_gt : z / 2 < (q : ℝ) - 1 := by linarith
        have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
        have heq_q : (q : ℝ) / ((q : ℝ) - 1) = 1 + 1 / ((q : ℝ) - 1) := by
          field_simp [hq1_pos.ne']; ring
        have hinv_le : 1 / ((q : ℝ) - 1) ≤ 2 / z := by
          rw [div_le_div_iff₀ hq1_pos (by linarith)]
          linarith
        rw [heq_q]
        linarith [Real.add_one_le_exp (2 / z)]
      calc ∏ q ∈ S₂, (q : ℝ) / ((q : ℝ) - 1)
          ≤ ∏ _q ∈ S₂, Real.exp (2 / z) :=
            Finset.prod_le_prod₀ (fun q hq ↦ by
              have hqz : z < (q : ℝ) := not_le.mp (Finset.mem_filter.mp hq).2
              exact div_nonneg (by linarith) (by linarith)) hterm
        _ = Real.exp ((S₂.card : ℝ) * (2 / z)) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ Real.exp 3 := by
            refine Real.exp_le_exp.mpr ?_
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
    have hratio : (n : ℝ) / (Nat.totient n : ℝ) ≤ Real.exp 10 * Real.log z := by
      rw [hsplit]
      calc (∏ q ∈ S₁, (q : ℝ) / ((q : ℝ) - 1)) * (∏ q ∈ S₂, (q : ℝ) / ((q : ℝ) - 1))
          ≤ (Real.exp 7 * Real.log z) * Real.exp 3 :=
            mul_le_mul hS₁_bound hS₂_bound (Finset.prod_nonneg fun q hq ↦ by
              have hqz : z < (q : ℝ) := not_le.mp (Finset.mem_filter.mp hq).2
              exact div_nonneg (by linarith) (by linarith)) (by positivity)
        _ = Real.exp 10 * Real.log z := by
            rw [mul_right_comm, ← Real.exp_add]
            norm_num
    rw [div_le_iff₀ hlogz_pos]
    rw [div_le_iff₀ htot_pos] at hratio
    calc Real.exp (-10) * (n : ℝ)
        ≤ Real.exp (-10) * (Real.exp 10 * Real.log z * (Nat.totient n : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (Real.exp_pos (-10)).le
      _ = (Nat.totient n : ℝ) * Real.log z := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
          norm_num
          ring

/-- Eventual prime `p - 1` totient lower bound: there exists `c > 0` such that eventually for all
primes `p`, `c * p / log (log p) ≤ φ(p - 1)`. -/
theorem exists_totient_sub_one_ge_div_log_log :
    ∃ c > (0 : ℝ), ∀ᶠ (p : ℕ) in Filter.atTop, p.Prime →
      c * (p : ℝ) / Real.log (Real.log (p : ℝ)) ≤ (Nat.totient (p - 1) : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_totient_ge_div_log_log
  refine ⟨c₀ / 2, by positivity, Filter.eventually_atTop.mpr ⟨5, fun p hp5 _ ↦ ?_⟩⟩
  have hp1_ge3 : 3 ≤ p - 1 := by omega
  have h1 := hc₀ (p - 1) hp1_ge3
  have hp1_ge_half : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
    have hnat : p ≤ 2 * (p - 1) := by omega
    have hreal : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hll_p1_pos : 0 < Real.log (Real.log ((p - 1 : ℕ) : ℝ)) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 12)
      (log_log_three_ge_inv_twelve.trans
        (Real.log_le_log hlog3_pos (Real.log_le_log (by norm_num) (by exact_mod_cast hp1_ge3))))
  have hlog_p1_pos : 0 < Real.log ((p - 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) (by exact_mod_cast hp1_ge3))
  have hll_le : Real.log (Real.log ((p - 1 : ℕ) : ℝ)) ≤ Real.log (Real.log (p : ℝ)) :=
    Real.log_le_log hlog_p1_pos
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.sub_le p 1))
  have hll_p_pos : 0 < Real.log (Real.log (p : ℝ)) := lt_of_lt_of_le hll_p1_pos hll_le
  calc (c₀ / 2) * (p : ℝ) / Real.log (Real.log (p : ℝ))
      ≤ c₀ * ((p - 1 : ℕ) : ℝ) / Real.log (Real.log (p : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ hll_p_pos.le
        nlinarith
    _ ≤ c₀ * ((p - 1 : ℕ) : ℝ) / Real.log (Real.log ((p - 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hll_p1_pos hll_le
    _ ≤ (Nat.totient (p - 1) : ℝ) := h1

/-- Eventual lower bound on the period `T = φ(p - 1) - 1`: there exists `c > 0` such that
eventually for all primes `p`, `c * p / log (log p) ≤ primRootPeriod p`. -/
theorem exists_primRootPeriod_ge_div_log_log :
    ∃ c > (0 : ℝ), ∀ᶠ (p : ℕ) in Filter.atTop, p.Prime →
      c * (p : ℝ) / Real.log (Real.log (p : ℝ)) ≤ (primRootPeriod p : ℝ) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_totient_sub_one_ge_div_log_log
  refine ⟨c₁ / 2, by positivity, ?_⟩
  filter_upwards [hc₁, Filter.eventually_ge_atTop 5] with p hp hp5 hprime
  have htot2 : 2 ≤ Nat.totient (p - 1) := two_le_totient_sub_one_of_five_le hp5
  have hper_ge : (Nat.totient (p - 1) : ℝ) / 2 ≤ (primRootPeriod p : ℝ) := by
    rw [primRootPeriod_def]
    have hnat : Nat.totient (p - 1) ≤ 2 * (Nat.totient (p - 1) - 1) := by omega
    have hreal : (Nat.totient (p - 1) : ℝ) ≤ 2 * ((Nat.totient (p - 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hbound := hp hprime
  calc (c₁ / 2) * (p : ℝ) / Real.log (Real.log (p : ℝ))
      = (c₁ * (p : ℝ) / Real.log (Real.log (p : ℝ))) / 2 := by ring
    _ ≤ (Nat.totient (p - 1) : ℝ) / 2 := by linarith
    _ ≤ (primRootPeriod p : ℝ) := hper_ge

/-- Scoped linear order on `Nat.Primes` inherited from `{p : ℕ // p.Prime}`. -/
scoped instance instLinearOrderPrimes : LinearOrder Nat.Primes :=
  inferInstanceAs (LinearOrder {p : ℕ // p.Prime})

/-- As `p → ∞` through `Nat.Primes`, the period `primRootPeriod p = φ(p - 1) - 1` tends to `∞`. -/
theorem tendsto_primRootPeriod_atTop :
    Filter.Tendsto (fun p : Nat.Primes ↦ primRootPeriod (p : ℕ)) Filter.atTop Filter.atTop := by
  obtain ⟨c, hc_pos, h_ev⟩ := exists_primRootPeriod_ge_div_log_log
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h_ev
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set M : ℕ := max (max N₀ 5) (⌈(2 * (B : ℝ) / c) ^ 2⌉₊ + 1)
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes M
  refine ⟨⟨p₀, hp₀_prime⟩, fun p hp_le ↦ ?_⟩
  have hp_ge_M : M ≤ (p : ℕ) := hp₀_ge.trans (show p₀ ≤ (p : ℕ) from hp_le)
  have hp_ge_N₀ : N₀ ≤ (p : ℕ) := (le_max_left _ _).trans ((le_max_left _ _).trans hp_ge_M)
  have hp_ge5 : 5 ≤ (p : ℕ) := (le_max_right _ _).trans ((le_max_left _ _).trans hp_ge_M)
  have hp_gt_sq : (2 * (B : ℝ) / c) ^ 2 < ((p : ℕ) : ℝ) := by
    have hceil : ⌈(2 * (B : ℝ) / c) ^ 2⌉₊ + 1 ≤ (p : ℕ) :=
      (le_max_right _ _).trans hp_ge_M
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hper := hN₀ (p : ℕ) hp_ge_N₀ p.2
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((p : ℕ) : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hlog_le_sqrt : Real.log ((p : ℕ) : ℝ) ≤ 2 * Real.sqrt ((p : ℕ) : ℝ) := by
    have hsq : ((p : ℕ) : ℝ) = (Real.sqrt ((p : ℕ) : ℝ)) ^ 2 :=
      (Real.sq_sqrt hp_pos.le).symm
    conv_lhs => rw [hsq, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hlog_pos : 0 < Real.log ((p : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < (p : ℕ)))
  have hll_pos : 0 < Real.log (Real.log ((p : ℕ) : ℝ)) := by
    have h3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ (p : ℕ))
    linarith [log_log_three_ge_inv_twelve,
      Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) h3)]
  have hll_le : Real.log (Real.log ((p : ℕ) : ℝ)) ≤ 2 * Real.sqrt ((p : ℕ) : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos, hlog_le_sqrt]
  have hsqrt_ge : 2 * (B : ℝ) / c ≤ Real.sqrt ((p : ℕ) : ℝ) := by
    by_cases hB : B = 0
    · subst hB; simp [hsqrt_pos.le]
    · exact (Real.le_sqrt (by positivity) hp_pos.le).mpr hp_gt_sq.le
  have hB_le : (B : ℝ) ≤ (primRootPeriod (p : ℕ) : ℝ) := by
    calc (B : ℝ) = (c / 2) * (2 * (B : ℝ) / c) := by field_simp [hc_pos.ne']
      _ ≤ (c / 2) * Real.sqrt ((p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      _ = c * ((p : ℕ) : ℝ) / (2 * Real.sqrt ((p : ℕ) : ℝ)) := by
          field_simp [hsqrt_pos.ne']
          rw [Real.sq_sqrt hp_pos.le]
      _ ≤ c * ((p : ℕ) : ℝ) / Real.log (Real.log ((p : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hll_pos hll_le
      _ ≤ (primRootPeriod (p : ℕ) : ℝ) := hper
  exact_mod_cast hB_le

private lemma primorial_div_totient_ge {k : ℕ} (hk : 16 ≤ k) :
    Real.exp (EulerProduct.meisselMertensConstant - 15) * Real.log (k : ℝ) ≤
      ((∏ q ∈ Nat.primesLE k, q : ℕ) : ℝ) /
        (Nat.totient (∏ q ∈ Nat.primesLE k, q) : ℝ) := by
  set M : ℕ := ∏ q ∈ Nat.primesLE k, q
  have hM_pos : 0 < M := Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primesLE hq).pos
  have hpf : M.primeFactors = Nat.primesLE k :=
    Nat.primeFactors_prod (fun q hq ↦ Nat.prime_of_mem_primesLE hq)
  rw [Nat.div_totient_eq_prod_primeFactors hM_pos.ne', hpf]
  have hterm : ∀ q ∈ Nat.primesLE k, Real.exp (1 / (q : ℝ)) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
    have h1_sub_pos : 0 < 1 - 1 / (q : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have hexp_neg : 1 - 1 / (q : ℝ) ≤ (Real.exp (1 / (q : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]
    have hinv : Real.exp (1 / (q : ℝ)) ≤ (1 - 1 / (q : ℝ))⁻¹ := by
      have h := one_div_le_one_div_of_le h1_sub_pos hexp_neg
      simpa [one_div] using h
    have heq_q : (1 - 1 / (q : ℝ))⁻¹ = (q : ℝ) / ((q : ℝ) - 1) := by
      field_simp [(by linarith : (q : ℝ) ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]
    exact hinv.trans_eq heq_q
  have hmertens_eq : ∑ q ∈ Nat.primesLE k, (1 / (q : ℝ)) =
      EulerProduct.mertensSecondSum (k : ℝ) := by
    rw [EulerProduct.mertensSecondSum_eq, Nat.floor_natCast]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
  have hlogk_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have h16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num) h16, Real.log_two_gt_d9]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have habs := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hk2
  have herr : 15 / Real.log (k : ℝ) ≤ 15 := by
    rw [div_le_iff₀ hlogk_pos]
    linarith
  have hmertens_ge : Real.log (Real.log (k : ℝ)) +
      (EulerProduct.meisselMertensConstant - 15) ≤ EulerProduct.mertensSecondSum (k : ℝ) := by
    linarith [(abs_le.mp habs).1]
  calc Real.exp (EulerProduct.meisselMertensConstant - 15) * Real.log (k : ℝ)
      = Real.exp (Real.log (Real.log (k : ℝ)) +
          (EulerProduct.meisselMertensConstant - 15)) := by
        rw [Real.exp_add, Real.exp_log hlogk_pos, mul_comm]
    _ ≤ Real.exp (EulerProduct.mertensSecondSum (k : ℝ)) :=
        Real.exp_le_exp.mpr hmertens_ge
    _ = ∏ q ∈ Nat.primesLE k, Real.exp (1 / (q : ℝ)) := by
        rw [← hmertens_eq, Real.exp_sum]
    _ ≤ ∏ q ∈ Nat.primesLE k, (q : ℝ) / ((q : ℝ) - 1) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hterm

/-- Optimality of the Hardy--Wright `n / log (log n)` totient lower bound: there exists `C > 0`
such that `φ(n) ≤ C * n / log (log n)` for infinitely many `n : ℕ`. -/
theorem exists_frequently_totient_le_div_log_log :
    ∃ C > 0, ∃ᶠ n in Filter.atTop,
      (Nat.totient n : ℝ) ≤ C * (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  set B : ℝ := EulerProduct.meisselMertensConstant - 15
  refine ⟨2 * Real.exp (-B), by positivity, Filter.frequently_atTop.mpr fun N₀ ↦ ?_⟩
  obtain ⟨k, hk_ge, hk_prime⟩ := Nat.exists_infinite_primes (max N₀ 16)
  have hk16 : 16 ≤ k := (le_max_right N₀ 16).trans hk_ge
  have hkN₀ : N₀ ≤ k := (le_max_left N₀ 16).trans hk_ge
  set n : ℕ := ∏ q ∈ Nat.primesLE k, q
  have hn_pos : 0 < n := Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primesLE hq).pos
  have hk_mem : k ∈ Nat.primesLE k := Nat.mem_primesLE.mpr ⟨le_rfl, hk_prime⟩
  have hk_le_n : k ≤ n := Nat.le_of_dvd hn_pos (Finset.dvd_prod_of_mem _ hk_mem)
  refine ⟨n, hkN₀.trans hk_le_n, ?_⟩
  have hcard_le : (Nat.primesLE k).card ≤ k := by
    have hsub : Nat.primesLE k ⊆ Finset.Icc 1 k := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hq).one_le, (Nat.mem_primesLE.mp hq).1⟩
    exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
  have hn_le_pow : n ≤ k ^ k := by
    calc n = ∏ q ∈ Nat.primesLE k, q := rfl
      _ ≤ ∏ _q ∈ Nat.primesLE k, k :=
          Finset.prod_le_prod fun q hq ↦ (Nat.mem_primesLE.mp hq).1
      _ = k ^ (Nat.primesLE k).card := Finset.prod_const k
      _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) hcard_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogn_le : Real.log (n : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : Real.log (n : ℝ) ≤ Real.log (((k ^ k : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn_le_pow)
    rw [Nat.cast_pow, Real.log_pow] at h1
    have h2 : Real.log (k : ℝ) ≤ (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hk_pos]
    nlinarith
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hk16.trans hk_le_n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num) hn16, Real.log_two_gt_d9]
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hlln_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.log (k : ℝ) := by
    calc Real.log (Real.log (n : ℝ)) ≤ Real.log ((k : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hlogn_le
      _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
  have htot_pos : (0 : ℝ) < (Nat.totient n : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hn_pos)
  have hprim := primorial_div_totient_ge hk16
  change Real.exp B * Real.log (k : ℝ) ≤ (n : ℝ) / (Nat.totient n : ℝ) at hprim
  rw [le_div_iff₀ htot_pos] at hprim
  rw [le_div_iff₀ hlln_pos]
  calc (Nat.totient n : ℝ) * Real.log (Real.log (n : ℝ))
      ≤ (Nat.totient n : ℝ) * (2 * Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlln_le htot_pos.le
    _ = 2 * Real.exp (-B) * (Real.exp B * Real.log (k : ℝ) * (Nat.totient n : ℝ)) := by
        rw [show 2 * Real.exp (-B) * (Real.exp B * Real.log (k : ℝ) * (Nat.totient n : ℝ)) =
          2 * (Real.exp (-B) * Real.exp B) * Real.log (k : ℝ) * (Nat.totient n : ℝ) by ring,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        ring
    _ ≤ 2 * Real.exp (-B) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hprim (by positivity)

/-- For every `ε > 0`, there are infinitely many primes `p` whose primitive-root density
`η(p) = φ(p - 1) / p` satisfies `primRootDensity p < ε`. -/
theorem infinite_primes_primRootDensity_lt {ε : ℝ} (hε : 0 < ε) :
    {p : ℕ | p.Prime ∧ primRootDensity p < ε}.Infinite := by
  set B : ℝ := EulerProduct.meisselMertensConstant - 15
  set k : ℕ := max 16 (⌊Real.exp (Real.exp (-B) / ε)⌋₊ + 1)
  have hk16 : 16 ≤ k := le_max_left _ _
  have hk_gt : Real.exp (Real.exp (-B) / ε) < (k : ℝ) := by
    have hgt : ⌊Real.exp (Real.exp (-B) / ε)⌋₊ + 1 ≤ k := le_max_right _ _
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
  have hlogk_gt : Real.exp (-B) / ε < Real.log (k : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hk_gt
    rwa [Real.log_exp] at h
  set M : ℕ := ∏ q ∈ Nat.primesLE k, q
  have hM_pos : 0 < M := Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primesLE hq).pos
  have hprim := primorial_div_totient_ge hk16
  change Real.exp B * Real.log (k : ℝ) ≤ (M : ℝ) / (Nat.totient M : ℝ) at hprim
  have hM_tot_lt : (Nat.totient M : ℝ) / (M : ℝ) < ε := by
    have htotM_pos : (0 : ℝ) < (Nat.totient M : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hM_pos)
    have hgt_inv : 1 / ε < (M : ℝ) / (Nat.totient M : ℝ) := by
      calc 1 / ε = Real.exp B * (Real.exp (-B) / ε) := by
            rw [← mul_div_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ < Real.exp B * Real.log (k : ℝ) :=
            mul_lt_mul_of_pos_left hlogk_gt (Real.exp_pos B)
        _ ≤ (M : ℝ) / (Nat.totient M : ℝ) := hprim
    rw [div_lt_div_iff₀ hε htotM_pos] at hgt_inv
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (q := M) (a := 1) hM_pos.ne'
    (Nat.coprime_one_left M)
  refine hinf.mono fun p hp ↦ ?_
  rcases hp with ⟨hp_prime, hp_mod⟩
  refine ⟨hp_prime, ?_⟩
  have hp1_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
  have hM_dvd : M ∣ p - 1 := (Nat.modEq_iff_dvd' hp_prime.one_le).mp hp_mod.symm
  have hpf_sub : M.primeFactors ⊆ (p - 1).primeFactors :=
    Nat.primeFactors_mono hM_dvd hp1_pos.ne'
  have hratio_ge : (M : ℝ) / (Nat.totient M : ℝ) ≤
      ((p - 1 : ℕ) : ℝ) / (Nat.totient (p - 1) : ℝ) := by
    rw [Nat.div_totient_eq_prod_primeFactors hM_pos.ne',
      Nat.div_totient_eq_prod_primeFactors hp1_pos.ne']
    refine Finset.prod_le_prod_of_subset_of_one_le₀ hpf_sub
      (fun q hq ↦ by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
        exact div_nonneg (by linarith) (by linarith))
      (fun q hq _ ↦ by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
        rw [one_le_div (by linarith)]
        linarith)
  have htotM_pos : (0 : ℝ) < (Nat.totient M : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hM_pos)
  have htot_p1_pos : (0 : ℝ) < (Nat.totient (p - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hp1_pos)
  have hfrac_le : (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
      (Nat.totient M : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_div_iff₀ htotM_pos htot_p1_pos] at hratio_ge
    linarith
  have hd_lt : primRootDensity p < (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    rw [primRootDensity_def]
    exact div_lt_div_of_pos_left htot_p1_pos (by positivity)
      (by exact_mod_cast (by omega : p - 1 < p))
  linarith

/-! ### Typical `φ(p - 1)` Euler product and numerical enclosures (Remark 3) -/

private lemma hasProd_primes_one_sub_inv_sq :
    HasProd (fun r : Nat.Primes ↦ (1 - 1 / ((r : ℕ) : ℝ) ^ 2)) (6 / Real.pi ^ 2) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have heuler := riemannZeta_eulerProduct_hasProd hs
  have hzeta : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzeta_ne : riemannZeta 2 ≠ 0 := by
    rw [hzeta]
    exact div_ne_zero (pow_ne_zero 2 hpi_ne) (by norm_num)
  have hinv := heuler.inv₀ hzeta_ne
  let g : Nat.Primes → ℝ := fun r ↦ 1 - 1 / ((r : ℕ) : ℝ) ^ 2
  have hterm : ∀ r : Nat.Primes, ((1 - ((r : ℕ) : ℂ) ^ (-2 : ℂ))⁻¹)⁻¹ = (g r : ℂ) := by
    intro r
    rw [inv_inv]
    have hcpow : ((r : ℕ) : ℂ) ^ (-2 : ℂ) = 1 / ((r : ℕ) : ℂ) ^ 2 := by
      rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg,
        zpow_two, ← sq, one_div]
    rw [hcpow]
    dsimp [g]
    push_cast
    rfl
  have hval : (riemannZeta 2)⁻¹ = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [hzeta, inv_div]
    push_cast
    rfl
  rw [hval] at hinv
  have hre := (Complex.continuous_re.tendsto ((6 / Real.pi ^ 2 : ℝ) : ℂ)).comp hinv
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun s ↦ ?_
  dsimp [Function.comp]
  have hprod : (∏ r ∈ s, ((1 - ((r : ℕ) : ℂ) ^ (-2 : ℂ))⁻¹)⁻¹) =
      ((∏ r ∈ s, g r : ℝ) : ℂ) := by
    rw [Finset.prod_congr rfl (fun r _ ↦ hterm r), Complex.ofReal_prod]
  rw [hprod, Complex.ofReal_re]

/-- Euler product identity `∏_r (1 - 1 / r^2) = 6 / π^2` over all primes `r`. -/
theorem tprod_primes_one_sub_inv_sq :
    (∏' r : Nat.Primes, (1 - 1 / ((r : ℕ) : ℝ) ^ 2)) = 6 / Real.pi ^ 2 :=
  hasProd_primes_one_sub_inv_sq.tprod_eq

/-- Scaled Euler product identity `(2 / 3) * ∏_r (1 - 1 / r^2) = 4 / π^2` over all primes `r`. -/
theorem two_div_three_mul_tprod_primes_one_sub_inv_sq :
    (2 / 3 : ℝ) * (∏' r : Nat.Primes, (1 - 1 / ((r : ℕ) : ℝ) ^ 2)) = 4 / Real.pi ^ 2 := by
  rw [tprod_primes_one_sub_inv_sq]
  ring

/-- Odd-prime Euler product identity `(1 / 2) * ∏_{r > 2} (1 - 1 / r^2) = 4 / π^2`. -/
theorem half_mul_tprod_odd_primes_one_sub_inv_sq :
    (1 / 2 : ℝ) * (∏' r : {r : ℕ // r.Prime ∧ 2 < r}, (1 - 1 / ((r : ℕ) : ℝ) ^ 2)) =
      4 / Real.pi ^ 2 := by
  classical
  let f : Nat.Primes → ℝ := fun r ↦ 1 - 1 / ((r : ℕ) : ℝ) ^ 2
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hf_p₂ : f p₂ = 3 / 4 := by
    dsimp [f, p₂]
    norm_num
  have hhas_odd : HasProd (fun x : {r : Nat.Primes // r ≠ p₂} ↦ f x.1)
      ((6 / Real.pi ^ 2) / (3 / 4)) := by
    let emb : {r : Nat.Primes // r ≠ p₂} ↪ Nat.Primes := Function.Embedding.subtype _
    let liftFinset : Finset {r : Nat.Primes // r ≠ p₂} → Finset Nat.Primes :=
      fun t ↦ insert p₂ (t.map emb)
    have h_atTop : Filter.Tendsto liftFinset Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro S
      refine ⟨S.subtype (fun r ↦ r ≠ p₂), fun t ht r hr ↦ ?_⟩
      dsimp [liftFinset]
      by_cases hr2 : r = p₂
      · exact Finset.mem_insert.mpr (Or.inl hr2)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr
          ⟨⟨r, hr2⟩, ht (Finset.mem_subtype.mpr hr), rfl⟩))
    have h_lim := (hasProd_primes_one_sub_inv_sq.comp h_atTop).div_const (3 / 4)
    refine h_lim.congr fun t ↦ ?_
    dsimp [Function.comp, liftFinset]
    have hnotmem : p₂ ∉ t.map emb := by
      rw [Finset.mem_map]
      rintro ⟨⟨r, hr_ne⟩, _, h_eq⟩
      exact hr_ne h_eq
    rw [Finset.prod_insert hnotmem, Finset.prod_map]
    change (f p₂ * ∏ x ∈ t, f x.1) / (3 / 4) = ∏ x ∈ t, f x.1
    rw [hf_p₂]
    ring
  let e : {r : ℕ // r.Prime ∧ 2 < r} ≃ {r : Nat.Primes // r ≠ p₂} :=
    { toFun := fun r ↦ ⟨⟨r.1, r.2.1⟩, fun h ↦ by
        have hv : r.1 = 2 := congrArg Subtype.val h
        exact absurd hv (by have := r.2.2; omega)⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2, by
        have hge := x.1.2.two_le
        have hne : x.1.1 ≠ 2 := fun h ↦ x.2 (Subtype.ext h)
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htprod : (∏' r : {r : ℕ // r.Prime ∧ 2 < r}, (1 - 1 / ((r : ℕ) : ℝ) ^ 2)) =
      (6 / Real.pi ^ 2) / (3 / 4) := by
    calc (∏' r : {r : ℕ // r.Prime ∧ 2 < r}, (1 - 1 / ((r : ℕ) : ℝ) ^ 2))
        = ∏' r : {r : ℕ // r.Prime ∧ 2 < r}, f (e r).1 := rfl
      _ = ∏' x : {r : Nat.Primes // r ≠ p₂}, f x.1 :=
          e.tprod_eq (fun x : {r : Nat.Primes // r ≠ p₂} ↦ f x.1)
      _ = (6 / Real.pi ^ 2) / (3 / 4) := hhas_odd.tprod_eq
  rw [htprod]
  ring

/-- Three-decimal numerical enclosure `0.627 < 1 / (2 - 4 / π^2) < 0.628` for the typical density
of `1`s in `primRootDiffSeq p`. -/
theorem typical_one_density_bounds :
    (0.627 : ℝ) < 1 / (2 - 4 / Real.pi ^ 2) ∧ 1 / (2 - 4 / Real.pi ^ 2) < 0.628 := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq_gt : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := sq_lt_sq' (by linarith) hpi_gt
  have hsq_lt : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hpi_lt
  have hsq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
  have hden_pos : 0 < 2 - 4 / Real.pi ^ 2 := by
    rw [sub_pos, div_lt_iff₀ hsq_pos]
    nlinarith
  constructor
  · rw [lt_div_iff₀ hden_pos]
    have h1 : 4 / (3.1416 : ℝ) ^ 2 < 4 / Real.pi ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) hsq_pos hsq_lt
    linarith
  · rw [div_lt_iff₀ hden_pos]
    have h1 : 4 / Real.pi ^ 2 < 4 / (3.1415 : ℝ) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq_gt
    linarith

/-- Three-decimal numerical enclosure `0.372 < (1 - 4 / π^2) / (2 - 4 / π^2) < 0.373` for the
typical density of `0`s in `primRootDiffSeq p`. -/
theorem typical_zero_density_bounds :
    (0.372 : ℝ) < (1 - 4 / Real.pi ^ 2) / (2 - 4 / Real.pi ^ 2) ∧
      (1 - 4 / Real.pi ^ 2) / (2 - 4 / Real.pi ^ 2) < 0.373 := by
  obtain ⟨h1, h2⟩ := typical_one_density_bounds
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hden_pos : 0 < 2 - 4 / Real.pi ^ 2 := by
    rw [sub_pos, div_lt_iff₀ hsq_pos]
    nlinarith [sq_lt_sq' (by linarith : -Real.pi < 3.1415) hpi_gt]
  have hsum : (1 - 4 / Real.pi ^ 2) / (2 - 4 / Real.pi ^ 2) =
      1 - 1 / (2 - 4 / Real.pi ^ 2) := by
    rw [eq_sub_iff_add_eq, ← add_div,
      show 1 - 4 / Real.pi ^ 2 + 1 = 2 - 4 / Real.pi ^ 2 by ring, div_self hden_pos.ne']
  rw [hsum]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2105_08003

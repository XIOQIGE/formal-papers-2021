/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Farmer, "Strong multiplicity one
   for the Selberg class", arXiv:2101.02771, https://arxiv.org/abs/2101.02771, DOI:
   https://doi.org/10.1112/mtk.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02771.EulerProductBounds
public import TauCeti.Analysis.Analytic.Order

import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Analysis.Contour.Argument.Principle

/-!
# Analytic Continuation and Off-Line Zero/Pole Agreement

Analytic continuation of $-F'/F + G'/G$ across $\mathrm{Re}(s) > 1/2$ and equality of pole
orders and off-line zero multiplicities for Selberg-class $L$-functions agreeing outside a thin
prime set in Michael Farmer, *"Strong multiplicity one for the Selberg class"*
(`arXiv:2101.02771`, Section 2), proved under standard Lean axioms:

1. **Difference of generalized von Mangoldt functions** (`vonMangoldtDiff`, `vonMangoldtDiff_def`):
   $\Lambda_F(n) - \Lambda_G(n) = (b_F(n) - b_G(n)) \Lambda(n)$.
2. **Absolute convergence on $\mathrm{Re}(s) > 1/2$** (`lSeriesSummable_vonMangoldtDiff`,
   `differentiableOn_LSeries_vonMangoldtDiff`): decomposition into primes in $E$, prime squares,
   and higher prime powers yielding holomorphy of $L(\Lambda_F - \Lambda_G, s)$ on
   $\mathrm{Re}(s) > 1/2$ (`line 161`).
3. **Off-line zero and pole-order agreement**
   (`poleOrder_and_analyticOrderNatAt_xiFunction_eq`): equality of pole orders at $s = 1$ and
   equality of zero multiplicities of $\xi_F$ and $\xi_G$ for all $\rho \notin \{0, 1\}$ with
   $\mathrm{Re}(\rho) \ne 1/2$.

## Main declarations

- `Papers.«arxiv-2101.02771».vonMangoldtDiff`, `vonMangoldtDiff_def`
- `Papers.«arxiv-2101.02771».lSeriesSummable_vonMangoldtDiff`
- `Papers.«arxiv-2101.02771».differentiableOn_LSeries_vonMangoldtDiff`
- `Papers.«arxiv-2101.02771».poleOrder_and_analyticOrderNatAt_xiFunction_eq`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 2 (`\label{background material}`, `lines 144–161`):
    `vonMangoldtDiff`, `lSeriesSummable_vonMangoldtDiff`,
    `differentiableOn_LSeries_vonMangoldtDiff`,
    `poleOrder_and_analyticOrderNatAt_xiFunction_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass
open scoped BigOperators

noncomputable section

/-! ### Analytic Continuation and Off-Line Zero/Pole Agreement (`lines 144–161`) -/

/-- Difference $\Lambda_F(n) - \Lambda_G(n) = (b_F(n) - b_G(n)) \Lambda(n)$ of generalized
von Mangoldt coefficients. -/
@[expose] def vonMangoldtDiff (F G : SelbergLFunction) (n : ℕ) : ℂ :=
  F.genVonMangoldt n - G.genVonMangoldt n

/-- Definitional expansion of `vonMangoldtDiff F G n`. -/
theorem vonMangoldtDiff_def (F G : SelbergLFunction) (n : ℕ) :
    vonMangoldtDiff F G n = F.genVonMangoldt n - G.genVonMangoldt n := rfl

/-- Summability of $p^{-\alpha}$ over primes $p \in E$ for a thin prime set $E$ of saving
$\delta$ whenever $\alpha > \max(0, 1/2 - \delta)$. -/
theorem summable_thin_prime_rpow {E : Set ℕ} {δ : ℝ} (hE : IsThinPrimeSet E δ)
    {α : ℝ} (hα_pos : 0 < α) (hα : 1 / 2 - δ < α) :
    Summable ({n : ℕ | n.Prime ∧ n ∈ E}.indicator fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
  classical
  rcases hE with ⟨hδ, C_E, hCE⟩
  have hCE' : ∀ x : ℝ, 1 ≤ x → (primeSetCount E x : ℝ) ≤ max C_E 0 * x ^ (1 / 2 - δ) :=
    fun x hx ↦ (hCE x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
  let shell : ℕ → ℕ → ℝ := fun j n ↦
    if n.Prime ∧ n ∈ E ∧ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) then (2 : ℝ) ^ ((j : ℝ) * (-α)) else 0
  have hshell_nn : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry shell p := fun p ↦ by
    dsimp only [Function.uncurry, shell]; split_ifs <;> positivity
  have hshell_row : ∀ j : ℕ, Summable fun n : ℕ ↦ shell j n := fun j ↦
    summable_of_ne_finset_zero (s := Finset.Icc 1 (2 ^ (j + 1))) fun n hn ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn; dsimp only [shell]; split_ifs with h
      · have := h.1.pos; omega
      · rfl
  let r : ℝ := (2 : ℝ) ^ (1 / 2 - δ - α)
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_geom : ℝ := max C_E 0 * (2 : ℝ) ^ (1 / 2 - δ)
  have hshell_col : Summable fun j : ℕ ↦ ∑' n : ℕ, shell j n := by
    refine ((summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hr_lt).mul_left
      C_geom).of_nonneg_of_le (fun j ↦ tsum_nonneg fun n ↦ hshell_nn (j, n)) fun j ↦ ?_
    rw [tsum_eq_sum (s := Finset.Icc 1 (2 ^ (j + 1))) fun n hn ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn; dsimp only [shell]; split_ifs with h
      · have := h.1.pos; omega
      · rfl]
    have hsum_le : ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)), shell j n ≤
        (primeSetCount E ((2 ^ (j + 1) : ℕ) : ℝ) : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (-α)) := by
      refine (Finset.sum_le_sum (f := shell j)
        (g := fun n ↦ if n.Prime ∧ n ∈ E then (2 : ℝ) ^ ((j : ℝ) * (-α)) else 0)
        fun n _ ↦ ?_).trans_eq ?_
      · dsimp only [shell]
        by_cases h1 : n.Prime ∧ n ∈ E ∧ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, h1.2.1⟩ h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]; split_ifs <;> positivity
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, primeSetCount_def,
          Nat.floor_natCast]
    have hpow1 : (1 : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow (j + 1) 2 zero_lt_two
    refine hsum_le.trans ((mul_le_mul_of_nonneg_right (hCE' _ hpow1) (by positivity)).trans_eq ?_)
    dsimp only [C_geom, r]
    rw [nat_rpow_eq_rpow_mul, Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 - δ - α)),
      ← Real.rpow_mul zero_le_two]
    calc max C_E 0 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (1 / 2 - δ)) * (2 : ℝ) ^ ((j : ℝ) * (-α))
        = max C_E 0 * ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (1 / 2 - δ)) *
            (2 : ℝ) ^ ((j : ℝ) * (-α))) := by ring
      _ = max C_E 0 * (2 : ℝ) ^ (1 / 2 - δ) * (2 : ℝ) ^ ((1 / 2 - δ - α) * (j : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two, mul_assoc, ← Real.rpow_add zero_lt_two]
          congr 2; push_cast; ring
  have hshell_diag : Summable fun n : ℕ ↦ shell (Nat.log 2 n) n :=
    ((summable_prod_of_nonneg hshell_nn).mpr ⟨hshell_row, hshell_col⟩).comp_injective
      fun _ _ h ↦ (Prod.mk.inj h).2
  refine hshell_diag.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
    fun n ↦ ?_
  by_cases h : n.Prime ∧ n ∈ E
  · rw [Set.indicator_of_mem h]
    have hlog_lo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 h.1.ne_zero
    have hlog_hi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    dsimp only [shell]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨h.1, h.2, hlog_lo, hlog_hi⟩ hnot]
    calc (n : ℝ) ^ (-α) ≤ ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hlog_lo) (by linarith)
      _ = (2 : ℝ) ^ ((Nat.log 2 n : ℝ) * (-α)) := by rw [nat_rpow_eq_rpow_mul, Nat.cast_ofNat]
  · rw [Set.indicator_of_notMem h]; exact hshell_nn (Nat.log 2 n, n)

private lemma norm_vonMangoldtDiff_prime_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ}
    (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ p : ℕ, p.Prime →
      ‖vonMangoldtDiff F G p‖ ≤ E.indicator (fun q ↦ C₁ * (q : ℝ) ^ ε) p := by
  classical
  obtain ⟨CF, hCF⟩ := hF.ramanujan (ε / 2) (by linarith)
  obtain ⟨CG, hCG⟩ := hG.ramanujan (ε / 2) (by linarith)
  let C₁ : ℝ := (max CF 0 + max CG 0) * (2 / ε)
  refine ⟨C₁, by positivity, fun p hp ↦ ?_⟩
  by_cases hpE : p ∈ E
  · rw [Set.indicator_of_mem hpE]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [vonMangoldtDiff_def, F.genVonMangoldt_def, G.genVonMangoldt_def,
      logDerivCoeff_prime_eq_coeff hF hp, logDerivCoeff_prime_eq_coeff hG hp,
      ← sub_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
    have ha : ‖F.coeff p - G.coeff p‖ ≤ (max CF 0 + max CG 0) * (p : ℝ) ^ (ε / 2) :=
      (norm_sub_le _ _).trans ((add_le_add
        ((hCF p hp.one_lt.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
          positivity)))
        ((hCG p hp.one_lt.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
          positivity)))
        ).trans_eq (by ring))
    have hlog : Real.log (p : ℝ) ≤ (2 / ε) * (p : ℝ) ^ (ε / 2) := by
      simpa [one_div_div] using log_le_inv_mul_rpow hp_pos (by linarith : 0 < ε / 2)
    exact (mul_le_mul ha hlog (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
      (by positivity)).trans_eq (by
        dsimp only [C₁]; rw [mul_mul_mul_comm, ← Real.rpow_add hp_pos]; congr 2; ring)
  · rw [Set.indicator_of_notMem hpE]
    simp [vonMangoldtDiff_def, F.genVonMangoldt_def, G.genVonMangoldt_def,
      logDerivCoeff_prime_eq_coeff hF hp, logDerivCoeff_prime_eq_coeff hG hp, hagree p hp hpE]

/-- Summability of the prime contribution to `LSeries (vonMangoldtDiff F G)` for
$\sigma > \max(0, 1/2 - \delta)$. -/
theorem summable_vonMangoldtDiff_prime {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ : 1 / 2 - δ < σ) :
    Summable ({n : ℕ | n.Prime}.indicator
      (fun n ↦ ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-σ))) := by
  classical
  have hδ : 0 < δ := hE.1
  let ε : ℝ := min (σ / 2) ((σ - (1 / 2 - δ)) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hα_pos : 0 < σ - ε := by have : ε ≤ σ / 2 := min_le_left _ _; linarith
  have hα_gt : 1 / 2 - δ < σ - ε := by
    have : ε ≤ (σ - (1 / 2 - δ)) / 2 := min_le_right _ _; linarith
  obtain ⟨C₁, hC₁, hprime_bound⟩ := norm_vonMangoldtDiff_prime_le hF hG hagree hε
  refine ((summable_thin_prime_rpow hE hα_pos hα_gt).mul_left C₁).of_nonneg_of_le
    (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n) fun n ↦ ?_
  by_cases hp : n.Prime
  · rw [Set.indicator_of_mem hp]
    have hpb := hprime_bound n hp
    by_cases hnE : n ∈ E
    · rw [Set.indicator_of_mem hnE] at hpb
      rw [Set.indicator_of_mem (⟨hp, hnE⟩ : n ∈ {k : ℕ | k.Prime ∧ k ∈ E})]
      calc ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-σ)
          ≤ (C₁ * (n : ℝ) ^ ε) * (n : ℝ) ^ (-σ) := by gcongr
        _ = C₁ * (n : ℝ) ^ (-(σ - ε)) := by
            rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hp.pos)]; congr 2; ring
    · rw [Set.indicator_of_notMem hnE] at hpb
      rw [le_antisymm hpb (norm_nonneg _), zero_mul]
      exact mul_nonneg hC₁ (Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
  · rw [Set.indicator_of_notMem hp]
    exact mul_nonneg hC₁ (Set.indicator_nonneg (fun _ _ ↦ by positivity) n)

private lemma exists_vonMangoldtDiff_pow_bound {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) :
    ∃ (θ' C₂ : ℝ), θ' < 1 / 2 ∧ 0 ≤ C₂ ∧
      ∀ n : ℕ, 1 ≤ n → ‖vonMangoldtDiff F G n‖ ≤ C₂ * (n : ℝ) ^ θ' := by
  obtain ⟨θF, hθF, CF, hCF⟩ := hF.eulerProduct_bound
  obtain ⟨θG, hθG, CG, hCG⟩ := hG.eulerProduct_bound
  let θ : ℝ := max (max θF θG) 0
  have hθ_lt : θ < 1 / 2 := max_lt (max_lt hθF hθG) (by norm_num)
  let η : ℝ := (1 / 2 - θ) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  refine ⟨θ + η, (max CF 0 + max CG 0) * (1 / η), by dsimp only [η]; linarith,
    by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbF : ‖F.logDerivCoeff n‖ ≤ max CF 0 * (n : ℝ) ^ θ :=
    (hCF n hn).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 ((le_max_left _ _).trans (le_max_left _ _)))
      (Real.rpow_nonneg hn_pos.le _) (le_max_right _ _))
  have hbG : ‖G.logDerivCoeff n‖ ≤ max CG 0 * (n : ℝ) ^ θ :=
    (hCG n hn).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 ((le_max_right _ _).trans (le_max_left _ _)))
      (Real.rpow_nonneg hn_pos.le _) (le_max_right _ _))
  have hdiff_b : ‖F.logDerivCoeff n - G.logDerivCoeff n‖ ≤ (max CF 0 + max CG 0) * (n : ℝ) ^ θ :=
    (norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add hbF hbG)
  rw [vonMangoldtDiff_def, F.genVonMangoldt_def, G.genVonMangoldt_def, ← sub_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hn_ge1)]
  exact (mul_le_mul hdiff_b (log_le_inv_mul_rpow hn_pos hη) (Real.log_nonneg hn_ge1)
    (by positivity)).trans_eq (by rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos])

private def primePowEmb (m₀ : ℕ) (q : {p : ℕ // p.Prime} × ℕ) : ℕ :=
  q.1.1 ^ (q.2 + m₀)

private lemma primePowEmb_injective (m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    Function.Injective (primePowEmb m₀) := by
  rintro ⟨⟨p, hp⟩, m₁⟩ ⟨⟨q, hq⟩, m₂⟩ h; dsimp only [primePowEmb] at h
  have hdvd : p ∣ q ^ (m₂ + m₀) := h ▸ dvd_pow_self p (by omega)
  obtain rfl : p = q := (hq.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hdvd)).resolve_left
    hp.ne_one
  obtain rfl : m₁ = m₂ := by have := Nat.pow_right_injective hp.two_le h; omega
  rfl

/-- Summability of the higher prime-power ($p^k$, $k \ge 3$) contribution to
`LSeries (vonMangoldtDiff F G)` for all $\sigma \ge 1/2$. -/
theorem summable_vonMangoldtDiff_prime_pow_ge_three {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Summable ({n : ℕ | IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p : ℕ, p.Prime → n ≠ p ^ 2}.indicator
      (fun n ↦ ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-σ))) := by
  classical
  obtain ⟨θ', C₂, hθ'_lt, hC₂_nn, hθ'_bound⟩ := exists_vonMangoldtDiff_pow_bound hF hG
  let M : ℕ := max 3 (Nat.ceil (4 / (1 / 2 - θ')))
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM_bound : 4 ≤ (M : ℝ) * (1 / 2 - θ') :=
    (div_le_iff₀ (by linarith)).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _))
  have hlow_exists : ∀ k ∈ Finset.Ico 3 M, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ p : ℕ, p.Prime → ‖vonMangoldtDiff F G (p ^ k)‖ * ((p ^ k : ℕ) : ℝ) ^ (-σ) ≤
        Ck * ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := fun k hk ↦ by
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    obtain ⟨CFk, _, hCFk⟩ :=
      exists_norm_logDerivCoeff_prime_pow_le hF k (by omega) (1 / 8) (by norm_num)
    obtain ⟨CGk, _, hCGk⟩ :=
      exists_norm_logDerivCoeff_prime_pow_le hG k (by omega) (1 / 8) (by norm_num)
    refine ⟨(CFk + CGk) * (8 * (k : ℝ)), by positivity, fun p hp ↦ ?_⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hlog : Real.log ((p ^ k : ℕ) : ℝ) ≤ (8 * (k : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      have := log_le_inv_mul_rpow hp_pos (by norm_num : (0 : ℝ) < 1 / 8)
      norm_num at this; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    rw [vonMangoldtDiff_def, F.genVonMangoldt_def, G.genVonMangoldt_def, ← sub_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k p hp.pos))]
    calc ‖F.logDerivCoeff (p ^ k) - G.logDerivCoeff (p ^ k)‖ *
            Real.log ((p ^ k : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (-σ)
        ≤ ((CFk + CGk) * (p : ℝ) ^ (1 / 8 : ℝ)) *
            ((8 * (k : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ)) * ((p ^ k : ℕ) : ℝ) ^ (-σ) := by
          gcongr
          exact (norm_sub_le _ _).trans ((add_le_add (hCFk p hp) (hCGk p hp)).trans_eq (by ring))
      _ ≤ (CFk + CGk) * (8 * (k : ℝ)) * ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
          rw [nat_rpow_eq_rpow_mul, mul_mul_mul_comm, ← Real.rpow_add hp_pos,
            mul_assoc ((CFk + CGk) * (8 * (k : ℝ))), ← Real.rpow_add hp_pos,
            ← Real.rpow_neg hp_pos.le]
          have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by nlinarith))
            (by positivity)
  choose! Ck hCk_nn hCk_bound using hlow_exists
  let w₁ : {p : ℕ // p.Prime} × ℕ → ℝ := fun q ↦
    if q.2 + 3 < M then Ck (q.2 + 3) * ((q.1.1 : ℝ) ^ (5 / 4 : ℝ))⁻¹ else 0
  let w₂ : {p : ℕ // p.Prime} × ℕ → ℝ := fun q ↦
    if M ≤ q.2 + 3 then C₂ * ((q.1.1 : ℝ) ^ (θ' - 1 / 2)) ^ (q.2 + 3) else 0
  have hw₁_nn : ∀ q, 0 ≤ w₁ q := fun q ↦ by
    dsimp only [w₁]; split_ifs with h
    · exact mul_nonneg (hCk_nn _ (Finset.mem_Ico.mpr ⟨by omega, h⟩)) (by positivity)
    · exact le_rfl
  have hw₂_nn : ∀ q, 0 ≤ w₂ q := fun q ↦ by dsimp only [w₂]; split_ifs <;> positivity
  let r : {p : ℕ // p.Prime} → ℝ := fun p ↦ (p.1 : ℝ) ^ ((θ' - 1 / 2) / 2)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ ((θ' - 1 / 2) / 2) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hr_lt : ∀ p : {p : ℕ // p.Prime}, r p < 1 := fun p ↦
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have hw₁_sum : Summable w₁ := by
    rw [summable_prod_of_nonneg hw₁_nn]
    let C_lo : ℝ := ∑ m ∈ Finset.range M, if m + 3 < M then Ck (m + 3) else 0
    refine ⟨fun p ↦ summable_of_ne_finset_zero (s := Finset.range M) fun m hm ↦ by
        simp only [Finset.mem_range, not_lt] at hm
        dsimp only [w₁]; rw [ite_eq_right_iff.mpr (by omega)],
      (((Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (5 / 4 : ℝ))).subtype _).mul_left
        C_lo).of_nonneg_of_le (fun p ↦ tsum_nonneg fun m ↦ hw₁_nn (p, m)) fun p ↦ ?_⟩
    rw [tsum_eq_sum (s := Finset.range M) fun m hm ↦ by
      simp only [Finset.mem_range, not_lt] at hm
      dsimp only [w₁]; rw [ite_eq_right_iff.mpr (by omega)]]
    dsimp only [w₁, C_lo]; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ by split_ifs <;> simp
  have hw₂_sum : Summable w₂ := by
    rw [summable_prod_of_nonneg hw₂_nn]
    let C_hi : ℝ := C₂ * (1 - (2 : ℝ) ^ ((θ' - 1 / 2) / 2))⁻¹
    have hpt : ∀ (p : {p : ℕ // p.Prime}) (m : ℕ),
        w₂ (p, m) ≤ (C₂ * r p ^ M) * r p ^ m := fun p m ↦ by
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
      dsimp only [w₂]; split_ifs with h
      · have hsq : (p.1 : ℝ) ^ (θ' - 1 / 2) = r p ^ 2 := by
          dsimp only [r]; rw [← Real.rpow_natCast ((p.1 : ℝ) ^ ((θ' - 1 / 2) / 2)),
            ← Real.rpow_mul hp_pos.le]; congr 1; push_cast; ring
        rw [hsq, ← pow_mul, mul_assoc C₂, ← pow_add]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (hr_lt p).le (by omega)) hC₂_nn
      · positivity
    have hrow₂ : ∀ p : {p : ℕ // p.Prime}, Summable fun m : ℕ ↦ w₂ (p, m) := fun p ↦
      ((summable_geometric_of_lt_one (by positivity) (hr_lt p)).mul_left
        (C₂ * r p ^ M)).of_nonneg_of_le (fun m ↦ hw₂_nn (p, m)) (hpt p)
    refine ⟨hrow₂, (((Real.summable_nat_rpow_inv.mpr
        (by linarith : 1 < (M : ℝ) * ((1 / 2 - θ') / 2))).subtype _).mul_left
          C_hi).of_nonneg_of_le
      (fun p ↦ tsum_nonneg fun m ↦ hw₂_nn (p, m)) fun p ↦ ?_⟩
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
    calc ∑' m : ℕ, w₂ (p, m) ≤ ∑' m : ℕ, (C₂ * r p ^ M) * r p ^ m :=
          (hrow₂ p).tsum_le_tsum (hpt p)
            ((summable_geometric_of_lt_one (by positivity) (hr_lt p)).mul_left _)
      _ = C₂ * r p ^ M * (1 - r p)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (hr_lt p)]
      _ ≤ C_hi * ((p.1 : ℝ) ^ ((M : ℝ) * ((1 / 2 - θ') / 2)))⁻¹ := by
          have h1 : r p ^ M = ((p.1 : ℝ) ^ ((M : ℝ) * ((1 / 2 - θ') / 2)))⁻¹ := by
            dsimp only [r]; rw [← Real.rpow_natCast ((p.1 : ℝ) ^ ((θ' - 1 / 2) / 2)),
              ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg hp_pos.le]; congr 1; ring
          have h2 : (1 - r p)⁻¹ ≤ (1 - (2 : ℝ) ^ ((θ' - 1 / 2) / 2))⁻¹ :=
            inv_anti₀ hden_pos (sub_le_sub_left
              (Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast p.2.two_le) (by
                linarith)) 1)
          rw [h1]; dsimp only [C_hi]; calc
            C₂ * ((p.1 : ℝ) ^ ((M : ℝ) * ((1 / 2 - θ') / 2)))⁻¹ * (1 - r p)⁻¹
              ≤ C₂ * ((p.1 : ℝ) ^ ((M : ℝ) * ((1 / 2 - θ') / 2)))⁻¹ *
                  (1 - (2 : ℝ) ^ ((θ' - 1 / 2) / 2))⁻¹ := by gcongr
            _ = C₂ * (1 - (2 : ℝ) ^ ((θ' - 1 / 2) / 2))⁻¹ *
                  ((p.1 : ℝ) ^ ((M : ℝ) * ((1 / 2 - θ') / 2)))⁻¹ := by ring
  refine (summable_extend_of_injective (primePowEmb_injective 3 (by omega))
    (hw₁_sum.add hw₂_sum)).of_nonneg_of_le
    (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n) fun n ↦ ?_
  by_cases hpp : IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p : ℕ, p.Prime → n ≠ p ^ 2
  · rw [Set.indicator_of_mem hpp]
    rcases hpp.1 with ⟨p, k, hp_pr, hk0, rfl⟩
    have hp : p.Prime := Nat.prime_iff.mpr hp_pr
    have hk3 : 3 ≤ k := by
      rcases k with _ | _ | _ | m
      · omega
      · exact absurd (by simpa using hp) hpp.2.1
      · exact absurd (by ring) (hpp.2.2 p hp)
      · omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    rw [← show primePowEmb 3 ⟨⟨p, hp⟩, m⟩ = p ^ (m + 3) from rfl,
      (primePowEmb_injective 3 (by omega)).extend_apply]
    dsimp only [Pi.add_apply, w₁, w₂]; split_ifs with hmM hmM2
    · omega
    · rw [add_zero]; exact hCk_bound (m + 3) (Finset.mem_Ico.mpr ⟨by omega, hmM⟩) p hp
    · rw [zero_add]; dsimp only [primePowEmb]
      have hn_pos : (0 : ℝ) < ((p ^ (m + 3) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
      have hexp_le : -σ ≤ -(1 / 2 : ℝ) := by linarith
      refine (mul_le_mul (hθ'_bound _ (Nat.one_le_pow _ _ hp.pos))
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow _ _ hp.pos)
          hexp_le) (by positivity) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add hn_pos, nat_rpow_eq_rpow_mul,
        ← Real.rpow_natCast ((p : ℝ) ^ (θ' - 1 / 2)),
        ← Real.rpow_mul (Nat.cast_nonneg (α := ℝ) p)]
      congr 2; push_cast; ring
    · omega
  · rw [Set.indicator_of_notMem hpp]
    by_cases hn : ∃ q, primePowEmb 3 q = n
    · rcases hn with ⟨q, rfl⟩; rw [(primePowEmb_injective 3 (by omega)).extend_apply]
      exact add_nonneg (hw₁_nn q) (hw₂_nn q)
    · rw [Function.extend_apply' _ _ _ hn]

private lemma summable_vonMangoldtDiff_prime_sq_of_gt_half {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable ({n : ℕ | ∃ p : ℕ, p.Prime ∧ n = p ^ 2}.indicator
      (fun n ↦ ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-σ))) := by
  classical
  let ε : ℝ := (σ - 1 / 2) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨CF2, _, hCF2⟩ := exists_norm_logDerivCoeff_prime_pow_le hF 2 (by omega) ε hε
  obtain ⟨CG2, _, hCG2⟩ := exists_norm_logDerivCoeff_prime_pow_le hG 2 (by omega) ε hε
  let C : ℝ := (CF2 + CG2) * (2 / ε)
  have hinj : Function.Injective (fun p : ℕ ↦ p ^ 2) := Nat.pow_left_injective two_ne_zero
  let g : ℕ → ℝ := Function.extend (fun p : ℕ ↦ p ^ 2)
    (fun p : ℕ ↦ if p.Prime then C * ((p : ℝ) ^ (σ + 1 / 2))⁻¹ else 0) (fun _ ↦ 0)
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    by_cases hn : ∃ p : ℕ, p ^ 2 = n
    · rcases hn with ⟨p, rfl⟩; dsimp only [g, C]; rw [hinj.extend_apply]; split_ifs <;> positivity
    · dsimp only [g]; rw [Function.extend_apply' _ _ _ hn]
  have hsum_g : Summable g := summable_extend_of_injective hinj
    (((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ + 1 / 2)).mul_left C).of_nonneg_of_le
      (fun _ ↦ by dsimp only [C]; split_ifs <;> positivity)
      fun _ ↦ by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by dsimp only [C]; positivity) (by positivity))
  refine hsum_g.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
    fun n ↦ ?_
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  · rw [Set.indicator_of_mem hsq]; rcases hsq with ⟨p, hp, rfl⟩
    dsimp only [g]; rw [hinj.extend_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hlog : Real.log ((p ^ 2 : ℕ) : ℝ) ≤ (2 / ε) * (p : ℝ) ^ ε := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 := log_le_inv_mul_rpow hp_pos hε
      have h2 : ((2 : ℕ) : ℝ) * ((1 / ε) * (p : ℝ) ^ ε) = (2 / ε) * (p : ℝ) ^ ε := by
        push_cast; ring
      nlinarith
    rw [vonMangoldtDiff_def, F.genVonMangoldt_def, G.genVonMangoldt_def, ← sub_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow 2 p hp.pos))]
    calc ‖F.logDerivCoeff (p ^ 2) - G.logDerivCoeff (p ^ 2)‖ *
            Real.log ((p ^ 2 : ℕ) : ℝ) * ((p ^ 2 : ℕ) : ℝ) ^ (-σ)
        ≤ ((CF2 + CG2) * (p : ℝ) ^ ε) * ((2 / ε) * (p : ℝ) ^ ε) * ((p ^ 2 : ℕ) : ℝ) ^ (-σ) := by
          gcongr
          exact (norm_sub_le _ _).trans ((add_le_add (hCF2 p hp) (hCG2 p hp)).trans_eq (by ring))
      _ = C * ((p : ℝ) ^ (σ + 1 / 2))⁻¹ := by
          dsimp only [C]; rw [nat_rpow_eq_rpow_mul, ← Real.rpow_neg hp_pos.le,
            show ((CF2 + CG2) * (p : ℝ) ^ ε) * ((2 / ε) * (p : ℝ) ^ ε) *
                (p : ℝ) ^ (((2 : ℕ) : ℝ) * -σ) =
              ((CF2 + CG2) * (2 / ε)) * (p : ℝ) ^ (-(σ + 1 / 2)) by
              have hpow : (p : ℝ) ^ ε * (p : ℝ) ^ ε * (p : ℝ) ^ (((2 : ℕ) : ℝ) * -σ) =
                  (p : ℝ) ^ (-(σ + 1 / 2)) := by
                rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
                congr 1; push_cast; dsimp only [ε]; ring
              calc ((CF2 + CG2) * (p : ℝ) ^ ε) * ((2 / ε) * (p : ℝ) ^ ε) *
                    (p : ℝ) ^ (((2 : ℕ) : ℝ) * -σ)
                  = ((CF2 + CG2) * (2 / ε)) *
                      ((p : ℝ) ^ ε * (p : ℝ) ^ ε * (p : ℝ) ^ (((2 : ℕ) : ℝ) * -σ)) := by ring
                _ = ((CF2 + CG2) * (2 / ε)) * (p : ℝ) ^ (-(σ + 1 / 2)) := by rw [hpow]]
  · rw [Set.indicator_of_notMem hsq]; exact hg_nn n

/-- Absolute convergence of `LSeries (vonMangoldtDiff F G) s` on $\mathrm{Re}(s) > 1/2$
(`line 161`). -/
theorem lSeriesSummable_vonMangoldtDiff {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (vonMangoldtDiff F G) s := by
  have hδ : 0 < δ := hE.1
  have h1 := summable_vonMangoldtDiff_prime hF hG hE hagree
    (by linarith : 0 < s.re) (by linarith : 1 / 2 - δ < s.re)
  have h2 := summable_vonMangoldtDiff_prime_pow_ge_three hF hG (by linarith : 1 / 2 ≤ s.re)
  have h3 := summable_vonMangoldtDiff_prime_sq_of_gt_half hF hG hs; rw [LSeriesSummable]
  refine summable_of_norm_le ((h1.add h2).add h3) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, norm_zero]
    exact add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) 0)
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) 0))
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) 0)
  · rw [LSeries.term_of_ne_zero hn, norm_div, norm_cpow_nat_eq_rpow (Nat.pos_of_ne_zero hn),
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    have hnn1 : 0 ≤ ({k : ℕ | k.Prime}.indicator
        (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-s.re))) n :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) n
    have hnn2 : 0 ≤ ({k : ℕ | IsPrimePow k ∧ ¬ k.Prime ∧ ∀ p : ℕ, p.Prime → k ≠ p ^ 2}.indicator
        (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-s.re))) n :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) n
    have hnn3 : 0 ≤ ({k : ℕ | ∃ p : ℕ, p.Prime ∧ k = p ^ 2}.indicator
        (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-s.re))) n :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) n
    by_cases hpp : IsPrimePow n
    · by_cases hp : n.Prime
      · have heq := Set.indicator_of_mem (s := {k : ℕ | k.Prime}) hp
          (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-s.re)); linarith
      · by_cases hsq : ∃ p : ℕ, p.Prime ∧ n = p ^ 2
        · have heq := Set.indicator_of_mem (s := {k : ℕ | ∃ p : ℕ, p.Prime ∧ k = p ^ 2}) hsq
            (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-s.re)); linarith
        · push Not at hsq
          have heq := Set.indicator_of_mem
            (s := {k : ℕ | IsPrimePow k ∧ ¬ k.Prime ∧ ∀ p : ℕ, p.Prime → k ≠ p ^ 2})
            ⟨hpp, hp, hsq⟩ (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-s.re)); linarith
    · have h0 : vonMangoldtDiff F G n = 0 := by
        simp [vonMangoldtDiff_def, hF.genVonMangoldt_eq_zero_of_not_isPrimePow hpp,
          hG.genVonMangoldt_eq_zero_of_not_isPrimePow hpp]
      rw [h0, norm_zero, zero_mul]; linarith

/-- Holomorphy of $L(\Lambda_F - \Lambda_G, s)$ on $\{s : \mathbb{C} \mid 1/2 < \mathrm{Re}(s)\}$
(`line 161`). -/
theorem differentiableOn_LSeries_vonMangoldtDiff {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p) :
    DifferentiableOn ℂ (LSeries (vonMangoldtDiff F G)) {s : ℂ | 1 / 2 < s.re} := by
  have habs : LSeries.abscissaOfAbsConv (vonMangoldtDiff F G) ≤ 1 / 2 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
      lSeriesSummable_vonMangoldtDiff hF hG hE hagree (by simpa using hx)
  exact (LSeries_differentiableOn (vonMangoldtDiff F G)).mono fun s hs ↦
    lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs)

private lemma analyticOrderAt_xiFunction_ne_top {H : SelbergLFunction} (hH : H.IsSelbergClass)
    (z : ℂ) : analyticOrderAt H.xiFunction z ≠ ⊤ := fun htop ↦ by
  have hev : H.xiFunction =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hzero_all := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun w _ ↦ hH.xiEntire.analyticAt w) (fun _ _ ↦ analyticAt_const)
    isPreconnected_univ (Set.mem_univ z) (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact hH.xiFunction_ne_zero_of_one_lt_re (s := 2) (by norm_num)
    (hzero_all (Set.mem_univ (2 : ℂ)))

private lemma analyticOrderNatAt_xiFunction_one_sub_conj {H : SelbergLFunction}
    (hH : H.IsSelbergClass) (ρ : ℂ) :
    analyticOrderNatAt H.xiFunction (1 - starRingEnd ℂ ρ) = analyticOrderNatAt H.xiFunction ρ :=
      by
  let ρ' : ℂ := 1 - starRingEnd ℂ ρ
  let n : ℕ := analyticOrderNatAt H.xiFunction ρ'
  have htheta' : H.xiFunction =Θ[𝓝 ρ'] fun w : ℂ ↦ (w - ρ') ^ n :=
    (hH.xiEntire.analyticAt ρ').analyticOrderAt_eq_natCast_iff_isTheta.mp
      (ENat.natCast_toNat (analyticOrderAt_xiFunction_ne_top hH ρ')).symm
  let τ : ℂ → ℂ := fun s ↦ 1 - starRingEnd ℂ s
  have hcomp := htheta'.comp_tendsto
    ((continuous_const.sub Complex.continuous_conj).continuousAt.tendsto : Tendsto τ (𝓝 ρ) (𝓝 ρ'))
  have hnorm_lhs : ∀ s : ℂ, ‖H.xiFunction s‖ = ‖H.xiFunction (τ s)‖ := fun s ↦ by
    rw [hH.functionalEquation s, norm_mul, hH.rootNumber_norm, one_mul, Complex.norm_conj]
  have hnorm_rhs : ∀ s : ℂ, ‖(s - ρ) ^ n‖ = ‖(τ s - ρ') ^ n‖ := fun s ↦ by
    rw [norm_pow, norm_pow]; congr 1
    rw [show τ s - ρ' = -starRingEnd ℂ (s - ρ) by dsimp only [τ, ρ']; rw [map_sub]; ring,
      norm_neg, Complex.norm_conj]
  obtain ⟨c₁, hc₁⟩ := Asymptotics.isBigO_iff.mp hcomp.1
  obtain ⟨c₂, hc₂⟩ := Asymptotics.isBigO_iff.mp hcomp.2
  have hord_ρ : analyticOrderAt H.xiFunction ρ = (n : ℕ∞) :=
    (hH.xiEntire.analyticAt ρ).analyticOrderAt_eq_natCast_iff_isTheta.mpr
      ⟨Asymptotics.isBigO_iff.mpr
         ⟨c₁, by filter_upwards [hc₁] with s hs; rwa [hnorm_lhs, hnorm_rhs]⟩,
       Asymptotics.isBigO_iff.mpr
         ⟨c₂, by filter_upwards [hc₂] with s hs; rwa [hnorm_lhs, hnorm_rhs]⟩⟩
  dsimp only [analyticOrderNatAt]; rw [hord_ρ, ENat.toNat_natCast]; rfl

private lemma differentiableAt_digamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.digamma z := by
  have hΓ_diff : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw ↦
    (Complex.differentiableAt_Gamma w fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp only [neg_re, natCast_re] at hre
      have : 0 < w.re := hw; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have hΓ_an := hΓ_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  rw [show Complex.digamma = fun w : ℂ ↦ deriv Complex.Gamma w / Complex.Gamma w from
    funext fun w ↦ by rw [Complex.digamma, logDeriv_apply]]
  exact (hΓ_an z hz).deriv.differentiableAt.div (hΓ_an z hz).differentiableAt
    (Complex.Gamma_ne_zero_of_re_pos hz)

private lemma isPreconnected_halfPlane_diff_one :
    IsPreconnected ({s : ℂ | 1 / 2 < s.re} \ {1}) := by
  let U_top := (Complex.reLm ⁻¹' Ioi (1 / 2)) ∩ (Complex.imLm ⁻¹' Ioi 0)
  let U_bot := (Complex.reLm ⁻¹' Ioi (1 / 2)) ∩ (Complex.imLm ⁻¹' Iio 0)
  let U_right := Complex.reLm ⁻¹' Ioi 1
  let U_mid := Complex.reLm ⁻¹' Ioo (1 / 2) 1
  have hu1 := IsPreconnected.union ((3 / 4 : ℂ) + Complex.I)
    (show (3 / 4 : ℂ) + Complex.I ∈ U_top from ⟨by simp; norm_num, by simp⟩)
    (show (3 / 4 : ℂ) + Complex.I ∈ U_mid from ⟨by simp; norm_num, by simp; norm_num⟩)
    (((convex_Ioi _).linear_preimage Complex.reLm).inter
      ((convex_Ioi _).linear_preimage Complex.imLm)).isPreconnected
    ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected
  have hu2 := IsPreconnected.union ((2 : ℂ) + Complex.I)
    (Or.inl (show (2 : ℂ) + Complex.I ∈ U_top from ⟨by simp; norm_num, by simp⟩))
    (show (2 : ℂ) + Complex.I ∈ U_right from by simp [U_right])
    hu1 ((convex_Ioi _).linear_preimage Complex.reLm).isPreconnected
  have hu3 := IsPreconnected.union ((2 : ℂ) - Complex.I)
    (Or.inr (show (2 : ℂ) - Complex.I ∈ U_right from by simp [U_right]))
    (show (2 : ℂ) - Complex.I ∈ U_bot from ⟨by simp; norm_num, by simp⟩)
    hu2 (((convex_Ioi _).linear_preimage Complex.reLm).inter
      ((convex_Iio _).linear_preimage Complex.imLm)).isPreconnected
  have heq : (((U_top ∪ U_mid) ∪ U_right) ∪ U_bot) = {s : ℂ | 1 / 2 < s.re} \ {1} := by
    ext s; simp only [U_top, U_mid, U_right, U_bot, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | h1) | ⟨h1, h2⟩)
      · exact ⟨h1, fun h ↦ by subst h; simp at h2⟩
      · exact ⟨h1, fun h ↦ by subst h; simp at h2⟩
      · change 1 < s.re at h1; exact ⟨by linarith, fun h ↦ by subst h; simp at h1⟩
      · exact ⟨h1, fun h ↦ by subst h; simp at h2⟩
    · rintro ⟨h1, hne⟩; rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
      · exact Or.inl (Or.inl (Or.inr ⟨h1, hlt⟩))
      · rcases lt_or_gt_of_ne (fun him0 ↦ hne (Complex.ext heq1 him0)) with hneg | hpos
        · exact Or.inr ⟨h1, hneg⟩
        · exact Or.inl (Or.inl (Or.inl ⟨h1, hpos⟩))
      · exact Or.inl (Or.inr hgt)
  exact heq ▸ hu3

private lemma lSeriesSummable_genVonMangoldt {H : SelbergLFunction} (hH : H.IsSelbergClass)
    {w : ℂ} (hw : 1 < w.re) : LSeriesSummable H.genVonMangoldt w := by
  let ε : ℝ := (w.re - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  refine summable_of_norm_le ((hH.lSeriesSummable_logDerivCoeff
    (s := ((1 + ε : ℝ) : ℂ)) (by simp; linarith)).norm.mul_left (1 / ε)) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    simp only [LSeries.term_of_ne_zero hn, norm_div, norm_cpow_nat_eq_rpow (Nat.pos_of_ne_zero
      hn),
      Complex.ofReal_re, H.genVonMangoldt_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hn_ge1)]
    rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    calc ‖H.logDerivCoeff n‖ * Real.log (n : ℝ) * (n : ℝ) ^ (-w.re)
        ≤ ‖H.logDerivCoeff n‖ * ((1 / ε) * (n : ℝ) ^ ε) * (n : ℝ) ^ (-w.re) := by
          gcongr; exact log_le_inv_mul_rpow hn_pos hε
      _ ≤ (1 / ε) * (‖H.logDerivCoeff n‖ * ((n : ℝ) ^ (1 + ε))⁻¹) := by
          rw [show ‖H.logDerivCoeff n‖ * ((1 / ε) * (n : ℝ) ^ ε) * (n : ℝ) ^ (-w.re) =
              (1 / ε) * (‖H.logDerivCoeff n‖ * ((n : ℝ) ^ ε * (n : ℝ) ^ (-w.re))) by ring,
            ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
          gcongr; dsimp only [ε]; linarith

private lemma exists_holomorphic_logDeriv_diff_on_halfPlane {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → F.xiFunction s ≠ 0 → G.xiFunction s ≠ 0 →
        logDeriv F.xiFunction s - logDeriv G.xiFunction s =
          ((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) / (s - 1) + Φ s := by
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let digammaSum : SelbergLFunction → ℂ → ℂ := fun H s ↦
    ∑ j : Fin H.numGamma, (H.gammaScale j : ℂ) *
      Complex.digamma ((H.gammaScale j : ℂ) * s + H.gammaShift j)
  have hdigamma_diff : ∀ H : SelbergLFunction, H.IsSelbergClass →
      DifferentiableOn ℂ (digammaSum H) U := fun H hH s hs ↦ by
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_sum fun j _ ↦ ?_)
    have hre : 0 < ((H.gammaScale j : ℂ) * s + H.gammaShift j).re := by
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have : 0 < s.re := by have : 1 / 2 < s.re := hs; linarith
      exact add_pos_of_pos_of_nonneg (mul_pos (hH.gammaScale_pos j) this)
        (hH.gammaShift_re_nonneg j)
    exact ((differentiableAt_digamma_of_re_pos hre).comp s (by fun_prop)).const_mul _
  let Φ : ℂ → ℂ := fun s ↦ ((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) / s +
    ((Real.log F.conductor : ℂ) - (Real.log G.conductor : ℂ)) +
    (digammaSum F s - digammaSum G s) - LSeries (vonMangoldtDiff F G) s
  have hΦ_diff : DifferentiableOn ℂ Φ U := fun s hs ↦ by
    have hs0 : s ≠ 0 := fun h ↦ by
      have : 1 / 2 < s.re := hs; rw [h, zero_re] at this; linarith
    exact (((((differentiableAt_const _).div differentiableAt_id hs0).add
      (differentiableAt_const _)).add
      (((hdigamma_diff F hF s hs).differentiableAt (hU_open.mem_nhds hs)).sub
        ((hdigamma_diff G hG s hs).differentiableAt (hU_open.mem_nhds hs)))).sub
      ((differentiableOn_LSeries_vonMangoldtDiff hF hG hE hagree s hs).differentiableAt
        (hU_open.mem_nhds hs))).differentiableWithinAt
  refine ⟨Φ, hΦ_diff, fun s hsU hs1 hFz hGz ↦ ?_⟩
  let W : ℂ → ℂ := fun w ↦
    deriv F.xiFunction w * G.xiFunction w - F.xiFunction w * deriv G.xiFunction w -
    (((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) / (w - (1 : ℂ)) + Φ w) *
      (F.xiFunction w * G.xiFunction w)
  have hdF : Differentiable ℂ (deriv F.xiFunction) :=
    fun x ↦ (hF.xiEntire.analyticAt x).deriv.differentiableAt
  have hdG : Differentiable ℂ (deriv G.xiFunction) :=
    fun x ↦ (hG.xiEntire.analyticAt x).deriv.differentiableAt
  have hW_diff : DifferentiableOn ℂ W (U \ {1}) := fun w hw ↦
    ((((hdF w).mul (hG.xiEntire w)).sub ((hF.xiEntire w).mul (hdG w))).sub
      ((((differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const (1 : ℂ)))
        (sub_ne_zero.mpr hw.2)).add ((hΦ_diff w hw.1).differentiableAt
        (hU_open.mem_nhds hw.1))).mul ((hF.xiEntire w).mul (hG.xiEntire
          w)))).differentiableWithinAt
  have hWs : W s = 0 := by
    have hev2 : W =ᶠ[𝓝 (2 : ℂ)] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (1 : ℝ))
        Complex.continuous_re).mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with w hw
      have hxiF := hF.xiFunction_ne_zero_of_one_lt_re hw
      have hxiG := hG.xiFunction_ne_zero_of_one_lt_re hw
      have hL_sub : LSeries F.genVonMangoldt w - LSeries G.genVonMangoldt w =
          LSeries (vonMangoldtDiff F G) w := by
        rw [← LSeries_sub (lSeriesSummable_genVonMangoldt hF hw)
          (lSeriesSummable_genVonMangoldt hG hw)]; rfl
      have hld_sub : logDeriv F.xiFunction w - logDeriv G.xiFunction w =
          ((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) / (w - (1 : ℂ)) + Φ w := by
        rw [hF.logDeriv_xiFunction_eq_of_one_lt_re hw, hG.logDeriv_xiFunction_eq_of_one_lt_re hw]
        dsimp only [Φ, digammaSum]; linear_combination -hL_sub
      rw [logDeriv_apply, logDeriv_apply] at hld_sub
      have hmul := congrArg (· * (F.xiFunction w * G.xiFunction w)) hld_sub
      have hfrac : (deriv F.xiFunction w / F.xiFunction w -
          deriv G.xiFunction w / G.xiFunction w) * (F.xiFunction w * G.xiFunction w) =
          deriv F.xiFunction w * G.xiFunction w - F.xiFunction w * deriv G.xiFunction w := by
        field_simp [hxiF, hxiG]
      dsimp only [W]; rw [← hfrac, hmul, sub_self]
    have hW_an := hW_diff.analyticOnNhd (hU_open.sdiff isClosed_singleton)
    exact hW_an.eqOn_of_preconnected_of_frequently_eq
      (fun _ _ ↦ analyticAt_const) isPreconnected_halfPlane_diff_one
      ⟨by simp [U]; norm_num, by norm_num⟩
      (hev2.filter_mono nhdsWithin_le_nhds).frequently ⟨hsU, hs1⟩
  dsimp only [W] at hWs; rw [logDeriv_apply, logDeriv_apply]
  have h1 : deriv F.xiFunction s * G.xiFunction s - F.xiFunction s * deriv G.xiFunction s =
      (((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) / (s - (1 : ℂ)) + Φ s) *
        (F.xiFunction s * G.xiFunction s) := by linear_combination hWs
  have hfrac : (deriv F.xiFunction s * G.xiFunction s - F.xiFunction s * deriv G.xiFunction s) /
      (F.xiFunction s * G.xiFunction s) =
      deriv F.xiFunction s / F.xiFunction s - deriv G.xiFunction s / G.xiFunction s := by
    field_simp [hFz, hGz]
  rw [← hfrac, congrArg (· / (F.xiFunction s * G.xiFunction s)) h1,
    mul_div_cancel_right₀ _ (mul_ne_zero hFz hGz)]

private lemma tendsto_sub_mul_zero_of_continuousAt {h : ℂ → ℂ} {z₀ : ℂ} (hh : ContinuousAt h z₀) :
    Tendsto (fun z : ℂ ↦ (z - z₀) * h z) (𝓝[≠] z₀) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 0) := by
    rw [← sub_self z₀]; exact (continuous_id.sub continuous_const).tendsto z₀
  simpa using (h1.mono_left nhdsWithin_le_nhds).mul (hh.tendsto.mono_left nhdsWithin_le_nhds)

private lemma local_order_diff_eq_poleOrder_diff {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {Φ : ℂ → ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ {s : ℂ | 1 / 2 < s.re})
    (hrel : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → F.xiFunction s ≠ 0 → G.xiFunction s ≠ 0 →
      logDeriv F.xiFunction s - logDeriv G.xiFunction s =
        ((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) / (s - 1) + Φ s)
    {z₀ : ℂ} (hz₀ : 1 / 2 < z₀.re) :
    (analyticOrderNatAt F.xiFunction z₀ : ℤ) - (analyticOrderNatAt G.xiFunction z₀ : ℤ) =
      if z₀ = 1 then (F.poleOrder : ℤ) - (G.poleOrder : ℤ) else 0 := by
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let nF : ℕ := analyticOrderNatAt F.xiFunction z₀
  let nG : ℕ := analyticOrderNatAt G.xiFunction z₀
  have hmF : meromorphicOrderAt F.xiFunction z₀ = ((nF : ℤ) : WithTop ℤ) := by
    rw [(hF.xiEntire.analyticAt z₀).meromorphicOrderAt_eq]; dsimp only [nF, analyticOrderNatAt]
    rw [← ENat.natCast_toNat (analyticOrderAt_xiFunction_ne_top hF z₀)]; rfl
  have hmG : meromorphicOrderAt G.xiFunction z₀ = ((nG : ℤ) : WithTop ℤ) := by
    rw [(hG.xiEntire.analyticAt z₀).meromorphicOrderAt_eq]; dsimp only [nG, analyticOrderNatAt]
    rw [← ENat.natCast_toNat (analyticOrderAt_xiFunction_ne_top hG z₀)]; rfl
  obtain ⟨gF, hgF_an, hgF_ne, hldF_ev⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (hF.xiEntire.analyticAt z₀).meromorphicAt hmF
  obtain ⟨gG, hgG_an, hgG_ne, hldG_ev⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (hG.xiEntire.analyticAt z₀).meromorphicAt hmG
  have hld_gF_cont : ContinuousAt (logDeriv gF) z₀ := by
    rw [show logDeriv gF = fun w ↦ deriv gF w / gF w from funext fun w ↦ logDeriv_apply gF w]
    exact hgF_an.deriv.continuousAt.div hgF_an.continuousAt hgF_ne
  have hld_gG_cont : ContinuousAt (logDeriv gG) z₀ := by
    rw [show logDeriv gG = fun w ↦ deriv gG w / gG w from funext fun w ↦ logDeriv_apply gG w]
    exact hgG_an.deriv.continuousAt.div hgG_an.continuousAt hgG_ne
  have hlim_lhs : Tendsto
      (fun z : ℂ ↦ (z - z₀) * (logDeriv F.xiFunction z - logDeriv G.xiFunction z))
      (𝓝[≠] z₀) (𝓝 ((nF : ℂ) - (nG : ℂ))) := by
    refine (by simpa using
      ((tendsto_const_nhds.add (tendsto_sub_mul_zero_of_continuousAt hld_gF_cont)).sub
        (tendsto_const_nhds.add (tendsto_sub_mul_zero_of_continuousAt hld_gG_cont))) :
      Tendsto (fun z : ℂ ↦ ((nF : ℂ) + (z - z₀) * logDeriv gF z) -
        ((nG : ℂ) + (z - z₀) * logDeriv gG z)) (𝓝[≠] z₀) (𝓝 ((nF : ℂ) - (nG : ℂ)))).congr' ?_
    filter_upwards [hldF_ev, hldG_ev, self_mem_nhdsWithin] with z hF_z hG_z hz_ne
    rw [hF_z, hG_z]; have hzz₀ : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne
    field_simp [hzz₀]; push_cast; ring
  have hxiF_ne_ev : ∀ᶠ z in 𝓝[≠] z₀, F.xiFunction z ≠ 0 :=
    ((hF.xiEntire.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      fun h0 ↦ analyticOrderAt_xiFunction_ne_top hF z₀ (analyticOrderAt_eq_top.mpr h0)
  have hxiG_ne_ev : ∀ᶠ z in 𝓝[≠] z₀, G.xiFunction z ≠ 0 :=
    ((hG.xiEntire.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      fun h0 ↦ analyticOrderAt_xiFunction_ne_top hG z₀ (analyticOrderAt_eq_top.mpr h0)
  have hΦ_term := tendsto_sub_mul_zero_of_continuousAt
    ((hΦ_diff z₀ hz₀).differentiableAt (hU_open.mem_nhds hz₀)).continuousAt
  have hev_eq :
      (fun z : ℂ ↦ (z - z₀) * (logDeriv F.xiFunction z - logDeriv G.xiFunction z)) =ᶠ[𝓝[≠] z₀]
      fun z : ℂ ↦ (z - z₀) * (((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) / (z - 1) + Φ z) := by
    have hne1_ev : ∀ᶠ z in 𝓝[≠] z₀, z ≠ 1 := by
      rcases eq_or_ne z₀ 1 with rfl | hz1
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz1)
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hz₀), hne1_ev, hxiF_ne_ev,
      hxiG_ne_ev] with z hzU hz1 hFz hGz
    rw [hrel z hzU hz1 hFz hGz]
  have hlim_rhs : Tendsto
      (fun z : ℂ ↦ (z - z₀) * (logDeriv F.xiFunction z - logDeriv G.xiFunction z))
      (𝓝[≠] z₀) (𝓝 (if z₀ = 1 then (F.poleOrder : ℂ) - (G.poleOrder : ℂ) else 0)) := by
    rcases eq_or_ne z₀ 1 with rfl | hz1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine (by simpa using tendsto_const_nhds.add hΦ_term :
        Tendsto (fun z : ℂ ↦ ((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) + (z - 1) * Φ z)
          (𝓝[≠] 1) (𝓝 ((F.poleOrder : ℂ) - (G.poleOrder : ℂ)))).congr' ?_
      filter_upwards [hev_eq, self_mem_nhdsWithin] with z hz_eq hz1'
      rw [hz_eq]; have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'; field_simp [hsub1]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz1]
      have hdiv_cont : ContinuousAt
          (fun z : ℂ ↦ ((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) / (z - 1)) z₀ :=
        continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz1)
      refine (by simpa using (tendsto_sub_mul_zero_of_continuousAt hdiv_cont).add hΦ_term :
        Tendsto (fun z : ℂ ↦
          (z - z₀) * (((F.poleOrder : ℂ) - (G.poleOrder : ℂ)) / (z - 1)) + (z - z₀) * Φ z)
          (𝓝[≠] z₀) (𝓝 0)).congr' ?_
      filter_upwards [hev_eq] with z hz_eq; rw [hz_eq]; ring
  have heq_c : ((nF : ℂ) - (nG : ℂ)) =
      if z₀ = 1 then (F.poleOrder : ℂ) - (G.poleOrder : ℂ) else 0 :=
    tendsto_nhds_unique hlim_lhs hlim_rhs
  split_ifs at heq_c ⊢ with hz1
  · exact_mod_cast heq_c
  · have hN : nF = nG := Nat.cast_injective (sub_eq_zero.mp heq_c)
    dsimp only [nF, nG] at hN; omega

/-- Off-line zero multiplicity agreement and pole-order relation (`lines 160–161`):
if $F, G \in \mathcal{S}$ satisfy $a_F(p) = a_G(p)$ outside a thin prime set $E$, then:
1. $\mathrm{ord}_{s=1}(\xi_F) - \mathrm{ord}_{s=1}(\xi_G) = m_F - m_G$, and
2. for every $\rho \in \mathbb{C}$ with $\mathrm{Re}(\rho) \ne 1/2$ and $\rho \notin \{0, 1\}$,
   $\mathrm{ord}_{s=\rho}(\xi_F) = \mathrm{ord}_{s=\rho}(\xi_G)$. -/
theorem poleOrder_and_analyticOrderNatAt_xiFunction_eq {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p) :
    ((analyticOrderNatAt F.xiFunction 1 : ℤ) - (analyticOrderNatAt G.xiFunction 1 : ℤ) =
        (F.poleOrder : ℤ) - (G.poleOrder : ℤ)) ∧
      (∀ ρ : ℂ, ρ.re ≠ 1 / 2 → ρ ≠ 0 → ρ ≠ 1 →
        analyticOrderNatAt F.xiFunction ρ = analyticOrderNatAt G.xiFunction ρ) := by
  obtain ⟨Φ, hΦ_diff, hrel⟩ := exists_holomorphic_logDeriv_diff_on_halfPlane hF hG hE hagree
  refine ⟨?_, ?_⟩
  · simpa using
      local_order_diff_eq_poleOrder_diff hF hG hΦ_diff hrel (z₀ := 1) (by simp; norm_num)
  · intro ρ hρ_half hρ0 hρ1
    rcases lt_or_gt_of_ne hρ_half with hlt | hgt
    · let ρ' : ℂ := 1 - starRingEnd ℂ ρ
      have hρ'_gt : 1 / 2 < ρ'.re := by simp [ρ']; linarith
      have hρ'_ne1 : ρ' ≠ 1 := fun h1 ↦ hρ0 (by
        have hconj : starRingEnd ℂ ρ = 0 := by
          have : 1 - starRingEnd ℂ ρ = 1 := h1; linear_combination -this
        exact (map_eq_zero (starRingEnd ℂ)).mp hconj)
      rw [← analyticOrderNatAt_xiFunction_one_sub_conj hF ρ,
        ← analyticOrderNatAt_xiFunction_one_sub_conj hG ρ]
      have hord := local_order_diff_eq_poleOrder_diff hF hG hΦ_diff hrel hρ'_gt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ'_ne1] at hord; dsimp only [ρ'] at hord; omega
    · have hord := local_order_diff_eq_poleOrder_diff hF hG hΦ_diff hrel hgt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ1] at hord; omega

end

end Papers.arxiv_2101_02771

end

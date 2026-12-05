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

public import PaperLib.InformationTheory.Coding.PeriodicSequenceComplexity
public import Papers.arxiv_2105_08003.Defs
public import Papers.arxiv_2105_08003.HeuristicTables
public import Papers.arxiv_2105_08003.TableCerts

import Mathlib.Tactic.NormNum

/-!
# Section 4 Table 2 Complete Verifications

This module completes the formal verification of all 15 rows of Section 4 Table 2 in Winterhof
and Xiao's paper (`main.tex`, lines 375–401):

* Rows 1–14 (`T = 11, 23, 43, 47, 53, 59, 71, 79, 83, 131, 163, 167, 179, 191`): primality of `T`,
  `q`, and `p`, `primRootPeriod p = T`, `q ∣ 2 ^ T - 1`, compositeness `¬ (2 ^ T - 1).Prime`,
  exact smallest prime divisor `(2 ^ T - 1).minFac = q` via verified binary-tree search,
  `Nat.log 2 q`, `orderOf (2 : ZMod T)`, non-constancy of `primRootDiffSeq p`, linear and
  `2`-adic complexity lower bounds (`ord_T(2) + ε ≤ L(s)` and `⌊log₂ q⌋ ≤ C(s)`), exact
  rational densities and 3-decimal enclosures, and boldface threshold checks.
* Row 15 (`T = 199, q = 164504919713, p = 751`): full unconditional factorization
  `2 ^ 199 - 1 = q * rem199` with primality of both `q` and `rem199` certified by a verified
  single-factor Pocklington chain, yielding `(2 ^ 199 - 1).minFac = 164504919713`,
  `Nat.log 2 q = 37`, non-constancy, complexity lower bounds, and the exact density enclosure
  `(0.266, 0.267)` (`primRootDensity_751_bounds`).

All proofs in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08003.minFac_two_pow_sub_one_199`,
  `Papers.arxiv_2105_08003.table2_row1` through `Papers.arxiv_2105_08003.table2_row15`.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §4 Table 2 (lines 375–394) and
  boldface criteria (lines 396–401).

## Formalization Notes

* Table 2 Row 8 (`T = 79, p = 331`): source prints `0.209...`; exact value is
  `80 / 331 ∈ (0.241, 0.242)` (`primRootDensity_331`, `primRootDensity_331_bounds`).
* Table 2 Row 15 (`T = 199, p = 751`): source prints `0.255...`; exact value is
  `200 / 751 ∈ (0.266, 0.267)` (`primRootDensity_751`, `primRootDensity_751_bounds`).
-/

public section

namespace Papers.arxiv_2105_08003

scoped instance instFactPrime43 : Fact (Nat.Prime 43) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime79 : Fact (Nat.Prime 79) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime139 : Fact (Nat.Prime 139) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime211 : Fact (Nat.Prime 211) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime163 : Fact (Nat.Prime 163) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime199 : Fact (Nat.Prime 199) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime271 : Fact (Nat.Prime 271) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime331 : Fact (Nat.Prime 331) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime197 : Fact (Nat.Prime 197) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime269 : Fact (Nat.Prime 269) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime499 : Fact (Nat.Prime 499) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime523 : Fact (Nat.Prime 523) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime419 : Fact (Nat.Prime 419) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime673 : Fact (Nat.Prime 673) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime751 : Fact (Nat.Prime 751) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

private lemma table2_row_core {T q kq depth logq p ord tot : ℕ} [Fact p.Prime]
    {pFacs ordFacs : List (ℕ × ℕ)} {a₁ b₁ a₂ b₂ : ℕ}
    (hT_cert : isPrimeCert 12 T = true) (hT_lt : T < 67158025) (hT2 : 2 < T)
    (hq_cert : isPrimeCert 12 q = true) (hq_lt : q < 67158025)
    (hq_pow : modPow 2 T q = 1) (hq_eq : q = 2 * T * kq + 1) (hq_lt_m : q < 2 ^ T - 1)
    (htree : checkRangeTree (2 ^ T - 1) (2 * T) kq depth 1 = true) (hcov : kq ≤ 1 + 2 ^ depth)
    (hlog_lo : 2 ^ logq ≤ q) (hlog_hi : q < 2 ^ (logq + 1))
    (hp5 : 5 ≤ p) (hp_sub : p - 1 = prodFacs pFacs) (hp_pf : allPrimesFacs pFacs = true)
    (hp_nd : allNodupBool pFacs = true) (htot : tot = totientFacs pFacs) (hper_T : T = tot - 1)
    (hord_fac : ord = prodFacs ordFacs) (hord_pf : allPrimesFacs ordFacs = true)
    (hord_lt : ord < 2 ^ 200) (hord_pow : modPow 2 ord T = 1)
    (hord_divs : ordFacs.all (fun x ↦ modPow 2 (ord / x.1) T != 1) = true)
    (ha₁b₁ : a₁ < b₁) (ha₂b₂ : a₂ < b₂) (hp_lt : p - 1 < 2 ^ 200)
    (ha₁ : isPrimRootBool p (p - 1) pFacs a₁ = true)
    (hb₁ : isPrimRootBool p (p - 1) pFacs b₁ = true)
    (hmid₁ : noPrimRootFrom p (p - 1) pFacs (a₁ + 1) (b₁ - a₁ - 1) = true)
    (ha₂ : isPrimRootBool p (p - 1) pFacs a₂ = true)
    (hb₂ : isPrimRootBool p (p - 1) pFacs b₂ = true)
    (hmid₂ : noPrimRootFrom p (p - 1) pFacs (a₂ + 1) (b₂ - a₂ - 1) = true)
    (hpar : (a₁ + b₁) % 2 ≠ (a₂ + b₂) % 2) :
    T.Prime ∧ q.Prime ∧ p.Prime ∧ primRootPeriod p = T ∧ q ∣ 2 ^ T - 1 ∧
      ¬ (2 ^ T - 1).Prime ∧ (2 ^ T - 1).minFac = q ∧ Nat.log 2 q = logq ∧
      orderOf (2 : ZMod T) = ord ∧ primRootDensity p = (tot : ℝ) / (p : ℝ) ∧
      (∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n) ∧
      ord + (if p % 4 = 1 then 1 else 0) ≤ Coding.linearComplexity (primRootDiffSeq p) ∧
      logq ≤ Coding.twoAdicComplexity (primRootDiffSeq p) := by
  have hT : T.Prime := prime_of_isPrimeCert hT_cert (by norm_num [hT_lt])
  have hq : q.Prime := prime_of_isPrimeCert hq_cert (by norm_num [hq_lt])
  have hp : p.Prime := Fact.out
  have hper : primRootPeriod p = T :=
    primRootPeriod_eq_of_cert pFacs hp_sub hp_pf hp_nd (by rw [hper_T, ← htot])
  have hqdvd : q ∣ 2 ^ T - 1 :=
    dvd_two_pow_sub_one_of_modPow (lt_trans hT_lt (by norm_num)) hq_pow
  have hnotM : ¬ (2 ^ T - 1).Prime := not_mersenne_prime_of_cert hq hqdvd hq_lt_m
  have hmin : (2 ^ T - 1).minFac = q :=
    minFac_two_pow_sub_one_eq hT hT2 hq hqdvd hq_eq htree hcov
  have hlog : Nat.log 2 q = logq := by
    have ha := Nat.le_log_of_pow_le (by norm_num) hlog_lo
    have hb := Nat.log_lt_of_lt_pow hq.ne_zero hlog_hi
    omega
  have hord : orderOf (2 : ZMod T) = ord :=
    orderOf_two_eq_of_cert ordFacs (by omega) hord_fac hord_pf hord_lt hord_pow hord_divs
  have hdens : primRootDensity p = (tot : ℝ) / (p : ℝ) :=
    primRootDensity_eq_of_cert pFacs hp_sub hp_pf hp_nd htot
  have hnc : ∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n :=
    exists_primRootDiffSeq_ne_of_cert pFacs rfl hp_sub hp_pf hp_lt ha₁b₁ ha₂b₂
      ha₁ hb₁ hmid₁ ha₂ hb₂ hmid₂ hpar
  obtain ⟨hL, hC⟩ := prime_period_bounds_of_nonconstant hp5 (hper.symm ▸ hT) hnc
  rw [hper, hord] at hL
  rw [hper, hmin, hlog] at hC
  have hL_eps : ord + (if p % 4 = 1 then 1 else 0) ≤
      Coding.linearComplexity (primRootDiffSeq p) := by
    by_cases hp4 : p % 4 = 1
    · simp only [hp4, ↓reduceIte]
      rwa [← hper, sum_primRootDiffSeq_eq_one_of_mod_four_eq_one hp4, ZMod.val_one] at hL
    · simp only [hp4, ↓reduceIte, add_zero]
      exact (Nat.le_add_right _ _).trans hL
  exact ⟨hT, hq, hp, hper, hqdvd, hnotM, hmin, hlog, hord, hdens, hnc, hL_eps, hC⟩

private def table2CertCheck (T q kq depth logq p ord tot : ℕ)
    (pFacs ordFacs : List (ℕ × ℕ)) (a₁ b₁ a₂ b₂ : ℕ) : Bool :=
  isPrimeCert 12 T && Nat.blt T 67158025 && Nat.blt 2 T &&
    isPrimeCert 12 q && Nat.blt q 67158025 &&
    (modPow 2 T q == 1) && (q == 2 * T * kq + 1) &&
    Nat.blt q (2 ^ Nat.min T 25 - 1) &&
    checkRangeTree (2 ^ T - 1) (2 * T) kq depth 1 && Nat.ble kq (1 + 2 ^ depth) &&
    Nat.ble (2 ^ logq) q && Nat.blt q (2 ^ (logq + 1)) &&
    Nat.ble 5 p && (p - 1 == prodFacs pFacs) && allPrimesFacs pFacs &&
    allNodupBool pFacs && (tot == totientFacs pFacs) && (T == tot - 1) &&
    (ord == prodFacs ordFacs) && allPrimesFacs ordFacs && Nat.blt ord 67158025 &&
    (modPow 2 ord T == 1) && ordFacs.all (fun x ↦ modPow 2 (ord / x.1) T != 1) &&
    Nat.blt a₁ b₁ && Nat.blt a₂ b₂ && Nat.blt p 67158025 &&
    isPrimRootBool p (p - 1) pFacs a₁ && isPrimRootBool p (p - 1) pFacs b₁ &&
    noPrimRootFrom p (p - 1) pFacs (a₁ + 1) (b₁ - a₁ - 1) &&
    isPrimRootBool p (p - 1) pFacs a₂ && isPrimRootBool p (p - 1) pFacs b₂ &&
    noPrimRootFrom p (p - 1) pFacs (a₂ + 1) (b₂ - a₂ - 1) &&
    ((a₁ + b₁) % 2 != (a₂ + b₂) % 2)

private lemma table2_row_cert {T q kq depth logq p ord tot : ℕ} [Fact p.Prime]
    {pFacs ordFacs : List (ℕ × ℕ)} {a₁ b₁ a₂ b₂ : ℕ}
    (hcert : table2CertCheck T q kq depth logq p ord tot pFacs ordFacs a₁ b₁ a₂ b₂ = true) :
    T.Prime ∧ q.Prime ∧ p.Prime ∧ primRootPeriod p = T ∧ q ∣ 2 ^ T - 1 ∧
      ¬ (2 ^ T - 1).Prime ∧ (2 ^ T - 1).minFac = q ∧ Nat.log 2 q = logq ∧
      orderOf (2 : ZMod T) = ord ∧ primRootDensity p = (tot : ℝ) / (p : ℝ) ∧
      (∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n) ∧
      ord + (if p % 4 = 1 then 1 else 0) ≤ Coding.linearComplexity (primRootDiffSeq p) ∧
      logq ≤ Coding.twoAdicComplexity (primRootDiffSeq p) := by
  simp only [table2CertCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.blt_eq,
    Nat.ble_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
    h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩,
    h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩
  have hpow : 2 ^ Nat.min T 25 ≤ 2 ^ T :=
    Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left _ _)
  exact table2_row_core h1 h2 h3 h4 h5 h6 h7 (by omega) h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 (lt_trans h21 (by norm_num)) h22 h23 h24 h25 (by omega) h27 h28 h29 h30 h31 h32 h33

private lemma table2_row_plain {T q kq depth logq p ord tot L : ℕ} [Fact p.Prime]
    {dens lo hi : ℝ} {pFacs ordFacs : List (ℕ × ℕ)} {a₁ b₁ a₂ b₂ : ℕ}
    (hcert : table2CertCheck T q kq depth logq p ord tot pFacs ordFacs a₁ b₁ a₂ b₂ = true)
    (hL : ord + (if p % 4 = 1 then 1 else 0) = L)
    (hdens : (tot : ℝ) / (p : ℝ) = dens) (hbounds : lo < dens ∧ dens < hi) :
    T.Prime ∧ q.Prime ∧ p.Prime ∧ primRootPeriod p = T ∧ q ∣ 2 ^ T - 1 ∧
      ¬ (2 ^ T - 1).Prime ∧ (2 ^ T - 1).minFac = q ∧ Nat.log 2 q = logq ∧
      orderOf (2 : ZMod T) = ord ∧ primRootDensity p = dens ∧
      (lo < primRootDensity p ∧ primRootDensity p < hi) ∧
      (∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n) ∧
      L ≤ Coding.linearComplexity (primRootDiffSeq p) ∧
      logq ≤ Coding.twoAdicComplexity (primRootDiffSeq p) := by
  rcases table2_row_cert hcert with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  have hp : primRootDensity p = dens := h10.trans hdens
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hp, hp ▸ hbounds, h11, hL ▸ h12, h13⟩

private lemma table2_row_ltThird {T q kq depth logq p ord tot L : ℕ} [Fact p.Prime]
    {dens lo hi : ℝ} {pFacs ordFacs : List (ℕ × ℕ)} {a₁ b₁ a₂ b₂ : ℕ}
    (hcert : table2CertCheck T q kq depth logq p ord tot pFacs ordFacs a₁ b₁ a₂ b₂ = true)
    (hL : ord + (if p % 4 = 1 then 1 else 0) = L)
    (hdens : (tot : ℝ) / (p : ℝ) = dens)
    (hbounds : lo < dens ∧ dens < hi ∧ dens < 1 / 3) :
    T.Prime ∧ q.Prime ∧ p.Prime ∧ primRootPeriod p = T ∧ q ∣ 2 ^ T - 1 ∧
      ¬ (2 ^ T - 1).Prime ∧ (2 ^ T - 1).minFac = q ∧ Nat.log 2 q = logq ∧
      orderOf (2 : ZMod T) = ord ∧ primRootDensity p = dens ∧
      (lo < primRootDensity p ∧ primRootDensity p < hi) ∧ primRootDensity p < 1 / 3 ∧
      (∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n) ∧
      L ≤ Coding.linearComplexity (primRootDiffSeq p) ∧
      logq ≤ Coding.twoAdicComplexity (primRootDiffSeq p) := by
  rcases table2_row_plain hcert hL hdens ⟨hbounds.1, hbounds.2.1⟩ with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h10 ▸ hbounds.2.2, h12, h13, h14⟩

private lemma table2_row_boldGe {T q kq depth logq p ord tot L : ℕ} [Fact p.Prime]
    {dens lo hi : ℝ} {pFacs ordFacs : List (ℕ × ℕ)} {a₁ b₁ a₂ b₂ : ℕ}
    (hcert : table2CertCheck T q kq depth logq p ord tot pFacs ordFacs a₁ b₁ a₂ b₂ = true)
    (hL : ord + (if p % 4 = 1 then 1 else 0) = L)
    (hdens : (tot : ℝ) / (p : ℝ) = dens)
    (hbold : (logq : ℝ) < (T : ℝ) / 10 ∧ lo < dens ∧ dens < hi ∧ 1 / 3 ≤ dens) :
    T.Prime ∧ q.Prime ∧ p.Prime ∧ primRootPeriod p = T ∧ q ∣ 2 ^ T - 1 ∧
      ¬ (2 ^ T - 1).Prime ∧ (2 ^ T - 1).minFac = q ∧ Nat.log 2 q = logq ∧
      (logq : ℝ) < (T : ℝ) / 10 ∧ orderOf (2 : ZMod T) = ord ∧ primRootDensity p = dens ∧
      (lo < primRootDensity p ∧ primRootDensity p < hi) ∧ 1 / 3 ≤ primRootDensity p ∧
      (∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n) ∧
      L ≤ Coding.linearComplexity (primRootDiffSeq p) ∧
      logq ≤ Coding.twoAdicComplexity (primRootDiffSeq p) := by
  rcases table2_row_plain hcert hL hdens ⟨hbold.2.1, hbold.2.2.1⟩ with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hbold.1, h9, h10, h11, h10 ▸ hbold.2.2.2, h12, h13, h14⟩

private lemma table2_row_boldLt {T q kq depth logq p ord tot L : ℕ} [Fact p.Prime]
    {dens lo hi : ℝ} {pFacs ordFacs : List (ℕ × ℕ)} {a₁ b₁ a₂ b₂ : ℕ}
    (hcert : table2CertCheck T q kq depth logq p ord tot pFacs ordFacs a₁ b₁ a₂ b₂ = true)
    (hL : ord + (if p % 4 = 1 then 1 else 0) = L)
    (hdens : (tot : ℝ) / (p : ℝ) = dens)
    (hbold : (logq : ℝ) < (T : ℝ) / 10 ∧ lo < dens ∧ dens < hi ∧ dens < 1 / 3) :
    T.Prime ∧ q.Prime ∧ p.Prime ∧ primRootPeriod p = T ∧ q ∣ 2 ^ T - 1 ∧
      ¬ (2 ^ T - 1).Prime ∧ (2 ^ T - 1).minFac = q ∧ Nat.log 2 q = logq ∧
      (logq : ℝ) < (T : ℝ) / 10 ∧ orderOf (2 : ZMod T) = ord ∧ primRootDensity p = dens ∧
      (lo < primRootDensity p ∧ primRootDensity p < hi) ∧ primRootDensity p < 1 / 3 ∧
      (∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n) ∧
      L ≤ Coding.linearComplexity (primRootDiffSeq p) ∧
      logq ≤ Coding.twoAdicComplexity (primRootDiffSeq p) := by
  rcases table2_row_plain hcert hL hdens ⟨hbold.2.1, hbold.2.2.1⟩ with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hbold.1, h9, h10, h11, h10 ▸ hbold.2.2.2, h12, h13, h14⟩

/-! ### 1. Section 4 Table 2 verifications (Rows 1–14) -/

/-- Complete Section 4 Table 2 Row 1 verification (`(T, q, p) = (11, 23, 43)`). -/
theorem table2_row1 :
    Nat.Prime 11 ∧ Nat.Prime 23 ∧ Nat.Prime 43 ∧ primRootPeriod 43 = 11 ∧ 23 ∣ 2 ^ 11 - 1 ∧
      ¬ (2 ^ 11 - 1).Prime ∧ (2 ^ 11 - 1).minFac = 23 ∧ Nat.log 2 23 = 4 ∧
      orderOf (2 : ZMod 11) = 10 ∧ primRootDensity 43 = 12 / 43 ∧
      ((0.279 : ℝ) < primRootDensity 43 ∧ primRootDensity 43 < 0.280) ∧
      (∃ m n, primRootDiffSeq 43 m ≠ primRootDiffSeq 43 n) ∧
      10 ≤ Coding.linearComplexity (primRootDiffSeq 43) ∧
      4 ≤ Coding.twoAdicComplexity (primRootDiffSeq 43) :=
  table2_row_plain (T := 11) (q := 23) (kq := 1) (depth := 1) (logq := 4) (p := 43)
    (ord := 10) (tot := 12) (L := 10) (dens := 12 / 43) (lo := 0.279) (hi := 0.280)
    (pFacs := [(2, 1), (3, 1), (7, 1)]) (ordFacs := [(2, 1), (5, 1)])
    (a₁ := 3) (b₁ := 5) (a₂ := 18) (b₂ := 19)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 2 verification (`(T, q, p) = (23, 47, 79)`). -/
theorem table2_row2 :
    Nat.Prime 23 ∧ Nat.Prime 47 ∧ Nat.Prime 79 ∧ primRootPeriod 79 = 23 ∧ 47 ∣ 2 ^ 23 - 1 ∧
      ¬ (2 ^ 23 - 1).Prime ∧ (2 ^ 23 - 1).minFac = 47 ∧ Nat.log 2 47 = 5 ∧
      orderOf (2 : ZMod 23) = 11 ∧ primRootDensity 79 = 24 / 79 ∧
      ((0.303 : ℝ) < primRootDensity 79 ∧ primRootDensity 79 < 0.304) ∧
      (∃ m n, primRootDiffSeq 79 m ≠ primRootDiffSeq 79 n) ∧
      11 ≤ Coding.linearComplexity (primRootDiffSeq 79) ∧
      5 ≤ Coding.twoAdicComplexity (primRootDiffSeq 79) :=
  table2_row_plain (T := 23) (q := 47) (kq := 1) (depth := 1) (logq := 5) (p := 79)
    (ord := 11) (tot := 24) (L := 11) (dens := 24 / 79) (lo := 0.303) (hi := 0.304)
    (pFacs := [(2, 1), (3, 1), (13, 1)]) (ordFacs := [(11, 1)])
    (a₁ := 35) (b₁ := 37) (a₂ := 6) (b₂ := 7)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 3 verification (`(T, q, p) = (43, 431, 139)`). -/
theorem table2_row3 :
    Nat.Prime 43 ∧ Nat.Prime 431 ∧ Nat.Prime 139 ∧ primRootPeriod 139 = 43 ∧ 431 ∣ 2 ^ 43 - 1 ∧
      ¬ (2 ^ 43 - 1).Prime ∧ (2 ^ 43 - 1).minFac = 431 ∧ Nat.log 2 431 = 8 ∧
      orderOf (2 : ZMod 43) = 14 ∧ primRootDensity 139 = 44 / 139 ∧
      ((0.316 : ℝ) < primRootDensity 139 ∧ primRootDensity 139 < 0.317) ∧
      (∃ m n, primRootDiffSeq 139 m ≠ primRootDiffSeq 139 n) ∧
      14 ≤ Coding.linearComplexity (primRootDiffSeq 139) ∧
      8 ≤ Coding.twoAdicComplexity (primRootDiffSeq 139) :=
  table2_row_plain (T := 43) (q := 431) (kq := 5) (depth := 3) (logq := 8) (p := 139)
    (ord := 14) (tot := 44) (L := 14) (dens := 44 / 139) (lo := 0.316) (hi := 0.317)
    (pFacs := [(2, 1), (3, 1), (23, 1)]) (ordFacs := [(2, 1), (7, 1)])
    (a₁ := 15) (b₁ := 17) (a₂ := 2) (b₂ := 3)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 4 verification (`(T, q, p) = (47, 2351, 211)`). -/
theorem table2_row4 :
    Nat.Prime 47 ∧ Nat.Prime 2351 ∧ Nat.Prime 211 ∧ primRootPeriod 211 = 47 ∧
      2351 ∣ 2 ^ 47 - 1 ∧ ¬ (2 ^ 47 - 1).Prime ∧ (2 ^ 47 - 1).minFac = 2351 ∧
      Nat.log 2 2351 = 11 ∧ orderOf (2 : ZMod 47) = 23 ∧ primRootDensity 211 = 48 / 211 ∧
      ((0.227 : ℝ) < primRootDensity 211 ∧ primRootDensity 211 < 0.228) ∧
      (∃ m n, primRootDiffSeq 211 m ≠ primRootDiffSeq 211 n) ∧
      23 ≤ Coding.linearComplexity (primRootDiffSeq 211) ∧
      11 ≤ Coding.twoAdicComplexity (primRootDiffSeq 211) :=
  table2_row_plain (T := 47) (q := 2351) (kq := 25) (depth := 5) (logq := 11) (p := 211)
    (ord := 23) (tot := 48) (L := 23) (dens := 48 / 211) (lo := 0.227) (hi := 0.228)
    (pFacs := [(2, 1), (3, 1), (5, 1), (7, 1)]) (ordFacs := [(23, 1)])
    (a₁ := 39) (b₁ := 41) (a₂ := 2) (b₂ := 3)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 5 verification (`(T, q, p) = (53, 6361, 163)`). -/
theorem table2_row5 :
    Nat.Prime 53 ∧ Nat.Prime 6361 ∧ Nat.Prime 163 ∧ primRootPeriod 163 = 53 ∧
      6361 ∣ 2 ^ 53 - 1 ∧ ¬ (2 ^ 53 - 1).Prime ∧ (2 ^ 53 - 1).minFac = 6361 ∧
      Nat.log 2 6361 = 12 ∧ orderOf (2 : ZMod 53) = 52 ∧ primRootDensity 163 = 54 / 163 ∧
      ((0.331 : ℝ) < primRootDensity 163 ∧ primRootDensity 163 < 0.332) ∧
      primRootDensity 163 < 1 / 3 ∧
      (∃ m n, primRootDiffSeq 163 m ≠ primRootDiffSeq 163 n) ∧
      52 ≤ Coding.linearComplexity (primRootDiffSeq 163) ∧
      12 ≤ Coding.twoAdicComplexity (primRootDiffSeq 163) :=
  table2_row_ltThird (T := 53) (q := 6361) (kq := 60) (depth := 6) (logq := 12) (p := 163)
    (ord := 52) (tot := 54) (L := 52) (dens := 54 / 163) (lo := 0.331) (hi := 0.332)
    (pFacs := [(2, 1), (3, 4)]) (ordFacs := [(2, 2), (13, 1)])
    (a₁ := 42) (b₁ := 44) (a₂ := 2) (b₂ := 3)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 6 verification (`(T, q, p) = (59, 179951, 199)`). -/
theorem table2_row6 :
    Nat.Prime 59 ∧ Nat.Prime 179951 ∧ Nat.Prime 199 ∧ primRootPeriod 199 = 59 ∧
      179951 ∣ 2 ^ 59 - 1 ∧ ¬ (2 ^ 59 - 1).Prime ∧ (2 ^ 59 - 1).minFac = 179951 ∧
      Nat.log 2 179951 = 17 ∧ orderOf (2 : ZMod 59) = 58 ∧ primRootDensity 199 = 60 / 199 ∧
      ((0.301 : ℝ) < primRootDensity 199 ∧ primRootDensity 199 < 0.302) ∧
      (∃ m n, primRootDiffSeq 199 m ≠ primRootDiffSeq 199 n) ∧
      58 ≤ Coding.linearComplexity (primRootDiffSeq 199) ∧
      17 ≤ Coding.twoAdicComplexity (primRootDiffSeq 199) :=
  table2_row_plain (T := 59) (q := 179951) (kq := 1525) (depth := 11) (logq := 17) (p := 199)
    (ord := 58) (tot := 60) (L := 58) (dens := 60 / 199) (lo := 0.301) (hi := 0.302)
    (pFacs := [(2, 1), (3, 2), (11, 1)]) (ordFacs := [(2, 1), (29, 1)])
    (a₁ := 39) (b₁ := 41) (a₂ := 38) (b₂ := 39)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 7 verification (`(T, q, p) = (71, 228479, 271)`). -/
theorem table2_row7 :
    Nat.Prime 71 ∧ Nat.Prime 228479 ∧ Nat.Prime 271 ∧ primRootPeriod 271 = 71 ∧
      228479 ∣ 2 ^ 71 - 1 ∧ ¬ (2 ^ 71 - 1).Prime ∧ (2 ^ 71 - 1).minFac = 228479 ∧
      Nat.log 2 228479 = 17 ∧ orderOf (2 : ZMod 71) = 35 ∧ primRootDensity 271 = 72 / 271 ∧
      ((0.265 : ℝ) < primRootDensity 271 ∧ primRootDensity 271 < 0.266) ∧
      (∃ m n, primRootDiffSeq 271 m ≠ primRootDiffSeq 271 n) ∧
      35 ≤ Coding.linearComplexity (primRootDiffSeq 271) ∧
      17 ≤ Coding.twoAdicComplexity (primRootDiffSeq 271) :=
  table2_row_plain (T := 71) (q := 228479) (kq := 1609) (depth := 11) (logq := 17) (p := 271)
    (ord := 35) (tot := 72) (L := 35) (dens := 72 / 271) (lo := 0.265) (hi := 0.266)
    (pFacs := [(2, 1), (3, 3), (5, 1)]) (ordFacs := [(5, 1), (7, 1)])
    (a₁ := 46) (b₁ := 48) (a₂ := 42) (b₂ := 43)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 8 verification (`(T, q, p) = (79, 2687, 331)`), including the
exact density enclosure `(0.241, 0.242)` correcting `0.209...`. -/
theorem table2_row8 :
    Nat.Prime 79 ∧ Nat.Prime 2687 ∧ Nat.Prime 331 ∧ primRootPeriod 331 = 79 ∧
      2687 ∣ 2 ^ 79 - 1 ∧ ¬ (2 ^ 79 - 1).Prime ∧ (2 ^ 79 - 1).minFac = 2687 ∧
      Nat.log 2 2687 = 11 ∧ orderOf (2 : ZMod 79) = 39 ∧ primRootDensity 331 = 80 / 331 ∧
      ((0.241 : ℝ) < primRootDensity 331 ∧ primRootDensity 331 < 0.242) ∧
      (∃ m n, primRootDiffSeq 331 m ≠ primRootDiffSeq 331 n) ∧
      39 ≤ Coding.linearComplexity (primRootDiffSeq 331) ∧
      11 ≤ Coding.twoAdicComplexity (primRootDiffSeq 331) :=
  table2_row_plain (T := 79) (q := 2687) (kq := 17) (depth := 4) (logq := 11) (p := 331)
    (ord := 39) (tot := 80) (L := 39) (dens := 80 / 331) (lo := 0.241) (hi := 0.242)
    (pFacs := [(2, 1), (3, 1), (5, 1), (11, 1)]) (ordFacs := [(3, 1), (13, 1)])
    (a₁ := 35) (b₁ := 37) (a₂ := 28) (b₂ := 29)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 9 verification (`(T, q, p) = (83, 167, 197)`, bold
`⌊log₂ q⌋ = 7 < 83 / 10` and `1 / 3 ≤ η(197)`). -/
theorem table2_row9 :
    Nat.Prime 83 ∧ Nat.Prime 167 ∧ Nat.Prime 197 ∧ primRootPeriod 197 = 83 ∧
      167 ∣ 2 ^ 83 - 1 ∧ ¬ (2 ^ 83 - 1).Prime ∧ (2 ^ 83 - 1).minFac = 167 ∧
      Nat.log 2 167 = 7 ∧ (7 : ℝ) < 83 / 10 ∧ orderOf (2 : ZMod 83) = 82 ∧
      primRootDensity 197 = 84 / 197 ∧
      ((0.426 : ℝ) < primRootDensity 197 ∧ primRootDensity 197 < 0.427) ∧
      1 / 3 ≤ primRootDensity 197 ∧
      (∃ m n, primRootDiffSeq 197 m ≠ primRootDiffSeq 197 n) ∧
      83 ≤ Coding.linearComplexity (primRootDiffSeq 197) ∧
      7 ≤ Coding.twoAdicComplexity (primRootDiffSeq 197) :=
  table2_row_boldGe (T := 83) (q := 167) (kq := 1) (depth := 1) (logq := 7) (p := 197)
    (ord := 82) (tot := 84) (L := 83) (dens := 84 / 197) (lo := 0.426) (hi := 0.427)
    (pFacs := [(2, 2), (7, 2)]) (ordFacs := [(2, 1), (41, 1)])
    (a₁ := 3) (b₁ := 5) (a₂ := 2) (b₂ := 3)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 10 verification (`(T, q, p) = (131, 263, 269)`, bold
`⌊log₂ q⌋ = 8 < 131 / 10` and `1 / 3 ≤ η(269)`). -/
theorem table2_row10 :
    Nat.Prime 131 ∧ Nat.Prime 263 ∧ Nat.Prime 269 ∧ primRootPeriod 269 = 131 ∧
      263 ∣ 2 ^ 131 - 1 ∧ ¬ (2 ^ 131 - 1).Prime ∧ (2 ^ 131 - 1).minFac = 263 ∧
      Nat.log 2 263 = 8 ∧ (8 : ℝ) < 131 / 10 ∧ orderOf (2 : ZMod 131) = 130 ∧
      primRootDensity 269 = 132 / 269 ∧
      ((0.490 : ℝ) < primRootDensity 269 ∧ primRootDensity 269 < 0.491) ∧
      1 / 3 ≤ primRootDensity 269 ∧
      (∃ m n, primRootDiffSeq 269 m ≠ primRootDiffSeq 269 n) ∧
      131 ≤ Coding.linearComplexity (primRootDiffSeq 269) ∧
      8 ≤ Coding.twoAdicComplexity (primRootDiffSeq 269) :=
  table2_row_boldGe (T := 131) (q := 263) (kq := 1) (depth := 1) (logq := 8) (p := 269)
    (ord := 130) (tot := 132) (L := 131) (dens := 132 / 269) (lo := 0.490) (hi := 0.491)
    (pFacs := [(2, 2), (67, 1)]) (ordFacs := [(2, 1), (5, 1), (13, 1)])
    (a₁ := 8) (b₁ := 10) (a₂ := 2) (b₂ := 3)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 11 verification (`(T, q, p) = (163, 150287, 499)`). -/
theorem table2_row11 :
    Nat.Prime 163 ∧ Nat.Prime 150287 ∧ Nat.Prime 499 ∧ primRootPeriod 499 = 163 ∧
      150287 ∣ 2 ^ 163 - 1 ∧ ¬ (2 ^ 163 - 1).Prime ∧ (2 ^ 163 - 1).minFac = 150287 ∧
      Nat.log 2 150287 = 17 ∧ orderOf (2 : ZMod 163) = 162 ∧ primRootDensity 499 = 164 / 499 ∧
      ((0.328 : ℝ) < primRootDensity 499 ∧ primRootDensity 499 < 0.329) ∧
      primRootDensity 499 < 1 / 3 ∧
      (∃ m n, primRootDiffSeq 499 m ≠ primRootDiffSeq 499 n) ∧
      162 ≤ Coding.linearComplexity (primRootDiffSeq 499) ∧
      17 ≤ Coding.twoAdicComplexity (primRootDiffSeq 499) :=
  table2_row_ltThird (T := 163) (q := 150287) (kq := 461) (depth := 9) (logq := 17) (p := 499)
    (ord := 162) (tot := 164) (L := 162) (dens := 164 / 499) (lo := 0.328) (hi := 0.329)
    (pFacs := [(2, 1), (3, 1), (83, 1)]) (ordFacs := [(2, 1), (3, 4)])
    (a₁ := 15) (b₁ := 17) (a₂ := 10) (b₂ := 11)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 12 verification (`(T, q, p) = (167, 2349023, 523)`). -/
theorem table2_row12 :
    Nat.Prime 167 ∧ Nat.Prime 2349023 ∧ Nat.Prime 523 ∧ primRootPeriod 523 = 167 ∧
      2349023 ∣ 2 ^ 167 - 1 ∧ ¬ (2 ^ 167 - 1).Prime ∧ (2 ^ 167 - 1).minFac = 2349023 ∧
      Nat.log 2 2349023 = 21 ∧ orderOf (2 : ZMod 167) = 83 ∧ primRootDensity 523 = 168 / 523 ∧
      ((0.321 : ℝ) < primRootDensity 523 ∧ primRootDensity 523 < 0.322) ∧
      primRootDensity 523 < 1 / 3 ∧
      (∃ m n, primRootDiffSeq 523 m ≠ primRootDiffSeq 523 n) ∧
      83 ≤ Coding.linearComplexity (primRootDiffSeq 523) ∧
      21 ≤ Coding.twoAdicComplexity (primRootDiffSeq 523) :=
  table2_row_ltThird (T := 167) (q := 2349023) (kq := 7033) (depth := 13) (logq := 21) (p := 523)
    (ord := 83) (tot := 168) (L := 83) (dens := 168 / 523) (lo := 0.321) (hi := 0.322)
    (pFacs := [(2, 1), (3, 2), (29, 1)]) (ordFacs := [(83, 1)])
    (a₁ := 30) (b₁ := 32) (a₂ := 21) (b₂ := 22)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 13 verification (`(T, q, p) = (179, 359, 419)`, bold
`⌊log₂ q⌋ = 8 < 179 / 10` and `1 / 3 ≤ η(419)`). -/
theorem table2_row13 :
    Nat.Prime 179 ∧ Nat.Prime 359 ∧ Nat.Prime 419 ∧ primRootPeriod 419 = 179 ∧
      359 ∣ 2 ^ 179 - 1 ∧ ¬ (2 ^ 179 - 1).Prime ∧ (2 ^ 179 - 1).minFac = 359 ∧
      Nat.log 2 359 = 8 ∧ (8 : ℝ) < 179 / 10 ∧ orderOf (2 : ZMod 179) = 178 ∧
      primRootDensity 419 = 180 / 419 ∧
      ((0.429 : ℝ) < primRootDensity 419 ∧ primRootDensity 419 < 0.430) ∧
      1 / 3 ≤ primRootDensity 419 ∧
      (∃ m n, primRootDiffSeq 419 m ≠ primRootDiffSeq 419 n) ∧
      178 ≤ Coding.linearComplexity (primRootDiffSeq 419) ∧
      8 ≤ Coding.twoAdicComplexity (primRootDiffSeq 419) :=
  table2_row_boldGe (T := 179) (q := 359) (kq := 1) (depth := 1) (logq := 8) (p := 419)
    (ord := 178) (tot := 180) (L := 178) (dens := 180 / 419) (lo := 0.429) (hi := 0.430)
    (pFacs := [(2, 1), (11, 1), (19, 1)]) (ordFacs := [(2, 1), (89, 1)])
    (a₁ := 6) (b₁ := 8) (a₂ := 10) (b₂ := 11)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Complete Section 4 Table 2 Row 14 verification (`(T, q, p) = (191, 383, 673)`, bold
`⌊log₂ q⌋ = 8 < 191 / 10`). -/
theorem table2_row14 :
    Nat.Prime 191 ∧ Nat.Prime 383 ∧ Nat.Prime 673 ∧ primRootPeriod 673 = 191 ∧
      383 ∣ 2 ^ 191 - 1 ∧ ¬ (2 ^ 191 - 1).Prime ∧ (2 ^ 191 - 1).minFac = 383 ∧
      Nat.log 2 383 = 8 ∧ (8 : ℝ) < 191 / 10 ∧ orderOf (2 : ZMod 191) = 95 ∧
      primRootDensity 673 = 192 / 673 ∧
      ((0.285 : ℝ) < primRootDensity 673 ∧ primRootDensity 673 < 0.286) ∧
      primRootDensity 673 < 1 / 3 ∧
      (∃ m n, primRootDiffSeq 673 m ≠ primRootDiffSeq 673 n) ∧
      96 ≤ Coding.linearComplexity (primRootDiffSeq 673) ∧
      8 ≤ Coding.twoAdicComplexity (primRootDiffSeq 673) :=
  table2_row_boldLt (T := 191) (q := 383) (kq := 1) (depth := 1) (logq := 8) (p := 673)
    (ord := 95) (tot := 192) (L := 96) (dens := 192 / 673) (lo := 0.285) (hi := 0.286)
    (pFacs := [(2, 5), (3, 1), (7, 1)]) (ordFacs := [(5, 1), (19, 1)])
    (a₁ := 17) (b₁ := 19) (a₂ := 19) (b₂ := 20)
    rfl rfl (by norm_num) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 2. Section 4 Table 2 Row 15 (`T = 199, q = 164504919713, p = 751`) -/

private def evalDigits8 : ℕ → List (ℕ × ℕ) → ℕ
  | e, [] => e
  | e, (d, _) :: rest => evalDigits8 (e * 256 + d) rest

private def checkPowTrace (a m target cur : ℕ) : List (ℕ × ℕ) → Bool
  | [] => cur == target
  | (d, next) :: rest =>
    Nat.blt d 256 &&
      ((modPow cur 256 m * modPow a d m) % m == next) &&
      checkPowTrace a m target next rest

private lemma pow_mod_of_checkPowTrace {a m target cur e₀ : ℕ}
    {steps : List (ℕ × ℕ)} (hcur : a ^ e₀ % m = cur)
    (htrace : checkPowTrace a m target cur steps = true) :
    a ^ evalDigits8 e₀ steps % m = target := by
  induction steps generalizing cur e₀ with
  | nil =>
    simp only [checkPowTrace, beq_iff_eq] at htrace
    simpa [evalDigits8, htrace] using hcur
  | cons hd rest ih =>
    rcases hd with ⟨d, next⟩
    simp only [checkPowTrace, Bool.and_eq_true, beq_iff_eq] at htrace
    rcases htrace with ⟨⟨hd_lt, hstep⟩, hrest⟩
    have hd_nat : d < 2 ^ 200 := lt_trans (Nat.blt_eq.mp hd_lt) (by norm_num)
    have heq : a ^ (e₀ * 256 + d) % m = next := by
      have h256 : 256 < 2 ^ 200 := by norm_num
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ e₀) 256 m, hcur]
      rw [modPow_eq h256, modPow_eq hd_nat] at hstep
      exact hstep
    exact ih heq hrest

private lemma pockStepTrace {n q a r : ℕ} {tFull tPart : List (ℕ × ℕ)} (hq : q.Prime)
    (hn : 2 ≤ n) (hdvd : q ∣ n - 1) (hsq : n < (q + 1) ^ 2) (he : n - 1 < 2 ^ 200)
    (he1 : evalDigits8 0 tFull = n - 1) (ht1 : checkPowTrace a n 1 1 tFull = true)
    (he2 : evalDigits8 0 tPart = (n - 1) / q) (ht2 : checkPowTrace a n r 1 tPart = true)
    (hr : 1 < r) (hgcd : Nat.gcd (r - 1) n = 1) : n.Prime := by
  have h0 : a ^ 0 % n = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h1 : modPow a (n - 1) n = 1 := by
    rw [modPow_eq he, ← he1]
    exact pow_mod_of_checkPowTrace h0 ht1
  have hdiv_lt : (n - 1) / q < 2 ^ 200 := lt_of_le_of_lt (Nat.div_le_self _ _) he
  have h2 : modPow a ((n - 1) / q) n = r := by
    rw [modPow_eq hdiv_lt, ← he2]
    exact pow_mod_of_checkPowTrace h0 ht2
  exact prime_of_pocklington hn hq hdvd hsq he h1 (by rwa [h2]) (by rwa [h2])

/-- Unconditional smallest prime divisor of `2 ^ 199 - 1` via verified Pocklington chains for
`q = 164504919713` and its prime cofactor `(2 ^ 199 - 1) / q`. -/
theorem minFac_two_pow_sub_one_199 :
    Nat.Prime 164504919713 ∧
      Nat.Prime 4884164093883941177660049098586324302977543600799 ∧
      (2 ^ 199 - 1).minFac = 164504919713 := by
  have hp5333 : Nat.Prime 5333 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp3690437 : Nat.Prime 3690437 :=
    pockStepTrace (a := 2) (r := 1881474)
      (tFull := [(56, 3237695), (79, 1652215), (196, 1)])
      (tPart := [(2, 4), (180, 1881474)])
      hp5333 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalDigits8]) rfl (by norm_num [evalDigits8]) rfl
      (by norm_num) (by norm_num)
  have hq : Nat.Prime 164504919713 :=
    pockStepTrace (a := 3) (r := 53499022480)
      (tFull := [
          (38, 157869166455), (77, 76213895131), (65, 27950494575), (222, 79984117843), (160, 1)])
      (tPart := [(174, 123367150670), (32, 53499022480)])
      hp3690437 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalDigits8]) rfl (by norm_num [evalDigits8]) rfl
      (by norm_num) (by norm_num)
  have hp86743 : Nat.Prime 86743 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp4684123 : Nat.Prime 4684123 :=
    pockStepTrace (a := 2) (r := 1839517)
      (tFull := [(71, 3309045), (121, 2697226), (90, 1)])
      (tPart := [(54, 1839517)])
      hp86743 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalDigits8]) rfl (by norm_num [evalDigits8]) rfl
      (by norm_num) (by norm_num)
  have hp112522002707 : Nat.Prime 112522002707 :=
    pockStepTrace (a := 2) (r := 35976607604)
      (tFull := [
          (26, 67108864), (50, 110941732502), (213, 6782944563), (129, 79137057093), (18, 1)])
      (tPart := [(93, 59210256510), (214, 35976607604)])
      hp4684123 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalDigits8]) rfl (by norm_num [evalDigits8]) rfl
      (by norm_num) (by norm_num)
  have hp544746695517252923 : Nat.Prime 544746695517252923 :=
    pockStepTrace (a := 2) (r := 58176213522124600)
      (tFull := [
          (7, 128), (143, 504898675314883489), (84, 474996795093573332), (59, 75190097355993635),
          (190, 464461244004139551), (223, 389090982827989910), (173, 177650809783036896),
          (58, 1)])
      (tPart := [(73, 459505556676501341), (223, 493787726689349206), (30, 58176213522124600)])
      hp112522002707 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalDigits8]) rfl (by norm_num [evalDigits8]) rfl
      (by norm_num) (by norm_num)
  have hp10894933910345058461 : Nat.Prime 10894933910345058461 :=
    pockStepTrace (a := 2) (r := 1048576)
      (tFull := [
          (151, 9356276681923722619), (50, 4265000513226201176), (148, 6183830123301313744),
          (170, 6598346983204547096), (233, 825330785581137249), (121, 10144048058181615786),
          (136, 2128351093041085977), (156, 1)])
      (tPart := [(20, 1048576)])
      hp544746695517252923 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalDigits8]) rfl (by norm_num [evalDigits8]) rfl
      (by norm_num) (by norm_num)
  have hp21789867820690116923 : Nat.Prime 21789867820690116923 :=
    pockStepTrace (a := 2) (r := 4)
      (tFull := [
          (1, 2), (46, 18841879014365709968), (101, 11827165409272467556),
          (41, 577562050824096363), (85, 19189749818907589113), (210, 18820590514050369512),
          (243, 13691604170088813691), (17, 9119810317953897638), (58, 1)])
      (tPart := [(2, 4)])
      hp10894933910345058461 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalDigits8]) rfl (by norm_num [evalDigits8]) rfl
      (by norm_num) (by norm_num)
  have hp950730248890788022133396044477987 : Nat.Prime 950730248890788022133396044477987 :=
    pockStepTrace (a := 2) (r := 626249615555100915421412124983677)
      (tFull := [
          (46, 70368744177664), (223, 689048965912190830097352121315359),
          (231, 795040984615328557843679250328491), (29, 373828840381367741681224684900188),
          (166, 204493913885462701903998061169350), (113, 575098463628695561891125080992584),
          (213, 822188781721200375997837927408303), (246, 884055591479971011806390571357116),
          (60, 899292066438884832056971677549099), (71, 550632675166556184825333155292670),
          (24, 567652011658075242105921856226113), (247, 465132258813274761800057519841849),
          (118, 451541699802649134149834921516860), (34, 1)])
      (tPart := [
          (39, 549755813888), (174, 780657237298858084785966630606223),
          (207, 108148299702559900930516608863193), (118, 557046824539044227602915088592748),
          (64, 431667975548778060952639287799649), (70, 626249615555100915421412124983677)])
      hp21789867820690116923 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalDigits8]) rfl (by norm_num [evalDigits8]) rfl
      (by norm_num) (by norm_num)
  have hrem : Nat.Prime 4884164093883941177660049098586324302977543600799 :=
    pockStepTrace (a := 3) (r := 1510657478851102241972954435541843965273478682361)
      (tFull := [
          (3, 27), (87, 4830837471073663655004447832911602277394705335609),
          (133, 2630191968079453867758319047333106523987484632066),
          (126, 4338932084820307579170799363464108810368272770278),
          (28, 4669050172775922329129679552347623476774106870538),
          (31, 1586884605729594898435142431166197905617872531058),
          (195, 1046252529175608542733222457846103837693705077988),
          (77, 995703228725853496761034150014371420598957569403),
          (107, 3584359143634313406959524840531265971056523786145),
          (18, 364095670410050839770123385098533102026783051301),
          (216, 593473312452542903607409471415318080655285862728),
          (205, 3131065525978329683621605332549156012294808418113),
          (57, 2874334635985805127403457487433664120618813135170),
          (139, 1331873609328798666485548600427127619764093198820),
          (155, 3036335356509114806947856706944268237569227161208),
          (126, 1692355039147534073318777397372688534990571363129),
          (189, 2682428613623506235146486086628461373050052857930),
          (149, 1482282163219558813472162059555522302648808227010),
          (62, 2822827110566633749374859313854924637032096334921),
          (122, 1455605080602808316046051936491174787091748197829), (158, 1)])
      (tPart := [
          (18, 387420489), (64, 4883889836902939819942803370708159705390584899281),
          (83, 356804714069008991471115872543254848273134100851),
          (96, 716206268391029461512366949883192873941322535398),
          (104, 3256867817749113966020131386022375227876739546307),
          (97, 857543013442475181307318040111855772242241212450),
          (202, 1510657478851102241972954435541843965273478682361)])
      hp950730248890788022133396044477987 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalDigits8]) rfl (by norm_num [evalDigits8]) rfl
      (by norm_num) (by norm_num)
  have hmul : 2 ^ 199 - 1 =
      164504919713 * 4884164093883941177660049098586324302977543600799 := by norm_num
  exact ⟨hq, hrem, minFac_eq_of_eq_mul_prime hmul hq hrem (by norm_num)⟩

/-- Complete Section 4 Table 2 Row 15 verification (`(T, q, p) = (199, 164504919713, 751)`),
including the exact density enclosure `(0.266, 0.267)` correcting `0.255...`. -/
theorem table2_row15 :
    Nat.Prime 199 ∧ Nat.Prime 164504919713 ∧ Nat.Prime 751 ∧ primRootPeriod 751 = 199 ∧
      164504919713 ∣ 2 ^ 199 - 1 ∧ ¬ (2 ^ 199 - 1).Prime ∧
      (2 ^ 199 - 1).minFac = 164504919713 ∧ Nat.log 2 164504919713 = 37 ∧
      orderOf (2 : ZMod 199) = 99 ∧ primRootDensity 751 = 200 / 751 ∧
      ((0.266 : ℝ) < primRootDensity 751 ∧ primRootDensity 751 < 0.267) ∧
      (∃ m n, primRootDiffSeq 751 m ≠ primRootDiffSeq 751 n) ∧
      99 ≤ Coding.linearComplexity (primRootDiffSeq 751) ∧
      37 ≤ Coding.twoAdicComplexity (primRootDiffSeq 751) := by
  have hT : Nat.Prime 199 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  obtain ⟨hq, _, hmin⟩ := minFac_two_pow_sub_one_199
  have hp : Nat.Prime 751 := Fact.out
  have hper : primRootPeriod 751 = 199 :=
    primRootPeriod_eq_of_cert (p := 751) (T := 199) [(2, 1), (3, 1), (5, 3)] rfl rfl rfl rfl
  have hqdvd : 164504919713 ∣ 2 ^ 199 - 1 := hmin ▸ Nat.minFac_dvd (2 ^ 199 - 1)
  have hq_lt_m : 164504919713 < 2 ^ 199 - 1 := by
    have : 2 ^ 38 < 2 ^ 199 := Nat.pow_lt_pow_right (by omega) (by omega)
    have : 164504919713 < 2 ^ 38 - 1 := by norm_num
    omega
  have hnotM : ¬ (2 ^ 199 - 1).Prime := not_mersenne_prime_of_cert hq hqdvd hq_lt_m
  have hlog : Nat.log 2 164504919713 = 37 := by
    have ha := Nat.le_log_of_pow_le (by norm_num) (by norm_num : 2 ^ 37 ≤ 164504919713)
    have hb := Nat.log_lt_of_lt_pow hq.ne_zero (by norm_num : 164504919713 < 2 ^ 38)
    omega
  have hord : orderOf (2 : ZMod 199) = 99 :=
    orderOf_two_eq_of_cert (T := 199) (ord := 99) [(3, 2), (11, 1)] (by norm_num) rfl rfl
      (by norm_num) rfl rfl
  have hnc : ∃ m n, primRootDiffSeq 751 m ≠ primRootDiffSeq 751 n :=
    exists_primRootDiffSeq_ne_of_cert [(2, 1), (3, 1), (5, 3)] (a₁ := 12) (b₁ := 14)
      (a₂ := 14) (b₂ := 15) rfl rfl rfl (by norm_num) (by omega) (by omega)
      rfl rfl rfl rfl rfl rfl (by decide)
  obtain ⟨hL, hC⟩ := prime_period_bounds_of_nonconstant (p := 751) (by norm_num)
    (hper.symm ▸ hT) hnc
  rw [hper, hord] at hL
  rw [hper, hmin, hlog] at hC
  exact ⟨hT, hq, hp, hper, hqdvd, hnotM, hmin, hlog, hord, primRootDensity_751,
    primRootDensity_751_bounds, hnc, (Nat.le_add_right _ _).trans hL, hC⟩

end Papers.arxiv_2105_08003

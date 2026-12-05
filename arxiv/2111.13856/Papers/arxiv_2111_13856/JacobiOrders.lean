module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Davis, "Benchmarks for quantum
   computers from Shor's algorithm", arXiv:2111.13856, https://arxiv.org/abs/2111.13856.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2111_13856.ChoiceProbabilities
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Jacobi Criteria for `c_q`, Order Bounds, and Register Size (`arXiv:2111.13856`, §4.3–4.4)

This module formalizes Sections 4.3 and 4.4 of E. D. Davis,
*Benchmarks for quantum computers from Shor's algorithm* (`arXiv:2111.13856`): Table 1
(``), the Jacobi symbol formulas (`eq:minus1`, `eq:plus2`), the sign test `s_k`
(`main.tex:711-716`), order 2-adic valuation bounds for Choices L and L̄ (`main.tex:720-734`),
the Carmichael-function order bounds (`eq:rbound`, `eq:rmax`), the register-size comparison
`m_Sh = 𝔪_{2 c_q + Δ}` (with its sharp repair for non-power-of-two orders and compiling
counterexample at `N = 15, b = 2`), and concrete intended-domain witnesses.

## Main results

- `Papers.arxiv_2111_13856.jacobiSym_neg_one_semiprime`,
  `Papers.arxiv_2111_13856.jacobiSym_two_semiprime`: `eq:minus1` and `eq:plus2`.
- `Papers.arxiv_2111_13856.table1_neg_one_eq_neg_one`, `table1_neg_one_eq_one_qnr`,
  `table1_neg_one_eq_one_qr`, `table1_two_eq_neg_one`, `table1_two_eq_one_qnr`,
  `table1_two_eq_one_qr`: all rows of Table 1 (``).
- `Papers.arxiv_2111_13856.powerSignTest_eq_neg_one_pow`, `powerSignTest_eq_one_of_lt`,
  `powerSignTest_eq_neg_one_at_cq`: termination of `s_k` at `k = c_q` (`main.tex:711-716`).
- `Papers.arxiv_2111_13856.choiceL_max_twoVal_bounds`, `choiceLBar_max_twoVal_eq`,
  `even_orderOf_of_isChoiceL`, `even_orderOf_of_isChoiceLBar`: Section 4.4 2-adic bounds.
- `Papers.arxiv_2111_13856.carmichael_semiprime`, `orderOf_dvd_carmichael`,
  `orderOf_le_div_two_pow_cq`, `orderOf_lt_rmax`: Carmichael bounds (`eq:rbound`, `eq:rmax`).
- `Papers.arxiv_2111_13856.shorRegisterSize_delta_nonneg`,
  `shorRegisterSize_eq_minRegisterSize_of_not_pow_two`,
  `shorRegisterSize_fifteen_counterexample`: register-size comparison (`main.tex:760-766`) and
  power-of-two counterexample.
-/

public section

namespace Papers.arxiv_2111_13856

open ZMod

/-! ### Section 4.3: Jacobi symbols `(-1/N)`, `(2/N)`, Table 1, and `s_k` -/

private theorem chi4_eq_neg_one_pow {n : ℕ} (hn : Odd n) :
    ZMod.χ₄ n = (-1 : ℤ) ^ ((n - 1) / 2) := by
  rw [ZMod.χ₄_nat_mod_four]
  rcases hn with ⟨t, rfl⟩
  have hmod : (2 * t + 1) % 4 = 1 ∨ (2 * t + 1) % 4 = 3 := by omega
  have hdiv : (2 * t + 1 - 1) / 2 = t := by omega
  rw [hdiv]
  rcases hmod with h1 | h3
  · have hev : Even t := ⟨t / 2, by omega⟩
    rw [h1, hev.neg_one_pow]; decide
  · have hodd : Odd t := ⟨t / 2, by omega⟩
    rw [h3, hodd.neg_one_pow]; decide

private theorem chi8_eq_neg_one_pow {n : ℕ} (hn : Odd n) :
    ZMod.χ₈ n = (-1 : ℤ) ^ ((n ^ 2 - 1) / 8) := by
  rw [ZMod.χ₈_nat_mod_eight]
  rcases hn with ⟨t, rfl⟩
  have hmod : (2 * t + 1) % 8 = 1 ∨ (2 * t + 1) % 8 = 3 ∨
      (2 * t + 1) % 8 = 5 ∨ (2 * t + 1) % 8 = 7 := by omega
  have hsq : ((2 * t + 1) ^ 2 - 1) / 8 = t * (t + 1) / 2 := by
    have : (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) := by
      have h1 : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
      omega
    omega
  rw [hsq]
  rcases hmod with h1 | h3 | h5 | h7
  · have h4 : t % 4 = 0 := by omega
    have hev : Even (t * (t + 1) / 2) := by
      rcases Nat.dvd_of_mod_eq_zero h4 with ⟨m, rfl⟩
      refine ⟨m * (4 * m + 1), ?_⟩
      have : 4 * m * (4 * m + 1) = 2 * (2 * (m * (4 * m + 1))) := by ring
      omega
    rw [h1, hev.neg_one_pow]; decide
  · have h4 : t % 4 = 1 := by omega
    have hodd : Odd (t * (t + 1) / 2) := by
      have ht : t = 4 * (t / 4) + 1 := by omega
      set m := t / 4
      refine ⟨4 * m ^ 2 + 3 * m, ?_⟩
      rw [ht]
      have : (4 * m + 1) * (4 * m + 1 + 1) = 2 * (2 * (4 * m ^ 2 + 3 * m) + 1) := by ring
      omega
    rw [h3, hodd.neg_one_pow]; decide
  · have h4 : t % 4 = 2 := by omega
    have hodd : Odd (t * (t + 1) / 2) := by
      have ht : t = 4 * (t / 4) + 2 := by omega
      set m := t / 4
      refine ⟨4 * m ^ 2 + 5 * m + 1, ?_⟩
      rw [ht]
      have : (4 * m + 2) * (4 * m + 2 + 1) = 2 * (2 * (4 * m ^ 2 + 5 * m + 1) + 1) := by ring
      omega
    rw [h5, hodd.neg_one_pow]; decide
  · have h4 : t % 4 = 3 := by omega
    have hev : Even (t * (t + 1) / 2) := by
      have ht : t = 4 * (t / 4) + 3 := by omega
      set m := t / 4
      refine ⟨4 * m ^ 2 + 7 * m + 3, ?_⟩
      rw [ht]
      have : (4 * m + 3) * (4 * m + 3 + 1) = 2 * (2 * (4 * m ^ 2 + 7 * m + 3)) := by ring
      omega
    rw [h7, hev.neg_one_pow]; decide

private theorem padicValNat_pred_pos {h : ℕ} (hp : h.Prime) (h2 : h ≠ 2) :
    1 ≤ padicValNat 2 (h - 1) := by
  have hev : 2 ∣ h - 1 := by have := hp.eq_two_or_odd.resolve_left h2; omega
  have hm : 0 < h - 1 := by have := hp.two_le; omega
  exact (one_le_padicValNat_two_iff hm.ne').mpr hev

private theorem jacobiSym_neg_one_prime {h : ℕ} (hp : h.Prime) (h2 : h ≠ 2) :
    jacobiSym (-1) h = (-1 : ℤ) ^ (2 ^ (padicValNat 2 (h - 1) - 1)) := by
  have hodd : Odd h := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
  rw [jacobiSym.at_neg_one hodd, chi4_eq_neg_one_pow hodd]
  have hc1 : 1 ≤ padicValNat 2 (h - 1) := padicValNat_pred_pos hp h2
  have hfac := oddPart_mul_pow_padicValNat (h - 1)
  have hodd_d : Odd (oddPart (h - 1)) := odd_oddPart (by have := hp.two_le; omega)
  have hdiv : (h - 1) / 2 = oddPart (h - 1) * 2 ^ (padicValNat 2 (h - 1) - 1) := by
    have h2pow : 2 ^ padicValNat 2 (h - 1) = 2 * 2 ^ (padicValNat 2 (h - 1) - 1) := by
      rw [← pow_succ', show padicValNat 2 (h - 1) - 1 + 1 = padicValNat 2 (h - 1) by omega]
    have heq : h - 1 = 2 * (oddPart (h - 1) * 2 ^ (padicValNat 2 (h - 1) - 1)) := by
      calc
        h - 1 = oddPart (h - 1) * 2 ^ padicValNat 2 (h - 1) := hfac.symm
        _ = oddPart (h - 1) * (2 * 2 ^ (padicValNat 2 (h - 1) - 1)) := by rw [h2pow]
        _ = 2 * (oddPart (h - 1) * 2 ^ (padicValNat 2 (h - 1) - 1)) := by ring
    omega
  rw [hdiv, pow_mul, hodd_d.neg_one_pow]

private theorem jacobiSym_two_prime {h : ℕ} (hp : h.Prime) (hc2 : 2 ≤ padicValNat 2 (h - 1)) :
    jacobiSym 2 h = (-1 : ℤ) ^ (2 ^ (padicValNat 2 (h - 1) - 2)) := by
  have h2 : h ≠ 2 := by
    rintro rfl
    have : padicValNat 2 (2 - 1) = 0 := padicValNat_two_one
    omega
  have hodd : Odd h := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_mod_eight]
  have hfac := oddPart_mul_pow_padicValNat (h - 1)
  have hodd_d : Odd (oddPart (h - 1)) := odd_oddPart (by have := hp.two_le; omega)
  have hpos : 1 ≤ h := hp.one_lt.le
  rcases eq_or_lt_of_le hc2 with hce | hcg
  · -- `c_h = 2`, so `h = 4 * d + 1 ≡ 5 (mod 8)`.
    rw [← hce] at hfac ⊢
    rcases hodd_d with ⟨m, hm⟩
    have hmod : h % 8 = 5 := by omega
    rw [hmod]
    decide
  · -- `c_h ≥ 3`, so `8 ∣ h - 1`, hence `h ≡ 1 (mod 8)`.
    have h8 : 8 ∣ h - 1 := by
      have hpow : 2 ^ 3 ∣ 2 ^ padicValNat 2 (h - 1) := pow_dvd_pow 2 hcg
      rw [← hfac]
      exact hpow.trans (dvd_mul_left _ _)
    have hmod : h % 8 = 1 := by omega
    have hev : Even (2 ^ (padicValNat 2 (h - 1) - 2)) := by
      have : 1 ≤ padicValNat 2 (h - 1) - 2 := by omega
      exact (even_two).pow_of_ne_zero (by omega)
    rw [hmod, hev.neg_one_pow]
    decide

/-- Equation `eq:minus1` (`main.tex:689-690`): for an odd semiprime `N = p * q`,
`J(-1 | pq) = (-1)^((pq - 1)/2) = (-1)^(2^(c_p - 1)) * (-1)^(2^(c_q - 1))`. -/
theorem jacobiSym_neg_one_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) :
    jacobiSym (-1) (p * q) = (-1 : ℤ) ^ ((p * q - 1) / 2) ∧
      jacobiSym (-1) (p * q) =
        (-1 : ℤ) ^ (2 ^ (padicValNat 2 (p - 1) - 1)) *
        (-1 : ℤ) ^ (2 ^ (padicValNat 2 (q - 1) - 1)) := by
  have hodd_p : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  have hodd_q : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2)
  have hodd_pq : Odd (p * q) := hodd_p.mul hodd_q
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  constructor
  · rw [jacobiSym.at_neg_one hodd_pq, chi4_eq_neg_one_pow hodd_pq]
  · rw [jacobiSym.mul_right, jacobiSym_neg_one_prime hp hp2, jacobiSym_neg_one_prime hq hq2]

/-- Equation `eq:plus2` (`main.tex:700-701`): for an odd semiprime `N = p * q` with
`2 ≤ c_q ≤ c_p`,
`J(2 | pq) = (-1)^(((pq)^2 - 1)/8) = (-1)^(2^(c_p - 2)) * (-1)^(2^(c_q - 2))`. -/
theorem jacobiSym_two_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcp2 : 2 ≤ padicValNat 2 (p - 1)) (hcq2 : 2 ≤ padicValNat 2 (q - 1)) :
    jacobiSym 2 (p * q) = (-1 : ℤ) ^ (((p * q) ^ 2 - 1) / 8) ∧
      jacobiSym 2 (p * q) =
        (-1 : ℤ) ^ (2 ^ (padicValNat 2 (p - 1) - 2)) *
        (-1 : ℤ) ^ (2 ^ (padicValNat 2 (q - 1) - 2)) := by
  have hp2 : p ≠ 2 := by rintro rfl; simp [padicValNat_two_one] at hcp2
  have hq2 : q ≠ 2 := by rintro rfl; simp [padicValNat_two_one] at hcq2
  have hodd_pq : Odd (p * q) :=
    (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)).mul
      (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2))
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  constructor
  · rw [jacobiSym.at_two hodd_pq, chi8_eq_neg_one_pow hodd_pq]
  · rw [jacobiSym.mul_right, jacobiSym_two_prime hp hcp2, jacobiSym_two_prime hq hcq2]

/-- Helper: `IsSquare (a : ZMod (p * q)) ↔ IsSquare (a : ZMod p) ∧ IsSquare (a : ZMod q)`
via CRT. -/
private theorem isSquare_zmod_mul_iff {p q : ℕ} (hcop : p.Coprime q) (a : ℤ) :
    IsSquare (a : ZMod (p * q)) ↔ IsSquare (a : ZMod p) ∧ IsSquare (a : ZMod q) := by
  set e := ZMod.chineseRemainder hcop
  have ha : e (a : ZMod (p * q)) = ((a : ZMod p), (a : ZMod q)) := by
    ext <;> simp [e]
  constructor
  · rintro ⟨x, hx⟩
    have h := congrArg e hx
    rw [ha, map_mul] at h
    exact ⟨⟨(e x).1, congrArg Prod.fst h⟩, ⟨(e x).2, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨e.symm (x, y), ?_⟩
    apply e.injective
    rw [ha, map_mul, e.apply_symm_apply]
    exact Prod.ext hx hy

/-- Helper: for an odd prime `h`, `IsSquare (-1 : ZMod h) ↔ 2 ≤ padicValNat 2 (h - 1)`. -/
private theorem isSquare_neg_one_zmod_prime_iff {h : ℕ} (hp : h.Prime) (h2 : h ≠ 2) :
    IsSquare (-1 : ZMod h) ↔ 2 ≤ padicValNat 2 (h - 1) := by
  have : Fact h.Prime := ⟨hp⟩
  have hne0 : ((-1 : ℤ) : ZMod h) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_one, neg_ne_zero]
    exact one_ne_zero
  have hleg : legendreSym h (-1) = (-1 : ℤ) ^ (2 ^ (padicValNat 2 (h - 1) - 1)) := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym_neg_one_prime hp h2]
  have hsq : IsSquare (-1 : ZMod h) ↔ legendreSym h (-1) = 1 := by
    simpa using (legendreSym.eq_one_iff h hne0).symm
  rw [hsq, hleg]
  have hc1 : 1 ≤ padicValNat 2 (h - 1) := padicValNat_pred_pos hp h2
  rcases eq_or_lt_of_le hc1 with he | hg
  · rw [← he]; simp
  · have hev : Even (2 ^ (padicValNat 2 (h - 1) - 1)) :=
      even_two.pow_of_ne_zero (by omega)
    rw [hev.neg_one_pow]
    simp [show 2 ≤ padicValNat 2 (h - 1) by omega]

/-- Helper: for a prime `h` with `2 ≤ c_h`, `IsSquare (2 : ZMod h) ↔ 3 ≤ padicValNat 2 (h - 1)`. -/
private theorem isSquare_two_zmod_prime_iff {h : ℕ} (hp : h.Prime)
    (hc2 : 2 ≤ padicValNat 2 (h - 1)) :
    IsSquare (2 : ZMod h) ↔ 3 ≤ padicValNat 2 (h - 1) := by
  have : Fact h.Prime := ⟨hp⟩
  have h2 : h ≠ 2 := by rintro rfl; simp [padicValNat_two_one] at hc2
  have hne0 : ((2 : ℤ) : ZMod h) ≠ 0 := by
    rw [Int.cast_ofNat]
    intro h0
    have hd : h ∣ 2 := (ZMod.natCast_eq_zero_iff 2 h).mp h0
    have := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    omega
  have hleg : legendreSym h 2 = (-1 : ℤ) ^ (2 ^ (padicValNat 2 (h - 1) - 2)) := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym_two_prime hp hc2]
  have hsq : IsSquare (2 : ZMod h) ↔ legendreSym h 2 = 1 := by
    simpa using (legendreSym.eq_one_iff h hne0).symm
  rw [hsq, hleg]
  rcases eq_or_lt_of_le hc2 with he | hg
  · rw [← he]; simp
  · have hev : Even (2 ^ (padicValNat 2 (h - 1) - 2)) :=
      even_two.pow_of_ne_zero (by omega)
    rw [hev.neg_one_pow]
    simp [show 3 ≤ padicValNat 2 (h - 1) by omega]

/-- Table 1 (`tb:jsi`), row 1 (`main.tex:693`): for odd distinct primes `p, q` with `c_q ≤ c_p`,
`J(-1 | pq) = -1 ↔ c_q = 1 ∧ c_q < c_p`. -/
theorem table1_neg_one_eq_neg_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    jacobiSym (-1) (p * q) = -1 ↔
      padicValNat 2 (q - 1) = 1 ∧ padicValNat 2 (q - 1) < padicValNat 2 (p - 1) := by
  rw [(jacobiSym_neg_one_semiprime hp hq hp2 hq2).2]
  have hcp1 : 1 ≤ padicValNat 2 (p - 1) := padicValNat_pred_pos hp hp2
  have hcq1 : 1 ≤ padicValNat 2 (q - 1) := padicValNat_pred_pos hq hq2
  rcases eq_or_lt_of_le hcq1 with hq_eq | hq_gt
  · rcases eq_or_lt_of_le hcp1 with hp_eq | hp_gt
    · rw [← hq_eq, ← hp_eq]; simp
    · have hev : Even (2 ^ (padicValNat 2 (p - 1) - 1)) :=
        even_two.pow_of_ne_zero (by omega)
      rw [← hq_eq, hev.neg_one_pow]
      simp [show 1 < padicValNat 2 (p - 1) by omega]
  · have hevp : Even (2 ^ (padicValNat 2 (p - 1) - 1)) :=
      even_two.pow_of_ne_zero (by omega)
    have hevq : Even (2 ^ (padicValNat 2 (q - 1) - 1)) :=
      even_two.pow_of_ne_zero (by omega)
    rw [hevp.neg_one_pow, hevq.neg_one_pow]
    simp [show padicValNat 2 (q - 1) ≠ 1 by omega]

/-- Table 1 (`tb:jsi`), row 2 (`main.tex:693-695`): `J(-1 | pq) = 1` and `-1` is a quadratic
non-residue modulo `pq` iff `c_p = 1 ∧ c_q = 1`. -/
theorem table1_neg_one_eq_one_qnr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    (jacobiSym (-1) (p * q) = 1 ∧ ¬ IsSquare (-1 : ZMod (p * q))) ↔
      padicValNat 2 (p - 1) = 1 ∧ padicValNat 2 (q - 1) = 1 := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hsq : IsSquare (-1 : ZMod (p * q)) ↔
      2 ≤ padicValNat 2 (p - 1) ∧ 2 ≤ padicValNat 2 (q - 1) := by
    have h := isSquare_zmod_mul_iff hcop (-1)
    simp only [Int.cast_neg, Int.cast_one] at h
    rw [h, isSquare_neg_one_zmod_prime_iff hp hp2, isSquare_neg_one_zmod_prime_iff hq hq2]
  rw [hsq, (jacobiSym_neg_one_semiprime hp hq hp2 hq2).2]
  have hcp1 : 1 ≤ padicValNat 2 (p - 1) := padicValNat_pred_pos hp hp2
  have hcq1 : 1 ≤ padicValNat 2 (q - 1) := padicValNat_pred_pos hq hq2
  rcases eq_or_lt_of_le hcq1 with hq_eq | hq_gt
  · rcases eq_or_lt_of_le hcp1 with hp_eq | hp_gt
    · rw [← hq_eq, ← hp_eq]; simp
    · have hev : Even (2 ^ (padicValNat 2 (p - 1) - 1)) :=
        even_two.pow_of_ne_zero (by omega)
      rw [← hq_eq, hev.neg_one_pow]
      simp [show padicValNat 2 (p - 1) ≠ 1 by omega]
  · have hevp : Even (2 ^ (padicValNat 2 (p - 1) - 1)) :=
      even_two.pow_of_ne_zero (by omega)
    have hevq : Even (2 ^ (padicValNat 2 (q - 1) - 1)) :=
      even_two.pow_of_ne_zero (by omega)
    rw [hevp.neg_one_pow, hevq.neg_one_pow]
    simp [show 2 ≤ padicValNat 2 (p - 1) by omega, show 2 ≤ padicValNat 2 (q - 1) by omega,
      show padicValNat 2 (q - 1) ≠ 1 by omega]

/-- Table 1 (`tb:jsi`), QR consequence (`main.tex:695`): `-1` is a quadratic residue modulo `pq`
iff `2 ≤ c_q` (assuming `c_q ≤ c_p`). -/
theorem table1_neg_one_eq_one_qr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    IsSquare (-1 : ZMod (p * q)) ↔ 2 ≤ padicValNat 2 (q - 1) := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have h := isSquare_zmod_mul_iff hcop (-1)
  simp only [Int.cast_neg, Int.cast_one] at h
  rw [h, isSquare_neg_one_zmod_prime_iff hp hp2, isSquare_neg_one_zmod_prime_iff hq hq2]
  omega

/-- Table 1 (`tb:jsi`), row 3 (`main.tex:703-704`): under `2 ≤ c_q ≤ c_p`,
`J(2 | pq) = -1 ↔ c_q = 2 ∧ c_q < c_p`. -/
theorem table1_two_eq_neg_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcq2 : 2 ≤ padicValNat 2 (q - 1)) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    jacobiSym 2 (p * q) = -1 ↔
      padicValNat 2 (q - 1) = 2 ∧ padicValNat 2 (q - 1) < padicValNat 2 (p - 1) := by
  have hcp2 : 2 ≤ padicValNat 2 (p - 1) := hcq2.trans hc
  rw [(jacobiSym_two_semiprime hp hq hcp2 hcq2).2]
  rcases eq_or_lt_of_le hcq2 with hq_eq | hq_gt
  · rcases eq_or_lt_of_le hcp2 with hp_eq | hp_gt
    · rw [← hq_eq, ← hp_eq]; simp
    · have hev : Even (2 ^ (padicValNat 2 (p - 1) - 2)) :=
        even_two.pow_of_ne_zero (by omega)
      rw [← hq_eq, hev.neg_one_pow]
      simp [show 2 < padicValNat 2 (p - 1) by omega]
  · have hevp : Even (2 ^ (padicValNat 2 (p - 1) - 2)) :=
      even_two.pow_of_ne_zero (by omega)
    have hevq : Even (2 ^ (padicValNat 2 (q - 1) - 2)) :=
      even_two.pow_of_ne_zero (by omega)
    rw [hevp.neg_one_pow, hevq.neg_one_pow]
    simp [show padicValNat 2 (q - 1) ≠ 2 by omega]

/-- Table 1 (`tb:jsi`), row 4 (`main.tex:704-705`): under `2 ≤ c_q ≤ c_p`,
`J(2 | pq) = 1` and `2` is a quadratic non-residue modulo `pq` iff `c_p = 2 ∧ c_q = 2`. -/
theorem table1_two_eq_one_qnr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcq2 : 2 ≤ padicValNat 2 (q - 1)) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    (jacobiSym 2 (p * q) = 1 ∧ ¬ IsSquare (2 : ZMod (p * q))) ↔
      padicValNat 2 (p - 1) = 2 ∧ padicValNat 2 (q - 1) = 2 := by
  have hcp2 : 2 ≤ padicValNat 2 (p - 1) := hcq2.trans hc
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hsq : IsSquare (2 : ZMod (p * q)) ↔
      3 ≤ padicValNat 2 (p - 1) ∧ 3 ≤ padicValNat 2 (q - 1) := by
    have h := isSquare_zmod_mul_iff hcop 2
    simp only [Int.cast_ofNat] at h
    rw [h, isSquare_two_zmod_prime_iff hp hcp2, isSquare_two_zmod_prime_iff hq hcq2]
  rw [hsq, (jacobiSym_two_semiprime hp hq hcp2 hcq2).2]
  rcases eq_or_lt_of_le hcq2 with hq_eq | hq_gt
  · rcases eq_or_lt_of_le hcp2 with hp_eq | hp_gt
    · rw [← hq_eq, ← hp_eq]; simp
    · have hev : Even (2 ^ (padicValNat 2 (p - 1) - 2)) :=
        even_two.pow_of_ne_zero (by omega)
      rw [← hq_eq, hev.neg_one_pow]
      simp [show padicValNat 2 (p - 1) ≠ 2 by omega]
  · have hevp : Even (2 ^ (padicValNat 2 (p - 1) - 2)) :=
      even_two.pow_of_ne_zero (by omega)
    have hevq : Even (2 ^ (padicValNat 2 (q - 1) - 2)) :=
      even_two.pow_of_ne_zero (by omega)
    rw [hevp.neg_one_pow, hevq.neg_one_pow]
    simp [show 3 ≤ padicValNat 2 (p - 1) by omega, show 3 ≤ padicValNat 2 (q - 1) by omega,
      show padicValNat 2 (q - 1) ≠ 2 by omega]

/-- Table 1 (`tb:jsi`), QR consequence (`main.tex:705-706`): under `2 ≤ c_q ≤ c_p`,
`2` is a quadratic residue modulo `pq` iff `3 ≤ c_q`. -/
theorem table1_two_eq_one_qr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcq2 : 2 ≤ padicValNat 2 (q - 1)) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    IsSquare (2 : ZMod (p * q)) ↔ 3 ≤ padicValNat 2 (q - 1) := by
  have hcp2 : 2 ≤ padicValNat 2 (p - 1) := hcq2.trans hc
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have h := isSquare_zmod_mul_iff hcop 2
  simp only [Int.cast_ofNat] at h
  rw [h, isSquare_two_zmod_prime_iff hp hcp2, isSquare_two_zmod_prime_iff hq hcq2]
  omega

/-- Sign test formula (`main.tex:711-716`): when `c_q < c_p` and `k ≤ c_q`,
`s_k = (-1)^((pq - 1)/2^k) = (-1)^(2^(c_q - k))`. -/
theorem powerSignTest_eq_neg_one_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : padicValNat 2 (q - 1) < padicValNat 2 (p - 1)) (hk : k ≤ padicValNat 2 (q - 1)) :
    powerSignTest (p * q) k = (-1 : ℤ) ^ (2 ^ (padicValNat 2 (q - 1) - k)) := by
  rw [powerSignTest_eq]
  set cp := padicValNat 2 (p - 1)
  set cq := padicValNat 2 (q - 1)
  set dp := oddPart (p - 1)
  set dq := oddPart (q - 1)
  have hfacp : dp * 2 ^ cp = p - 1 := oddPart_mul_pow_padicValNat (p - 1)
  have hfacq : dq * 2 ^ cq = q - 1 := oddPart_mul_pow_padicValNat (q - 1)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hodd_dq : Odd dq := odd_oddPart (by have := hq.two_le; omega)
  -- `p * q - 1 = 2^cq * (2^cp * dp * dq + 2^(cp - cq) * dp + dq)`.
  set M : ℕ := 2 ^ cp * dp * dq + 2 ^ (cp - cq) * dp + dq
  have hpq_sub : p * q - 1 = 2 ^ cq * M := by
    have hp_eq : p = dp * 2 ^ cp + 1 := by omega
    have hq_eq : q = dq * 2 ^ cq + 1 := by omega
    have h2cp : 2 ^ cp = 2 ^ cq * 2 ^ (cp - cq) := by
      rw [← pow_add, Nat.add_sub_of_le hc.le]
    have hexp : p * q = 2 ^ cq * M + 1 := by
      rw [hp_eq, hq_eq]
      simp only [M]
      calc
        (dp * 2 ^ cp + 1) * (dq * 2 ^ cq + 1)
          = 2 ^ cq * (2 ^ cp * dp * dq) + dp * 2 ^ cp + 2 ^ cq * dq + 1 := by ring
        _ = 2 ^ cq * (2 ^ cp * dp * dq) + dp * (2 ^ cq * 2 ^ (cp - cq)) + 2 ^ cq * dq + 1 := by
            rw [← h2cp]
        _ = 2 ^ cq * (2 ^ cp * dp * dq + 2 ^ (cp - cq) * dp + dq) + 1 := by ring
    omega
  have hodd_M : Odd M := by
    have h1 : Even (2 ^ cp * dp * dq) :=
      ((even_two.pow_of_ne_zero (by omega)).mul_right dp).mul_right dq
    have h2 : Even (2 ^ (cp - cq) * dp) :=
      (even_two.pow_of_ne_zero (by omega)).mul_right dp
    exact (h1.add h2).add_odd hodd_dq
  have hdiv : (p * q - 1) / 2 ^ k = 2 ^ (cq - k) * M := by
    rw [hpq_sub]
    have h2cq : 2 ^ cq = 2 ^ k * 2 ^ (cq - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [h2cq, mul_assoc, Nat.mul_div_right _ (by positivity)]
  rw [hdiv, mul_comm, pow_mul, hodd_M.neg_one_pow]

/-- Before reaching `c_q` (`k < c_q < c_p`), the sign test yields `s_k = 1` (`main.tex:714-716`). -/
theorem powerSignTest_eq_one_of_lt {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : padicValNat 2 (q - 1) < padicValNat 2 (p - 1)) (hk : k < padicValNat 2 (q - 1)) :
    powerSignTest (p * q) k = 1 := by
  rw [powerSignTest_eq_neg_one_pow hp hq hc hk.le]
  exact (even_two.pow_of_ne_zero (by omega)).neg_one_pow

/-- At `k = c_q < c_p`, the sign test terminates with `s_{c_q} = -1` (`main.tex:715-716`). -/
theorem powerSignTest_eq_neg_one_at_cq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : padicValNat 2 (q - 1) < padicValNat 2 (p - 1)) :
    powerSignTest (p * q) (padicValNat 2 (q - 1)) = -1 := by
  rw [powerSignTest_eq_neg_one_pow hp hq hc le_rfl]
  simp

/-! ### Section 4.4: Order bounds and register-size comparison -/

/-- For Choice L (`J(b | pq) = -1`), `c_q ≤ v₂(orderOf b) ≤ c_p` (`main.tex:728`). -/
theorem choiceL_max_twoVal_bounds {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1))
    {b : (ZMod (p * q))ˣ} (hb : isChoiceL p q b) :
    padicValNat 2 (q - 1) ≤ padicValNat 2 (orderOf b) ∧
      padicValNat 2 (orderOf b) ≤ padicValNat 2 (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  set bp := (ZMod.unitsChineseRemainder hcop b).1
  set bq := (ZMod.unitsChineseRemainder hcop b).2
  have hr : padicValNat 2 (orderOf b) =
      max (padicValNat 2 (orderOf bp)) (padicValNat 2 (orderOf bq)) := by
    rw [orderOf_eq_lcm_unitsChineseRemainder hcop b,
      padicValNat_two_lcm (orderOf_pos bp).ne' (orderOf_pos bq).ne']
  rw [hr]
  rcases (isChoiceL_iff hp hq hpq b).mp hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [isSquare_units_iff_padicValNat_orderOf_lt hp2] at h1
    rw [not_isSquare_units_iff_padicValNat_orderOf_eq hq2] at h2
    change padicValNat 2 (orderOf bp) < _ at h1
    change padicValNat 2 (orderOf bq) = _ at h2
    omega
  · rw [not_isSquare_units_iff_padicValNat_orderOf_eq hp2] at h1
    rw [isSquare_units_iff_padicValNat_orderOf_lt hq2] at h2
    change padicValNat 2 (orderOf bp) = _ at h1
    change padicValNat 2 (orderOf bq) < _ at h2
    omega

/-- For Choice L̄ (`¬ IsSquare b ∧ J(b | pq) = 1`), `v₂(orderOf b) = c_p` (`main.tex:732`). -/
theorem choiceLBar_max_twoVal_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1))
    {b : (ZMod (p * q))ˣ} (hb : isChoiceLBar p q b) :
    padicValNat 2 (orderOf b) = padicValNat 2 (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  set bp := (ZMod.unitsChineseRemainder hcop b).1
  set bq := (ZMod.unitsChineseRemainder hcop b).2
  have hr : padicValNat 2 (orderOf b) =
      max (padicValNat 2 (orderOf bp)) (padicValNat 2 (orderOf bq)) := by
    rw [orderOf_eq_lcm_unitsChineseRemainder hcop b,
      padicValNat_two_lcm (orderOf_pos bp).ne' (orderOf_pos bq).ne']
  obtain ⟨h1, h2⟩ := (isChoiceLBar_iff hp hq hpq b).mp hb
  rw [not_isSquare_units_iff_padicValNat_orderOf_eq hp2] at h1
  rw [not_isSquare_units_iff_padicValNat_orderOf_eq hq2] at h2
  change padicValNat 2 (orderOf bp) = _ at h1
  change padicValNat 2 (orderOf bq) = _ at h2
  omega

/-- Every Choice L element has even order (`main.tex:734`). -/
theorem even_orderOf_of_isChoiceL {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1))
    {b : (ZMod (p * q))ˣ} (hb : isChoiceL p q b) :
    Even (orderOf b) := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcq1 : 1 ≤ padicValNat 2 (q - 1) := padicValNat_pred_pos hq hq2
  have hge := (choiceL_max_twoVal_bounds hp hq hp2 hq2 hpq hc hb).1
  rw [even_iff_two_dvd, ← one_le_padicValNat_two_iff (orderOf_pos b).ne']
  omega

/-- Every Choice L̄ element has even order (`main.tex:734`). -/
theorem even_orderOf_of_isChoiceLBar {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1))
    {b : (ZMod (p * q))ˣ} (hb : isChoiceLBar p q b) :
    Even (orderOf b) := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcp1 : 1 ≤ padicValNat 2 (p - 1) := padicValNat_pred_pos hp hp2
  have heq := choiceLBar_max_twoVal_eq hp hq hp2 hq2 hpq hc hb
  rw [even_iff_two_dvd, ← one_le_padicValNat_two_iff (orderOf_pos b).ne']
  omega

/-- Carmichael's `λ(pq) = lcm(p - 1, q - 1)` for distinct primes `p, q` (`main.tex:742`). -/
theorem carmichael_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ArithmeticFunction.carmichael (p * q) = Nat.lcm (p - 1) (q - 1) := by
  rw [ArithmeticFunction.carmichael_mul ((Nat.coprime_primes hp hq).mpr hpq),
    ArithmeticFunction.carmichael_of_prime hp, ArithmeticFunction.carmichael_of_prime hq]

/-- Every unit `b ∈ (ZMod (p * q))ˣ` has order dividing `λ(pq)` (`main.tex:738-743`). -/
theorem orderOf_dvd_carmichael {p q : ℕ} (b : (ZMod (p * q))ˣ) :
    orderOf b ∣ ArithmeticFunction.carmichael (p * q) :=
  orderOf_dvd_iff_pow_eq_one.mpr (ArithmeticFunction.pow_carmichael b)

/-- Equation `eq:rbound` (`main.tex:748`): for distinct odd primes `p, q` with `c_q ≤ c_p`,
`orderOf b ≤ (p - 1)(q - 1) / gcd(p - 1, q - 1) ≤ (p - 1)(q - 1) / 2^c_q`. -/
theorem orderOf_le_div_two_pow_cq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) (b : (ZMod (p * q))ˣ) :
    orderOf b ≤ (p - 1) * (q - 1) / Nat.gcd (p - 1) (q - 1) ∧
      (p - 1) * (q - 1) / Nat.gcd (p - 1) (q - 1) ≤
        (p - 1) * (q - 1) / 2 ^ padicValNat 2 (q - 1) := by
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have hlcm_pos : 0 < Nat.lcm (p - 1) (q - 1) := Nat.lcm_pos hp1 hq1
  have hlcm_eq : Nat.lcm (p - 1) (q - 1) = (p - 1) * (q - 1) / Nat.gcd (p - 1) (q - 1) := by
    have hmul := Nat.gcd_mul_lcm (p - 1) (q - 1)
    have hgcd_pos : 0 < Nat.gcd (p - 1) (q - 1) := Nat.gcd_pos_of_pos_left _ hp1
    exact (Nat.eq_div_of_mul_eq_right hgcd_pos.ne' hmul).symm
  constructor
  · have hdvd := orderOf_dvd_carmichael b
    rw [carmichael_semiprime hp hq hpq] at hdvd
    rw [← hlcm_eq]
    exact Nat.le_of_dvd hlcm_pos hdvd
  · have h2p : 2 ^ padicValNat 2 (q - 1) ∣ p - 1 := by
      have h1 : 2 ^ padicValNat 2 (q - 1) ∣ 2 ^ padicValNat 2 (p - 1) := pow_dvd_pow 2 hc
      have h2 : 2 ^ padicValNat 2 (p - 1) ∣ p - 1 :=
        ⟨oddPart (p - 1), by rw [mul_comm]; exact (oddPart_mul_pow_padicValNat (p - 1)).symm⟩
      exact h1.trans h2
    have h2q : 2 ^ padicValNat 2 (q - 1) ∣ q - 1 :=
      ⟨oddPart (q - 1), by rw [mul_comm]; exact (oddPart_mul_pow_padicValNat (q - 1)).symm⟩
    have h2gcd : 2 ^ padicValNat 2 (q - 1) ≤ Nat.gcd (p - 1) (q - 1) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp1) (Nat.dvd_gcd h2p h2q)
    exact Nat.div_le_div_left h2gcd (by positivity)

/-- Equation `eq:rmax` (`main.tex:751-755`): for distinct odd primes `p, q` with `c_q ≤ c_p`,
`orderOf b < r_max = (p * q - 1) / 2^c_q` (and `< p * q / 2^c_q`). -/
theorem orderOf_lt_rmax {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) (b : (ZMod (p * q))ˣ) :
    (orderOf b : ℝ) < ((p * q - 1 : ℕ) : ℝ) / (2 : ℝ) ^ padicValNat 2 (q - 1) := by
  have hle := (orderOf_le_div_two_pow_cq hp hq hpq hc b).1.trans
    (orderOf_le_div_two_pow_cq hp hq hpq hc b).2
  have hdiv_le : (((p - 1) * (q - 1) / 2 ^ padicValNat 2 (q - 1) : ℕ) : ℝ) ≤
      (((p - 1) * (q - 1) : ℕ) : ℝ) / (2 : ℝ) ^ padicValNat 2 (q - 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self ((p - 1) * (q - 1)) (2 ^ padicValNat 2 (q - 1))
  have hstrict_nat : (p - 1) * (q - 1) < p * q - 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hpq1 : 1 ≤ p * q := by nlinarith
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hexp : (p - 1) * (q - 1) + (p + q - 2) = p * q - 1 := by
      zify [hp1, hq1, hpq1, show 2 ≤ p + q by omega]
      ring
    omega
  have hstrict_R : (((p - 1) * (q - 1) : ℕ) : ℝ) < ((p * q - 1 : ℕ) : ℝ) := by
    exact_mod_cast hstrict_nat
  calc
    (orderOf b : ℝ)
      ≤ (((p - 1) * (q - 1) / 2 ^ padicValNat 2 (q - 1) : ℕ) : ℝ) := by exact_mod_cast hle
    _ ≤ (((p - 1) * (q - 1) : ℕ) : ℝ) / (2 : ℝ) ^ padicValNat 2 (q - 1) := hdiv_le
    _ < ((p * q - 1 : ℕ) : ℝ) / (2 : ℝ) ^ padicValNat 2 (q - 1) :=
        div_lt_div_of_pos_right hstrict_R (by positivity)

/-- Non-negativity of `Δ = ⌈2 log₂(N / 2^c_q)⌉ - ⌈2 log₂ r⌉` (`main.tex:765`). -/
theorem shorRegisterSize_delta_nonneg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) (b : (ZMod (p * q))ˣ) :
    (0 : ℤ) ≤
      ⌈2 * Real.logb 2 (((p * q : ℕ) : ℝ) / (2 : ℝ) ^ padicValNat 2 (q - 1))⌉ -
        ⌈2 * Real.logb 2 (orderOf b : ℝ)⌉ := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hr_pos : (0 : ℝ) < (orderOf b : ℝ) := by exact_mod_cast orderOf_pos b
  have hlt := orderOf_lt_rmax hp hq hpq hc b
  have hsub_le : ((p * q - 1 : ℕ) : ℝ) ≤ ((p * q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (p * q) 1
  have hr_lt : (orderOf b : ℝ) < ((p * q : ℕ) : ℝ) / (2 : ℝ) ^ padicValNat 2 (q - 1) :=
    hlt.trans_le (div_le_div_of_nonneg_right hsub_le (by positivity))
  have hlog_le : 2 * Real.logb 2 (orderOf b : ℝ) ≤
      2 * Real.logb 2 (((p * q : ℕ) : ℝ) / (2 : ℝ) ^ padicValNat 2 (q - 1)) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hr_pos hr_lt.le
    linarith
  have hceil_le : ⌈2 * Real.logb 2 (orderOf b : ℝ)⌉ ≤
      ⌈2 * Real.logb 2 (((p * q : ℕ) : ℝ) / (2 : ℝ) ^ padicValNat 2 (q - 1))⌉ :=
    Int.ceil_le_ceil hlog_le
  omega

private theorem natCast_natCeil_eq_ceil {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉₊ : ℤ) = ⌈x⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  refine ⟨?_, by exact_mod_cast Nat.le_ceil x⟩
  rcases eq_or_ne ⌈x⌉₊ 0 with h0 | h0
  · rw [h0]; norm_num; linarith
  · have hpos : 0 < ⌈x⌉₊ := Nat.pos_of_ne_zero h0
    have hlt : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := Nat.lt_ceil.mp (Nat.sub_lt hpos Nat.one_pos)
    have hsub : ((⌈x⌉₊ : ℤ) : ℝ) - 1 = ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_sub hpos, Nat.cast_one]
    linarith

/-- Repaired register-size identity (`main.tex:763-765`): when `r = orderOf b` is not a power of
`2`, Shor's register size `m_Sh = ⌈2 log₂ N⌉` satisfies `m_Sh = 𝔪_{2 c_q + Δ}`, where
`Δ = ⌈2 log₂(N / 2^c_q)⌉ - ⌈2 log₂ r⌉ ≥ 0`. -/
theorem shorRegisterSize_eq_minRegisterSize_of_not_pow_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) (b : (ZMod (p * q))ˣ)
    (hnot2 : ∀ k : ℕ, orderOf b ≠ 2 ^ k) :
    let cq := padicValNat 2 (q - 1)
    let Δ : ℤ :=
      ⌈2 * Real.logb 2 (((p * q : ℕ) : ℝ) / (2 : ℝ) ^ cq)⌉ -
        ⌈2 * Real.logb 2 (orderOf b : ℝ)⌉
    shorRegisterSize (p * q) = minRegisterSize (orderOf b) (2 * (cq : ℤ) + Δ) := by
  intro cq Δ
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  set r := orderOf b
  have hr_pos : 1 ≤ r := orderOf_pos b
  have hΔ_nn : (0 : ℤ) ≤ Δ := shorRegisterSize_delta_nonneg hp hq hpq hc b
  have hq_nn : (0 : ℤ) ≤ 2 * (cq : ℤ) + Δ := by omega
  have hlog_r_nn : (0 : ℝ) ≤ 2 * Real.logb 2 (r : ℝ) := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
    linarith
  have hfl_r_nn : (0 : ℤ) ≤ ⌊2 * Real.logb 2 (r : ℝ)⌋ := Int.floor_nonneg.mpr hlog_r_nn
  -- `minRegisterSize r 0 = ⌈2 log₂ r⌉₊` since `r` is not a power of 2!
  have hm0 : minRegisterSize r 0 = ⌈2 * Real.logb 2 (r : ℝ)⌉₊ :=
    (minRegisterSize_zero_eq_ceil_iff hr_pos).mpr (by rintro ⟨k, hk⟩; exact hnot2 k hk)
  -- `2 * log₂(N / 2^cq) = 2 * log₂ N - 2 * cq`, so `⌈2 log₂ N⌉ = 2 * cq + ⌈2 log₂(N / 2^cq)⌉`.
  have hN_pos : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by
    exact_mod_cast mul_pos hp.pos hq.pos
  have hlog_div : 2 * Real.logb 2 (((p * q : ℕ) : ℝ) / (2 : ℝ) ^ cq) =
      2 * Real.logb 2 ((p * q : ℕ) : ℝ) - (2 * (cq : ℤ) : ℝ) := by
    rw [Real.logb_div hN_pos.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    push_cast; ring
  have hceil_shift : ⌈2 * Real.logb 2 (((p * q : ℕ) : ℝ) / (2 : ℝ) ^ cq)⌉ + 2 * (cq : ℤ) =
      ⌈2 * Real.logb 2 ((p * q : ℕ) : ℝ)⌉ := by
    rw [hlog_div, show 2 * Real.logb 2 ((p * q : ℕ) : ℝ) - (2 * (cq : ℤ) : ℝ) =
      2 * Real.logb 2 ((p * q : ℕ) : ℝ) + (-(2 * (cq : ℤ)) : ℤ) by push_cast; ring,
      Int.ceil_add_intCast]
    omega
  have hmr_int : (minRegisterSize r (2 * (cq : ℤ) + Δ) : ℤ) =
      (2 * (cq : ℤ) + Δ) + (minRegisterSize r 0 : ℤ) := by
    have h1 := minRegisterSize_intCast_eq hr_pos (q := 2 * (cq : ℤ) + Δ) (by omega)
    have h0 := minRegisterSize_intCast_eq hr_pos (q := 0) (by omega)
    omega
  have hm0_int : (minRegisterSize r 0 : ℤ) = ⌈2 * Real.logb 2 (r : ℝ)⌉ := by
    rw [hm0]
    exact natCast_natCeil_eq_ceil hlog_r_nn
  have hshor_int : (shorRegisterSize (p * q) : ℤ) = ⌈2 * Real.logb 2 ((p * q : ℕ) : ℝ)⌉ := by
    rw [shorRegisterSize_eq]
    exact natCast_natCeil_eq_ceil (by
      have : (1 : ℝ) ≤ ((p * q : ℕ) : ℝ) := by
        exact_mod_cast (by have := hp.two_le; have := hq.two_le; nlinarith : 1 ≤ p * q)
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) this
      linarith)
  have heq_int : (shorRegisterSize (p * q) : ℤ) = (minRegisterSize r (2 * (cq : ℤ) + Δ) : ℤ) := by
    rw [hshor_int, hmr_int, hm0_int]
    change ⌈2 * Real.logb 2 ((p * q : ℕ) : ℝ)⌉ =
      (2 * (cq : ℤ) +
        (⌈2 * Real.logb 2 (((p * q : ℕ) : ℝ) / (2 : ℝ) ^ cq)⌉ -
          ⌈2 * Real.logb 2 (r : ℝ)⌉)) + ⌈2 * Real.logb 2 (r : ℝ)⌉
    linarith [hceil_shift]
  exact_mod_cast heq_int

/-- Concrete counterexample to the unqualified identity `m_Sh = 𝔪_{2 c_q + Δ}` (`main.tex:763`)
when `r = orderOf b` is a power of `2`: for `N = 5 * 3 = 15` (`c_q = 1`) and `b = 2`
(`orderOf b = 4 = 2²`), `Δ = 2`, `m_Sh = 8`, and `𝔪_{2 c_q + Δ} = 𝔪_4 = 9 ≠ 8`. -/
theorem shorRegisterSize_fifteen_counterexample :
    ∃ b : (ZMod (5 * 3))ˣ,
      orderOf b = 4 ∧
      padicValNat 2 (3 - 1) = 1 ∧
      let Δ : ℤ :=
        ⌈2 * Real.logb 2 (((5 * 3 : ℕ) : ℝ) / (2 : ℝ) ^ padicValNat 2 (3 - 1))⌉ -
          ⌈2 * Real.logb 2 (orderOf b : ℝ)⌉
      Δ = 2 ∧
      shorRegisterSize (5 * 3) = 8 ∧
      minRegisterSize (orderOf b) (2 * (padicValNat 2 (3 - 1) : ℤ) + Δ) = 9 := by
  let b : (ZMod (5 * 3))ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hord : orderOf b = 4 := by
    have hb4 : b ^ 4 = 1 := by decide
    have hdvd : orderOf b ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hb4
    have hpos : 0 < orderOf b := orderOf_pos b
    have hne1 : orderOf b ≠ 1 := by
      intro h1; have := orderOf_eq_one_iff.mp h1; revert this; decide
    have hne2 : orderOf b ≠ 2 := by
      intro h2
      have : b ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one b
      revert this; decide
    have hle : orderOf b ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : orderOf b <;> omega
  have hcq : padicValNat 2 (3 - 1) = 1 := by
    rw [show 3 - 1 = 2 by norm_num, padicValNat_two_self]
  have hlog4 : 2 * Real.logb 2 (4 : ℝ) = 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hceil15 : ⌈2 * Real.logb 2 ((15 : ℕ) : ℝ)⌉ = 8 := by
    rw [Int.ceil_eq_iff]
    norm_num
    constructor
    · have h1 : (7 : ℝ) / 2 < Real.logb 2 (15 : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
        have hsq : ((2 : ℝ) ^ ((7 : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (7 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hpos : 0 < (2 : ℝ) ^ ((7 : ℝ) / 2) := by positivity
        nlinarith [hsq]
      linarith
    · have h2 : Real.logb 2 (15 : ℝ) ≤ 4 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
        norm_num
      linarith
  have hceil_half : ⌈2 * Real.logb 2 (((5 * 3 : ℕ) : ℝ) / (2 : ℝ) ^ 1)⌉ = 6 := by
    have h1 : 2 * Real.logb 2 (((5 * 3 : ℕ) : ℝ) / (2 : ℝ) ^ 1) =
        2 * Real.logb 2 ((15 : ℕ) : ℝ) + ((-2 : ℤ) : ℝ) := by
      rw [pow_one, Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
      norm_num
      ring
    rw [h1, Int.ceil_add_intCast, hceil15]
    norm_num
  refine ⟨b, hord, hcq, ?_, ?_, ?_⟩
  · rw [hord, hcq, hceil_half]
    norm_num [hlog4]
  · rw [shorRegisterSize_eq]
    have hnat : (⌈2 * Real.logb 2 ((15 : ℕ) : ℝ)⌉₊ : ℤ) = 8 := by
      rw [natCast_natCeil_eq_ceil (by
        have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ (15 : ℕ))
        linarith)]
      exact hceil15
    exact_mod_cast hnat
  · rw [hord, hcq, hceil_half]
    have hq : 2 * ((1 : ℕ) : ℤ) + (6 - ⌈2 * Real.logb 2 ((4 : ℕ) : ℝ)⌉) = 4 := by
      norm_num [hlog4]
    rw [hq, minRegisterSize_eq_iff 4 4 (by norm_num)]
    norm_num

/-! ### Non-vacuity witnesses on concrete odd semiprimes -/

/-- Joint non-vacuity witness for Scheme A (`c_q < c_p`), Choice L, Choice L̄, Table 1 row 1,
and the sign test on `N = 5 * 3 = 15` (`c_p = 2, c_q = 1`). -/
theorem witness_semiprime_fifteen :
    Nat.Prime 5 ∧ Nat.Prime 3 ∧ (5 : ℕ) ≠ 2 ∧ (3 : ℕ) ≠ 2 ∧ (5 : ℕ) ≠ 3 ∧
      padicValNat 2 (3 - 1) < padicValNat 2 (5 - 1) ∧
      jacobiSym (-1) (5 * 3) = -1 ∧
      powerSignTest (5 * 3) 1 = -1 ∧
      (∃ b : (ZMod (5 * 3))ˣ, isChoiceL 5 3 b ∧ shorFactorSucceeds 5 3 b) ∧
      (∃ b : (ZMod (5 * 3))ˣ, isChoiceLBar 5 3 b ∧ shorFactorSucceeds 5 3 b) := by
  have hp : Nat.Prime 5 := by decide
  have hq : Nat.Prime 3 := by decide
  have hcp : padicValNat 2 (5 - 1) = 2 := by
    rw [show 5 - 1 = 2 ^ 2 by norm_num, padicValNat_two_pow]
  have hcq : padicValNat 2 (3 - 1) = 1 := by
    rw [show 3 - 1 = 2 by norm_num, padicValNat_two_self]
  have hlt : padicValNat 2 (3 - 1) < padicValNat 2 (5 - 1) := by omega
  refine ⟨hp, hq, by decide, by decide, by decide, hlt, ?_, ?_, ?_, ?_⟩
  · exact (table1_neg_one_eq_neg_one hp hq (by decide) (by decide) hlt.le).mpr ⟨hcq, hlt⟩
  · rw [← hcq]; exact powerSignTest_eq_neg_one_at_cq hp hq hlt
  · let b7 : (ZMod (5 * 3))ˣ := ZMod.unitOfCoprime 7 (by decide)
    have hb7_val : ((b7 : ZMod (5 * 3)).val : ℤ) = 7 := by
      have h : (b7 : ZMod (5 * 3)) = (7 : ℕ) := ZMod.coe_unitOfCoprime 7 _
      rw [h, ZMod.val_natCast_of_lt (by norm_num)]
      norm_num
    refine ⟨b7, ?_, ?_⟩
    · rw [isChoiceL_iff_jacobiSym, hb7_val, jacobiSym.mul_right,
        jacobiSym.mod_left 7 5, jacobiSym.mod_left 7 3]
      norm_num [jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_mod_eight]
    · rw [shorFactorSucceeds_iff_candidate_prime hp hq (by decide) (by decide) (by decide)]
      have hord : orderOf b7 = 4 := by
        have h4 : b7 ^ 4 = 1 := by decide
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h4
        have hpos := orderOf_pos b7
        have hne1 : orderOf b7 ≠ 1 := by
          intro h; have := orderOf_eq_one_iff.mp h; revert this; decide
        have hne2 : orderOf b7 ≠ 2 := by
          intro h
          have : b7 ^ 2 = 1 := by rw [← h]; exact pow_orderOf_eq_one b7
          revert this; decide
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        interval_cases h : orderOf b7 <;> omega
      rw [hord]
      refine ⟨⟨2, rfl⟩, Or.inr ?_⟩
      rw [shorFactorCandidate_eq, hord]
      decide
  · let b2 : (ZMod (5 * 3))ˣ := ZMod.unitOfCoprime 2 (by decide)
    have hb2_val : ((b2 : ZMod (5 * 3)).val : ℤ) = 2 := by
      have h : (b2 : ZMod (5 * 3)) = (2 : ℕ) := ZMod.coe_unitOfCoprime 2 _
      rw [h, ZMod.val_natCast_of_lt (by norm_num)]
      norm_num
    have h2L : isChoiceLBar 5 3 b2 := by
      rw [isChoiceLBar_iff_not_isSquare_and_jacobiSym, hb2_val]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx⟩
        have hval : (2 : ZMod 15) = (x : ZMod 15) * (x : ZMod 15) := by
          simpa [b2] using congrArg Units.val hx
        have hno : ∀ y : ZMod 15, (2 : ZMod 15) ≠ y * y := by decide
        exact hno (x : ZMod 15) hval
      · rw [jacobiSym.at_two (by decide : Odd (5 * 3)), ZMod.χ₈_nat_mod_eight]
        decide
    exact ⟨b2, h2L, choiceLBar_succeeds_of_lt hp hq (by decide) (by decide) (by decide) hlt h2L⟩

/-- Joint non-vacuity witness for Scheme B (`c_p = c_q = 1`) and Table 1 row 2 on
`N = 7 * 3 = 21`, plus Table 1 rows 3–4 on `N = 17 * 5 = 85` (`c_p = 4, c_q = 2`). -/
theorem witness_semiprimes_table1 :
    (jacobiSym (-1) (7 * 3) = 1 ∧ ¬ IsSquare (-1 : ZMod (7 * 3)) ∧
      padicValNat 2 (7 - 1) = 1 ∧ padicValNat 2 (3 - 1) = 1) ∧
    (jacobiSym 2 (17 * 5) = -1 ∧
      padicValNat 2 (5 - 1) = 2 ∧ padicValNat 2 (5 - 1) < padicValNat 2 (17 - 1)) := by
  have h7 : Nat.Prime 7 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h17 : Nat.Prime 17 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hc7 : padicValNat 2 (7 - 1) = 1 := by
    rw [show 7 - 1 = 2 * 3 by norm_num, padicValNat_two_mul (by norm_num) (by norm_num),
      padicValNat_two_self, padicValNat_two_eq_zero_of_not_dvd (by norm_num)]
  have hc3 : padicValNat 2 (3 - 1) = 1 := by
    rw [show 3 - 1 = 2 by norm_num, padicValNat_two_self]
  have hc17 : padicValNat 2 (17 - 1) = 4 := by
    rw [show 17 - 1 = 2 ^ 4 by norm_num, padicValNat_two_pow]
  have hc5 : padicValNat 2 (5 - 1) = 2 := by
    rw [show 5 - 1 = 2 ^ 2 by norm_num, padicValNat_two_pow]
  refine ⟨⟨?_, ?_, hc7, hc3⟩, ⟨?_, hc5, by omega⟩⟩
  · exact ((table1_neg_one_eq_one_qnr h7 h3 (by decide) (by decide) (by decide)
      (by omega)).mpr ⟨hc7, hc3⟩).1
  · exact ((table1_neg_one_eq_one_qnr h7 h3 (by decide) (by decide) (by decide)
      (by omega)).mpr ⟨hc7, hc3⟩).2
  · exact (table1_two_eq_neg_one h17 h5 (by omega) (by omega)).mpr ⟨hc5, by omega⟩

end Papers.arxiv_2111_13856

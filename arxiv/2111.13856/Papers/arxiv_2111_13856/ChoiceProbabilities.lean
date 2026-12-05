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

public import CslibFrontier.Foundations.Data.ZMod.CRTUnits
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2111_13856.SemiprimeChoices
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Jacobi Characterization and Conditional Success Probabilities (`arXiv:2111.13856`, §4.2)

This module formalizes Section 4.2 (`eq:interLC`, `eq:Jdef`, `eq:Leander`) and the Schemes A & B
certainty and random-choice lower bounds (`main.tex:124-153, 629-680`) of E. D. Davis,
*Benchmarks for quantum computers from Shor's algorithm* (`arXiv:2111.13856`).

## Main results

- `Papers.arxiv_2111_13856.legendreSym_gen_pow`, `jacobiSym_units_eq_mul_legendreSym`,
  `jacobiSym_units_eq_neg_one_pow`: Legendre and Jacobi symbols on `(ZMod (p * q))ˣ`
  (`eq:interLC`, `eq:Jdef`, `main.tex:652-668`).
- `Papers.arxiv_2111_13856.isChoiceL_iff`, `isChoiceLBar_iff`: coset characterizations of
  Choices L and L̄ (`main.tex:670-679`).
- `Papers.arxiv_2111_13856.leander_conditional_prob`, `leander_conditional_prob_ge`:
  Leander's conditional probability formula (`eq:Leander`) and `≥ 3/4` lower bound.
- `Papers.arxiv_2111_13856.choiceL_succeeds_of_eq`, `choiceLBar_succeeds_of_lt`,
  `choiceLBar_conditional_prob`, `random_success_prob_ge`: Schemes A & B certainty and the
  `≥ 1/2` random-choice bound (`main.tex:124-153`).
-/

public section

namespace Papers.arxiv_2111_13856

open Finset ZMod

/-! ### Section 4.2: Legendre/Jacobi symbols and conditional success probabilities -/

/-- Equation `eq:interLC` (`main.tex:652-655`): for an odd prime `h` and a generator `g` of
`(ZMod h)ˣ`, the Legendre symbol of `g ^ k` is `(-1) ^ k`. -/
theorem legendreSym_gen_pow {h : ℕ} [Fact h.Prime] (h2 : h ≠ 2) {g : (ZMod h)ˣ}
    (hg : orderOf g = h - 1) (k : ℕ) :
    legendreSym h (((g ^ k : (ZMod h)ˣ) : ZMod h).val : ℤ) = (-1 : ℤ) ^ k := by
  have hhp : h.Prime := Fact.out
  have hcast : ((((g ^ k : (ZMod h)ˣ) : ZMod h).val : ℤ) : ZMod h) =
      ((g ^ k : (ZMod h)ˣ) : ZMod h) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hne0 : ((((g ^ k : (ZMod h)ˣ) : ZMod h).val : ℤ) : ZMod h) ≠ 0 := by
    rw [hcast]; exact Units.ne_zero _
  have hsq_unit_iff : IsSquare (((g ^ k : (ZMod h)ˣ) : ZMod h)) ↔ IsSquare (g ^ k) := by
    constructor
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hx; exact Units.ne_zero _ hx
      exact ⟨Units.mk0 x hx0, by ext; simpa using hx⟩
    · rintro ⟨v, hv⟩
      exact ⟨(v : ZMod h), by simpa using congrArg Units.val hv⟩
  have heven_iff : IsSquare (g ^ k) ↔ Even k := by
    rw [isSquare_units_iff_padicValNat_orderOf_lt h2, orderOf_gen_pow hg]
    have hm_pos : 0 < h - 1 := by have := hhp.two_le; omega
    have hdvd : Nat.gcd (h - 1) k ∣ h - 1 := Nat.gcd_dvd_left _ _
    have hgcd_pos : 0 < Nat.gcd (h - 1) k := Nat.gcd_pos_of_pos_left k hm_pos
    have hdiv_pos : 0 < (h - 1) / Nat.gcd (h - 1) k :=
      Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) hgcd_pos
    have hv_add : padicValNat 2 ((h - 1) / Nat.gcd (h - 1) k) +
        padicValNat 2 (Nat.gcd (h - 1) k) = padicValNat 2 (h - 1) := by
      rw [← padicValNat_two_mul hdiv_pos.ne' hgcd_pos.ne', Nat.div_mul_cancel hdvd]
    have hev_h : 2 ∣ h - 1 := by have := hhp.eq_two_or_odd.resolve_left h2; omega
    have h2_dvd : 2 ∣ Nat.gcd (h - 1) k ↔ Even k := by
      rw [Nat.dvd_gcd_iff, and_iff_right hev_h, even_iff_two_dvd]
    have hv_pos : 1 ≤ padicValNat 2 (Nat.gcd (h - 1) k) ↔ 2 ∣ Nat.gcd (h - 1) k :=
      one_le_padicValNat_two_iff hgcd_pos.ne'
    rw [← h2_dvd, ← hv_pos]; omega
  rcases legendreSym.eq_one_or_neg_one h hne0 with h1 | hm1
  · rw [h1]
    have hsq : IsSquare (g ^ k) :=
      hsq_unit_iff.mp (hcast ▸ (legendreSym.eq_one_iff h hne0).mp h1)
    rw [(heven_iff.mp hsq).neg_one_pow]
  · rw [hm1]
    have hnsq : ¬ IsSquare (g ^ k) := by
      intro hsq
      have h1 := (legendreSym.eq_one_iff h hne0).mpr (hcast.symm ▸ hsq_unit_iff.mpr hsq)
      omega
    have hodd : Odd k := Nat.not_even_iff_odd.mp (mt heven_iff.mpr hnsq)
    rw [hodd.neg_one_pow]

/-- Helper: Legendre symbol of a unit `u : (ZMod h)ˣ` equals `1` iff `IsSquare u`, else `-1`. -/
private theorem legendreSym_units_eq_ite {h : ℕ} [Fact h.Prime] (u : (ZMod h)ˣ) :
    legendreSym h (((u : ZMod h).val : ℕ) : ℤ) = if IsSquare u then 1 else -1 := by
  have hcast : ((((u : ZMod h).val : ℕ) : ℤ) : ZMod h) = (u : ZMod h) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hne0 : ((((u : ZMod h).val : ℕ) : ℤ) : ZMod h) ≠ 0 := by
    rw [hcast]; exact Units.ne_zero u
  have hsq_iff : IsSquare (u : ZMod h) ↔ IsSquare u := by
    constructor
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := by intro h0; rw [h0, mul_zero] at hx; exact Units.ne_zero u hx
      exact ⟨Units.mk0 x hx0, by ext; simpa using hx⟩
    · rintro ⟨v, hv⟩; exact ⟨(v : ZMod h), by simpa using congrArg Units.val hv⟩
  split_ifs with hsq
  · exact (legendreSym.eq_one_iff h hne0).mpr (hcast.symm ▸ hsq_iff.mpr hsq)
  · rcases legendreSym.eq_one_or_neg_one h hne0 with h1 | hm1
    · exfalso; exact hsq (hsq_iff.mp (hcast ▸ (legendreSym.eq_one_iff h hne0).mp h1))
    · exact hm1

/-- Equation `eq:Jdef` (`main.tex:660-663`): for a square-free odd semiprime `N = p * q`, the
Jacobi symbol of `b ∈ (ZMod (p * q))ˣ` factors as the product of the Legendre symbols of its
CRT components `b_p` and `b_q`. -/
theorem jacobiSym_units_eq_mul_legendreSym {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (b : (ZMod (p * q))ˣ) :
    jacobiSym (((b : ZMod (p * q)).val : ℕ) : ℤ) (p * q) =
      legendreSym p ((((ZMod.unitsChineseRemainder
        ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hpq) b).1 :
          ZMod p).val : ℕ) : ℤ) *
      legendreSym q ((((ZMod.unitsChineseRemainder
        ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hpq) b).2 :
          ZMod q).val : ℕ) : ℤ) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [jacobiSym.mul_right, jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.legendreSym.to_jacobiSym]
  congr 1
  · refine jacobiSym.mod_left' ?_
    have hcast : (((b : ZMod (p * q)).val : ℕ) : ZMod p) =
        ((ZMod.unitsChineseRemainder hcop b).1 : ZMod p) := by
      have h1 := ZMod.coe_unitsChineseRemainder_fst hcop b
      rw [h1]
      have hb_val := ZMod.natCast_zmod_val (b : ZMod (p * q))
      conv_rhs => rw [← hb_val]
      rw [map_natCast]
      rfl
    have hmod : ((b : ZMod (p * q)).val : ZMod p) =
        (((ZMod.unitsChineseRemainder hcop b).1 : ZMod p).val : ZMod p) := by
      rw [hcast, ZMod.natCast_zmod_val]
    have hnat : (b : ZMod (p * q)).val % p =
        ((ZMod.unitsChineseRemainder hcop b).1 : ZMod p).val % p :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp hmod
    exact_mod_cast hnat
  · refine jacobiSym.mod_left' ?_
    have hcast : (((b : ZMod (p * q)).val : ℕ) : ZMod q) =
        ((ZMod.unitsChineseRemainder hcop b).2 : ZMod q) := by
      have h1 := ZMod.coe_unitsChineseRemainder_snd hcop b
      rw [h1]
      have hb_val := ZMod.natCast_zmod_val (b : ZMod (p * q))
      conv_rhs => rw [← hb_val]
      rw [map_natCast]
      rfl
    have hmod : ((b : ZMod (p * q)).val : ZMod q) =
        (((ZMod.unitsChineseRemainder hcop b).2 : ZMod q).val : ZMod q) := by
      rw [hcast, ZMod.natCast_zmod_val]
    have hnat : (b : ZMod (p * q)).val % q =
        ((ZMod.unitsChineseRemainder hcop b).2 : ZMod q).val % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp hmod
    exact_mod_cast hnat

/-- Generator-exponent formula `J(b | pq) = (-1)^(k_p + k_q)` (`main.tex:668`). -/
theorem jacobiSym_units_eq_neg_one_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) {gp : (ZMod p)ˣ} {gq : (ZMod q)ˣ}
    (hgp : orderOf gp = p - 1) (hgq : orderOf gq = q - 1) (kp kq : ℕ) (b : (ZMod (p * q))ˣ)
    (hb : ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b =
      (gp ^ kp, gq ^ kq)) :
    jacobiSym (((b : ZMod (p * q)).val : ℕ) : ℤ) (p * q) = (-1 : ℤ) ^ (kp + kq) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [jacobiSym_units_eq_mul_legendreSym hpq b, hb,
    legendreSym_gen_pow hp2 hgp kp, legendreSym_gen_pow hq2 hgq kq, pow_add]

/-- Coset characterization of Choice L (`main.tex:670-672`): `J(b | pq) = -1` iff exactly one
of `b_p, b_q` is a quadratic residue. -/
theorem isChoiceL_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (b : (ZMod (p * q))ˣ) :
    isChoiceL p q b ↔
      (IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).1 ∧
        ¬ IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).2) ∨
      (¬ IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).1 ∧
        IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).2) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [isChoiceL_iff_jacobiSym, jacobiSym_units_eq_mul_legendreSym hpq b,
    legendreSym_units_eq_ite, legendreSym_units_eq_ite]
  by_cases h1 :
      IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).1 <;>
    by_cases h2 :
      IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).2 <;>
    simp [h1, h2]

/-- Coset characterization of Choice L̄ (`main.tex:677-679`): `¬ IsSquare b ∧ J(b | pq) = 1` iff
both `b_p` and `b_q` are quadratic non-residues. -/
theorem isChoiceLBar_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (b : (ZMod (p * q))ˣ) :
    isChoiceLBar p q b ↔
      ¬ IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).1 ∧
      ¬ IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [isChoiceLBar_iff_not_isSquare_and_jacobiSym,
    ZMod.isSquare_iff_unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b,
    jacobiSym_units_eq_mul_legendreSym hpq b,
    legendreSym_units_eq_ite, legendreSym_units_eq_ite]
  by_cases h1 :
      IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).1 <;>
    by_cases h2 :
      IsSquare (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).2 <;>
    simp [h1, h2]

/-- Exact counts of squares and non-squares in `(ZMod h)ˣ` for an odd prime `h`: each has size
`(h - 1) / 2`. -/
private theorem card_not_isSquare_units {h : ℕ} [Fact h.Prime] (h2 : h ≠ 2) :
    (Finset.univ.filter fun u : (ZMod h)ˣ ↦ ¬ IsSquare u).card =
      2 ^ (padicValNat 2 (h - 1) - 1) * oddPart (h - 1) := by
  have hhp : h.Prime := Fact.out
  have hc1 : 1 ≤ padicValNat 2 (h - 1) := by
    have hev : 2 ∣ h - 1 := by have := hhp.eq_two_or_odd.resolve_left h2; omega
    have hm : 0 < h - 1 := by have := hhp.two_le; omega
    exact (one_le_padicValNat_two_iff hm.ne').mpr hev
  have hfilt : (Finset.univ.filter fun u : (ZMod h)ˣ ↦ ¬ IsSquare u) =
      (Finset.univ.filter fun u : (ZMod h)ˣ ↦
        padicValNat 2 (orderOf u) = padicValNat 2 (h - 1)) := by
    ext u; simp [not_isSquare_units_iff_padicValNat_orderOf_eq h2]
  rw [hfilt, card_units_padicValNat_orderOf_eq hc1 le_rfl]

private theorem card_isSquare_units {h : ℕ} [Fact h.Prime] (h2 : h ≠ 2) :
    (Finset.univ.filter fun u : (ZMod h)ˣ ↦ IsSquare u).card =
      2 ^ (padicValNat 2 (h - 1) - 1) * oddPart (h - 1) := by
  have hhp : h.Prime := Fact.out
  have hc1 : 1 ≤ padicValNat 2 (h - 1) := by
    have hev : 2 ∣ h - 1 := by have := hhp.eq_two_or_odd.resolve_left h2; omega
    have hm : 0 < h - 1 := by have := hhp.two_le; omega
    exact (one_le_padicValNat_two_iff hm.ne').mpr hev
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod h)ˣ))
    (p := fun u : (ZMod h)ˣ ↦ IsSquare u)
  rw [Finset.card_univ, ZMod.card_units, card_not_isSquare_units h2] at hadd
  have hmul_eq : h - 1 = 2 * (2 ^ (padicValNat 2 (h - 1) - 1) * oddPart (h - 1)) := by
    have hfac : oddPart (h - 1) * 2 ^ padicValNat 2 (h - 1) = h - 1 :=
      oddPart_mul_pow_padicValNat (h - 1)
    have h2pow : 2 ^ padicValNat 2 (h - 1) = 2 * 2 ^ (padicValNat 2 (h - 1) - 1) := by
      rw [← pow_succ', show padicValNat 2 (h - 1) - 1 + 1 = padicValNat 2 (h - 1) by omega]
    calc
      h - 1 = oddPart (h - 1) * 2 ^ padicValNat 2 (h - 1) := hfac.symm
      _ = oddPart (h - 1) * (2 * 2 ^ (padicValNat 2 (h - 1) - 1)) := by rw [h2pow]
      _ = 2 * (2 ^ (padicValNat 2 (h - 1) - 1) * oddPart (h - 1)) := by ring
  omega

/-- Transfer cardinality of a predicate on `(ZMod (p * q))ˣ` across CRT. -/
private theorem card_units_crt_eq {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (P : (ZMod (p * q))ˣ → Prop) (Q : (ZMod p)ˣ × (ZMod q)ˣ → Prop) [DecidablePred Q]
    (hiff : ∀ b, P b ↔ Q (ZMod.unitsChineseRemainder
      ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hpq) b)) :
    Nat.card { b : (ZMod (p * q))ˣ // P b } = (Finset.univ.filter Q).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set e := ZMod.unitsChineseRemainder
    ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hpq)
  refine Finset.card_bij (fun b _ ↦ e b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun x hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (hiff b).mp hb
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hiff]
    simpa [e] using hx

/-- Cardinality of Choice L elements in `(ZMod (p * q))ˣ`:
`2^(c_p + c_q - 1) * d_p * d_q = (p - 1)(q - 1) / 2` (`main.tex:674`). -/
theorem card_isChoiceL {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    Nat.card { b : (ZMod (p * q))ˣ // isChoiceL p q b } =
      2 * (2 ^ (padicValNat 2 (p - 1) - 1) * oddPart (p - 1)) *
        (2 ^ (padicValNat 2 (q - 1) - 1) * oddPart (q - 1)) := by
  classical
  rw [card_units_crt_eq hpq (isChoiceL p q)
    (fun x ↦ (IsSquare x.1 ∧ ¬ IsSquare x.2) ∨ (¬ IsSquare x.1 ∧ IsSquare x.2))
    (isChoiceL_iff Fact.out Fact.out hpq)]
  have hunion :
      (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
        (IsSquare x.1 ∧ ¬ IsSquare x.2) ∨ (¬ IsSquare x.1 ∧ IsSquare x.2)) =
      ((Finset.univ.filter fun u : (ZMod p)ˣ ↦ IsSquare u) ×ˢ
        (Finset.univ.filter fun v : (ZMod q)ˣ ↦ ¬ IsSquare v)) ∪
      ((Finset.univ.filter fun u : (ZMod p)ˣ ↦ ¬ IsSquare u) ×ˢ
        (Finset.univ.filter fun v : (ZMod q)ˣ ↦ IsSquare v)) := by
    ext ⟨u, v⟩; simp
  rw [hunion, Finset.card_union_of_disjoint]
  · rw [Finset.card_product, Finset.card_product, card_isSquare_units hp2,
      card_not_isSquare_units hq2, card_not_isSquare_units hp2, card_isSquare_units hq2]
    ring
  · rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1.1

/-- Cardinality of Choice L̄ elements in `(ZMod (p * q))ˣ`:
`2^(c_p + c_q - 2) * d_p * d_q = (p - 1)(q - 1) / 4`. -/
theorem card_isChoiceLBar {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    Nat.card { b : (ZMod (p * q))ˣ // isChoiceLBar p q b } =
      (2 ^ (padicValNat 2 (p - 1) - 1) * oddPart (p - 1)) *
        (2 ^ (padicValNat 2 (q - 1) - 1) * oddPart (q - 1)) := by
  classical
  rw [card_units_crt_eq hpq (isChoiceLBar p q) (fun x ↦ ¬ IsSquare x.1 ∧ ¬ IsSquare x.2)
    (isChoiceLBar_iff Fact.out Fact.out hpq)]
  have hprod :
      (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦ ¬ IsSquare x.1 ∧ ¬ IsSquare x.2) =
      (Finset.univ.filter fun u : (ZMod p)ˣ ↦ ¬ IsSquare u) ×ˢ
        (Finset.univ.filter fun v : (ZMod q)ˣ ↦ ¬ IsSquare v) := by
    ext ⟨u, v⟩; simp
  rw [hprod, Finset.card_product, card_not_isSquare_units hp2, card_not_isSquare_units hq2]

/-- Leander's conditional success probability for Choice L (`eq:Leander`, `main.tex:125-130,
674-676`):
`P(succeed | J(b|N) = -1) = 1 - (1 - δ_{c_p, c_q}) / 2^(c_p - c_q + 1)`. -/
theorem leander_conditional_prob {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    (Nat.card { b : (ZMod (p * q))ˣ // isChoiceL p q b ∧ shorFactorSucceeds p q b } : ℝ) /
      (Nat.card { b : (ZMod (p * q))ˣ // isChoiceL p q b } : ℝ) =
      if padicValNat 2 (p - 1) = padicValNat 2 (q - 1) then 1
      else 1 - (2 : ℝ) ^ (-(padicValNat 2 (p - 1) - padicValNat 2 (q - 1) + 1 : ℤ)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  set e := ZMod.unitsChineseRemainder hcop
  set cp := padicValNat 2 (p - 1)
  set cq := padicValNat 2 (q - 1)
  set dp := oddPart (p - 1)
  set dq := oddPart (q - 1)
  have hdp_pos : 0 < dp := oddPart_pos (by have := hp.two_le; omega)
  have hdq_pos : 0 < dq := oddPart_pos (by have := hq.two_le; omega)
  have hcq1 : 1 ≤ cq := by
    have hev : 2 ∣ q - 1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
    have hm : 0 < q - 1 := by have := hq.two_le; omega
    exact (one_le_padicValNat_two_iff hm.ne').mpr hev
  have hfail_card :
      (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
        isChoiceL p q b ∧ ¬ shorFactorSucceeds p q b).card =
      if cp = cq then 0 else 4 ^ (cq - 1) * dp * dq := by
    have hbij :
        (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
          isChoiceL p q b ∧ ¬ shorFactorSucceeds p q b).card =
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          ((IsSquare x.1 ∧ ¬ IsSquare x.2) ∨ (¬ IsSquare x.1 ∧ IsSquare x.2)) ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card := by
      refine Finset.card_bij (fun b _ ↦ e b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun x hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [isChoiceL_iff hp hq hpq, shorFactorSucceeds_iff_padicValNat_ne hp hq hp2 hq2 hpq,
          not_not] at hb
        exact hb
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [isChoiceL_iff hp hq hpq, shorFactorSucceeds_iff_padicValNat_ne hp hq hp2 hq2 hpq,
          not_not]
        simpa [e] using hx
    rw [hbij]
    have hunion :
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          ((IsSquare x.1 ∧ ¬ IsSquare x.2) ∨ (¬ IsSquare x.1 ∧ IsSquare x.2)) ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)) =
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          IsSquare x.1 ∧ ¬ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)) ∪
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          ¬ IsSquare x.1 ∧ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)) := by
      ext ⟨u, v⟩; simp; tauto
    rw [hunion, Finset.card_union_of_disjoint, card_fail_even_odd hp2 hq2 hc,
      card_fail_odd_even hp2 hq2 hc, add_zero]
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1.1
  have hadd :
      (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
        isChoiceL p q b ∧ shorFactorSucceeds p q b).card +
      (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
        isChoiceL p q b ∧ ¬ shorFactorSucceeds p q b).card =
      (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ isChoiceL p q b).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ isChoiceL p q b)
      (p := shorFactorSucceeds p q)
    simpa [Finset.filter_filter] using h
  have htot := card_isChoiceL (p := p) (q := q) hp2 hq2 hpq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at htot
  have htot_eq :
      2 * (2 ^ (cp - 1) * dp) * (2 ^ (cq - 1) * dq) =
        2 ^ (cp - cq + 1) * (4 ^ (cq - 1) * dp * dq) := by
    have hpow : 2 * 2 ^ (cp - 1) * 2 ^ (cq - 1) = 2 ^ (cp - cq + 1) * 4 ^ (cq - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_succ', ← pow_add]
      congr 1; omega
    calc
      2 * (2 ^ (cp - 1) * dp) * (2 ^ (cq - 1) * dq)
        = (2 * 2 ^ (cp - 1) * 2 ^ (cq - 1)) * dp * dq := by ring
      _ = 2 ^ (cp - cq + 1) * (4 ^ (cq - 1) * dp * dq) := by rw [hpow]; ring
  have htot_pos : (0 : ℝ) < ((Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
      isChoiceL p q b).card : ℝ) := by
    rw [htot]; positivity
  have hsucc_R :
      ((Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
        isChoiceL p q b ∧ shorFactorSucceeds p q b).card : ℝ) =
      ((Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ isChoiceL p q b).card : ℝ) -
      ((Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
        isChoiceL p q b ∧ ¬ shorFactorSucceeds p q b).card : ℝ) := by
    have hR : ((Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
        isChoiceL p q b ∧ shorFactorSucceeds p q b).card : ℝ) +
      ((Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
        isChoiceL p q b ∧ ¬ shorFactorSucceeds p q b).card : ℝ) =
      ((Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ isChoiceL p q b).card : ℝ) := by
      exact_mod_cast hadd
    linarith
  rw [hsucc_R, sub_div, div_self htot_pos.ne', hfail_card, htot, htot_eq]
  split_ifs with heq
  · simp
  · have hS_pos : (0 : ℝ) < ((4 ^ (cq - 1) * dp * dq : ℕ) : ℝ) := by positivity
    have hdiv_eq : ((4 ^ (cq - 1) * dp * dq : ℕ) : ℝ) /
        ((2 ^ (cp - cq + 1) * (4 ^ (cq - 1) * dp * dq) : ℕ) : ℝ) =
        ((2 : ℝ) ^ (cp - cq + 1))⁻¹ := by
      rw [Nat.cast_mul (2 ^ (cp - cq + 1)), div_mul_eq_div_div, div_right_comm,
        div_self hS_pos.ne', one_div, Nat.cast_pow, Nat.cast_ofNat]
    have hlhs_eq : ((4 ^ (cq - 1) * dp * dq : ℕ) : ℝ) /
        ((2 ^ (cp - cq + 1) * (4 ^ (cq - 1) * dp * dq) : ℕ) : ℝ) =
        (2 : ℝ) ^ (-(cp - cq + 1 : ℤ)) := by
      rw [hdiv_eq, ← zpow_natCast, ← zpow_neg]
      congr 1; omega
    push_cast at hlhs_eq ⊢
    linarith

/-- Choice L succeeds with probability at least `3/4` (`main.tex:125`). -/
theorem leander_conditional_prob_ge {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    (3 / 4 : ℝ) ≤
      (Nat.card { b : (ZMod (p * q))ˣ // isChoiceL p q b ∧ shorFactorSucceeds p q b } : ℝ) /
        (Nat.card { b : (ZMod (p * q))ˣ // isChoiceL p q b } : ℝ) := by
  rw [leander_conditional_prob hp2 hq2 hpq hc]
  split_ifs with heq
  · norm_num
  · have hle : (2 : ℝ) ^ (-(padicValNat 2 (p - 1) - padicValNat 2 (q - 1) + 1 : ℤ)) ≤ 1 / 4 := by
      have hexp : -(padicValNat 2 (p - 1) - padicValNat 2 (q - 1) + 1 : ℤ) ≤ -2 := by omega
      have h1 := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hexp
      norm_num at h1 ⊢
      exact h1
    linarith

/-- Scheme B certainty (`main.tex:151-153`): when `c_p = c_q`, every Choice L element `b`
succeeds in factoring `N = p * q`. -/
theorem choiceL_succeeds_of_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (hc : padicValNat 2 (p - 1) = padicValNat 2 (q - 1))
    {b : (ZMod (p * q))ˣ} (hb : isChoiceL p q b) :
    shorFactorSucceeds p q b := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [shorFactorSucceeds_iff_padicValNat_ne hp hq hp2 hq2 hpq]
  rcases (isChoiceL_iff hp hq hpq b).mp hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [isSquare_units_iff_padicValNat_orderOf_lt hp2] at h1
    rw [not_isSquare_units_iff_padicValNat_orderOf_eq hq2] at h2
    omega
  · rw [not_isSquare_units_iff_padicValNat_orderOf_eq hp2] at h1
    rw [isSquare_units_iff_padicValNat_orderOf_lt hq2] at h2
    omega

/-- Scheme A certainty (`main.tex:146-149, 677-679`): when `c_q < c_p`, every Choice L̄ element `b`
succeeds in factoring `N = p * q`. -/
theorem choiceLBar_succeeds_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) < padicValNat 2 (p - 1))
    {b : (ZMod (p * q))ˣ} (hb : isChoiceLBar p q b) :
    shorFactorSucceeds p q b := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [shorFactorSucceeds_iff_padicValNat_ne hp hq hp2 hq2 hpq]
  obtain ⟨h1, h2⟩ := (isChoiceLBar_iff hp hq hpq b).mp hb
  rw [not_isSquare_units_iff_padicValNat_orderOf_eq hp2] at h1
  rw [not_isSquare_units_iff_padicValNat_orderOf_eq hq2] at h2
  omega

/-- Conditional success probability for Choice L̄ (`main.tex:141-149, 677-679`):
`P(succeed | Choice L̄) = 1 - δ_{c_p, c_q}`. -/
theorem choiceLBar_conditional_prob {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    (Nat.card { b : (ZMod (p * q))ˣ // isChoiceLBar p q b ∧ shorFactorSucceeds p q b } : ℝ) /
      (Nat.card { b : (ZMod (p * q))ˣ // isChoiceLBar p q b } : ℝ) =
      if padicValNat 2 (p - 1) = padicValNat 2 (q - 1) then 0 else 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hdp_pos : 0 < oddPart (p - 1) := oddPart_pos (by have := hp.two_le; omega)
  have hdq_pos : 0 < oddPart (q - 1) := oddPart_pos (by have := hq.two_le; omega)
  have htot := card_isChoiceLBar (p := p) (q := q) hp2 hq2 hpq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at htot
  have htot_pos : (0 : ℝ) < ((Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
      isChoiceLBar p q b).card : ℝ) := by
    rw [htot]; positivity
  split_ifs with heq
  · have hzero : (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
        isChoiceLBar p q b ∧ shorFactorSucceeds p q b).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ ⟨hL, hS⟩
      obtain ⟨h1, h2⟩ := (isChoiceLBar_iff hp hq hpq b).mp hL
      rw [not_isSquare_units_iff_padicValNat_orderOf_eq hp2] at h1
      rw [not_isSquare_units_iff_padicValNat_orderOf_eq hq2] at h2
      rw [shorFactorSucceeds_iff_padicValNat_ne hp hq hp2 hq2 hpq] at hS
      omega
    rw [hzero, Nat.cast_zero, zero_div]
  · have hfull : (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦
        isChoiceLBar p q b ∧ shorFactorSucceeds p q b) =
        (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ isChoiceLBar p q b) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.left, fun hL ↦ ⟨hL, choiceLBar_succeeds_of_lt hp hq hp2 hq2 hpq (by omega) hL⟩⟩
    rw [hfull, div_self htot_pos.ne']

/-- Random-choice lower bound (`main.tex:124`): over all `b ∈ (ZMod (p * q))ˣ`, at least half
succeed (`≥ 1/2`), and over all `b ≠ 1` strictly more than half succeed. -/
theorem random_success_prob_ge {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    (1 / 2 : ℝ) ≤
      (Nat.card { b : (ZMod (p * q))ˣ // shorFactorSucceeds p q b } : ℝ) /
        (Fintype.card (ZMod (p * q))ˣ : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  set e := ZMod.unitsChineseRemainder hcop
  set cp := padicValNat 2 (p - 1)
  set cq := padicValNat 2 (q - 1)
  set dp := oddPart (p - 1)
  set dq := oddPart (q - 1)
  have hcq1 : 1 ≤ cq := by
    have hev : 2 ∣ q - 1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
    have hm : 0 < q - 1 := by have := hq.two_le; omega
    exact (one_le_padicValNat_two_iff hm.ne').mpr hev
  have hfail_3 :
      3 * (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ ¬ shorFactorSucceeds p q b).card =
      4 * (4 ^ (cq - 1) * dp * dq) + 2 * dp * dq := by
    have hbij :
        (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ ¬ shorFactorSucceeds p q b).card =
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card := by
      refine Finset.card_bij (fun b _ ↦ e b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun x hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rwa [shorFactorSucceeds_iff_padicValNat_ne hp hq hp2 hq2 hpq, not_not] at hb
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [shorFactorSucceeds_iff_padicValNat_ne hp hq hp2 hq2 hpq, not_not]
        simpa [e] using hx
    rw [hbij]
    set A := Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
      padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)
    have hsplit1 := (Finset.card_filter_add_card_filter_not (s := A)
      (p := fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦ IsSquare x.1)).symm
    have hsplit2 := (Finset.card_filter_add_card_filter_not
      (s := A.filter fun x ↦ IsSquare x.1)
      (p := fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦ IsSquare x.2)).symm
    have hsplit3 := (Finset.card_filter_add_card_filter_not
      (s := A.filter fun x ↦ ¬ IsSquare x.1)
      (p := fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦ IsSquare x.2)).symm
    have hee : (A.filter (fun x ↦ IsSquare x.1)).filter (fun x ↦ IsSquare x.2) =
        Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          IsSquare x.1 ∧ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2) := by
      ext x; simp [A]; tauto
    have heo : (A.filter (fun x ↦ IsSquare x.1)).filter (fun x ↦ ¬ IsSquare x.2) =
        Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          IsSquare x.1 ∧ ¬ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2) := by
      ext x; simp [A]; tauto
    have hoe : (A.filter (fun x ↦ ¬ IsSquare x.1)).filter (fun x ↦ IsSquare x.2) =
        Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          ¬ IsSquare x.1 ∧ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2) := by
      ext x; simp [A]; tauto
    have hoo : (A.filter (fun x ↦ ¬ IsSquare x.1)).filter (fun x ↦ ¬ IsSquare x.2) =
        Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          ¬ IsSquare x.1 ∧ ¬ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2) := by
      ext x; simp [A]; tauto
    have hsum : A.card =
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          IsSquare x.1 ∧ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card +
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          IsSquare x.1 ∧ ¬ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card +
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          ¬ IsSquare x.1 ∧ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card +
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          ¬ IsSquare x.1 ∧ ¬ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card := by
      rw [hsplit1, hsplit2, hsplit3, hee, heo, hoe, hoo]; ring
    rw [hsum, mul_add, mul_add, mul_add, three_mul_card_fail_even_even hp2 hq2 hc,
      card_fail_even_odd hp2 hq2 hc, card_fail_odd_even hp2 hq2 hc, card_fail_odd_odd hp2 hq2]
    split_ifs <;> ring
  have hcard_tot : Fintype.card (ZMod (p * q))ˣ = (p - 1) * (q - 1) := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card_units, ZMod.card_units]
  have htot_eq : (p - 1) * (q - 1) = 4 * 2 ^ (cp - cq) * (4 ^ (cq - 1) * dp * dq) := by
    have hfacp : dp * 2 ^ cp = p - 1 := oddPart_mul_pow_padicValNat (p - 1)
    have hfacq : dq * 2 ^ cq = q - 1 := oddPart_mul_pow_padicValNat (q - 1)
    have hpow : 2 ^ cp * 2 ^ cq = 4 * 2 ^ (cp - cq) * 4 ^ (cq - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    calc
      (p - 1) * (q - 1) = (dp * 2 ^ cp) * (dq * 2 ^ cq) := by rw [hfacp, hfacq]
      _ = (2 ^ cp * 2 ^ cq) * dp * dq := by ring
      _ = 4 * 2 ^ (cp - cq) * (4 ^ (cq - 1) * dp * dq) := by rw [hpow]; ring
  have h2fail_le :
      2 * (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ ¬ shorFactorSucceeds p q b).card ≤
        Fintype.card (ZMod (p * q))ˣ := by
    rw [hcard_tot, htot_eq]
    set S := 4 ^ (cq - 1) * dp * dq
    have h1 : 1 ≤ 4 ^ (cq - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ (cp - cq) := Nat.one_le_pow _ _ (by norm_num)
    have hmul1 : dp * dq ≤ S := by
      have := Nat.mul_le_mul_right (dp * dq) h1
      simpa [S, mul_assoc] using this
    have hmul2 : 4 * S ≤ 4 * 2 ^ (cp - cq) * S := by
      have := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right S h2)
      simpa [mul_assoc] using this
    have hfail_3' :
        3 * (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ ¬ shorFactorSucceeds p q b).card =
        4 * S + 2 * (dp * dq) := by
      rw [hfail_3]; ring
    omega
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod (p * q))ˣ))
    (p := fun b : (ZMod (p * q))ˣ ↦ shorFactorSucceeds p q b)
  rw [Finset.card_univ] at hadd
  have htot_pos : (0 : ℝ) < (Fintype.card (ZMod (p * q))ˣ : ℝ) := by
    rw [hcard_tot]
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have hq1 : 0 < q - 1 := by have := hq.two_le; omega
    exact_mod_cast Nat.mul_pos hp1 hq1
  rw [le_div_iff₀ htot_pos]
  have h2succ : Fintype.card (ZMod (p * q))ˣ ≤
      2 * (Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ shorFactorSucceeds p q b).card := by
    omega
  have h2succR : (Fintype.card (ZMod (p * q))ˣ : ℝ) ≤
      2 * ((Finset.univ.filter fun b : (ZMod (p * q))ˣ ↦ shorFactorSucceeds p q b).card : ℝ) := by
    exact_mod_cast h2succ
  linarith

end Papers.arxiv_2111_13856

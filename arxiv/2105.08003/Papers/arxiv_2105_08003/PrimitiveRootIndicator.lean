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

public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2105_08003.Defs

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Multiplicative-Character Expansion of the Primitive-Root Sign Indicator

This module establishes the Vinogradov multiplicative-character Fourier expansion of the
primitive-root sign indicator `primRootSign p` on `(ZMod p)ˣ`, evaluates its trivial-character
Fourier coefficient, proves sharp `ℓ¹` Fourier norm bounds in terms of `2 ^ ω(p - 1)` and the
divisor count `τ(p - 1)`, and bounds the main-term shift between `(p - s) η₁^z (1 - η₁)^(s - z)`
and `p η^z (1 - η)^(s - z)`.

All proofs in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08003.primRootIndCoeff`, `Papers.arxiv_2105_08003.primRootSignCoeff`:
  multiplicative-character Fourier coefficients of the `{0, 1}` primitive-root indicator and of
  the `{1, -1}` level-set indicators `c(x) = e`.
* `Papers.arxiv_2105_08003.sum_primRootIndCoeff_mul_apply`,
  `Papers.arxiv_2105_08003.sum_primRootSignCoeff_mul_apply`:
  pointwise multiplicative-character Fourier expansions on nonzero `x : ZMod p`.
* `Papers.arxiv_2105_08003.prod_primRootSign_eq_sum_mulChar`,
  `Papers.arxiv_2105_08003.signPatternCount_eq_sum_mulChar`:
  multi-factor character expansion of consecutive sign-pattern indicators and of
  `signPatternCount p ε`.
* `Papers.arxiv_2105_08003.primRootIndCoeff_one`,
  `Papers.arxiv_2105_08003.primRootSignCoeff_one`,
  `Papers.arxiv_2105_08003.sum_norm_primRootSignCoeff_pos_le`,
  `Papers.arxiv_2105_08003.sum_norm_primRootSignCoeff_neg_le`:
  trivial-character evaluations and sharp `ℓ¹` Fourier norm bounds for odd primes `p ≥ 3`.
* `Papers.arxiv_2105_08003.abs_sub_primRootMainTerm_le`:
  uniform `2 s` bound between `(p - s) η₁^z (1 - η₁)^(s - z)` and `p η^z (1 - η)^(s - z)`.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §2.1 (``,
  ``, lines 117–128).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08003

/-- Scoped `Fintype` instance on complex multiplicative characters modulo a prime `p`. -/
noncomputable scoped instance instFintypeMulCharZModComplex (p : ℕ) [Fact p.Prime] :
    Fintype (MulChar (ZMod p) ℂ) :=
  Fintype.ofFinite (MulChar (ZMod p) ℂ)

/-- Scoped classical `DecidableEq` instance on complex multiplicative characters modulo `p`. -/
noncomputable scoped instance instDecidableEqMulCharZModComplex (p : ℕ) :
    DecidableEq (MulChar (ZMod p) ℂ) :=
  Classical.decEq (MulChar (ZMod p) ℂ)

/-! ### 1. Cyclic power-residue criterion in `(ZMod p)ˣ` and Möbius inversion -/

private lemma orderOf_unit_dvd_sub_one {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    orderOf u ∣ p - 1 := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_units, ZMod.card]
  exact hcard ▸ orderOf_dvd_card (x := u)

private lemma isPrimitiveRoot_coe_unit_iff_div_orderOf_eq_one {p : ℕ} [Fact p.Prime]
    (u : (ZMod p)ˣ) :
    IsPrimitiveRoot (u : ZMod p) (p - 1) ↔ (p - 1) / orderOf u = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdvd : orderOf u ∣ p - 1 := orderOf_unit_dvd_sub_one u
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
  constructor
  · intro h
    rw [h, Nat.div_self (by omega)]
  · intro h
    have hmul := Nat.div_mul_cancel hdvd
    rw [h, one_mul] at hmul
    exact hmul

/-- In the cyclic group `(ZMod p)ˣ` of order `p - 1`, a unit `u` is a `d`-th power (for
`d ∣ p - 1`) if and only if `d` divides `(p - 1) / orderOf u`. -/
theorem exists_pow_eq_unit_iff_dvd_div_orderOf {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : d ∈ (p - 1).divisors) (u : (ZMod p)ˣ) :
    (∃ v : (ZMod p)ˣ, v ^ d = u) ↔ d ∣ (p - 1) / orderOf u := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd_dvd : d ∣ p - 1 := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_unit_dvd_sub_one u
  have hord_pos : 0 < orderOf u := orderOf_pos u
  set q := (p - 1) / d
  have hqd : d * q = p - 1 := Nat.mul_div_cancel' hd_dvd
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
    · rw [hq0, mul_zero] at hqd; omega
    · exact hq_pos
  constructor
  · rintro ⟨v, rfl⟩
    have hv_pow : (v ^ d) ^ q = 1 := by
      rw [← pow_mul, hqd]
      have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by rw [Fintype.card_units, ZMod.card]
      exact hcard ▸ pow_card_eq_one (x := v)
    obtain ⟨t, ht⟩ := orderOf_dvd_of_pow_eq_one hv_pow
    refine ⟨t, ?_⟩
    have h1 : (p - 1) / orderOf (v ^ d) * orderOf (v ^ d) = d * t * orderOf (v ^ d) := by
      rw [Nat.div_mul_cancel hord_dvd, ← hqd, ht]
      ring
    exact Nat.eq_of_mul_eq_mul_right hord_pos h1
  · rintro ⟨t, ht⟩
    have hq_eq : q = orderOf u * t := by
      have h1 : d * q = d * (orderOf u * t) := by
        rw [hqd, ← Nat.div_mul_cancel hord_dvd, ht]
        ring
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
    have huq : u ^ q = 1 := by
      rw [hq_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hg_ord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, ZMod.card]
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hgm : g ^ (m * (q : ℤ)) = 1 := by
      rw [zpow_mul, zpow_natCast, huq]
    have hdvd_z : ((p - 1 : ℕ) : ℤ) ∣ m * (q : ℤ) := by
      rw [← hg_ord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hgm
    rw [← hqd, Nat.cast_mul] at hdvd_z
    have hq_z_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    obtain ⟨r, hr⟩ := (mul_dvd_mul_iff_right hq_z_ne).mp hdvd_z
    refine ⟨g ^ r, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm r (d : ℤ), ← hr]

private lemma sum_torsionFinset_unit_eq_ite {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : d ∈ (p - 1).divisors) (u : (ZMod p)ˣ) :
    ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) *
        ∑ χ ∈ MulChar.torsionFinset (ZMod p) ℂ d, χ (u : ZMod p) =
      if d ∣ (p - 1) / orderOf u then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  classical
  let _ : NeZero (Monoid.exponent (ZMod p)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  have hd_dvd : d ∣ p - 1 := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hcard : (MulChar.torsionFinset (ZMod p) ℂ d).card = d := by
    rw [MulChar.card_torsionFinset_complex, ZMod.card, Nat.gcd_eq_left hd_dvd]
  have hex : (∃ v : (ZMod p)ˣ, ((v ^ d : (ZMod p)ˣ) : ZMod p) = (u : ZMod p)) ↔
      d ∣ (p - 1) / orderOf u := by
    simp_rw [Units.ext_iff.symm]
    exact exists_pow_eq_unit_iff_dvd_div_orderOf hd u
  rw [MulChar.sum_torsionFinset d (u : ZMod p), hcard]
  by_cases h : d ∣ (p - 1) / orderOf u
  · rw [ite_eq_left (hex.mpr h), ite_eq_left h, div_mul_cancel₀ _ hd_ne]
  · rw [ite_eq_right (mt hex.mp h), ite_eq_right h, mul_zero]

private lemma sum_divisors_moebius_eq_ite (m : ℕ) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) = if m = 1 then 1 else 0 := by
  have hz : ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then (1 : ℤ) else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f m)
      ArithmeticFunction.moebius_mul_coe_zeta
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have hc : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ)) =
      ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    push_cast; rfl
  rw [hc, hz]
  split_ifs <;> simp

/-! ### 2. Multiplicative-character Fourier coefficients and pointwise expansion -/

/-- Multiplicative-character Fourier coefficient of the `{0, 1}` primitive-root indicator modulo
`p`, defined by `∑_{d ∣ p - 1, χ^d = 1} μ(d) / d`. -/
noncomputable def primRootIndCoeff (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ d ∈ (p - 1).divisors with χ ∈ MulChar.torsionFinset (ZMod p) ℂ d,
    (ArithmeticFunction.moebius d : ℂ) / (d : ℂ)

/-- Unfolding equation for `primRootIndCoeff`. -/
theorem primRootIndCoeff_def (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    primRootIndCoeff p χ =
      ∑ d ∈ (p - 1).divisors with χ ∈ MulChar.torsionFinset (ZMod p) ℂ d,
        (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) := by
  rfl

/-- Equivalent divisor-sum presentation of `primRootIndCoeff p χ` filtered by `χ ^ d = 1`. -/
theorem primRootIndCoeff_eq_sum_pow_eq_one (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    primRootIndCoeff p χ =
      ∑ d ∈ (p - 1).divisors with χ ^ d = 1,
        (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) := by
  classical
  rw [primRootIndCoeff_def]
  congr 1
  ext d
  simp only [Finset.mem_filter, MulChar.mem_torsionFinset]

/-- Multiplicative-character Fourier coefficient of the `{0, 1}` level-set indicator
`1_{primRootSign p x = e}` on `(ZMod p)ˣ` for `e ∈ {1, -1}`. -/
noncomputable def primRootSignCoeff (p : ℕ) [Fact p.Prime] (e : ℤ)
    (χ : MulChar (ZMod p) ℂ) : ℂ :=
  if e = 1 then primRootIndCoeff p χ else (if χ = 1 then 1 else 0) - primRootIndCoeff p χ

/-- Unfolding equation for `primRootSignCoeff`. -/
theorem primRootSignCoeff_def (p : ℕ) [Fact p.Prime] (e : ℤ) (χ : MulChar (ZMod p) ℂ) :
    primRootSignCoeff p e χ =
      if e = 1 then primRootIndCoeff p χ
      else (if χ = 1 then 1 else 0) - primRootIndCoeff p χ := by
  rfl

/-- At `e = 1`, `primRootSignCoeff p 1 χ` coincides with `primRootIndCoeff p χ`. -/
@[simp]
theorem primRootSignCoeff_pos (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    primRootSignCoeff p 1 χ = primRootIndCoeff p χ := by
  simp [primRootSignCoeff_def]

/-- At `e = -1`, `primRootSignCoeff p (-1) χ` equals `1_{χ = 1} - primRootIndCoeff p χ`. -/
@[simp]
theorem primRootSignCoeff_neg (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    primRootSignCoeff p (-1) χ = (if χ = 1 then 1 else 0) - primRootIndCoeff p χ := by
  rw [primRootSignCoeff_def, ite_eq_right (by decide : (-1 : ℤ) ≠ 1)]

/-- Vinogradov multiplicative-character expansion of the `{0, 1}` primitive-root indicator for
every nonzero `x : ZMod p`. -/
theorem sum_primRootIndCoeff_mul_apply {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    ∑ χ : MulChar (ZMod p) ℂ, primRootIndCoeff p χ * χ x =
      if x ∈ primitiveRoots (p - 1) (ZMod p) then 1 else 0 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let u : (ZMod p)ˣ := Units.mk0 x hx
  have hu : (u : ZMod p) = x := Units.val_mk0 hx
  have hcomm : ∑ χ : MulChar (ZMod p) ℂ, primRootIndCoeff p χ * χ x =
      ∑ d ∈ (p - 1).divisors,
        ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) *
          ∑ χ ∈ MulChar.torsionFinset (ZMod p) ℂ d, χ x := by
    simp_rw [primRootIndCoeff_def, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, show (Finset.univ : Finset (MulChar (ZMod p) ℂ)).filter
        (· ∈ MulChar.torsionFinset (ZMod p) ℂ d) = MulChar.torsionFinset (ZMod p) ℂ d by
      ext χ; simp, ← Finset.mul_sum]
  rw [hcomm, ← hu]
  have hterm : ∀ d ∈ (p - 1).divisors,
      ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) *
          ∑ χ ∈ MulChar.torsionFinset (ZMod p) ℂ d, χ (u : ZMod p) =
        if d ∣ (p - 1) / orderOf u then (ArithmeticFunction.moebius d : ℂ) else 0 :=
    fun d hd ↦ sum_torsionFinset_unit_eq_ite hd u
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  set m := (p - 1) / orderOf u
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_unit_dvd_sub_one u
  have hm_dvd : m ∣ p - 1 := Nat.div_dvd_of_dvd hord_dvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hmul := Nat.div_mul_cancel hord_dvd
      change m * orderOf u = p - 1 at hmul
      rw [hm0, zero_mul] at hmul
      omega
    · exact hm_pos
  have hfilt : (p - 1).divisors.filter (fun d ↦ d ∣ m) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun h ↦ ⟨h.2, hm_pos.ne'⟩, fun h ↦ ⟨⟨h.1.trans hm_dvd, by omega⟩, h.1⟩⟩
  rw [hfilt, sum_divisors_moebius_eq_ite m]
  have hp1_pos : 0 < p - 1 := by omega
  by_cases hmem : (u : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)
  · have hprim : IsPrimitiveRoot (u : ZMod p) (p - 1) := (mem_primitiveRoots hp1_pos).mp hmem
    have hm1 : m = 1 := (isPrimitiveRoot_coe_unit_iff_div_orderOf_eq_one u).mp hprim
    rw [ite_eq_left hm1, ite_eq_left hmem]
  · have hprim : ¬ IsPrimitiveRoot (u : ZMod p) (p - 1) :=
      mt (mem_primitiveRoots hp1_pos).mpr hmem
    have hm1 : m ≠ 1 :=
      mt (isPrimitiveRoot_coe_unit_iff_div_orderOf_eq_one u).mpr hprim
    rw [ite_eq_right hm1, ite_eq_right hmem]

/-- Conditional `IsPrimitiveRoot` form of `sum_primRootIndCoeff_mul_apply`. -/
theorem sum_primRootIndCoeff_mul_apply_ite {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0)
    [Decidable (IsPrimitiveRoot x (p - 1))] :
    ∑ χ : MulChar (ZMod p) ℂ, primRootIndCoeff p χ * χ x =
      if IsPrimitiveRoot x (p - 1) then 1 else 0 := by
  have hp1_pos : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  rw [sum_primRootIndCoeff_mul_apply hx]
  by_cases hprim : IsPrimitiveRoot x (p - 1)
  · rw [ite_eq_left ((mem_primitiveRoots hp1_pos).mpr hprim), ite_eq_left hprim]
  · rw [ite_eq_right (mt (mem_primitiveRoots hp1_pos).mp hprim), ite_eq_right hprim]

/-- Pointwise multiplicative-character Fourier expansion of the level-set indicator
`if primRootSign p x = e then 1 else 0` for any nonzero `x : ZMod p` and `e ∈ {1, -1}`. -/
theorem sum_primRootSignCoeff_mul_apply {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0)
    {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∑ χ : MulChar (ZMod p) ℂ, primRootSignCoeff p e χ * χ x =
      if primRootSign p x = e then 1 else 0 := by
  classical
  rcases he with rfl | rfl
  · simp_rw [primRootSignCoeff_pos]
    rw [sum_primRootIndCoeff_mul_apply_ite hx]
    by_cases hprim : IsPrimitiveRoot x (p - 1)
    · rw [ite_eq_left hprim, ite_eq_left (primRootSign_eq_one_iff.mpr hprim)]
    · rw [ite_eq_right hprim, ite_eq_right (mt primRootSign_eq_one_iff.mp hprim)]
  · simp_rw [primRootSignCoeff_neg, sub_mul]
    rw [Finset.sum_sub_distrib, sum_primRootIndCoeff_mul_apply_ite hx]
    have h1 : ∑ χ : MulChar (ZMod p) ℂ, (if χ = 1 then (1 : ℂ) else 0) * χ x = 1 := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)
    rw [h1]
    by_cases hprim : IsPrimitiveRoot x (p - 1)
    · have hne : primRootSign p x ≠ -1 := by
        rw [primRootSign_eq_one_iff.mpr hprim]; decide
      rw [ite_eq_left hprim, ite_eq_right hne, sub_self]
    · rw [ite_eq_right hprim, ite_eq_left (primRootSign_eq_neg_one_iff.mpr hprim), sub_zero]

private lemma shift_natCast_ne_zero_of_mem_Icc {p s j : ℕ} (hj : j ∈ Finset.Icc 1 (p - s))
    (i : Fin s) :
    ((j + i.1 : ℕ) : ZMod p) ≠ 0 := by
  rw [Finset.mem_Icc] at hj
  have hlt : j + i.1 < p := by have := i.2; omega
  have hpos : 0 < j + i.1 := by omega
  intro h0
  have hdvd : p ∣ j + i.1 := (ZMod.natCast_eq_zero_iff (j + i.1) p).mp h0
  have hle : p ≤ j + i.1 := Nat.le_of_dvd hpos hdvd
  omega

/-- Multi-factor multiplicative-character expansion of the consecutive sign-pattern indicator at
any `j ∈ {1, …, p - s}` for `ε : Fin s → {1, -1}`. -/
theorem prod_primRootSign_eq_sum_mulChar {p s : ℕ} [Fact p.Prime] {ε : Fin s → ℤ}
    (hε : ∀ i : Fin s, ε i = 1 ∨ ε i = -1) {j : ℕ} (hj : j ∈ Finset.Icc 1 (p - s)) :
    (if ∀ i : Fin s, primRootSign p ((j + i.1 : ℕ) : ZMod p) = ε i then (1 : ℂ) else 0) =
      ∑ χ : Fin s → MulChar (ZMod p) ℂ,
        (∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)) *
          ∏ i : Fin s, (χ i) ((j + i.1 : ℕ) : ZMod p) := by
  have hprod_ite :
      (if ∀ i : Fin s, primRootSign p ((j + i.1 : ℕ) : ZMod p) = ε i then (1 : ℂ) else 0) =
        ∏ i : Fin s,
          (if primRootSign p ((j + i.1 : ℕ) : ZMod p) = ε i then (1 : ℂ) else 0) := by
    by_cases hall : ∀ i : Fin s, primRootSign p ((j + i.1 : ℕ) : ZMod p) = ε i
    · rw [ite_eq_left hall, Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm
  rw [hprod_ite]
  have hfactor : ∀ i : Fin s,
      (if primRootSign p ((j + i.1 : ℕ) : ZMod p) = ε i then (1 : ℂ) else 0) =
        ∑ χ : MulChar (ZMod p) ℂ,
          primRootSignCoeff p (ε i) χ * χ ((j + i.1 : ℕ) : ZMod p) := fun i ↦
    (sum_primRootSignCoeff_mul_apply (shift_natCast_ne_zero_of_mem_Icc hj i) (hε i)).symm
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Complete multiplicative-character expansion of `(signPatternCount p ε : ℂ)` into products of
Fourier coefficients multiplied by incomplete shifted character-product sums over
`j ∈ {1, …, p - s}`. -/
theorem signPatternCount_eq_sum_mulChar {p s : ℕ} [Fact p.Prime] {ε : Fin s → ℤ}
    (hε : ∀ i : Fin s, ε i = 1 ∨ ε i = -1) :
    (signPatternCount p ε : ℂ) =
      ∑ χ : Fin s → MulChar (ZMod p) ℂ,
        (∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)) *
          ∑ j ∈ Finset.Icc 1 (p - s), ∏ i : Fin s, (χ i) ((j : ZMod p) + (i.1 : ZMod p)) := by
  have hcard : (signPatternCount p ε : ℂ) =
      ∑ j ∈ Finset.Icc 1 (p - s),
        (if ∀ i : Fin s, primRootSign p ((j + i.1 : ℕ) : ZMod p) = ε i then (1 : ℂ) else 0) := by
    rw [signPatternCount_def, Finset.sum_boole]
  rw [hcard]
  have hcongr : ∀ j ∈ Finset.Icc 1 (p - s),
      (if ∀ i : Fin s, primRootSign p ((j + i.1 : ℕ) : ZMod p) = ε i then (1 : ℂ) else 0) =
        ∑ χ : Fin s → MulChar (ZMod p) ℂ,
          (∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)) *
            ∏ i : Fin s, (χ i) ((j : ZMod p) + (i.1 : ZMod p)) := by
    intro j hj
    rw [prod_primRootSign_eq_sum_mulChar hε hj]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    congr 2
    ext i
    rw [Nat.cast_add]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [← Finset.mul_sum]

/-! ### 3. Trivial-character evaluation and sharp `ℓ¹` Fourier norm bounds -/

private lemma sum_divisors_moebius_div_eq_totient_div {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) =
      (Nat.totient n : ℂ) / (n : ℂ) := by
  have htot : ∀ m : ℕ, m > 0 → ∑ d ∈ m.divisors, (Nat.totient d : ℤ) = (m : ℤ) :=
    fun m _ ↦ by exact_mod_cast Nat.sum_totient m
  have hmoeb : ∑ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (x.2 : ℤ) = (Nat.totient n : ℤ) :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp htot) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun d q ↦ ArithmeticFunction.moebius d * (q : ℤ))] at hmoeb
  have hmoebC : ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℂ) * ((n / d : ℕ) : ℂ) = (Nat.totient n : ℂ) := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℂ) hmoeb
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [eq_div_iff hn_ne, mul_comm, Finset.mul_sum]
  rw [← hmoebC]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have hmul_nat : (n / d : ℕ) * d = n := Nat.div_mul_cancel hd_dvd
  have hmulC : ((n / d : ℕ) : ℂ) * (d : ℂ) = (n : ℂ) := by exact_mod_cast hmul_nat
  calc (n : ℂ) * ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ))
      = (((n / d : ℕ) : ℂ) * (d : ℂ)) * ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) := by
          rw [hmulC]
    _ = (ArithmeticFunction.moebius d : ℂ) * ((n / d : ℕ) : ℂ) := by
          field_simp [hd_ne]

/-- At the trivial character `χ = 1`, `primRootIndCoeff p 1 = φ(p - 1) / (p - 1)`. -/
@[simp]
theorem primRootIndCoeff_one (p : ℕ) [Fact p.Prime] :
    primRootIndCoeff p 1 = (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [primRootIndCoeff_eq_sum_pow_eq_one]
  have hfilt : (p - 1).divisors.filter (fun d ↦ (1 : MulChar (ZMod p) ℂ) ^ d = 1) =
      (p - 1).divisors := by
    ext d
    simp [one_pow]
  rw [hfilt]
  exact sum_divisors_moebius_div_eq_totient_div (by omega)

/-- Evaluation of `primRootSignCoeff p e 1` at the trivial character `χ = 1`. -/
theorem primRootSignCoeff_one (p : ℕ) [Fact p.Prime] (e : ℤ) :
    primRootSignCoeff p e 1 =
      if e = 1 then (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)
      else 1 - (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ) := by
  simp [primRootSignCoeff_def]

/-- At `e = 1` and `χ = 1`, `primRootSignCoeff p 1 1 = φ(p - 1) / (p - 1)`. -/
theorem primRootSignCoeff_pos_one (p : ℕ) [Fact p.Prime] :
    primRootSignCoeff p 1 1 = (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ) := by
  simp

/-- At `e = -1` and `χ = 1`, `primRootSignCoeff p (-1) 1 = 1 - φ(p - 1) / (p - 1)`. -/
theorem primRootSignCoeff_neg_one (p : ℕ) [Fact p.Prime] :
    primRootSignCoeff p (-1) 1 = 1 - (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ) := by
  simp

/-- Evaluation of the multi-factor trivial-character Fourier coefficient
`∏ i, primRootSignCoeff p (ε i) 1` for any sign pattern `ε : Fin s → {1, -1}`. -/
theorem prod_primRootSignCoeff_one {p s : ℕ} [Fact p.Prime] {ε : Fin s → ℤ}
    (hε : ∀ i : Fin s, ε i = 1 ∨ ε i = -1) :
    ∏ i : Fin s, primRootSignCoeff p (ε i) 1 =
      ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^
          (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card *
        (1 - (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^
          (s - (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card) := by
  set P := Finset.univ.filter (fun i : Fin s ↦ ε i = 1)
  set Q := Finset.univ.filter (fun i : Fin s ↦ ε i ≠ 1)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    exact (Finset.mem_filter.mp hiQ).2 (Finset.mem_filter.mp hiP).2
  have hunion : P ∪ Q = (Finset.univ : Finset (Fin s)) := by
    ext i
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [em (ε i = 1)]
  have hQcard : Q.card = s - P.card := by
    have hsum : P.card + Q.card = s := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hunion, Finset.prod_union hdisj, ← hQcard]
  congr 1
  · calc ∏ i ∈ P, primRootSignCoeff p (ε i) 1
        = ∏ _i ∈ P, ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) :=
            Finset.prod_congr rfl fun i hi ↦ by
              rw [(Finset.mem_filter.mp hi).2, primRootSignCoeff_pos_one]
      _ = ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^ P.card := by
            rw [Finset.prod_const]
  · calc ∏ i ∈ Q, primRootSignCoeff p (ε i) 1
        = ∏ _i ∈ Q, (1 - (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) :=
            Finset.prod_congr rfl fun i hi ↦ by
              have hne : ε i ≠ 1 := (Finset.mem_filter.mp hi).2
              rcases hε i with h1 | hneg1
              · exact absurd h1 hne
              · rw [hneg1, primRootSignCoeff_neg_one]
      _ = (1 - (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^ Q.card := by
            rw [Finset.prod_const]

/-- Decomposition of `(signPatternCount p ε : ℂ)` into the `χ = 1` main term plus the sum over
nontrivial character tuples `χ ≠ 1`. -/
theorem signPatternCount_eq_mainTerm_add_sum_erase_one {p s : ℕ} [Fact p.Prime] {ε : Fin s → ℤ}
    (hε : ∀ i : Fin s, ε i = 1 ∨ ε i = -1) :
    (signPatternCount p ε : ℂ) =
      ((p - s : ℕ) : ℂ) *
          ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^
            (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card *
          (1 - (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^
            (s - (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card) +
        ∑ χ ∈ (Finset.univ : Finset (Fin s → MulChar (ZMod p) ℂ)).erase 1,
          (∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)) *
            ∑ j ∈ Finset.Icc 1 (p - s), ∏ i : Fin s, (χ i) ((j : ZMod p) + (i.1 : ZMod p)) := by
  rw [signPatternCount_eq_sum_mulChar hε,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin s → MulChar (ZMod p) ℂ))]
  congr 1
  have h1eval : ∑ j ∈ Finset.Icc 1 (p - s),
      ∏ i : Fin s, (1 : MulChar (ZMod p) ℂ) ((j : ZMod p) + (i.1 : ZMod p)) =
      ((p - s : ℕ) : ℂ) := by
    have hprod1 : ∀ j ∈ Finset.Icc 1 (p - s),
        ∏ i : Fin s, (1 : MulChar (ZMod p) ℂ) ((j : ZMod p) + (i.1 : ZMod p)) = 1 := by
      intro j hj
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← Nat.cast_add]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (shift_natCast_ne_zero_of_mem_Icc hj i))
    rw [Finset.sum_congr rfl hprod1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_one]
  simp only [Pi.one_apply]
  rw [prod_primRootSignCoeff_one hε, h1eval]
  ring

private lemma sum_divisors_abs_moebius_le_two_pow {a : ℕ} (ha : a ≠ 0) :
    ∑ d ∈ a.divisors, |(ArithmeticFunction.moebius d : ℝ)| ≤ (2 : ℝ) ^ a.primeFactors.card := by
  have hterm : ∀ d ∈ a.divisors,
      |(ArithmeticFunction.moebius d : ℝ)| = if Squarefree d then (1 : ℝ) else 0 := by
    intro d _
    rw [← Int.cast_abs, ArithmeticFunction.abs_moebius]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hle_nat : (a.divisors.filter Squarefree).card ≤ 2 ^ a.primeFactors.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn Nat.primeFactors (fun d hd ↦ ?_)
      (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_coe, Finset.mem_powerset]
      exact Nat.primeFactors_mono hd.1.1 ha
    · rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
      rw [← Nat.prod_primeFactors_of_squarefree hd₁.2,
        ← Nat.prod_primeFactors_of_squarefree hd₂.2, h]
  exact_mod_cast hle_nat

private lemma sum_erase_one_norm_primRootIndCoeff_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ χ ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1, ‖primRootIndCoeff p χ‖ ≤
      (2 : ℝ) ^ (p - 1).primeFactors.card - 3 / 2 := by
  have hp1_ne : p - 1 ≠ 0 := by omega
  have hbound_each : ∀ χ ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
      ‖primRootIndCoeff p χ‖ ≤
        ∑ d ∈ (p - 1).divisors.erase 1,
          if χ ∈ MulChar.torsionFinset (ZMod p) ℂ d then
            |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ)
          else 0 := by
    intro χ hχ
    have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    have hfilt : (p - 1).divisors.filter (fun d ↦ χ ∈ MulChar.torsionFinset (ZMod p) ℂ d) =
        ((p - 1).divisors.erase 1).filter (fun d ↦ χ ∈ MulChar.torsionFinset (ZMod p) ℂ d) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_erase, MulChar.mem_torsionFinset]
      refine ⟨fun ⟨hd, hpow⟩ ↦ ⟨⟨?_, hd⟩, hpow⟩, fun ⟨⟨_, hd⟩, hpow⟩ ↦ ⟨hd, hpow⟩⟩
      rintro rfl
      rw [pow_one] at hpow
      exact hχ_ne hpow
    rw [primRootIndCoeff_def, hfilt]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    split_ifs
    · rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
    · exact le_rfl
  refine (Finset.sum_le_sum hbound_each).trans ?_
  rw [Finset.sum_comm]
  have hinner : ∀ d ∈ (p - 1).divisors.erase 1,
      (∑ χ ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
        if χ ∈ MulChar.torsionFinset (ZMod p) ℂ d then
          |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ)
        else 0) =
        |(ArithmeticFunction.moebius d : ℝ)| -
          |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ) := by
    intro d hd
    have hd_div : d ∈ (p - 1).divisors := Finset.mem_of_mem_erase hd
    have hd_dvd : d ∣ p - 1 := Nat.dvd_of_mem_divisors hd_div
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have h1mem : (1 : MulChar (ZMod p) ℂ) ∈ MulChar.torsionFinset (ZMod p) ℂ d := by
      rw [MulChar.mem_torsionFinset, one_pow]
    have hset : ((Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1).filter
        (· ∈ MulChar.torsionFinset (ZMod p) ℂ d) =
        (MulChar.torsionFinset (ZMod p) ℂ d).erase 1 := by
      ext χ
      simp [Finset.mem_erase]
    have hcard : ((MulChar.torsionFinset (ZMod p) ℂ d).erase 1).card = d - 1 := by
      rw [Finset.card_erase_of_mem h1mem, MulChar.card_torsionFinset_complex, ZMod.card,
        Nat.gcd_eq_left hd_dvd]
    rw [← Finset.sum_filter, Finset.sum_const, hset, hcard, nsmul_eq_mul,
      Nat.cast_sub hd_pos, Nat.cast_one]
    field_simp [hd_ne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  have h1mem_div : 1 ∈ (p - 1).divisors := Nat.one_mem_divisors.mpr hp1_ne
  have hsum_abs : ∑ d ∈ (p - 1).divisors.erase 1, |(ArithmeticFunction.moebius d : ℝ)| ≤
      (2 : ℝ) ^ (p - 1).primeFactors.card - 1 := by
    have hadd := Finset.sum_erase_add (p - 1).divisors
      (fun d ↦ |(ArithmeticFunction.moebius d : ℝ)|) h1mem_div
    rw [ArithmeticFunction.moebius_apply_one, Int.cast_one, abs_one] at hadd
    linarith [sum_divisors_abs_moebius_le_two_pow hp1_ne]
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have h2mem : 2 ∈ (p - 1).divisors.erase 1 := by
    rw [Finset.mem_erase, Nat.mem_divisors]
    refine ⟨by decide, ?_, hp1_ne⟩
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨m, by omega⟩
  have hsum_div : (1 : ℝ) / 2 ≤
      ∑ d ∈ (p - 1).divisors.erase 1, |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ) := by
    have hle := Finset.single_le_sum
      (f := fun d ↦ |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ))
      (fun d _ ↦ by positivity) h2mem
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two, Int.cast_neg, Int.cast_one,
      abs_neg, abs_one, Nat.cast_ofNat] at hle
    exact hle
  linarith

/-- Sharp `2 ^ ω(p - 1) - 1` bound on the `ℓ¹` Fourier norm of `primRootSignCoeff p 1` for every
odd prime `p ≥ 3`. -/
theorem sum_norm_primRootSignCoeff_pos_le_two_pow {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ χ : MulChar (ZMod p) ℂ, ‖primRootSignCoeff p 1 χ‖ ≤
      (2 : ℝ) ^ (p - 1).primeFactors.card - 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : MulChar (ZMod p) ℂ))]
  simp_rw [primRootSignCoeff_pos]
  have h1 : ‖primRootIndCoeff p 1‖ ≤ 1 / 2 := by
    rw [primRootIndCoeff_one, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have htot := totient_sub_one_le_div_two hp3
    have h2 : (2 : ℝ) * (Nat.totient (p - 1) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * Nat.totient (p - 1) ≤ p - 1)
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < p - 1)
    rw [div_le_div_iff₀ hp1_pos two_pos]
    linarith
  linarith [sum_erase_one_norm_primRootIndCoeff_le hp3]

/-- Sharp `τ(p - 1) - 1` bound on the `ℓ¹` Fourier norm of `primRootSignCoeff p 1` for every odd
prime `p ≥ 3`. -/
theorem sum_norm_primRootSignCoeff_pos_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ χ : MulChar (ZMod p) ℂ, ‖primRootSignCoeff p 1 χ‖ ≤
      ((p - 1).divisors.card : ℝ) - 1 := by
  have hpow : (2 : ℝ) ^ (p - 1).primeFactors.card ≤ ((p - 1).divisors.card : ℝ) := by
    exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (a := p - 1) (by omega)
  linarith [sum_norm_primRootSignCoeff_pos_le_two_pow hp3]

/-- Sharp `ℓ¹` Fourier norm bound `≤ τ(p - 1)` for `primRootSignCoeff p (-1)` for every odd prime
`p ≥ 3`. -/
theorem sum_norm_primRootSignCoeff_neg_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ χ : MulChar (ZMod p) ℂ, ‖primRootSignCoeff p (-1) χ‖ ≤
      ((p - 1).divisors.card : ℝ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : MulChar (ZMod p) ℂ))]
  have h1 : ‖primRootSignCoeff p (-1) 1‖ ≤ 1 := by
    rw [primRootSignCoeff_neg_one]
    have hle : Nat.totient (p - 1) ≤ p - 1 := Nat.totient_le (p - 1)
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < p - 1)
    have hdiv_nonneg : 0 ≤ (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ) := by positivity
    have hdiv_le : (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hp1_pos]
      exact_mod_cast hle
    set r : ℝ := 1 - (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)
    have hcast : ((r : ℝ) : ℂ) = 1 - (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ) := by
      dsimp [r]; push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp [r]; linarith)]
    dsimp [r]; linarith
  have herase : ∑ χ ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
      ‖primRootSignCoeff p (-1) χ‖ =
      ∑ χ ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1, ‖primRootIndCoeff p χ‖ := by
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    rw [primRootSignCoeff_neg, ite_eq_right hχ_ne, zero_sub, norm_neg]
  rw [herase]
  have hpow : (2 : ℝ) ^ (p - 1).primeFactors.card ≤ ((p - 1).divisors.card : ℝ) := by
    exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (a := p - 1) (by omega)
  linarith [sum_erase_one_norm_primRootIndCoeff_le hp3]

/-- Uniform `ℓ¹` Fourier norm bound `≤ τ(p - 1)` for `primRootSignCoeff p e` across both signs
`e ∈ {1, -1}` and every odd prime `p ≥ 3`. -/
theorem sum_norm_primRootSignCoeff_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {e : ℤ}
    (he : e = 1 ∨ e = -1) :
    ∑ χ : MulChar (ZMod p) ℂ, ‖primRootSignCoeff p e χ‖ ≤ ((p - 1).divisors.card : ℝ) := by
  rcases he with rfl | rfl
  · linarith [sum_norm_primRootSignCoeff_pos_le hp3]
  · exact sum_norm_primRootSignCoeff_neg_le hp3

/-- Sharp product `ℓ¹` Fourier norm bound for any length-`s` sign pattern `ε : Fin s → {1, -1}`
with `z` entries equal to `1` and odd prime `p ≥ 3`. -/
theorem sum_norm_prod_primRootSignCoeff_le {p s : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {ε : Fin s → ℤ} (hε : ∀ i : Fin s, ε i = 1 ∨ ε i = -1) :
    ∑ χ : Fin s → MulChar (ZMod p) ℂ, ‖∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)‖ ≤
      (((p - 1).divisors.card : ℝ) - 1) ^
          (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card *
        ((p - 1).divisors.card : ℝ) ^
          (s - (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card) := by
  have hfact : ∑ χ : Fin s → MulChar (ZMod p) ℂ,
      ‖∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)‖ =
      ∏ i : Fin s, ∑ χ : MulChar (ZMod p) ℂ, ‖primRootSignCoeff p (ε i) χ‖ := by
    simp_rw [norm_prod]
    exact (Fintype.prod_sum (f := fun i χ ↦ ‖primRootSignCoeff p (ε i) χ‖)).symm
  rw [hfact]
  set P := Finset.univ.filter (fun i : Fin s ↦ ε i = 1)
  set Q := Finset.univ.filter (fun i : Fin s ↦ ε i ≠ 1)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    exact (Finset.mem_filter.mp hiQ).2 (Finset.mem_filter.mp hiP).2
  have hunion : P ∪ Q = (Finset.univ : Finset (Fin s)) := by
    ext i
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [em (ε i = 1)]
  have hQcard : Q.card = s - P.card := by
    have hsum : P.card + Q.card = s := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hunion, Finset.prod_union hdisj, ← hQcard]
  have hP_le : ∏ i ∈ P, ∑ χ : MulChar (ZMod p) ℂ, ‖primRootSignCoeff p (ε i) χ‖ ≤
      (((p - 1).divisors.card : ℝ) - 1) ^ P.card := by
    calc ∏ i ∈ P, ∑ χ : MulChar (ZMod p) ℂ, ‖primRootSignCoeff p (ε i) χ‖
        ≤ ∏ _i ∈ P, (((p - 1).divisors.card : ℝ) - 1) := by
            gcongr with i hi
            rw [(Finset.mem_filter.mp hi).2]
            exact sum_norm_primRootSignCoeff_pos_le hp3
      _ = (((p - 1).divisors.card : ℝ) - 1) ^ P.card := by rw [Finset.prod_const]
  have hQ_le : ∏ i ∈ Q, ∑ χ : MulChar (ZMod p) ℂ, ‖primRootSignCoeff p (ε i) χ‖ ≤
      ((p - 1).divisors.card : ℝ) ^ Q.card := by
    calc ∏ i ∈ Q, ∑ χ : MulChar (ZMod p) ℂ, ‖primRootSignCoeff p (ε i) χ‖
        ≤ ∏ _i ∈ Q, ((p - 1).divisors.card : ℝ) := by
            gcongr with i
            exact sum_norm_primRootSignCoeff_le hp3 (hε i)
      _ = ((p - 1).divisors.card : ℝ) ^ Q.card := by rw [Finset.prod_const]
  have hτ1_nonneg : 0 ≤ (((p - 1).divisors.card : ℝ) - 1) ^ P.card := by
    apply pow_nonneg
    have hcard_ge : 1 ≤ (p - 1).divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hcard_R : (1 : ℝ) ≤ ((p - 1).divisors.card : ℝ) := by exact_mod_cast hcard_ge
    linarith
  exact mul_le_mul hP_le hQ_le
    (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hτ1_nonneg

/-! ### 4. Main-term comparison (`η₁ = φ(p - 1) / (p - 1)` vs `η = φ(p - 1) / p`) -/

private lemma abs_pow_sub_pow_le_of_mem_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∀ n : ℕ, |a ^ n - b ^ n| ≤ (n : ℝ) * |a - b|
  | 0 => by simp
  | n + 1 => by
    have hsplit : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hsplit]
    have hbn0 : 0 ≤ b ^ n := pow_nonneg hb0 n
    have hbn1 : b ^ n ≤ 1 := pow_le_one₀ hb0 hb1
    have h1 : |a * (a ^ n - b ^ n)| ≤ |a ^ n - b ^ n| := by
      rw [abs_mul, abs_of_nonneg ha0]
      exact mul_le_of_le_one_left (abs_nonneg _) ha1
    have h2 : |(a - b) * b ^ n| ≤ |a - b| := by
      rw [abs_mul, abs_of_nonneg hbn0]
      exact mul_le_of_le_one_right (abs_nonneg _) hbn1
    have ih := abs_pow_sub_pow_le_of_mem_Icc ha0 ha1 hb0 hb1 n
    have htri := abs_add_le (a * (a ^ n - b ^ n)) ((a - b) * b ^ n)
    push_cast
    linarith

private lemma abs_mul_sub_mul_le_of_mem_Icc (u₁ u₂ v₁ v₂ : ℝ)
    (hu₁0 : 0 ≤ u₁) (hu₁1 : u₁ ≤ 1) (hv₂0 : 0 ≤ v₂) (hv₂1 : v₂ ≤ 1) :
    |u₁ * v₁ - u₂ * v₂| ≤ |u₁ - u₂| + |v₁ - v₂| := by
  have hsplit : u₁ * v₁ - u₂ * v₂ = u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂ := by ring
  rw [hsplit]
  have h1 : |u₁ * (v₁ - v₂)| ≤ |v₁ - v₂| := by
    rw [abs_mul, abs_of_nonneg hu₁0]
    exact mul_le_of_le_one_left (abs_nonneg _) hu₁1
  have h2 : |(u₁ - u₂) * v₂| ≤ |u₁ - u₂| := by
    rw [abs_mul, abs_of_nonneg hv₂0]
    exact mul_le_of_le_one_right (abs_nonneg _) hv₂1
  linarith [abs_add_le (u₁ * (v₁ - v₂)) ((u₁ - u₂) * v₂)]

/-- Main-term comparison bound: for every prime `p ≥ 3`, every `s : ℕ`, and every `z ≤ s`, the
difference between `(p - s) η₁^z (1 - η₁)^(s - z)` (with `η₁ = φ(p - 1) / (p - 1)`) and
`p η^z (1 - η)^(s - z)` (with `η = primRootDensity p = φ(p - 1) / p`) has absolute value at most
`2 s`. -/
theorem abs_sub_primRootMainTerm_le {p s z : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hz : z ≤ s) :
    |(p - s : ℝ) * ((Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)) ^ z *
          (1 - (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)) ^ (s - z) -
        (p : ℝ) * (primRootDensity p) ^ z * (1 - primRootDensity p) ^ (s - z)| ≤
      2 * (s : ℝ) := by
  set η₁ : ℝ := (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)
  set η : ℝ := primRootDensity p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    rw [← hp1_cast]; exact_mod_cast (by omega : 0 < p - 1)
  have hη₁_nonneg : 0 ≤ η₁ := div_nonneg (Nat.cast_nonneg _) hp1_pos.le
  have hη₁_half : η₁ ≤ 1 / 2 := by
    dsimp [η₁]
    rw [← hp1_cast, div_le_div_iff₀ (by rw [hp1_cast]; exact hp1_pos) two_pos]
    have htot := totient_sub_one_le_div_two hp3
    have h2 : (2 : ℝ) * (Nat.totient (p - 1) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * Nat.totient (p - 1) ≤ p - 1)
    linarith
  have hη₁_le_one : η₁ ≤ 1 := by linarith
  have hη_nonneg : 0 ≤ η := (primRootDensity_pos p).le
  have hη_le_one : η ≤ 1 := by linarith [primRootDensity_lt_half hp3]
  have hdiff_eq : η₁ - η = η₁ / (p : ℝ) := by
    dsimp [η₁, η]
    rw [primRootDensity_def]
    field_simp [hp_pos.ne', hp1_pos.ne']
    ring
  have habs_diff : |η₁ - η| ≤ 1 / (p : ℝ) := by
    rw [hdiff_eq, abs_of_nonneg (div_nonneg hη₁_nonneg hp_pos.le)]
    exact div_le_div_of_nonneg_right hη₁_le_one hp_pos.le
  have hprod_diff : |η₁ ^ z * (1 - η₁) ^ (s - z) - η ^ z * (1 - η) ^ (s - z)| ≤
      (s : ℝ) * |η₁ - η| := by
    have hstep := abs_mul_sub_mul_le_of_mem_Icc
      (η₁ ^ z) (η ^ z) ((1 - η₁) ^ (s - z)) ((1 - η) ^ (s - z))
      (pow_nonneg hη₁_nonneg z) (pow_le_one₀ hη₁_nonneg hη₁_le_one)
      (pow_nonneg (by linarith) (s - z)) (pow_le_one₀ (by linarith) (by linarith))
    have hpow1 := abs_pow_sub_pow_le_of_mem_Icc hη₁_nonneg hη₁_le_one hη_nonneg hη_le_one z
    have hpow2 := abs_pow_sub_pow_le_of_mem_Icc (a := 1 - η₁) (b := 1 - η)
      (by linarith) (by linarith) (by linarith) (by linarith) (s - z)
    have hsub_abs : |(1 - η₁) - (1 - η)| = |η₁ - η| := by
      rw [show (1 - η₁) - (1 - η) = -(η₁ - η) by ring, abs_neg]
    rw [hsub_abs] at hpow2
    have hzs : (z : ℝ) + ((s - z : ℕ) : ℝ) = (s : ℝ) := by
      rw [Nat.cast_sub hz]; ring
    calc |η₁ ^ z * (1 - η₁) ^ (s - z) - η ^ z * (1 - η) ^ (s - z)|
        ≤ (z : ℝ) * |η₁ - η| + ((s - z : ℕ) : ℝ) * |η₁ - η| := by linarith
      _ = ((z : ℝ) + ((s - z : ℕ) : ℝ)) * |η₁ - η| := by ring
      _ = (s : ℝ) * |η₁ - η| := by rw [hzs]
  have hterm1 : |(p : ℝ) * (η₁ ^ z * (1 - η₁) ^ (s - z) - η ^ z * (1 - η) ^ (s - z))| ≤
      (s : ℝ) := by
    rw [abs_mul, abs_of_pos hp_pos]
    calc (p : ℝ) * |η₁ ^ z * (1 - η₁) ^ (s - z) - η ^ z * (1 - η) ^ (s - z)|
        ≤ (p : ℝ) * ((s : ℝ) * |η₁ - η|) :=
          mul_le_mul_of_nonneg_left hprod_diff hp_pos.le
      _ ≤ (p : ℝ) * ((s : ℝ) * (1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left habs_diff (Nat.cast_nonneg s)) hp_pos.le
      _ = (s : ℝ) := by field_simp [hp_pos.ne']
  have hpow_z_nonneg : 0 ≤ η₁ ^ z := pow_nonneg hη₁_nonneg z
  have hpow_z_le : η₁ ^ z ≤ 1 := pow_le_one₀ hη₁_nonneg hη₁_le_one
  have hpow_sz_nonneg : 0 ≤ (1 - η₁) ^ (s - z) := pow_nonneg (by linarith) (s - z)
  have hpow_sz_le : (1 - η₁) ^ (s - z) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hprod_le_one : η₁ ^ z * (1 - η₁) ^ (s - z) ≤ 1 := by nlinarith
  have hprod_nonneg : 0 ≤ η₁ ^ z * (1 - η₁) ^ (s - z) := mul_nonneg hpow_z_nonneg hpow_sz_nonneg
  have hterm2 : |(s : ℝ) * (η₁ ^ z * (1 - η₁) ^ (s - z))| ≤ (s : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg s), abs_of_nonneg hprod_nonneg]
    exact mul_le_of_le_one_right (Nat.cast_nonneg s) hprod_le_one
  set A : ℝ := (p : ℝ) * (η₁ ^ z * (1 - η₁) ^ (s - z) - η ^ z * (1 - η) ^ (s - z))
  set B : ℝ := (s : ℝ) * (η₁ ^ z * (1 - η₁) ^ (s - z))
  have hrewrite :
      ((p : ℝ) - (s : ℝ)) * η₁ ^ z * (1 - η₁) ^ (s - z) -
          (p : ℝ) * η ^ z * (1 - η) ^ (s - z) = A - B := by
    dsimp [A, B]; ring
  have htri : |A - B| ≤ |A| + |B| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le A B
  change |((p : ℝ) - (s : ℝ)) * η₁ ^ z * (1 - η₁) ^ (s - z) -
      (p : ℝ) * η ^ z * (1 - η) ^ (s - z)| ≤ 2 * (s : ℝ)
  rw [hrewrite]
  linarith

/-- Natural-subtraction cast variant of `abs_sub_primRootMainTerm_le` for `s < p` and `z ≤ s`. -/
theorem abs_natCast_sub_primRootMainTerm_le {p s z : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hs : s < p) (hz : z ≤ s) :
    |((p - s : ℕ) : ℝ) * ((Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ z *
          (1 - (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ (s - z) -
        (p : ℝ) * (primRootDensity p) ^ z * (1 - primRootDensity p) ^ (s - z)| ≤
      2 * (s : ℝ) := by
  rw [Nat.cast_sub hs.le, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  exact abs_sub_primRootMainTerm_le hp3 hz

end Papers.arxiv_2105_08003

module

public import PaperLib.InformationTheory.Coding.BSymbol
public import Papers.arxiv_2110_00805.BSymbolWeights
public import Papers.arxiv_2110_00805.Preliminaries

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, Ferruh Ozbudak,
   "Complete b-symbol weight distribution of some irreducible cyclic codes", arXiv:2110.00805
   (v1), https://arxiv.org/abs/2110.00805. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Complete $b$-Symbol Weight Distribution, Weight Enumerator, and MDS Property

This module formalizes the complete $b$-symbol Hamming weight distribution, weight enumerator,
maximum distance separable (MDS) optimality at $b = r$, and explicit $\mathbb{F}_{81}$ evaluation
of Zhu, Shi, and Özbudak (*Complete $b$-symbol weight distribution of some irreducible cyclic
codes*, `arXiv:2110.00805v1`, Section 3 Corollary 3.1 and Section 4 Example 4.1) on the canonical
shared carriers `TauCeti.bSymbolWeightDistribution` and `TauCeti.bSymbolWeightPolynomial`:

1. **$b$-symbol weight distribution and enumerator characterizations**: proves filter and
   codeword-sum characterizations `bSymbolWeightDistribution_eq_card_filter` and
   `bSymbolWeightPolynomial_eq_sum` for `TauCeti.bSymbolWeightDistribution` and
   `TauCeti.bSymbolWeightPolynomial`.
2. **Closed-form weight parameters $u_1$ and $u_2$**: defines natural-number parameters
   `bSymbolWeightParamSquare` ($u_1$) and `bSymbolWeightParamNonsquare` ($u_2$) and proves their
   rational and codeword weight identities (`cast_bSymbolWeightParamSquare`,
   `cast_bSymbolWeightParamNonsquare`, `bSymbolWeight_codeword_eq_paramSquare`,
   `bSymbolWeight_codeword_eq_paramNonsquare`).
3. **Complete weight enumerators and MDS $r$-symbol codes (Corollary 3.1)**: proves the two-weight
   distribution `bSymbolWeightDistribution_traceCode_of_lt_finrank` and weight enumerator
   $$A(T) = 1 + \frac{q^r - 1}{2}(T^{u_1} + T^{u_2})$$
   (`bSymbolWeightPolynomial_traceCode_of_lt_finrank`) for $2 \le b \le r - 1$, the constant-weight
   distribution `bSymbolWeightDistribution_traceCode_of_finrank_le` and weight enumerator
   $$A(T) = 1 + (q^r - 1) T^n$$
   (`bSymbolWeightPolynomial_traceCode_of_finrank_le`) for $r \le b$ (in particular
   $r \le b < n - 1$), the minimum $b$-symbol distance `bSymbolMinDist_traceCode_of_finrank_le`, and
   MDS $r$-symbol optimality `isBSymbolMDS_traceCode_finrank` at $b = r$.
4. **Explicit $\mathbb{F}_{81}$ example (Section 4 Example 4.1)**: verifies for $q = 3$, $r = 4$,
   $N = 2$, $n = 40$, $b = 2$ and a primitive root $\gamma \in \mathbb{F}_{81}$ satisfying
   $\gamma^4 + 2\gamma^3 + 2 = 0$ that $\mu(2) = 3$, $u_1 = 38$, $u_2 = 34$, and the $2$-symbol
   weight enumerator is $1 + 40 T^{34} + 40 T^{38}$.

## Main declarations

- `Papers.arxiv_2110_00805.bSymbolWeightDistribution_eq_card_filter`,
  `Papers.arxiv_2110_00805.bSymbolWeightPolynomial_eq_sum`: finite filter and codeword-sum
  characterizations of `TauCeti.bSymbolWeightDistribution` and `TauCeti.bSymbolWeightPolynomial`.
- `Papers.arxiv_2110_00805.bSymbolWeightParamSquare`,
  `Papers.arxiv_2110_00805.bSymbolWeightParamNonsquare`: natural-number weight parameters $u_1$
  and $u_2$ for $2 \le b \le r - 1$.
- `Papers.arxiv_2110_00805.bSymbolWeightDistribution_traceCode_of_lt_finrank`,
  `Papers.arxiv_2110_00805.bSymbolWeightPolynomial_traceCode_of_lt_finrank`: Corollary 3.1
  two-weight $b$-symbol distribution and enumerator for $2 \le b \le r - 1$.
- `Papers.arxiv_2110_00805.bSymbolWeightDistribution_traceCode_of_finrank_le`,
  `Papers.arxiv_2110_00805.bSymbolWeightPolynomial_traceCode_of_finrank_le`,
  `Papers.arxiv_2110_00805.bSymbolMinDist_traceCode_of_finrank_le`,
  `Papers.arxiv_2110_00805.isBSymbolMDS_traceCode_finrank`: Corollary 3.1 constant-weight
  enumerator for $r \le b$ and MDS optimality at $b = r$.
- `Papers.arxiv_2110_00805.mu_example_gf81`,
  `Papers.arxiv_2110_00805.bSymbolWeightParamSquare_example_gf81`,
  `Papers.arxiv_2110_00805.bSymbolWeightParamNonsquare_example_gf81`,
  `Papers.arxiv_2110_00805.bSymbolWeightPolynomial_example_gf81`: Section 4 Example 4.1 over
  $\mathbb{F}_{81}$.

## Source correspondence

`main.tex`:
- Section 2, lines 187–190: `TauCeti.bSymbolWeightDistribution`,
  `TauCeti.bSymbolWeightPolynomial`, `bSymbolWeightDistribution_eq_card_filter`,
  `bSymbolWeightPolynomial_eq_sum`.
- Section 3, Corollary 3.1 (`\label{corollary.weight.enumerator}`, lines 357–395):
  `bSymbolWeightParamSquare`, `bSymbolWeightParamNonsquare`,
  `bSymbolWeightDistribution_traceCode_of_lt_finrank`,
  `bSymbolWeightPolynomial_traceCode_of_lt_finrank`,
  `bSymbolWeightDistribution_traceCode_of_finrank_le`,
  `bSymbolWeightPolynomial_traceCode_of_finrank_le`,
  `bSymbolMinDist_traceCode_of_finrank_le`, `isBSymbolMDS_traceCode_finrank`.
- Section 4, Example 4.1 (lines 637–669): `mu_example_gf81`,
  `bSymbolWeightParamSquare_example_gf81`, `bSymbolWeightParamNonsquare_example_gf81`,
  `bSymbolWeightPolynomial_example_gf81`.

## Formalization Notes

None.
-/

@[expose] public section

namespace TauCeti

/-- Number of codewords in `C` of `b`-symbol Hamming weight `w`. -/
noncomputable def bSymbolWeightDistribution (b : ℕ) {n : ℕ} {α : Type*}
    [Zero α] [DecidableEq α] (C : Set (Fin n → α)) (w : ℕ) : ℕ :=
  Nat.card {x : Fin n → α // x ∈ C ∧ bSymbolWeight b x = w}

theorem bSymbolWeightDistribution_def (b : ℕ) {n : ℕ} {α : Type*}
    [Zero α] [DecidableEq α] (C : Set (Fin n → α)) (w : ℕ) :
    bSymbolWeightDistribution b C w =
      Nat.card {x : Fin n → α // x ∈ C ∧ bSymbolWeight b x = w} :=
  rfl

/-- The `b`-symbol Hamming weight enumerator polynomial of `C`. -/
noncomputable def bSymbolWeightPolynomial (b : ℕ) {n : ℕ} {α : Type*}
    [Zero α] [DecidableEq α] (C : Set (Fin n → α)) : Polynomial ℤ :=
  ∑ w ∈ Finset.range (n + 1),
    Polynomial.monomial w (bSymbolWeightDistribution b C w : ℤ)

theorem bSymbolWeightPolynomial_def (b : ℕ) {n : ℕ} {α : Type*}
    [Zero α] [DecidableEq α] (C : Set (Fin n → α)) :
    bSymbolWeightPolynomial b C =
      ∑ w ∈ Finset.range (n + 1),
        Polynomial.monomial w (bSymbolWeightDistribution b C w : ℤ) :=
  rfl

end TauCeti

namespace Papers.arxiv_2110_00805

/-! ### 1. Complete $b$-Symbol Weight Distribution, Weight Enumerator, and MDS Property -/

section WeightEnumeratorAndMDS

private lemma pos_of_mul_eq_card_sub_one' {E : Type*} [Field E] [Fintype E] {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1) :
    0 < n ∧ 0 < N := by
  have hgt : 1 < Fintype.card E := Fintype.one_lt_card
  have hn_pos : 0 < n := by
    by_contra! h0
    interval_cases n
    omega
  have hN_pos : 0 < N := by
    by_contra! h0
    interval_cases N
    omega
  exact ⟨hn_pos, hN_pos⟩

/-- `TauCeti.bSymbolWeightDistribution b C w` counts the codewords `x ∈ C` with
`TauCeti.bSymbolWeight b x = w`. -/
theorem bSymbolWeightDistribution_eq_card_filter {b n : ℕ} {α : Type*}
    [Zero α] [Fintype α] [DecidableEq α] (C : Set (Fin n → α)) (w : ℕ) :
    TauCeti.bSymbolWeightDistribution b C w =
      (@Finset.filter (Fin n → α) (fun x ↦ x ∈ C ∧ TauCeti.bSymbolWeight b x = w)
        (Classical.decPred _) Finset.univ).card := by
  classical
  rw [TauCeti.bSymbolWeightDistribution_def, Nat.card_eq_fintype_card]
  convert Fintype.card_subtype (fun x : Fin n → α ↦ x ∈ C ∧ TauCeti.bSymbolWeight b x = w)

/-- For a finite code `C`, `TauCeti.bSymbolWeightPolynomial b C` equals the sum of
`Polynomial.X ^ (TauCeti.bSymbolWeight b x)` over `x ∈ hC.toFinset`. -/
theorem bSymbolWeightPolynomial_eq_sum {b n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] {C : Set (Fin n → α)} (hC : C.Finite) :
    TauCeti.bSymbolWeightPolynomial b C =
      ∑ x ∈ hC.toFinset, (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b x := by
  classical
  rw [TauCeti.bSymbolWeightPolynomial_def]
  rw [← Finset.sum_fiberwise_of_maps_to (s := hC.toFinset)
    (t := Finset.range (n + 1)) (g := TauCeti.bSymbolWeight b)
    (fun x _ ↦ Finset.mem_range_succ_iff.mpr (TauCeti.bSymbolWeight_le b x))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcongr :
      (∑ x ∈ hC.toFinset.filter (fun x ↦ TauCeti.bSymbolWeight b x = w),
          (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b x) =
        ∑ _x ∈ hC.toFinset.filter (fun x ↦ TauCeti.bSymbolWeight b x = w),
          (Polynomial.X : Polynomial ℤ) ^ w := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
    ← Polynomial.C_eq_natCast]
  congr 3
  rw [TauCeti.bSymbolWeightDistribution_def,
    Nat.card_congr
      ({ toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨hC.mem_toFinset.mpr x.2.1, x.2.2⟩⟩
         invFun := fun x ↦ ⟨x.1, hC.mem_toFinset.mp (Finset.mem_filter.mp x.2).1,
           (Finset.mem_filter.mp x.2).2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } :
        {x : Fin n → α // x ∈ C ∧ TauCeti.bSymbolWeight b x = w} ≃
          {x // x ∈ hC.toFinset.filter (fun x ↦ TauCeti.bSymbolWeight b x = w)}),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Closed-form natural-number weight parameter `u₁` (for square-indexed nonzero codewords when
`2 ≤ b ≤ r - 1`) in Corollary 3.1. -/
noncomputable def bSymbolWeightParamSquare (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (p e r N b : ℕ) (η : E) : ℕ :=
  let q : ℤ := Fintype.card F
  let s : ℤ := if p % 4 = 1 then 1 else (-1 : ℤ) ^ (e * r / 2)
  (((q ^ b - 1) * q ^ r +
      s * (2 * (mu F N η b : ℤ) * (q - 1) - (q ^ b - 1)) * q ^ (r / 2)) /
    ((N : ℤ) * q ^ b)).toNat

/-- Closed-form natural-number weight parameter `u₂` (for non-square-indexed nonzero codewords when
`2 ≤ b ≤ r - 1`) in Corollary 3.1. -/
noncomputable def bSymbolWeightParamNonsquare (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (p e r N b : ℕ) (η : E) : ℕ :=
  let q : ℤ := Fintype.card F
  let s : ℤ := if p % 4 = 1 then 1 else (-1 : ℤ) ^ (e * r / 2)
  (((q ^ b - 1) * q ^ r -
      s * (2 * (mu F N η b : ℤ) * (q - 1) - (q ^ b - 1)) * q ^ (r / 2)) /
    ((N : ℤ) * q ^ b)).toNat

private lemma not_isSquare_of_isPrimitiveRoot {E : Type*} [Field E] [Fintype E] {p : ℕ}
    [CharP E p] (hp_odd : p ≠ 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    ¬ IsSquare η := by
  have hgt : 1 < Fintype.card E := Fintype.one_lt_card
  have hring : ringChar E ≠ 2 := by
    rw [ringChar.eq E p]
    exact hp_odd
  have hodd : Odd (Fintype.card E) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hring)
  rcases hodd with ⟨m, hm⟩
  have hm_pos : 0 < m := by omega
  have hsub : Fintype.card E - 1 = 2 * m := by omega
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h0 := hη.ne_zero (by omega)
    simp [hx] at h0
  have hpow_m : η ^ m = 1 := by
    calc
      η ^ m = (x * x) ^ m := by rw [hx]
      _ = x ^ (2 * m) := by rw [← sq, ← pow_mul, mul_comm]
      _ = x ^ (Fintype.card E - 1) := by rw [hsub]
      _ = 1 := FiniteField.pow_card_sub_one_eq_one x hx0
  have hdvd : Fintype.card E - 1 ∣ m := hη.dvd_of_pow_eq_one m hpow_m
  have hle : Fintype.card E - 1 ≤ m := Nat.le_of_dvd hm_pos hdvd
  omega

private lemma nat_eq_param_aux {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {r n N b : ℕ} (hfin : Module.finrank F E = r)
    (hnN : n * N = Fintype.card E - 1) (hb2 : 2 ≤ b) (s sign : ℤ) (muVal w : ℕ)
    (hw : (w : ℚ) =
      (((Fintype.card F : ℚ) ^ b - 1) /
          ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
        ((Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) + (sign : ℚ) * (s : ℚ) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) +
        (sign : ℚ) * (2 * (muVal : ℚ) * (s : ℚ) * ((Fintype.card F : ℚ) - 1) *
          (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b)) :
    ((((Fintype.card F : ℤ) ^ b - 1) * (Fintype.card F : ℤ) ^ r +
        sign * s * (2 * (muVal : ℤ) * ((Fintype.card F : ℤ) - 1) -
          ((Fintype.card F : ℤ) ^ b - 1)) * (Fintype.card F : ℤ) ^ (r / 2)) /
      ((N : ℤ) * (Fintype.card F : ℤ) ^ b)).toNat = w := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  obtain ⟨_, hN_pos⟩ := pos_of_mul_eq_card_sub_one' hnN
  have hcardE : (Fintype.card E : ℚ) = (Fintype.card F : ℚ) ^ r := by
    have hc : Fintype.card E = Fintype.card F ^ r := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := F) (V := E), hfin]
    exact_mod_cast hc
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq1_ne : (Fintype.card F : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (Fintype.card F : ℚ) := Nat.one_lt_cast.mpr hq_gt
    linarith
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hqb_eq :
      (Fintype.card F : ℚ) ^ (b - 1) * (Fintype.card F : ℚ) = (Fintype.card F : ℚ) ^ b := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  let num : ℤ := ((Fintype.card F : ℤ) ^ b - 1) * (Fintype.card F : ℤ) ^ r +
    sign * s * (2 * (muVal : ℤ) * ((Fintype.card F : ℤ) - 1) -
      ((Fintype.card F : ℤ) ^ b - 1)) * (Fintype.card F : ℤ) ^ (r / 2)
  let den : ℤ := (N : ℤ) * (Fintype.card F : ℤ) ^ b
  have hden_pos : 0 < den := mul_pos (Nat.cast_pos.mpr hN_pos)
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) b)
  have hden_ne : (den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_pos.ne'
  have hrat : (w : ℚ) = (num : ℚ) / (den : ℚ) := by
    rw [hw]
    simp only [num, den]
    push_cast
    rw [hcardE, ← hqb_eq]
    field_simp [hq_ne, hq1_ne, hN_ne]
    ring
  have hq_mul : (w : ℚ) * (den : ℚ) = (num : ℚ) := (eq_div_iff hden_ne).mp hrat
  have hmul_z : (w : ℤ) * den = num := by
    exact_mod_cast hq_mul
  change (num / den).toNat = w
  rw [← hmul_z, Int.mul_ediv_cancel _ hden_pos.ne', Int.toNat_natCast]

/-- Rational evaluation of `bSymbolWeightParamSquare` matching Corollary 3.1 (`u₁`). -/
theorem cast_bSymbolWeightParamSquare {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) :
    (bSymbolWeightParamSquare F p e r N b η : ℚ) =
      if p % 4 = 1 then
        (((Fintype.card F : ℚ) ^ b - 1) /
            ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
          ((Fintype.card E : ℚ) -
            ((Fintype.card E : ℚ) + ((Fintype.card F : ℚ) - 1) *
              (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) +
          (2 * (mu F N η b : ℚ) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b)
      else
        (((Fintype.card F : ℚ) ^ b - 1) /
            ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
          ((Fintype.card E : ℚ) -
            ((Fintype.card E : ℚ) + (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
              (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) +
          (2 * (mu F N η b : ℚ) * (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  classical
  have hw1 := bSymbolWeight_codeword_of_isSquare hp_odd hcardF hfin hr_even hr_ge hnN hgcd hη
    hb2 hbr (one_ne_zero (α := E)) IsSquare.one
  have hparam :
      bSymbolWeightParamSquare F p e r N b η =
        TauCeti.bSymbolWeight b (codeword F n N η 1) := by
    rw [bSymbolWeightParamSquare]
    have haux := nat_eq_param_aux hfin hnN hb2
      (if p % 4 = 1 then 1 else (-1 : ℤ) ^ (e * r / 2)) 1 (mu F N η b) _ (by
        rw [hw1]
        by_cases hp1 : p % 4 = 1 <;> simp [hp1])
    simpa only [one_mul] using haux
  rw [hparam, hw1]

/-- Rational evaluation of `bSymbolWeightParamNonsquare` matching Corollary 3.1 (`u₂`). -/
theorem cast_bSymbolWeightParamNonsquare {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) :
    (bSymbolWeightParamNonsquare F p e r N b η : ℚ) =
      if p % 4 = 1 then
        (((Fintype.card F : ℚ) ^ b - 1) /
            ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
          ((Fintype.card E : ℚ) -
            ((Fintype.card E : ℚ) - ((Fintype.card F : ℚ) - 1) *
              (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) -
          (2 * (mu F N η b : ℚ) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b)
      else
        (((Fintype.card F : ℚ) ^ b - 1) /
            ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
          ((Fintype.card E : ℚ) -
            ((Fintype.card E : ℚ) - (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
              (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) -
          (2 * (mu F N η b : ℚ) * (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  classical
  have hwη := bSymbolWeight_codeword_of_not_isSquare hp_odd hcardF hfin hr_even hr_ge hnN hgcd
    hη hb2 hbr (not_isSquare_of_isPrimitiveRoot hp_odd hη)
  have hparam :
      bSymbolWeightParamNonsquare F p e r N b η =
        TauCeti.bSymbolWeight b (codeword F n N η η) := by
    rw [bSymbolWeightParamNonsquare]
    have haux := nat_eq_param_aux hfin hnN hb2
      (if p % 4 = 1 then 1 else (-1 : ℤ) ^ (e * r / 2)) (-1) (mu F N η b) _ (by
        rw [hwη]
        by_cases hp1 : p % 4 = 1 <;>
          · simp only [hp1, ↓reduceIte, Int.cast_pow, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
            ring)
    simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using haux
  rw [hparam, hwη]

/-- For `2 ≤ b < r`, every nonzero square-indexed codeword `codeword F n N η a` has $b$-symbol
weight `bSymbolWeightParamSquare F p e r N b η`. -/
theorem bSymbolWeight_codeword_eq_paramSquare {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) {a : E}
    (ha : a ≠ 0) (hsq : IsSquare a) :
    TauCeti.bSymbolWeight b (codeword F n N η a) = bSymbolWeightParamSquare F p e r N b η := by
  apply Nat.cast_injective (R := ℚ)
  rw [bSymbolWeight_codeword_of_isSquare hp_odd hcardF hfin hr_even hr_ge hnN hgcd hη hb2 hbr
      ha hsq,
    cast_bSymbolWeightParamSquare hp_odd hcardF hfin hr_even hr_ge hnN hgcd hη hb2 hbr]

/-- For `2 ≤ b < r`, every non-square-indexed codeword `codeword F n N η a` has $b$-symbol weight
`bSymbolWeightParamNonsquare F p e r N b η`. -/
theorem bSymbolWeight_codeword_eq_paramNonsquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) {a : E}
    (hnsq : ¬ IsSquare a) :
    TauCeti.bSymbolWeight b (codeword F n N η a) = bSymbolWeightParamNonsquare F p e r N b η := by
  apply Nat.cast_injective (R := ℚ)
  rw [bSymbolWeight_codeword_of_not_isSquare hp_odd hcardF hfin hr_even hr_ge hnN hgcd hη hb2
      hbr hnsq,
    cast_bSymbolWeightParamNonsquare hp_odd hcardF hfin hr_even hr_ge hnN hgcd hη hb2 hbr]

private lemma bSymbolWeightDistribution_traceCode_eq_card_filter {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {n N b : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) (w : ℕ) :
    TauCeti.bSymbolWeightDistribution b (traceCode F n N η : Set (Fin n → F)) w =
      (Finset.univ.filter fun a : E ↦ TauCeti.bSymbolWeight b (codeword F n N η a) = w).card := by
  obtain ⟨hn_pos, _⟩ := pos_of_mul_eq_card_sub_one' hnN
  have hinj := codeword_injective (F := F) (E := E) hn_pos hnN hgcd hη
  rw [bSymbolWeightDistribution_eq_card_filter]
  refine (Finset.card_bij (fun a _ ↦ codeword F n N η a) ?_
    (fun _ _ _ _ h ↦ hinj h) ?_).symm
  · intro a ha
    have hwa : TauCeti.bSymbolWeight b (codeword F n N η a) = w := (Finset.mem_filter.mp ha).2
    exact (@Finset.mem_filter (Fin n → F) _ (Classical.decPred _) Finset.univ _).mpr
      ⟨Finset.mem_univ _, codeword_mem_traceCode F n N η a, hwa⟩
  · intro x hx
    have hx' : x ∈ (traceCode F n N η : Set (Fin n → F)) ∧ TauCeti.bSymbolWeight b x = w :=
      ((@Finset.mem_filter (Fin n → F) _ (Classical.decPred _) Finset.univ x).mp hx).2
    obtain ⟨a, rfl⟩ := mem_traceCode_iff.mp hx'.1
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.2⟩, rfl⟩

private lemma bSymbolWeightPolynomial_traceCode_eq_sum {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {n N b : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    TauCeti.bSymbolWeightPolynomial b (traceCode F n N η : Set (Fin n → F)) =
      1 + ∑ a ∈ (Finset.univ : Finset E).erase 0,
        (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η a) := by
  classical
  obtain ⟨hn_pos, _⟩ := pos_of_mul_eq_card_sub_one' hnN
  have hinj := codeword_injective (F := F) (E := E) hn_pos hnN hgcd hη
  have hC_fin : (traceCode F n N η : Set (Fin n → F)).Finite := Set.toFinite _
  rw [bSymbolWeightPolynomial_eq_sum hC_fin]
  have hbij :
      (∑ x ∈ hC_fin.toFinset, (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b x) =
        ∑ a : E, (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η a) := by
    refine (Finset.sum_bij (fun a _ ↦ codeword F n N η a)
      (fun a _ ↦ hC_fin.mem_toFinset.mpr (codeword_mem_traceCode F n N η a))
      (fun _ _ _ _ h ↦ hinj h) ?_ (fun _ _ ↦ rfl)).symm
    intro x hx
    obtain ⟨a, rfl⟩ := mem_traceCode_iff.mp (hC_fin.mem_toFinset.mp hx)
    exact ⟨a, Finset.mem_univ _, rfl⟩
  rw [hbij]
  have h0 := Finset.add_sum_erase (Finset.univ : Finset E)
    (fun a : E ↦ (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η a))
    (Finset.mem_univ (0 : E))
  rw [codeword_zero, TauCeti.bSymbolWeight_zero, pow_zero] at h0
  exact h0.symm

private lemma card_filter_units_eq {E : Type*} [Field E] [Fintype E]
    (s : Finset Eˣ) (P : E → Prop) [DecidablePred P] (hP : ∀ x : E, P x → x ≠ 0)
    (hiff : ∀ u : Eˣ, u ∈ s ↔ P (u : E)) :
    (Finset.univ.filter P).card = s.card := by
  refine Finset.card_bij (fun a ha ↦ Units.mk0 a (hP a (Finset.mem_filter.mp ha).2))
    (fun a ha ↦ (hiff _).mpr (by simpa using (Finset.mem_filter.mp ha).2))
    (fun _ _ _ _ h ↦ congrArg Units.val h) ?_
  intro u hu
  exact ⟨(u : E), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff u).mp hu⟩, Units.ext rfl⟩

/-- **Corollary 3.1 (small $b$ weight distribution)**: for `2 ≤ b ≤ r - 1`, the $b$-symbol weight
distribution of `traceCode F n N η` is supported on `{0, u₁, u₂}` with multiplicities `1`,
`(q^r - 1)/2`, and `(q^r - 1)/2`. -/
theorem bSymbolWeightDistribution_traceCode_of_lt_finrank {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b ≤ r - 1)
    (w : ℕ) :
    TauCeti.bSymbolWeightDistribution b (traceCode F n N η : Set (Fin n → F)) w =
      (if w = 0 then 1 else 0) +
        (if w = bSymbolWeightParamSquare F p e r N b η then (Fintype.card E - 1) / 2 else 0) +
        (if w = bSymbolWeightParamNonsquare F p e r N b η then
          (Fintype.card E - 1) / 2 else 0) := by
  classical
  have hbr' : b < r := by omega
  have hringE : ringChar E ≠ 2 := by rw [ringChar.eq E p]; exact hp_odd
  set u₁ := bSymbolWeightParamSquare F p e r N b η
  set u₂ := bSymbolWeightParamNonsquare F p e r N b η
  rw [bSymbolWeightDistribution_traceCode_eq_card_filter hnN hgcd hη]
  let S_all := Finset.univ.filter fun a : E ↦ TauCeti.bSymbolWeight b (codeword F n N η a) = w
  have h0_split := Finset.card_filter_add_card_filter_not (s := S_all) (p := fun a : E ↦ a = 0)
  have h0_card : (S_all.filter fun a : E ↦ a = 0).card = if w = 0 then 1 else 0 := by
    by_cases hw0 : w = 0
    · subst hw0
      simp only [↓reduceIte]
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext a
      simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, codeword_zero, TauCeti.bSymbolWeight_zero], h⟩⟩
    · rw [ite_eq_right hw0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro a ha rfl
      have hwa := (Finset.mem_filter.mp ha).2
      rw [codeword_zero, TauCeti.bSymbolWeight_zero] at hwa
      exact hw0 hwa.symm
  have hsq_split := Finset.card_filter_add_card_filter_not
    (s := S_all.filter fun a : E ↦ ¬ a = 0) (p := fun a : E ↦ IsSquare a)
  have hsq_card :
      ((S_all.filter fun a : E ↦ ¬ a = 0).filter fun a : E ↦ IsSquare a).card =
        if w = u₁ then (Fintype.card E - 1) / 2 else 0 := by
    have hfilt : ((S_all.filter fun a : E ↦ ¬ a = 0).filter fun a : E ↦ IsSquare a) =
        Finset.univ.filter fun a : E ↦
          TauCeti.bSymbolWeight b (codeword F n N η a) = w ∧ a ≠ 0 ∧ IsSquare a := by
      ext a; simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    rw [hfilt]
    by_cases hwu : w = u₁
    · rw [ite_eq_left hwu, ← card_squareUnits hringE]
      refine card_filter_units_eq (squareUnits E) _ (fun _ h ↦ h.2.1) fun u ↦ ?_
      rw [mem_squareUnits_iff]
      exact ⟨fun hsq ↦ ⟨(bSymbolWeight_codeword_eq_paramSquare hp_odd hcardF hfin hr_even hr_ge
        hnN hgcd hη hb2 hbr' u.ne_zero hsq).trans hwu.symm, u.ne_zero, hsq⟩, fun h ↦ h.2.2⟩
    · rw [ite_eq_right hwu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro a _ ⟨hwa, ha0, hsq⟩
      exact hwu (hwa.symm.trans (bSymbolWeight_codeword_eq_paramSquare hp_odd hcardF hfin
        hr_even hr_ge hnN hgcd hη hb2 hbr' ha0 hsq))
  have hnsq_card :
      ((S_all.filter fun a : E ↦ ¬ a = 0).filter fun a : E ↦ ¬ IsSquare a).card =
        if w = u₂ then (Fintype.card E - 1) / 2 else 0 := by
    have hfilt : ((S_all.filter fun a : E ↦ ¬ a = 0).filter fun a : E ↦ ¬ IsSquare a) =
        Finset.univ.filter fun a : E ↦
          TauCeti.bSymbolWeight b (codeword F n N η a) = w ∧ a ≠ 0 ∧ ¬ IsSquare a := by
      ext a; simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    rw [hfilt]
    by_cases hwu : w = u₂
    · rw [ite_eq_left hwu, ← card_nonsquareUnits hringE]
      refine card_filter_units_eq (nonsquareUnits E) _ (fun _ h ↦ h.2.1) fun u ↦ ?_
      rw [mem_nonsquareUnits_iff]
      exact ⟨fun hnsq ↦ ⟨(bSymbolWeight_codeword_eq_paramNonsquare hp_odd hcardF hfin hr_even hr_ge
        hnN hgcd hη hb2 hbr' hnsq).trans hwu.symm, u.ne_zero, hnsq⟩, fun h ↦ h.2.2⟩
    · rw [ite_eq_right hwu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro a _ ⟨hwa, _, hnsq⟩
      exact hwu (hwa.symm.trans (bSymbolWeight_codeword_eq_paramNonsquare hp_odd hcardF hfin
        hr_even hr_ge hnN hgcd hη hb2 hbr' hnsq))
  change S_all.card = _
  rw [← h0_split, ← hsq_split, h0_card, hsq_card, hnsq_card]
  omega

/-- **Corollary 3.1 (small $b$ weight enumerator)**: for `2 ≤ b ≤ r - 1`, the $b$-symbol Hamming
weight enumerator of `traceCode F n N η` is `1 + ((q^r - 1)/2) * (T^u₁ + T^u₂)`. -/
theorem bSymbolWeightPolynomial_traceCode_of_lt_finrank {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b ≤ r - 1) :
    TauCeti.bSymbolWeightPolynomial b (traceCode F n N η : Set (Fin n → F)) =
      1 + Polynomial.C (((Fintype.card E - 1) / 2 : ℕ) : ℤ) *
        (Polynomial.X ^ bSymbolWeightParamSquare F p e r N b η +
          Polynomial.X ^ bSymbolWeightParamNonsquare F p e r N b η) := by
  classical
  have hbr' : b < r := by omega
  have hringE : ringChar E ≠ 2 := by
    rw [ringChar.eq E p]
    exact hp_odd
  rw [bSymbolWeightPolynomial_traceCode_eq_sum hnN hgcd hη]
  congr 1
  have herase :
      (∑ a ∈ (Finset.univ : Finset E).erase 0,
          (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η a)) =
        ∑ u : Eˣ,
          (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η (u : E)) := by
    refine Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u _ ↦ ⟨(u : E), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [herase, ← squareUnits_union_nonsquareUnits E,
    Finset.sum_union (disjoint_squareUnits_nonsquareUnits E)]
  have hsq_sum :
      (∑ u ∈ squareUnits E,
          (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η (u : E))) =
        Polynomial.C (((Fintype.card E - 1) / 2 : ℕ) : ℤ) *
          Polynomial.X ^ bSymbolWeightParamSquare F p e r N b η := by
    have hcongr :
        (∑ u ∈ squareUnits E,
            (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η (u : E))) =
          ∑ _u ∈ squareUnits E,
            (Polynomial.X : Polynomial ℤ) ^ bSymbolWeightParamSquare F p e r N b η := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [bSymbolWeight_codeword_eq_paramSquare hp_odd hcardF hfin hr_even hr_ge hnN hgcd hη
        hb2 hbr' u.ne_zero (mem_squareUnits_iff.mp hu)]
    rw [hcongr, Finset.sum_const, card_squareUnits hringE, nsmul_eq_mul,
      ← Polynomial.C_eq_natCast]
  have hnsq_sum :
      (∑ u ∈ nonsquareUnits E,
          (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η (u : E))) =
        Polynomial.C (((Fintype.card E - 1) / 2 : ℕ) : ℤ) *
          Polynomial.X ^ bSymbolWeightParamNonsquare F p e r N b η := by
    have hcongr :
        (∑ u ∈ nonsquareUnits E,
            (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η (u : E))) =
          ∑ _u ∈ nonsquareUnits E,
            (Polynomial.X : Polynomial ℤ) ^ bSymbolWeightParamNonsquare F p e r N b η := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [bSymbolWeight_codeword_eq_paramNonsquare hp_odd hcardF hfin hr_even hr_ge hnN hgcd hη
        hb2 hbr' (mem_nonsquareUnits_iff.mp hu)]
    rw [hcongr, Finset.sum_const, card_nonsquareUnits hringE, nsmul_eq_mul,
      ← Polynomial.C_eq_natCast]
  rw [hsq_sum, hnsq_sum, mul_add]

/-- **Corollary 3.1 (large $b$ weight distribution)**: for `r ≤ b` (in particular `r ≤ b < n - 1`),
`traceCode F n N η` has one codeword of $b$-symbol weight `0` and `q^r - 1` codewords of
$b$-symbol weight `n`. -/
theorem bSymbolWeightDistribution_traceCode_of_finrank_le {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ}
    (hbr : Module.finrank F E ≤ b) (w : ℕ) :
    TauCeti.bSymbolWeightDistribution b (traceCode F n N η : Set (Fin n → F)) w =
      if w = 0 then 1 else if w = n then Fintype.card E - 1 else 0 := by
  classical
  obtain ⟨hn_pos, _⟩ := pos_of_mul_eq_card_sub_one' hnN
  rw [bSymbolWeightDistribution_traceCode_eq_card_filter hnN hgcd hη]
  by_cases hw0 : w = 0
  · subst w
    simp only [↓reduceIte]
    have heq : (Finset.univ.filter fun a : E ↦ TauCeti.bSymbolWeight b (codeword F n N η a) = 0) =
        ({0} : Finset E) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h0
        by_contra ha0
        have hwn := bSymbolWeight_codeword_of_finrank_le hnN hgcd hη hbr ha0
        rw [h0] at hwn
        omega
      · rintro rfl
        rw [codeword_zero, TauCeti.bSymbolWeight_zero]
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right hw0]
    by_cases hwn : w = n
    · subst w
      simp only [↓reduceIte]
      have heq :
          (Finset.univ.filter fun a : E ↦ TauCeti.bSymbolWeight b (codeword F n N η a) = n) =
            (Finset.univ : Finset E).erase 0 := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro h
          rintro rfl
          rw [codeword_zero, TauCeti.bSymbolWeight_zero] at h
          omega
        · intro ha0
          exact bSymbolWeight_codeword_of_finrank_le hnN hgcd hη hbr ha0
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · rw [ite_eq_right hwn]
      have heq :
          (Finset.univ.filter fun a : E ↦ TauCeti.bSymbolWeight b (codeword F n N η a) = w) =
            ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hwa
        by_cases ha0 : a = 0
        · subst ha0
          rw [codeword_zero, TauCeti.bSymbolWeight_zero] at hwa
          exact hw0 hwa.symm
        · exact hwn (hwa.symm.trans (bSymbolWeight_codeword_of_finrank_le hnN hgcd hη hbr ha0))
      rw [heq, Finset.card_empty]

/-- **Corollary 3.1 (large $b$ weight enumerator)**: for `r ≤ b` (in particular `r ≤ b < n - 1`),
the $b$-symbol Hamming weight enumerator of `traceCode F n N η` is `1 + (q^r - 1) * T^n`. -/
theorem bSymbolWeightPolynomial_traceCode_of_finrank_le {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ}
    (hbr : Module.finrank F E ≤ b) :
    TauCeti.bSymbolWeightPolynomial b (traceCode F n N η : Set (Fin n → F)) =
      1 + Polynomial.C ((Fintype.card E - 1 : ℕ) : ℤ) * Polynomial.X ^ n := by
  classical
  rw [bSymbolWeightPolynomial_traceCode_eq_sum hnN hgcd hη]
  congr 1
  have hcongr :
      (∑ a ∈ (Finset.univ : Finset E).erase 0,
          (Polynomial.X : Polynomial ℤ) ^ TauCeti.bSymbolWeight b (codeword F n N η a)) =
        ∑ _a ∈ (Finset.univ : Finset E).erase 0, (Polynomial.X : Polynomial ℤ) ^ n := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [bSymbolWeight_codeword_of_finrank_le hnN hgcd hη hbr (Finset.mem_erase.mp ha).1]
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, ← Polynomial.C_eq_natCast]

/-- For `Module.finrank F E ≤ b`, the minimum $b$-symbol distance of `traceCode F n N η` is `n`. -/
theorem bSymbolMinDist_traceCode_of_finrank_le {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hbr : Module.finrank F E ≤ b) :
    TauCeti.bSymbolMinDist b (traceCode F n N η : Set (Fin n → F)) = n := by
  obtain ⟨hn_pos, _⟩ := pos_of_mul_eq_card_sub_one' hnN
  have hinj := codeword_injective (F := F) (E := E) hn_pos hnN hgcd hη
  have hnt : (traceCode F n N η : Set (Fin n → F)).Nontrivial := by
    refine ⟨codeword F n N η 0, codeword_mem_traceCode F n N η 0,
      codeword F n N η 1, codeword_mem_traceCode F n N η 1, ?_⟩
    exact fun h ↦ zero_ne_one (hinj h)
  refine le_antisymm (TauCeti.bSymbolMinDist_le_card b _) ?_
  refine (TauCeti.le_bSymbolMinDist_iff hnt).mpr ?_
  intro x hx y hy hxy
  have hsub_mem : x - y ∈ traceCode F n N η := (traceCode F n N η).sub_mem hx hy
  obtain ⟨a, ha_eq⟩ := mem_traceCode_iff.mp hsub_mem
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [codeword_zero] at ha_eq
    exact hxy (sub_eq_zero.mp ha_eq.symm)
  rw [TauCeti.bSymbolDist_eq_bSymbolWeight_sub, ← ha_eq,
    bSymbolWeight_codeword_of_finrank_le hnN hgcd hη hbr ha0]

/-- **Corollary 3.1 (MDS property at $b = r$)**: when `b = Module.finrank F E`, `traceCode F n N η`
is a maximum distance separable (MDS) $r$-symbol code. -/
theorem isBSymbolMDS_traceCode_finrank {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp_odd : p ≠ 2) (hr_ge : 2 ≤ Module.finrank F E) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    IsBSymbolMDS (Module.finrank F E) (traceCode F n N η : Set (Fin n → F)) := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  obtain ⟨hn_pos, _⟩ := pos_of_mul_eq_card_sub_one' hnN
  have hinj := codeword_injective (F := F) (E := E) hn_pos hnN hgcd hη
  have hnt : (traceCode F n N η : Set (Fin n → F)).Nontrivial := by
    refine ⟨codeword F n N η 0, codeword_mem_traceCode F n N η 0,
      codeword F n N η 1, codeword_mem_traceCode F n N η 1, ?_⟩
    exact fun h ↦ zero_ne_one (hinj h)
  have hdist : TauCeti.bSymbolMinDist (Module.finrank F E)
      (traceCode F n N η : Set (Fin n → F)) = n :=
    bSymbolMinDist_traceCode_of_finrank_le hnN hgcd hη le_rfl
  have hr_lt_n : Module.finrank F E < n := finrank_lt_length hp_odd hr_ge rfl hnN hgcd
  refine ⟨hnt, by omega, by rw [hdist]; exact hr_lt_n.le, ?_⟩
  rw [hdist, Nat.sub_self, zero_add]
  change Nat.card (traceCode F n N η) = Fintype.card F ^ Module.finrank F E
  rw [natCard_traceCode hn_pos hnN hgcd hη, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  exact Module.natCard_eq_pow_finrank (K := F) (V := E)

end WeightEnumeratorAndMDS

/-! ### 2. Concrete $\mathbb{F}_{81}$ Verification (Section 4, Example 4.1) -/

section ExampleGF81

attribute [local instance] ZMod.algebra

private lemma gf81_root_powers {E : Type*} [Field E] [CharP E 3] {γ : E}
    (hpoly : γ ^ 4 + 2 * γ ^ 3 + 2 = 0) :
    1 + γ ^ 2 = γ ^ 58 ∧ 1 + (2 : ZMod 3) • γ ^ 2 = γ ^ 65 := by
  have h3 : (3 : E) = 0 := CharP.cast_eq_zero E 3
  have hsmul2 : (2 : ZMod 3) • γ ^ 2 = 2 * γ ^ 2 := by
    rw [Algebra.smul_def]
    have h2 : algebraMap (ZMod 3) E 2 = 2 := by
      change algebraMap (ZMod 3) E ((1 : ZMod 3) + 1) = 2
      rw [map_add, map_one]
      norm_num
    rw [h2]
  have hγ4 : γ ^ 4 = 1 + γ ^ 3 := by
    calc
      γ ^ 4 = 1 + γ ^ 3 + (γ ^ 4 + 2 * γ ^ 3 + 2) - 3 * (γ ^ 3 + 1) := by ring
      _ = 1 + γ ^ 3 := by rw [hpoly, h3]; ring
  have hγ5 : γ ^ 5 = 1 + γ + γ ^ 3 := by
    calc
      γ ^ 5 = γ * γ ^ 4 := by ring
      _ = γ * (1 + γ ^ 3) := by rw [hγ4]
      _ = 1 + γ + γ ^ 3 + (γ ^ 4 - 1 - γ ^ 3) := by ring
      _ = 1 + γ + γ ^ 3 := by rw [hγ4]; ring
  have hγ6 : γ ^ 6 = 1 + γ + γ ^ 2 + γ ^ 3 := by
    calc
      γ ^ 6 = γ * γ ^ 5 := by ring
      _ = γ * (1 + γ + γ ^ 3) := by rw [hγ5]
      _ = 1 + γ + γ ^ 2 + γ ^ 3 + (γ ^ 4 - 1 - γ ^ 3) := by ring
      _ = 1 + γ + γ ^ 2 + γ ^ 3 := by rw [hγ4]; ring
  have hγ8 : γ ^ 8 = 2 + γ + γ ^ 2 := by
    calc
      γ ^ 8 = γ ^ 4 * γ ^ 4 := by ring
      _ = (1 + γ ^ 3) * (1 + γ ^ 3) := by rw [hγ4]
      _ = 1 + 2 * γ ^ 3 + γ ^ 6 := by ring
      _ = 1 + 2 * γ ^ 3 + (1 + γ + γ ^ 2 + γ ^ 3) := by rw [hγ6]
      _ = 2 + γ + γ ^ 2 + 3 * γ ^ 3 := by ring
      _ = 2 + γ + γ ^ 2 := by rw [h3]; ring
  have hγ10 : γ ^ 10 = 1 + 2 * γ ^ 2 + 2 * γ ^ 3 := by
    calc
      γ ^ 10 = γ ^ 2 * γ ^ 8 := by ring
      _ = γ ^ 2 * (2 + γ + γ ^ 2) := by rw [hγ8]
      _ = 2 * γ ^ 2 + γ ^ 3 + γ ^ 4 := by ring
      _ = 2 * γ ^ 2 + γ ^ 3 + (1 + γ ^ 3) := by rw [hγ4]
      _ = 1 + 2 * γ ^ 2 + 2 * γ ^ 3 := by ring
  have hγ20 : γ ^ 20 = 2 + 2 * γ ^ 2 + 2 * γ ^ 3 := by
    calc
      γ ^ 20 = γ ^ 10 * γ ^ 10 := by ring
      _ = (1 + 2 * γ ^ 2 + 2 * γ ^ 3) * (1 + 2 * γ ^ 2 + 2 * γ ^ 3) := by rw [hγ10]
      _ = 1 + 4 * γ ^ 2 + 4 * γ ^ 3 + 4 * γ ^ 4 + 8 * γ ^ 5 + 4 * γ ^ 6 := by ring
      _ = 1 + 4 * γ ^ 2 + 4 * γ ^ 3 + 4 * (1 + γ ^ 3) + 8 * (1 + γ + γ ^ 3) +
            4 * (1 + γ + γ ^ 2 + γ ^ 3) := by rw [hγ4, hγ5, hγ6]
      _ = 2 + 2 * γ ^ 2 + 2 * γ ^ 3 + 3 * (5 + 4 * γ + 2 * γ ^ 2 + 6 * γ ^ 3) := by ring
      _ = 2 + 2 * γ ^ 2 + 2 * γ ^ 3 := by rw [h3]; ring
  have hγ40 : γ ^ 40 = 2 := by
    calc
      γ ^ 40 = γ ^ 20 * γ ^ 20 := by ring
      _ = (2 + 2 * γ ^ 2 + 2 * γ ^ 3) * (2 + 2 * γ ^ 2 + 2 * γ ^ 3) := by rw [hγ20]
      _ = 4 + 8 * γ ^ 2 + 8 * γ ^ 3 + 4 * γ ^ 4 + 8 * γ ^ 5 + 4 * γ ^ 6 := by ring
      _ = 4 + 8 * γ ^ 2 + 8 * γ ^ 3 + 4 * (1 + γ ^ 3) + 8 * (1 + γ + γ ^ 3) +
            4 * (1 + γ + γ ^ 2 + γ ^ 3) := by rw [hγ4, hγ5, hγ6]
      _ = 2 + 3 * (6 + 4 * γ + 4 * γ ^ 2 + 8 * γ ^ 3) := by ring
      _ = 2 := by rw [h3]; ring
  have hγ50 : γ ^ 50 = 2 + γ ^ 2 + γ ^ 3 := by
    calc
      γ ^ 50 = γ ^ 40 * γ ^ 10 := by ring
      _ = 2 * (1 + 2 * γ ^ 2 + 2 * γ ^ 3) := by rw [hγ40, hγ10]
      _ = 2 + γ ^ 2 + γ ^ 3 + 3 * (γ ^ 2 + γ ^ 3) := by ring
      _ = 2 + γ ^ 2 + γ ^ 3 := by rw [h3]; ring
  have hγ58 : γ ^ 58 = 1 + γ ^ 2 := by
    calc
      γ ^ 58 = γ ^ 50 * γ ^ 8 := by ring
      _ = (2 + γ ^ 2 + γ ^ 3) * (2 + γ + γ ^ 2) := by rw [hγ50, hγ8]
      _ = 4 + 2 * γ + 4 * γ ^ 2 + 3 * γ ^ 3 + 2 * γ ^ 4 + γ ^ 5 := by ring
      _ = 4 + 2 * γ + 4 * γ ^ 2 + 3 * γ ^ 3 + 2 * (1 + γ ^ 3) + (1 + γ + γ ^ 3) := by rw [hγ4, hγ5]
      _ = 1 + γ ^ 2 + 3 * (2 + γ + γ ^ 2 + 2 * γ ^ 3) := by ring
      _ = 1 + γ ^ 2 := by rw [h3]; ring
  have hγ65 : γ ^ 65 = 1 + (2 : ZMod 3) • γ ^ 2 := by
    rw [hsmul2]
    calc
      γ ^ 65 = γ ^ 58 * γ ^ 6 * γ := by ring
      _ = (1 + γ ^ 2) * (1 + γ + γ ^ 2 + γ ^ 3) * γ := by rw [hγ58, hγ6]
      _ = γ + γ ^ 2 + 2 * γ ^ 3 + 2 * γ ^ 4 + γ ^ 5 + γ ^ 6 := by ring
      _ = γ + γ ^ 2 + 2 * γ ^ 3 + 2 * (1 + γ ^ 3) + (1 + γ + γ ^ 3) +
            (1 + γ + γ ^ 2 + γ ^ 3) := by rw [hγ4, hγ5, hγ6]
      _ = 1 + 2 * γ ^ 2 + 3 * (1 + γ + 2 * γ ^ 3) := by ring
      _ = 1 + 2 * γ ^ 2 := by rw [h3]; ring
  exact ⟨hγ58.symm, hγ65.symm⟩

/-- **Section 4 Example 4.1 (`mu(2) = 3` over $\mathbb{F}_{81}$)**: for $q = 3$, $r = 4$,
$N = 2$, $b = 2$, and a primitive $80$-th root $\gamma \in \mathbb{F}_{81}$ with
$\gamma^4 + 2\gamma^3 + 2 = 0$, the projective square-count invariant is `mu (ZMod 3) 2 γ 2 = 3`. -/
theorem mu_example_gf81 {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 3) E]
    (hcardE : Fintype.card E = 81) {γ : E} (hγ : IsPrimitiveRoot γ 80)
    (hpoly : γ ^ 4 + 2 * γ ^ 3 + 2 = 0) :
    mu (ZMod 3) 2 γ 2 = 3 := by
  classical
  have hcharE : CharP E 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) E).injective 3
  obtain ⟨h58, h65⟩ := gf81_root_powers hpoly
  have hP2 : projSet (ZMod 3) 2 γ 2 = {1, γ ^ 2, 1 + γ ^ 2, 1 + (2 : ZMod 3) • γ ^ 2} := by
    rw [projSet_two]
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (⟨c, rfl⟩ | rfl)
      · fin_cases c
        · left
          change 1 + (0 : ZMod 3) • γ ^ 2 = 1
          rw [zero_smul, add_zero]
        · right; right; left
          change 1 + (1 : ZMod 3) • γ ^ 2 = 1 + γ ^ 2
          rw [one_smul]
        · right; right; right; rfl
      · right; left; rfl
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨0, by rw [zero_smul, add_zero]⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨1, by rw [one_smul]⟩
      · exact Or.inl ⟨2, rfl⟩
  have hnsqγ : ¬ IsSquare γ := by
    have hγ' : IsPrimitiveRoot γ (Fintype.card E - 1) := by simpa [hcardE] using hγ
    exact not_isSquare_of_isPrimitiveRoot (p := 3) (by decide) hγ'
  have hsq1 : IsSquare (1 : E) := IsSquare.one
  have hsq2 : IsSquare (γ ^ 2) := ⟨γ, sq γ⟩
  have hsq3 : IsSquare (1 + γ ^ 2) := by
    rw [h58]
    exact ⟨γ ^ 29, by rw [← sq, ← pow_mul]⟩
  have h65_eq : (1 + (2 : ZMod 3) • γ ^ 2 : E) = γ ^ 65 := by
    have halg : ZMod.algebra E 3 = ‹Algebra (ZMod 3) E› := Subsingleton.elim _ _
    rw [← halg]
    exact h65
  have hnsq4 : ¬ IsSquare (1 + (2 : ZMod 3) • γ ^ 2) := by
    rw [h65_eq, show (65 : ℕ) = 32 * 2 + 1 by decide, pow_add, pow_mul, pow_one]
    intro hsq
    have hne : (γ ^ 32) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 32 (hγ.ne_zero (by decide)))
    obtain ⟨t, ht⟩ := hsq
    refine hnsqγ ⟨t * (γ ^ 32)⁻¹, ?_⟩
    calc
      γ = (γ * (γ ^ 32) ^ 2) * ((γ ^ 32) ^ 2)⁻¹ := (mul_inv_cancel_right₀ hne _).symm
      _ = ((γ ^ 32) ^ 2 * γ) * ((γ ^ 32) ^ 2)⁻¹ := by rw [mul_comm γ ((γ ^ 32) ^ 2)]
      _ = (t * t) * ((γ ^ 32) ^ 2)⁻¹ := by rw [ht]
      _ = (t * (γ ^ 32)⁻¹) * (t * (γ ^ 32)⁻¹) := by rw [sq, mul_inv]; ring
  have hne1 : (1 : E) ≠ γ ^ 2 := by
    intro h
    exact hγ.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by decide) h.symm
  have hne2 : (1 : E) ≠ 1 + γ ^ 2 := by
    intro h
    have h0 : γ ^ 2 = 0 := by linear_combination -h
    exact pow_ne_zero 2 (hγ.ne_zero (by decide)) h0
  have hne3 : γ ^ 2 ≠ 1 + γ ^ 2 := by
    intro h
    exact zero_ne_one (α := E) (by linear_combination h)
  have hfilt : ((projSet (ZMod 3) 2 γ 2).filter fun x ↦ IsSquare x) = {1, γ ^ 2, 1 + γ ^ 2} := by
    rw [hP2]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hx hnsq4
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hsq1⟩
      · exact ⟨Or.inr (Or.inl rfl), hsq2⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hsq3⟩
  rw [mu_eq_card_filter, hfilt, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [hne3]
  · simp [hne1, hne2]

/-- **Section 4 Example 4.1 (`u₁ = 38` over $\mathbb{F}_{81}$)**: for $q = 3$, $r = 4$, $N = 2$,
$b = 2$, and $\gamma^4 + 2\gamma^3 + 2 = 0$, the square-branch $2$-symbol weight parameter is
`bSymbolWeightParamSquare (ZMod 3) 3 1 4 2 2 γ = 38`. -/
theorem bSymbolWeightParamSquare_example_gf81 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 3) E] (hcardE : Fintype.card E = 81) {γ : E} (hγ : IsPrimitiveRoot γ 80)
    (hpoly : γ ^ 4 + 2 * γ ^ 3 + 2 = 0) :
    bSymbolWeightParamSquare (ZMod 3) 3 1 4 2 2 γ = 38 := by
  rw [bSymbolWeightParamSquare, mu_example_gf81 hcardE hγ hpoly]
  norm_num [ZMod.card]

/-- **Section 4 Example 4.1 (`u₂ = 34` over $\mathbb{F}_{81}$)**: for $q = 3$, $r = 4$, $N = 2$,
$b = 2$, and $\gamma^4 + 2\gamma^3 + 2 = 0$, the non-square-branch $2$-symbol weight parameter is
`bSymbolWeightParamNonsquare (ZMod 3) 3 1 4 2 2 γ = 34`. -/
theorem bSymbolWeightParamNonsquare_example_gf81 {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 3) E] (hcardE : Fintype.card E = 81) {γ : E} (hγ : IsPrimitiveRoot γ 80)
    (hpoly : γ ^ 4 + 2 * γ ^ 3 + 2 = 0) :
    bSymbolWeightParamNonsquare (ZMod 3) 3 1 4 2 2 γ = 34 := by
  rw [bSymbolWeightParamNonsquare, mu_example_gf81 hcardE hγ hpoly]
  norm_num [ZMod.card]

/-- **Section 4 Example 4.1 ($2$-symbol weight enumerator over $\mathbb{F}_{81}$)**: for $q = 3$,
$r = 4$, $N = 2$, $n = 40$, $b = 2$, and $\gamma^4 + 2\gamma^3 + 2 = 0$, the $2$-symbol Hamming
weight enumerator of `traceCode (ZMod 3) 40 2 γ` is `1 + 40 * T ^ 34 + 40 * T ^ 38`. -/
theorem bSymbolWeightPolynomial_example_gf81 {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 3) E] (hcardE : Fintype.card E = 81) {γ : E} (hγ : IsPrimitiveRoot γ 80)
    (hpoly : γ ^ 4 + 2 * γ ^ 3 + 2 = 0) :
    TauCeti.bSymbolWeightPolynomial 2 (traceCode (ZMod 3) 40 2 γ : Set (Fin 40 → ZMod 3)) =
      1 + Polynomial.C 40 * Polynomial.X ^ 34 + Polynomial.C 40 * Polynomial.X ^ 38 := by
  classical
  have _ : Finite E := Finite.of_fintype E
  have hcharE : CharP E 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) E).injective 3
  have hfin : Module.finrank (ZMod 3) E = 4 := by
    have hpow : 3 ^ Module.finrank (ZMod 3) E = 3 ^ 4 := by
      have hc := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := E)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, hcardE] at hc
      exact hc.symm
    exact Nat.pow_right_injective (by decide) hpow
  have hEnum := bSymbolWeightPolynomial_traceCode_of_lt_finrank (F := ZMod 3) (E := E) (p := 3)
    (by decide) (e := 1) (r := 4) (by simp [ZMod.card]) hfin ⟨2, rfl⟩ (by decide)
    (n := 40) (N := 2) (by omega) (by simp [hcardE, ZMod.card]) (by simpa [hcardE] using hγ)
    (b := 2) (by decide) (by decide)
  rw [hEnum, bSymbolWeightParamSquare_example_gf81 hcardE hγ hpoly,
    bSymbolWeightParamNonsquare_example_gf81 hcardE hγ hpoly, hcardE]
  norm_num
  ring

end ExampleGF81

end Papers.arxiv_2110_00805

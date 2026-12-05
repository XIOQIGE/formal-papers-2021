module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhul, Arne Winterhof, "Normality of
   the Thue-Morse function for finite fields along polynomial values", arXiv:2106.12218,
   https://arxiv.org/abs/2106.12218, DOI: https://doi.org/10.1007/s40993-022-00335-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12218.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Data.Nat.Choose.Digits

/-!
# Distribution of the Thue–Morse Function Along Arbitrary Polynomials

This module formalizes Section 6, Section 7.1, and the arbitrary-polynomial statements from
Section 1.3 of Mehdi Makhul and Arne Winterhof, *"Normality of the Thue-Morse function for finite
fields along polynomial values"* (`arXiv:2106.12218`), under standard Lean axioms.

## Main declarations

- `abs_card_patternSet_sub_le_of_coprime`: Theorem `\ref{arb}` Part 1 (Weil-bound estimate for
  `1 ≤ d`, `Nat.Coprime d q`, `1 ≤ s ≤ d % p`).
- `dartyge_sarkozy_card_patternSet_sub_le`, `dartyge_sarkozy_card_filter_sub_le`: the `s = 1`
  Dartyge–Sárközy specialization `\eqref{DarSar}`.
- `not_exists_eq_pow_sub_add_C_X_pow_prime`, `abs_card_patternSet_X_pow_prime_sub_le`:
  Artin–Schreier non-representability and `s = 1` estimate for `f(X) = X^p`.
- `exists_patternSet_eq_empty_of_natDegree_lt_s`: Theorem `\ref{arb}` Part 2 for all
  `1 ≤ d` and `d + 1 ≤ s ≤ q` (`f₀ : (ZMod p)[X]`), via the Reed–Muller/finite-difference box
  construction when `s ≤ r` and cardinality when `r < s`.
- `exists_patternSet_eq_empty_of_natDegree_mul_finrank_lt`: repaired Theorem `\ref{arb}` Part 3
  (`d * r < s`, without requiring `s ≤ q` or injectivity).
- `dichotomy_card_patternSet_of_natDegree_lt_prime`: the `1 ≤ d < p` dichotomy corollary.
- `tendsto_card_patternSet_div_atTop_r`, `tendsto_card_patternSet_div_atTop_p`: $r$-normality
  and $p$-normality `Filter.Tendsto` asymptotics.
- `exists_patternSet_eq_empty_of_eq_inv_mul_pow_sub`, `counterexample_coprime_galoisField_2_4`,
  `exists_counterexample_coprime_galoisField_2_4`: Section 7.1 counterexample family and concrete
  `GaloisField 2 4` witness (`|0 - 8| = 8 > (2 - 1) * √16 = 4`).

## Source correspondence

`main.tex` (`arXiv:2106.12218`):
- Section 1.2 (lines 112–122): `dartyge_sarkozy_card_patternSet_sub_le`,
  `abs_card_patternSet_X_pow_prime_sub_le`.
- Section 1.3 & Section 6 (lines 214–247, 563–680): Theorem `\ref{arb}` Parts 1–3,
  dichotomy, $r$-normality, and $p$-normality.
- Section 7.1 (lines 685–708): `` counterexample family and `GaloisField 2 4`
  witness.

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2106_12218.Errata` for the strictness
repair $d r < s$ in `Theorem \ref{arb}` Part 3
(`exists_patternSet_eq_empty_of_natDegree_mul_finrank_lt`) vs. the boundary inequality
$q \ge s \ge d r$ stated in Section 1.3 (`erratum_arb_part3_counterexample`).
-/

public section

open Polynomial Finset
open scoped BigOperators

namespace Papers.arxiv_2106_12218

section SharedHelpers

private lemma algebra_zmod_eq {p : ℕ} {R : Type*} [CommSemiring R]
    (h₁ h₂ : Algebra (ZMod p) R) : h₁ = h₂ :=
  Algebra.algebra_ext h₁ h₂ fun r ↦
    DFunLike.congr_fun
      (Subsingleton.elim (@algebraMap (ZMod p) R _ _ h₁) (@algebraMap (ZMod p) R _ _ h₂)) r

private lemma trace_zmod_pow_char (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (x : Fq) :
    Algebra.trace (ZMod p) Fq (x ^ p) = Algebra.trace (ZMod p) Fq x := by
  have halg : ZMod.algebra Fq p = ‹Algebra (ZMod p) Fq› := algebra_zmod_eq _ _
  have hchar : FiniteField.traceAddChar p Fq (x ^ p) = FiniteField.traceAddChar p Fq x :=
    FiniteField.traceAddChar_pow_char p x
  rw [FiniteField.traceAddChar_apply, FiniteField.traceAddChar_apply,
    ZMod.injective_stdAddChar.eq_iff, halg] at hchar
  exact hchar

private lemma not_dvd_of_coprime_card {p r d : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hdcop : Nat.Coprime d (Fintype.card Fq)) : ¬ p ∣ d := by
  have hr : 1 ≤ r := one_le_finrank_of_basis B
  have hp_dvd : p ∣ Fintype.card Fq := by
    rw [card_fq_eq_pow B]
    exact dvd_pow_self p (by omega)
  have hcp : Nat.Coprime d p := hdcop.coprime_dvd_right hp_dvd
  intro hdvd
  have h1 : p ∣ 1 := hcp ▸ Nat.dvd_gcd hdvd dvd_rfl
  exact (Fact.out : p.Prime).not_dvd_one h1

private lemma galoisField_finrank (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Module.finrank (ZMod p) (GaloisField p r) = r := by
  let Fq := GaloisField p r
  have _ : Fintype Fq := Fintype.ofFinite Fq
  have hcard1 : Nat.card Fq = p ^ r := GaloisField.card p r (by omega)
  have hcard2 : Nat.card Fq = p ^ Module.finrank (ZMod p) Fq := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Fq), Nat.card_zmod]
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (hcard2.symm.trans hcard1)

private lemma sqrt_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ k ihk => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ihk, pow_succ]

end SharedHelpers

section TheoremArbPart1

private lemma linCombPoly_coeff {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X])
    (α : Fin s → Fq) (a : Fin s → ZMod p) (ℓ : ℕ) :
    (linCombPoly B f α a).coeff ℓ =
      dualBasisSum B * ∑ j ∈ Finset.Icc ℓ f.natDegree,
        f.coeff j * ((j.choose ℓ : Fq) * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) *
          α i ^ (j - ℓ)) := by
  rw [linCombPoly_def, coeff_C_mul, finsetSum_coeff]
  congr 1
  have hterm : ∀ i : Fin s,
      (C (algebraMap (ZMod p) Fq (a i)) * f.comp (X + C (α i))).coeff ℓ =
        algebraMap (ZMod p) Fq (a i) * ∑ j ∈ Finset.Icc ℓ f.natDegree,
          f.coeff j * ((j.choose ℓ : Fq) * α i ^ (j - ℓ)) := fun i ↦ by
    rw [coeff_C_mul, ← taylor_apply, taylor_coeff, hasseDeriv_apply, eval_sum, sum_def]
    congr 1
    have hsub : f.support ⊆ Finset.range (f.natDegree + 1) :=
      fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj))
    rw [Finset.sum_subset hsub (fun j _ hj ↦ by
      simp [notMem_support_iff.mp hj])]
    have hsplit : ∀ k : ℕ,
        (monomial (k - ℓ) (↑(k.choose ℓ) * f.coeff k)).eval (α i) =
          if k < ℓ then 0 else f.coeff k * ((k.choose ℓ : Fq) * α i ^ (k - ℓ)) := fun k ↦ by
      split_ifs with hlt
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · simp only [eval_monomial]
        ring
    simp_rw [hsplit]
    rw [Finset.range_eq_Ico]
    by_cases hℓ : ℓ ≤ f.natDegree
    · rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le ℓ) (by omega : ℓ ≤ f.natDegree + 1)]
      have hlo : ∑ k ∈ Finset.Ico 0 ℓ,
          (if k < ℓ then (0 : Fq) else f.coeff k * ((k.choose ℓ : Fq) * α i ^ (k - ℓ))) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_Ico.mp hk).2]
      rw [hlo, zero_add,
        show Finset.Ico ℓ (f.natDegree + 1) = Finset.Icc ℓ f.natDegree from
          Finset.Ico_succ_right_eq_Icc ℓ f.natDegree]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hge : ¬ k < ℓ := not_lt.mpr (Finset.mem_Icc.mp hk).1
      simp [hge]
    · have hemp : Finset.Icc ℓ f.natDegree = ∅ :=
        Finset.Icc_eq_empty_of_lt (lt_of_not_ge hℓ)
      rw [hemp, Finset.sum_empty]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : k < ℓ := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (by omega)
      simp [hlt]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma abs_card_patternSet_sub_le_of_not_dvd {p r s d : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (hd1 : 1 ≤ d) (hndvd : ¬ p ∣ d)
    (f : Fq[X]) (hf : f.natDegree = d) (hs1 : 1 ≤ s) (hsd : s ≤ d % p)
    {α : Fin s → Fq} (hα : Function.Injective α) (c : Fin s → ZMod p) :
    |(patternSet B f α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      ((d : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hd0_pos : 1 ≤ d % p := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  rw [← hf]
  refine abs_card_patternSet_sub_le_weil B hs1 f α c fun a ha ⟨g, c₀, heq⟩ ↦ ?_
  have hdeg_le : (linCombPoly B f α a).natDegree ≤ d - d % p := by
    rcases Nat.eq_zero_or_pos (linCombPoly B f α a).natDegree with h0 | hpos
    · omega
    · obtain ⟨⟨m, hm⟩, _, _⟩ := Polynomial.dvd_natDegree_of_eq_pow_sub_add_C hpos heq
      have hle_d : (linCombPoly B f α a).natDegree ≤ d :=
        (linCombPoly_natDegree_le B f α a).trans hf.le
      have hdiv_mod : d = p * (d / p) + d % p := (Nat.div_add_mod d p).symm
      have hmod_lt : d % p < p := Nat.mod_lt d hp_pos
      have hm_le : m ≤ d / p := by
        by_contra! hm_gt
        have h1 : p * (d / p + 1) ≤ p * m := Nat.mul_le_mul_left p hm_gt
        rw [mul_add, mul_one] at h1
        omega
      have hpm : p * m ≤ p * (d / p) := Nat.mul_le_mul_left p hm_le
      omega
  have hvanish : ∀ k < d % p, ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * α i ^ k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hlt_deg : (linCombPoly B f α a).natDegree < d - k := by
        have hmod_le : d % p ≤ d := Nat.mod_le d p
        omega
      have hcoeff0 : (linCombPoly B f α a).coeff (d - k) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt_deg
      rw [linCombPoly_coeff, hf, mul_eq_zero] at hcoeff0
      have hsum0 := hcoeff0.resolve_left (dualBasisSum_ne_zero B)
      have hk_le_d : k ≤ d := hk.le.trans (Nat.mod_le d p)
      have hmem_d : d ∈ Finset.Icc (d - k) d := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← Finset.sum_erase_add _ _ hmem_d] at hsum0
      have herase0 : ∑ j ∈ (Finset.Icc (d - k) d).erase d,
          f.coeff j * ((j.choose (d - k) : Fq) *
            ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * α i ^ (j - (d - k))) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_Icc] at hj
        have hj_lt : j - (d - k) < k := by omega
        have hsub_ih := ih (j - (d - k)) hj_lt (hj_lt.trans hk)
        rw [hsub_ih, mul_zero, mul_zero]
      rw [herase0, zero_add, show d - (d - k) = k by omega] at hsum0
      have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
      have hlead : f.coeff d ≠ 0 := by
        rw [← hf]
        exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
      have hch_ndvd : ¬ p ∣ d.choose (d - k) := by
        rw [Nat.choose_symm hk_le_d]
        have hd_split : d = d % p + p * (d / p) := (Nat.mod_add_div d p).symm
        have hk_split : k = k + p * 0 := by ring
        rw [hd_split, hk_split, Nat.dvd_choose_add_mul_iff (Nat.mod_lt d hp_pos)
          (hk.trans (Nat.mod_lt d hp_pos))]
        push Not
        exact ⟨hk.le, by simpa using hp_prime.not_dvd_one⟩
      have hch_ne : (d.choose (d - k) : Fq) ≠ 0 := by
        intro h0
        exact hch_ndvd ((CharP.cast_eq_zero_iff Fq p _).mp h0)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum0).resolve_left hlead)).resolve_left hch_ne
  have hfin : ∀ j : Fin s,
      ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * α i ^ (j : ℕ) = 0 := fun j ↦
    hvanish j.1 (j.2.trans_le hsd)
  have ha_map0 : (fun i : Fin s ↦ algebraMap (ZMod p) Fq (a i)) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hα hfin
  have ha0 : a = 0 := funext fun i ↦
    (algebraMap (ZMod p) Fq).injective (by simpa using congrFun ha_map0 i)
  exact ha ha0

/-- Arbitrary-polynomial pattern bound: for `1 ≤ d` with `Nat.Coprime d q`, `f : Fq[X]` of
degree `d`, `1 ≤ s ≤ d % p`, any injective `α : Fin s → Fq`, and any `c : Fin s → ZMod p`,
$$
  \bigl| |\mathcal{T}(\underline{c}, \mathcal{A}, f)| - p^{r - s} \bigr| \le (d - 1)\sqrt{q}.
$$ -/
theorem abs_card_patternSet_sub_le_of_coprime {p r s d : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (hd1 : 1 ≤ d)
    (hdcop : Nat.Coprime d (Fintype.card Fq)) (f : Fq[X]) (hf : f.natDegree = d)
    (hs1 : 1 ≤ s) (hsd : s ≤ d % p) {α : Fin s → Fq} (hα : Function.Injective α)
    (c : Fin s → ZMod p) :
    |(patternSet B f α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      ((d : ℝ) - 1) * Real.sqrt (Fintype.card Fq) :=
  abs_card_patternSet_sub_le_of_not_dvd B hd1 (not_dvd_of_coprime_card B hdcop)
    f hf hs1 hsd hα c

/-- Identification of the `s = 1` pattern set `patternSet B f ![0] ![c]` with the filtered set
`{ξ : Fq | thueMorse B (f.eval ξ) = c}`. -/
lemma patternSet_singleton_zero_eq {p r : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X]) (c : ZMod p) :
    patternSet B f ![0] ![c] = Finset.univ.filter fun ξ : Fq ↦ thueMorse B (f.eval ξ) = c := by
  ext ξ
  simp [mem_patternSet]

/-- Dartyge–Sárközy `s = 1` bound: for `f : Fq[X]` of degree `d` coprime to `p` and any
`c : ZMod p`,
$$
  \bigl| |\mathcal{T}(c, f)| - p^{r - 1} \bigr| \le (d - 1)\sqrt{q}.
$$ -/
theorem dartyge_sarkozy_card_patternSet_sub_le {p r d : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (hd : Nat.Coprime d p) (f : Fq[X])
    (hf : f.natDegree = d) (c : ZMod p) :
    |(patternSet B f ![0] ![c]).card - (p : ℝ) ^ ((r : ℤ) - 1)| ≤
      ((d : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  have hp_prime : p.Prime := Fact.out
  have hndvd : ¬ p ∣ d := fun hdvd ↦
    hp_prime.not_dvd_one (hd ▸ Nat.dvd_gcd hdvd dvd_rfl)
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ hndvd (by simp [h0])
  have hsd : 1 ≤ d % p := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hinj : Function.Injective (![0] : Fin 1 → Fq) :=
    fun i j _ ↦ Subsingleton.elim i j
  simpa using abs_card_patternSet_sub_le_of_not_dvd B hd1 hndvd f hf le_rfl hsd hinj ![c]

/-- Filter formulation of the Dartyge–Sárközy `s = 1` bound. -/
theorem dartyge_sarkozy_card_filter_sub_le {p r d : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (hd : Nat.Coprime d p) (f : Fq[X])
    (hf : f.natDegree = d) (c : ZMod p) :
    |((Finset.univ.filter fun ξ : Fq ↦ thueMorse B (f.eval ξ) = c).card : ℝ) -
        (p : ℝ) ^ ((r : ℤ) - 1)| ≤
      ((d : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  rw [← patternSet_singleton_zero_eq]
  exact dartyge_sarkozy_card_patternSet_sub_le B hd f hf c

/-- For any nonzero scalar `k : Fq`, `C k * X ^ p` is not of the Artin–Schreier form
`g ^ p - g + C c₀` in `Fq[X]`. -/
theorem not_exists_eq_pow_sub_add_C_C_mul_X_pow_prime (p : ℕ) [Fact p.Prime] {Fq : Type*}
    [Field Fq] [CharP Fq p] {k : Fq} (hk : k ≠ 0) :
    ¬ ∃ (g : Fq[X]) (c₀ : Fq), C k * X ^ p = g ^ p - g + C c₀ := by
  rintro ⟨g, c₀, heq⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdeg_lhs : (C k * X ^ p).natDegree = p := by
    rw [natDegree_C_mul hk, natDegree_X_pow]
  obtain ⟨_, hmul, hg1⟩ :=
    Polynomial.dvd_natDegree_of_eq_pow_sub_add_C (by omega : 1 ≤ (C k * X ^ p).natDegree) heq
  rw [hdeg_lhs] at hmul
  have hg_deg : g.natDegree = 1 := by
    nlinarith
  have hg_form : g = C (g.coeff 1) * X + C (g.coeff 0) := by
    ext n
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
    · have : n = 0 := by omega
      subst this
      simp
    · simp
    · rw [coeff_add, coeff_C_mul_X, coeff_C]
      have hgn : g.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hgn, show n ≠ 1 by omega, show n ≠ 0 by omega]
  have hg_lead : g.coeff 1 ≠ 0 := by
    have hg_ne : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hlead : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    rwa [Polynomial.leadingCoeff, hg_deg] at hlead
  have hgp : g ^ p = C (g.coeff 1 ^ p) * X ^ p + C (g.coeff 0 ^ p) := by
    nth_rw 1 [hg_form]
    rw [add_pow_char, mul_pow, ← C_pow, ← C_pow]
  have hcoeff1 := congrArg (fun P : Fq[X] ↦ P.coeff 1) heq
  rw [hgp] at hcoeff1
  nth_rw 1 [hg_form] at hcoeff1
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, mul_one, mul_zero,
    show (1 : ℕ) ≠ p by omega, ↓reduceIte, one_ne_zero, add_zero, zero_sub] at hcoeff1
  exact hg_lead (neg_eq_zero.mp hcoeff1.symm)

/-- Over a field of prime characteristic `p`, `X ^ p` is not of the form `g ^ p - g + C c₀`. -/
theorem not_exists_eq_pow_sub_add_C_X_pow_prime (p : ℕ) [Fact p.Prime] (Fq : Type*) [Field Fq]
    [CharP Fq p] :
    ¬ ∃ (g : Fq[X]) (c₀ : Fq), (X : Fq[X]) ^ p = g ^ p - g + C c₀ := by
  simpa using not_exists_eq_pow_sub_add_C_C_mul_X_pow_prime p (k := (1 : Fq)) one_ne_zero

/-- Although `gcd(p, p) = p ≠ 1`, the polynomial `f(X) = X^p` satisfies the `s = 1` Weil bound
because `F_{a₀}(X)` is not of the form `g^p - g + c₀`. -/
theorem abs_card_patternSet_X_pow_prime_sub_le {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (α : Fin 1 → Fq) (c : Fin 1 → ZMod p) :
    |(patternSet B (X ^ p) α c).card - (p : ℝ) ^ ((r : ℤ) - 1)| ≤
      ((p : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  have hdeg : ((X : Fq[X]) ^ p).natDegree = p := natDegree_X_pow p
  have hweil := abs_card_patternSet_sub_le_weil B le_rfl (X ^ p) α c fun a ha ⟨g, c₀, heq⟩ ↦ by
    have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by fin_cases i; exact h0)
    let k : Fq := dualBasisSum B * algebraMap (ZMod p) Fq (a 0)
    have hk : k ≠ 0 := mul_ne_zero (dualBasisSum_ne_zero B)
      (by simpa using (algebraMap (ZMod p) Fq).injective.ne ha0)
    have hlin : linCombPoly B (X ^ p) α a = C k * X ^ p + C (k * α 0 ^ p) := by
      rw [linCombPoly_def, Fin.sum_univ_one]
      simp only [X_pow_comp, add_pow_char, mul_add, ← C_pow, ← C_mul, ← mul_assoc]
      rfl
    rw [hlin] at heq
    refine not_exists_eq_pow_sub_add_C_C_mul_X_pow_prime p hk ⟨g, c₀ - k * α 0 ^ p, ?_⟩
    rw [← add_sub_cancel_right (C k * X ^ p) (C (k * α 0 ^ p)), heq, map_sub]
    ring
  simpa [hdeg] using hweil

end TheoremArbPart1

section TheoremArbPart2

private def digitSum (p n : ℕ) : ℕ := (p.digits n).sum

private lemma digitSum_zero (p : ℕ) : digitSum p 0 = 0 := by
  simp [digitSum]

private lemma digitSum_pos_of_pos {p n : ℕ} (hn : 0 < n) : 0 < digitSum p n := by
  rcases Nat.lt_or_ge n p with hlt | hge
  · simp [digitSum, Nat.digits_of_lt p n hn.ne' hlt, hn]
  · have hd : p.digits n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
    have hlast : (p.digits n).getLast hd ≠ 0 := Nat.getLast_digit_ne_zero p hn.ne'
    have hmem : (p.digits n).getLast hd ∈ p.digits n := List.getLast_mem hd
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hlast) (List.le_sum_of_mem hmem)

private lemma list_sum_le_ofDigits {p : ℕ} (hp : 1 ≤ p) (L : List ℕ) :
    L.sum ≤ Nat.ofDigits p L := by
  induction L with
  | nil => simp
  | cons d tl ih =>
    rw [List.sum_cons, Nat.ofDigits_cons]
    have hmul : Nat.ofDigits p tl ≤ p * Nat.ofDigits p tl := Nat.le_mul_of_pos_left _ hp
    omega

private lemma digitSum_le_self {p n : ℕ} (hp : 1 ≤ p) : digitSum p n ≤ n := by
  calc digitSum p n = (p.digits n).sum := rfl
    _ ≤ Nat.ofDigits p (p.digits n) := list_sum_le_ofDigits hp (p.digits n)
    _ = n := Nat.ofDigits_digits p n

private lemma digitSum_add_mul {p r q : ℕ} (hp : 1 < p) (hr : r < p) (hq : r ≠ 0 ∨ q ≠ 0) :
    digitSum p (r + p * q) = r + digitSum p q := by
  simp [digitSum, Nat.digits_add p hp r q hr hq]

private lemma digitSum_sub_add_eq {p i j : ℕ} (hp : p.Prime) (hij : i ≤ j)
    (hndvd : ¬ p ∣ j.choose i) :
    digitSum p (j - i) + digitSum p i = digitSum p j := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    rcases eq_or_ne j 0 with rfl | hj0
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [digitSum_zero]
    · have hp1 : 1 < p := hp.one_lt
      have hp_pos : 0 < p := hp.pos
      have _ : Fact p.Prime := ⟨hp⟩
      have hndvd' : ¬ p ∣ (j % p + p * (j / p)).choose (i % p + p * (i / p)) := by
        simpa [Nat.mod_add_div] using hndvd
      rw [Nat.dvd_choose_add_mul_iff (Nat.mod_lt j hp_pos) (Nat.mod_lt i hp_pos),
        not_or, not_lt] at hndvd'
      have hmod : i % p ≤ j % p := hndvd'.1
      have hdiv_ndvd : ¬ p ∣ (j / p).choose (i / p) := hndvd'.2
      have hdiv_le : i / p ≤ j / p := Nat.div_le_div_right hij
      have hj_div_lt : j / p < j := Nat.div_lt_self (Nat.pos_of_ne_zero hj0) hp1
      have hih := ih (j / p) hj_div_lt hdiv_le hdiv_ndvd
      have hsub_eq : j - i = (j % p - i % p) + p * (j / p - i / p) := by
        have h1 : j = j % p + p * (j / p) := (Nat.mod_add_div j p).symm
        have h2 : i = i % p + p * (i / p) := (Nat.mod_add_div i p).symm
        have h3 : p * (j / p - i / p) = p * (j / p) - p * (i / p) := Nat.mul_sub p _ _
        have h4 : p * (i / p) ≤ p * (j / p) := Nat.mul_le_mul_left p hdiv_le
        omega
      have hd_j : digitSum p j = j % p + digitSum p (j / p) := by
        have := Nat.digits_def' hp1 (Nat.pos_of_ne_zero hj0)
        simp [digitSum, this]
      have hd_i : digitSum p i = i % p + digitSum p (i / p) := by
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [digitSum_zero]
        · have := Nat.digits_def' hp1 (Nat.pos_of_ne_zero hi0)
          simp [digitSum, this]
      have hd_sub : digitSum p (j - i) = (j % p - i % p) + digitSum p (j / p - i / p) := by
        rcases eq_or_ne (j - i) 0 with h0 | hne
        · have hji : j = i := by omega
          subst hji
          simp [digitSum_zero]
        · rw [hsub_eq]
          refine digitSum_add_mul hp1 (by have := Nat.mod_lt j hp_pos; omega) ?_
          by_contra! hboth
          have : j - i = 0 := by rw [hsub_eq, hboth.1, hboth.2]; simp
          exact hne this
      rw [hd_sub, hd_i, hd_j]
      omega

private lemma box_card_le_succ_of_le_digitSum {p a b n : ℕ} (hp : 1 < p) (hb : b < p - 1)
    (hle : a * (p - 1) + (b + 1) ≤ digitSum p n) :
    (b + 2) * p ^ a ≤ n + 1 := by
  induction a generalizing n with
  | zero =>
    have h1 : b + 1 ≤ digitSum p n := by simpa using hle
    have h2 : digitSum p n ≤ n := digitSum_le_self hp.le
    rw [pow_zero, mul_one]
    omega
  | succ a ih =>
    have hn_pos : 0 < n := by
      by_contra! h0
      have : n = 0 := by omega
      subst this
      simp [digitSum_zero] at hle
    have hdigits : digitSum p n = n % p + digitSum p (n / p) := by
      simp [digitSum, Nat.digits_def' hp hn_pos]
    have hmod_le : n % p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt n (by omega))
    have hdiv_le : a * (p - 1) + (b + 1) ≤ digitSum p (n / p) := by
      rw [hdigits] at hle
      have h1 : (a + 1) * (p - 1) = a * (p - 1) + (p - 1) := by ring
      rw [h1] at hle
      omega
    have ih_res := ih hdiv_le
    rcases lt_or_eq_of_le ih_res with hlt | heq
    · have hmul : (b + 2) * p ^ (a + 1) ≤ p * (n / p) := by
        calc (b + 2) * p ^ (a + 1) = p * ((b + 2) * p ^ a) := by ring
          _ ≤ p * (n / p) := Nat.mul_le_mul_left p (Nat.lt_add_one_iff.mp hlt)
      have hdiv_mul : p * (n / p) ≤ n := Nat.mul_div_le n p
      omega
    · have hq_eq : n / p = (b + 2) * p ^ a - 1 := by rw [heq, Nat.add_sub_cancel]
      have hrep_of : ∀ k : ℕ, Nat.ofDigits p (List.replicate k (p - 1)) = p ^ k - 1 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.replicate_succ, Nat.ofDigits_cons, ihk]
          have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
          zify [hp.le, hpk, Nat.one_le_pow (k + 1) p (by omega)]
          ring
      have hL_eq :
          Nat.ofDigits p (List.replicate a (p - 1) ++ [b + 1]) = (b + 2) * p ^ a - 1 := by
        rw [Nat.ofDigits_append, hrep_of a, List.length_replicate, Nat.ofDigits_singleton]
        have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p (by omega)
        zify [hpa, show 1 ≤ (b + 2) * p ^ a by nlinarith]
        ring
      have hq_digits : p.digits (n / p) = List.replicate a (p - 1) ++ [b + 1] := by
        rw [hq_eq, ← hL_eq]
        refine Nat.digits_ofDigits p hp _ (fun l hl ↦ ?_) (fun hne ↦ ?_)
        · rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hl
          rcases hl with ⟨_, rfl⟩ | rfl <;> omega
        · rw [List.getLast_append_of_right_ne_nil _ _ (by simp)]
          simp
      have hq_sum : digitSum p (n / p) = a * (p - 1) + (b + 1) := by
        simp [digitSum, hq_digits]
      rw [hdigits, hq_sum] at hle
      have hmod_eq : n % p = p - 1 := by
        have : (a + 1) * (p - 1) = a * (p - 1) + (p - 1) := by ring
        omega
      have hn_eq : n = (p - 1) + p * ((b + 2) * p ^ a - 1) := by
        calc n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
          _ = (p - 1) + p * ((b + 2) * p ^ a - 1) := by rw [hmod_eq, hq_eq]
      have hpa : 1 ≤ (b + 2) * p ^ a := by nlinarith [Nat.one_le_pow a p (by omega)]
      zify [hp.le, hpa] at hn_eq ⊢
      linear_combination -hn_eq

private lemma sum_neg_one_pow_mul_choose_mul_pow_eq_zero (n e : ℕ) (he : e ≤ n) :
    ∑ x ∈ Finset.range (n + 2),
      (-1 : ℤ) ^ x * ((n + 1).choose x : ℤ) * (x : ℤ) ^ e = 0 := by
  let θ : ℤ[X] →ₗ[ℤ] ℤ[X] :=
    { toFun := fun P ↦ X * derivative P
      map_add' := fun P Q ↦ by simp [mul_add]
      map_smul' := fun c P ↦ by simp [mul_left_comm] }
  have hθ_apply : ∀ P : ℤ[X], θ P = X * derivative P := fun _ ↦ rfl
  have hθ_sum : ∀ (k : ℕ) (S : Finset ℕ) (F : ℕ → ℤ[X]),
      θ^[k] (∑ x ∈ S, F x) = ∑ x ∈ S, θ^[k] (F x) := fun k ↦ by
    induction k with
    | zero => intro S F; simp
    | succ k ih => intro S F; simp only [Function.iterate_succ_apply', ih, map_sum]
  have hθ_mon : ∀ (k : ℕ) (a : ℤ) (x : ℕ),
      θ^[k] (C a * X ^ x) = C (a * (x : ℤ) ^ k) * X ^ x := fun k a x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hθ_apply]
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
        rw [Nat.succ_eq_add_one, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
        simp only [map_mul, map_pow, map_natCast]
        ring
  have hθ_dvd : ∀ (k m : ℕ) (P : ℤ[X]),
      (1 - X : ℤ[X]) ^ m ∣ P → (1 - X : ℤ[X]) ^ (m - k) ∣ θ^[k] P := fun k ↦ by
    induction k with
    | zero => intro m P h; simpa using h
    | succ k ih =>
      intro m P h
      have hstep : ∀ (r : ℕ) (Q : ℤ[X]),
          (1 - X : ℤ[X]) ^ r ∣ Q → (1 - X : ℤ[X]) ^ (r - 1) ∣ θ Q := by
        rintro (_ | r) Q ⟨R, rfl⟩
        · simp
        · refine ⟨X * (-(↑(r + 1) : ℤ[X]) * R + (1 - X) * derivative R), ?_⟩
          rw [hθ_apply, derivative_mul, derivative_pow, derivative_sub, derivative_one,
            derivative_X]
          simp only [Nat.add_sub_cancel, zero_sub, mul_neg, mul_one, map_natCast]
          rw [pow_succ']
          ring
      have h1 := ih m P h
      have h2 := hstep (m - k) (θ^[k] P) h1
      rw [show m - k - 1 = m - (k + 1) by omega] at h2
      simpa only [Function.iterate_succ_apply'] using h2
  have hexpand : (1 - X : ℤ[X]) ^ (n + 1) =
      ∑ x ∈ Finset.range (n + 2),
        C ((-1 : ℤ) ^ x * ((n + 1).choose x : ℤ)) * X ^ x := by
    rw [sub_eq_add_neg, add_comm 1 (-X), add_pow]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, ← map_one C, ← map_neg C, ← map_pow C,
      ← map_natCast C, mul_right_comm, ← map_mul C]
  have hdvd : (1 - X : ℤ[X]) ^ (n + 1 - e) ∣ θ^[e] ((1 - X : ℤ[X]) ^ (n + 1)) :=
    hθ_dvd e (n + 1) ((1 - X : ℤ[X]) ^ (n + 1)) dvd_rfl
  have hdvd1 : (1 - X : ℤ[X]) ∣ θ^[e] ((1 - X : ℤ[X]) ^ (n + 1)) := by
    have hpow : (1 - X : ℤ[X]) ∣ (1 - X : ℤ[X]) ^ (n + 1 - e) := by
      simpa using pow_dvd_pow (1 - X : ℤ[X]) (by omega : 1 ≤ n + 1 - e)
    exact hpow.trans hdvd
  have heval0 : (θ^[e] ((1 - X : ℤ[X]) ^ (n + 1))).eval 1 = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd1 (by simp)
  rw [hexpand, hθ_sum] at heval0
  simp_rw [hθ_mon] at heval0
  simpa [Polynomial.eval_finsetSum] using heval0

private lemma sum_box_prod_pow_eq_zero {p a_val b_val : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Algebra (ZMod p) Fq] (β : Fin (a_val + 1) → ℕ)
    (hβ : ∑ k : Fin (a_val + 1), β k ≤ a_val * (p - 1) + b_val) :
    ∑ x : Fin (b_val + 2) × (Fin a_val → Fin p),
      algebraMap (ZMod p) Fq ((-1 : ZMod p) ^ x.1.1 * ((b_val + 1).choose x.1.1 : ZMod p)) *
        ∏ k : Fin (a_val + 1),
          algebraMap (ZMod p) Fq
            (Fin.cases (x.1.1 : ZMod p) (fun t ↦ ((x.2 t).1 : ZMod p)) k) ^ β k = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hfactor :
      ∑ x : Fin (b_val + 2) × (Fin a_val → Fin p),
        algebraMap (ZMod p) Fq ((-1 : ZMod p) ^ x.1.1 * ((b_val + 1).choose x.1.1 : ZMod p)) *
          ∏ k : Fin (a_val + 1),
            algebraMap (ZMod p) Fq
              (Fin.cases (x.1.1 : ZMod p) (fun t ↦ ((x.2 t).1 : ZMod p)) k) ^ β k =
      (∑ x₀ : Fin (b_val + 2),
        algebraMap (ZMod p) Fq ((-1 : ZMod p) ^ x₀.1 * ((b_val + 1).choose x₀.1 : ZMod p)) *
          algebraMap (ZMod p) Fq (x₀.1 : ZMod p) ^ β 0) *
      ∏ t : Fin a_val, ∑ u : Fin p, algebraMap (ZMod p) Fq (u.1 : ZMod p) ^ β t.succ := by
    rw [Fintype.prod_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    ring
  rw [hfactor]
  rw [Fin.sum_univ_succ] at hβ
  by_cases h0 : β 0 ≤ b_val
  · have hleft : ∑ x₀ : Fin (b_val + 2),
        algebraMap (ZMod p) Fq ((-1 : ZMod p) ^ x₀.1 * ((b_val + 1).choose x₀.1 : ZMod p)) *
          algebraMap (ZMod p) Fq (x₀.1 : ZMod p) ^ β 0 = 0 := by
      have hz := congrArg (Int.castRingHom Fq)
        (sum_neg_one_pow_mul_choose_mul_pow_eq_zero b_val (β 0) h0)
      rw [map_zero, map_sum, ← Fin.sum_univ_eq_sum_range] at hz
      refine (Finset.sum_congr rfl fun x₀ _ ↦ ?_).trans hz
      simp [Int.cast_neg, Int.cast_one]
    rw [hleft, zero_mul]
  · have ht : ∃ t : Fin a_val, β t.succ < p - 1 := by
      by_contra! hall
      have hge : a_val * (p - 1) ≤ ∑ t : Fin a_val, β t.succ := by
        calc a_val * (p - 1) = ∑ _ : Fin a_val, (p - 1) := by simp
          _ ≤ ∑ t : Fin a_val, β t.succ := Finset.sum_le_sum fun t _ ↦ hall t
      omega
    obtain ⟨t₀, ht₀⟩ := ht
    have hprod0 : ∏ t : Fin a_val,
        ∑ u : Fin p, algebraMap (ZMod p) Fq (u.1 : ZMod p) ^ β t.succ = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      have hsum_zmod : ∑ u : Fin p, ((u.1 : ZMod p) ^ β t₀.succ) = 0 := by
        have hz : ∑ z : ZMod p, z ^ β t₀.succ = 0 :=
          FiniteField.sum_pow_lt_card_sub_one (ZMod p) (β t₀.succ)
            (by simpa [ZMod.card] using ht₀)
        have heq : ∑ u : Fin p, ((u.1 : ZMod p) ^ β t₀.succ) = ∑ z : ZMod p, z ^ β t₀.succ := by
          refine Finset.sum_nbij' (fun u ↦ (u.1 : ZMod p))
            (fun z ↦ ⟨z.val, ZMod.val_lt z⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun u _ ↦ Fin.ext (ZMod.val_cast_of_lt u.2))
            (fun z _ ↦ ZMod.natCast_zmod_val z) fun _ _ ↦ rfl
        rw [heq, hz]
      have hmap := congrArg (algebraMap (ZMod p) Fq) hsum_zmod
      simpa using hmap
    rw [hprod0, mul_zero]

private lemma linear_comb_prod_monomials {p N d₁ d₂ : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] {g₁ g₂ : (Fin N → ZMod p) → Fq}
    (h₁ : ∃ (K₁ : ℕ) (c₁ : Fin K₁ → Fq) (β₁ : Fin K₁ → Fin N → ℕ),
      (∀ i, ∑ k, β₁ i k = d₁) ∧
        ∀ y, g₁ y = ∑ i, c₁ i * ∏ k, algebraMap (ZMod p) Fq (y k) ^ β₁ i k)
    (h₂ : ∃ (K₂ : ℕ) (c₂ : Fin K₂ → Fq) (β₂ : Fin K₂ → Fin N → ℕ),
      (∀ j, ∑ k, β₂ j k = d₂) ∧
        ∀ y, g₂ y = ∑ j, c₂ j * ∏ k, algebraMap (ZMod p) Fq (y k) ^ β₂ j k) :
    ∃ (K : ℕ) (c : Fin K → Fq) (β : Fin K → Fin N → ℕ),
      (∀ i, ∑ k, β i k = d₁ + d₂) ∧
        ∀ y, g₁ y * g₂ y = ∑ i, c i * ∏ k, algebraMap (ZMod p) Fq (y k) ^ β i k := by
  rcases h₁ with ⟨K₁, c₁, β₁, hd₁, hg₁⟩
  rcases h₂ with ⟨K₂, c₂, β₂, hd₂, hg₂⟩
  refine ⟨K₁ * K₂,
    fun idx ↦ let ij := finProdFinEquiv.symm idx; c₁ ij.1 * c₂ ij.2,
    fun idx k ↦ let ij := finProdFinEquiv.symm idx; β₁ ij.1 k + β₂ ij.2 k,
    fun idx ↦ ?_, fun y ↦ ?_⟩
  · simp only [Finset.sum_add_distrib, hd₁, hd₂]
  · rw [hg₁ y, hg₂ y, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun ij ↦ ?_
    simp only [Equiv.symm_apply_apply, pow_add, Finset.prod_mul_distrib]
    ring

private lemma linear_comb_pow_of_nat {p N e : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (v : Fin N → Fq) :
    ∃ (K : ℕ) (c : Fin K → Fq) (β : Fin K → Fin N → ℕ),
      (∀ i, ∑ k, β i k = e) ∧
        ∀ y : Fin N → ZMod p,
          (∑ k : Fin N, algebraMap (ZMod p) Fq (y k) * v k) ^ e =
            ∑ i : Fin K, c i * ∏ k : Fin N, algebraMap (ZMod p) Fq (y k) ^ β i k := by
  induction e with
  | zero =>
    refine ⟨1, fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ by simp, fun _ ↦ by simp⟩
  | succ e ih =>
    have h1 : ∃ (K : ℕ) (c : Fin K → Fq) (β : Fin K → Fin N → ℕ),
        (∀ i, ∑ k, β i k = 1) ∧ ∀ y : Fin N → ZMod p,
          (∑ k : Fin N, algebraMap (ZMod p) Fq (y k) * v k) =
            ∑ i : Fin K, c i * ∏ k : Fin N, algebraMap (ZMod p) Fq (y k) ^ β i k := by
      refine ⟨N, v, fun i k ↦ if k = i then (1 : ℕ) else 0,
        fun i ↦ by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte], fun y ↦ ?_⟩
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod : ∏ k : Fin N, algebraMap (ZMod p) Fq (y k) ^ (if k = i then 1 else 0) =
          algebraMap (ZMod p) Fq (y i) := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro k _ hki
          simp [hki]
        · simp
      rw [hprod, mul_comm]
    have hprod := linear_comb_prod_monomials ih h1
    rcases hprod with ⟨K, c, β, hdeg, heq⟩
    exact ⟨K, c, β, hdeg, fun y ↦ by rw [pow_succ, heq y]⟩

private lemma linear_comb_pow_eq_sum_monomials {p N m : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (v : Fin N → Fq) :
    ∃ (K : ℕ) (c : Fin K → Fq) (β : Fin K → Fin N → ℕ),
      (∀ i, ∑ k, β i k = digitSum p m) ∧
        ∀ y : Fin N → ZMod p,
          (∑ k : Fin N, algebraMap (ZMod p) Fq (y k) * v k) ^ m =
            ∑ i : Fin K, c i * ∏ k : Fin N, algebraMap (ZMod p) Fq (y k) ^ β i k := by
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa [digitSum_zero] using linear_comb_pow_of_nat (e := 0) v
    · have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      have hm_lt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp1
      have hrem := linear_comb_pow_of_nat (p := p) (e := m % p) v
      have hih := ih (m / p) hm_lt (fun k ↦ v k ^ p)
      have hpow_p : ∀ y : Fin N → ZMod p,
          (∑ k : Fin N, algebraMap (ZMod p) Fq (y k) * v k) ^ p =
            ∑ k : Fin N, algebraMap (ZMod p) Fq (y k) * v k ^ p := fun y ↦ by
        have hfrob := map_sum (frobenius Fq p)
          (fun k : Fin N ↦ algebraMap (ZMod p) Fq (y k) * v k) Finset.univ
        simp only [frobenius_def, map_mul] at hfrob
        rw [hfrob]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← map_pow, ZMod.pow_card]
      have hmul := linear_comb_prod_monomials hrem hih
      rcases hmul with ⟨K, c, β, hdeg, heq⟩
      have hd_eq : digitSum p m = m % p + digitSum p (m / p) := by
        simp [digitSum, Nat.digits_def' hp1 (Nat.pos_of_ne_zero hm0)]
      refine ⟨K, c, β, fun i ↦ by rw [hd_eq, hdeg i], fun y ↦ ?_⟩
      have hm_split : m = m % p + p * (m / p) := (Nat.mod_add_div m p).symm
      conv_lhs => rw [hm_split, pow_add, pow_mul, hpow_p y]
      exact heq y

private lemma sum_box_eval_sub_eq_zero {p r d : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (hd1 : 1 ≤ d)
    (f : Fq[X]) (hf : f.natDegree ≤ d)
    (M : ℕ) (hM : ∀ j ∈ Finset.Icc 1 d, digitSum p j - 1 ≤ M)
    (ha_lt : M / (p - 1) + 1 ≤ r) :
    let a_val := M / (p - 1)
    let b_val := M % (p - 1)
    let Box := Fin (b_val + 2) × (Fin a_val → Fin p)
    let α₀ : Box → Fq := fun x ↦
      algebraMap (ZMod p) Fq (x.1.1 : ZMod p) *
          B ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) ha_lt⟩ +
        ∑ t : Fin a_val, algebraMap (ZMod p) Fq ((x.2 t).1 : ZMod p) *
          B ⟨t.1 + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right t.2 1) ha_lt⟩
    let w : Box → ZMod p := fun x ↦
      (-1 : ZMod p) ^ x.1.1 * ((b_val + 1).choose x.1.1 : ZMod p)
    ∀ ξ : Fq,
      ∑ x : Box, algebraMap (ZMod p) Fq (w x) * (f.eval (ξ + α₀ x) - f.eval (α₀ x)) = 0 := by
  intro a_val b_val Box α₀ w ξ
  have hp_prime : p.Prime := Fact.out
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  have hM_eq : a_val * (p - 1) + b_val = M := by
    simpa [a_val, b_val] using Nat.div_add_mod' M (p - 1)
  let v : Fin (a_val + 1) → Fq := fun k ↦ B ⟨k.1, Nat.lt_of_lt_of_le k.2 ha_lt⟩
  let coord : Box → Fin (a_val + 1) → ZMod p :=
    fun x k ↦ Fin.cases (x.1.1 : ZMod p) (fun t ↦ ((x.2 t).1 : ZMod p)) k
  have hα_eq : ∀ x : Box,
      α₀ x = ∑ k : Fin (a_val + 1), algebraMap (ZMod p) Fq (coord x k) * v k :=
    fun x ↦ by
      rw [Fin.sum_univ_succ]
      simp [α₀, coord, v]
  have hpow_vanish : ∀ m : ℕ, digitSum p m ≤ M →
      ∑ x : Box, algebraMap (ZMod p) Fq (w x) * α₀ x ^ m = 0 := fun m hm ↦ by
    obtain ⟨K, c, β, hdeg, heq⟩ := linear_comb_pow_eq_sum_monomials (p := p) (m := m) v
    have hsum : ∑ x : Box, algebraMap (ZMod p) Fq (w x) * α₀ x ^ m =
        ∑ i : Fin K, c i * ∑ x : Box, algebraMap (ZMod p) Fq (w x) *
          ∏ k : Fin (a_val + 1), algebraMap (ZMod p) Fq (coord x k) ^ β i k := by
      simp_rw [hα_eq, heq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdeg_le : ∑ k : Fin (a_val + 1), β i k ≤ a_val * (p - 1) + b_val := by
      rw [hdeg i, hM_eq]
      exact hm
    have hbox0 := sum_box_prod_pow_eq_zero (Fq := Fq) (β i) hdeg_le
    rw [hbox0, mul_zero]
  have hdiff_eq : ∀ y : Fq, f.eval (ξ + y) - f.eval y =
      ∑ j ∈ Finset.Icc 1 d, f.coeff j *
        ∑ i ∈ Finset.Icc 1 j, (j.choose i : Fq) * ξ ^ i * y ^ (j - i) := fun y ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), ← Finset.sum_sub_distrib]
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ d + 1)]
    simp only [Nat.Ico_zero_eq_range, Finset.sum_range_one, pow_zero, sub_self, zero_add]
    rw [show Finset.Ico 1 (d + 1) = Finset.Icc 1 d from Finset.Ico_succ_right_eq_Icc 1 d]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [← mul_sub, add_pow]
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ j + 1)]
    simp only [Nat.Ico_zero_eq_range, Finset.sum_range_one, pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_left]
    rw [show Finset.Ico 1 (j + 1) = Finset.Icc 1 j from Finset.Ico_succ_right_eq_Icc 1 j]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hdiff_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have hi_mem := Finset.mem_Icc.mp hi
  have hpull : ∑ x : Box, algebraMap (ZMod p) Fq (w x) *
      (f.coeff j * ((j.choose i : Fq) * ξ ^ i * α₀ x ^ (j - i))) =
      f.coeff j * ((j.choose i : Fq) * ξ ^ i) *
        ∑ x : Box, algebraMap (ZMod p) Fq (w x) * α₀ x ^ (j - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hpull]
  by_cases hdvd : p ∣ j.choose i
  · have hch0 : (j.choose i : Fq) = 0 := (CharP.cast_eq_zero_iff Fq p _).mpr hdvd
    simp [hch0]
  · have hsub_eq := digitSum_sub_add_eq hp_prime hi_mem.2 hdvd
    have hi_pos : 0 < digitSum p i := digitSum_pos_of_pos hi_mem.1
    have hle_M : digitSum p (j - i) ≤ M := by
      have h1 := hM j hj
      omega
    rw [hpow_vanish (j - i) hle_M, mul_zero]

/-- Non-uniformity for polynomials over `ZMod p`: for any `1 ≤ d`, any `f₀ : (ZMod p)[X]` of
degree `d`, and any `d + 1 ≤ s ≤ q`, there exist an injective map `α : Fin s → Fq` and a pattern
`c : Fin s → ZMod p` such that `patternSet B f α c = ∅`. This holds unconditionally for all
`1 ≤ d` and `d + 1 ≤ s ≤ q` (without requiring `d < p` or `Nat.Coprime d q`). -/
theorem exists_patternSet_eq_empty_of_natDegree_lt_s {p r s d : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (hd1 : 1 ≤ d)
    (f₀ : (ZMod p)[X]) (hf₀ : f₀.natDegree = d)
    (hds : d + 1 ≤ s) (hsq : s ≤ Fintype.card Fq) :
    ∃ (α : Fin s → Fq), Function.Injective α ∧
      ∃ c : Fin s → ZMod p, patternSet B (f₀.map (algebraMap (ZMod p) Fq)) α c = ∅ := by
  classical
  let f : Fq[X] := f₀.map (algebraMap (ZMod p) Fq)
  have hf_deg : f.natDegree = d := by
    simp [f, hf₀]
  have hp_prime : p.Prime := Fact.out
  by_cases hrs : r < s
  · have eFq : Fin (Fintype.card Fq) ≃ Fq := (Fintype.equivFin Fq).symm
    let α : Fin s → Fq := fun i ↦ eFq (Fin.castLE hsq i)
    have hα : Function.Injective α := eFq.injective.comp (Fin.castLE_injective hsq)
    let Φ : Fq → (Fin s → ZMod p) := fun ξ i ↦ thueMorse B (f.eval (ξ + α i))
    have hcard_lt : Fintype.card Fq < Fintype.card (Fin s → ZMod p) := by
      rw [card_fq_eq_pow B, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact Nat.pow_lt_pow_right hp_prime.one_lt hrs
    have hnot_surj : ¬ Function.Surjective Φ :=
      fun hsurj ↦ (Fintype.card_le_of_surjective Φ hsurj).not_gt hcard_lt
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨c, hc⟩ := hnot_surj
    refine ⟨α, hα, c, Finset.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦ ?_⟩
    exact hc ξ (funext fun i ↦ (mem_patternSet B f α c ξ).mp hξ i)
  · have hsr : s ≤ r := Nat.le_of_not_lt hrs
    let S := Finset.Icc 1 d
    have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd1⟩⟩
    let M : ℕ := S.sup' hS fun j ↦ digitSum p j - 1
    obtain ⟨jstar, hjstar_mem, hjstar_eq⟩ := Finset.exists_mem_eq_sup' hS fun j ↦ digitSum p j - 1
    have hjstar := Finset.mem_Icc.mp hjstar_mem
    let a_val : ℕ := M / (p - 1)
    let b_val : ℕ := M % (p - 1)
    have hb_lt : b_val < p - 1 := Nat.mod_lt M (Nat.sub_pos_of_lt hp_prime.one_lt)
    have hM_eq : a_val * (p - 1) + (b_val + 1) = digitSum p jstar := by
      have hpos : 1 ≤ digitSum p jstar := digitSum_pos_of_pos hjstar.1
      have hdiv : a_val * (p - 1) + b_val = M := by
        simpa [a_val, b_val] using Nat.div_add_mod' M (p - 1)
      omega
    have hbox_le : (b_val + 2) * p ^ a_val ≤ d + 1 := by
      have h1 := box_card_le_succ_of_le_digitSum hp_prime.one_lt hb_lt hM_eq.le
      omega
    have ha_lt : a_val + 1 ≤ r := by
      have hpow : a_val + 1 < 2 * p ^ a_val := by
        have h2a : a_val + 1 ≤ 2 ^ a_val := by
          induction a_val with
          | zero => decide
          | succ k ihk =>
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            calc k + 1 + 1 ≤ 2 ^ k + 1 := by omega
              _ ≤ 2 ^ k + 2 ^ k := by omega
              _ = 2 ^ (k + 1) := by ring
        have hp2 : 2 ^ a_val ≤ p ^ a_val := Nat.pow_le_pow_left hp_prime.two_le a_val
        nlinarith
      have hb2 : 2 * p ^ a_val ≤ (b_val + 2) * p ^ a_val :=
        Nat.mul_le_mul_right (p ^ a_val) (by omega)
      omega
    let Box := Fin (b_val + 2) × (Fin a_val → Fin p)
    let m : ℕ := Fintype.card Box
    have hm_eq : m = (b_val + 2) * p ^ a_val := by
      simp [m, Box]
    have hm_le_s : m ≤ s := by omega
    have hm_le_q : m ≤ Fintype.card Fq := hm_le_s.trans hsq
    let α₀ : Box → Fq := fun x ↦
      algebraMap (ZMod p) Fq (x.1.1 : ZMod p) * B ⟨0, by omega⟩ +
        ∑ t : Fin a_val, algebraMap (ZMod p) Fq ((x.2 t).1 : ZMod p) * B ⟨t.1 + 1, by omega⟩
    have hα₀_inj : Function.Injective α₀ := by
      have hrepr0 : ∀ z : Box, B.equivFun (α₀ z) ⟨0, by omega⟩ = (z.1.1 : ZMod p) := fun z ↦ by
        simp only [α₀, ← Algebra.smul_def, map_add, map_sum, LinearEquiv.map_smul,
          Module.Basis.equivFun_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ↓reduceIte, mul_one]
        have hsum0 : ∑ t : Fin a_val,
            ((z.2 t).1 : ZMod p) * (if (⟨t.1 + 1, by omega⟩ : Fin r) = ⟨0, by omega⟩
              then (1 : ZMod p) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by
            have h0 : (⟨t.1 + 1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h
              simp at this
            simp [h0]
        rw [hsum0, add_zero]
      have hrepr_t : ∀ (z : Box) (t₀ : Fin a_val),
          B.equivFun (α₀ z) ⟨t₀.1 + 1, by omega⟩ = ((z.2 t₀).1 : ZMod p) := fun z t₀ ↦ by
        simp only [α₀, ← Algebra.smul_def, map_add, map_sum, LinearEquiv.map_smul,
          Module.Basis.equivFun_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        have h0 : (⟨0, by omega⟩ : Fin r) ≠ ⟨t₀.1 + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h
          simp at this
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), mul_zero, zero_add,
          Finset.sum_eq_single t₀]
        · simp
        · intro t _ htt₀
          have hne : (⟨t.1 + 1, by omega⟩ : Fin r) ≠ ⟨t₀.1 + 1, by omega⟩ := fun h ↦
            htt₀ (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          simp [hne]
        · simp
      intro x y hxy
      have hcast0 : (x.1.1 : ZMod p) = (y.1.1 : ZMod p) := by
        rw [← hrepr0 x, ← hrepr0 y, hxy]
      have hx0 : x.1 = y.1 := Fin.ext <| by
        have h1 := congrArg ZMod.val hcast0
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
      have hx2 : x.2 = y.2 := funext fun t₀ ↦ by
        have hcastt : ((x.2 t₀).1 : ZMod p) = ((y.2 t₀).1 : ZMod p) := by
          rw [← hrepr_t x t₀, ← hrepr_t y t₀, hxy]
        exact Fin.ext <| by
          have h1 := congrArg ZMod.val hcastt
          rwa [ZMod.val_natCast_of_lt (x.2 t₀).2, ZMod.val_natCast_of_lt (y.2 t₀).2] at h1
      exact Prod.ext hx0 hx2
    let eBox : Box ≃ Fin m := Fintype.equivFinOfCardEq rfl
    let img : Finset Fq := Finset.univ.image α₀
    have himg_card : img.card = m := by
      rw [Finset.card_image_of_injective _ hα₀_inj, Finset.card_univ]
    let compSet : Finset Fq := Finset.univ \ img
    have hcomp_card : Fintype.card compSet = Fintype.card Fq - m := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, himg_card]
    have hs_sub_le : s - m ≤ Fintype.card compSet := by omega
    let eComp : Fin (Fintype.card compSet) ≃ compSet := (Fintype.equivFin compSet).symm
    let α : Fin s → Fq := fun k ↦
      if hk : k.1 < m then α₀ (eBox.symm ⟨k.1, hk⟩)
      else (eComp (Fin.castLE hs_sub_le ⟨k.1 - m, by omega⟩)).1
    have hα_inj : Function.Injective α := by
      intro i j hij
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [α, hi, hj, ↓reduceDIte] at hij
        have hbox := eBox.symm.injective (hα₀_inj hij)
        exact Fin.ext (by simpa using congrArg Fin.val hbox)
      · simp only [α, hi, hj, ↓reduceDIte] at hij
        exfalso
        have hmem_img : α₀ (eBox.symm ⟨i.1, hi⟩) ∈ img :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hnot_img :
            (eComp (Fin.castLE hs_sub_le ⟨j.1 - m, by omega⟩)).1 ∉ img :=
          (Finset.mem_sdiff.mp
            (eComp (Fin.castLE hs_sub_le ⟨j.1 - m, by omega⟩)).2).2
        exact hnot_img (hij ▸ hmem_img)
      · simp only [α, hi, hj, ↓reduceDIte] at hij
        exfalso
        have hmem_img : α₀ (eBox.symm ⟨j.1, hj⟩) ∈ img :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hnot_img :
            (eComp (Fin.castLE hs_sub_le ⟨i.1 - m, by omega⟩)).1 ∉ img :=
          (Finset.mem_sdiff.mp
            (eComp (Fin.castLE hs_sub_le ⟨i.1 - m, by omega⟩)).2).2
        exact hnot_img (hij.symm ▸ hmem_img)
      · simp only [α, hi, hj, ↓reduceDIte] at hij
        have hc := eComp.injective (Subtype.ext hij)
        have hval := congrArg Fin.val (Fin.castLE_injective hs_sub_le hc)
        exact Fin.ext (by have h := hval; dsimp at h; omega)
    let w : Box → ZMod p := fun x ↦
      (-1 : ZMod p) ^ x.1.1 * ((b_val + 1).choose x.1.1 : ZMod p)
    let a : Fin s → ZMod p := fun k ↦
      if hk : k.1 < m then w (eBox.symm ⟨k.1, hk⟩) else 0
    have ha_ne : a ≠ 0 := by
      let x₀ : Box := (0, fun _ ↦ 0)
      let k₀ : Fin s := Fin.castLE hm_le_s (eBox x₀)
      have hk₀ : k₀.1 < m := (eBox x₀).2
      have hk₀_eq : (⟨k₀.1, hk₀⟩ : Fin m) = eBox x₀ := Fin.ext rfl
      have ha_k₀ : a k₀ = 1 := by
        simp only [a, hk₀, ↓reduceDIte, hk₀_eq, eBox.symm_apply_apply]
        simp [w, x₀]
      intro ha0
      have h0 : a k₀ = 0 := congrFun ha0 k₀
      rw [ha_k₀] at h0
      exact one_ne_zero h0
    have hvanish : ∀ ξ : Fq,
        ∑ k : Fin s, algebraMap (ZMod p) Fq (a k) * (f.eval (ξ + α k) - f.eval (α k)) = 0 :=
      fun ξ ↦ by
        have hre : ∑ k : Fin s,
              algebraMap (ZMod p) Fq (a k) * (f.eval (ξ + α k) - f.eval (α k)) =
            ∑ x : Box, algebraMap (ZMod p) Fq (w x) * (f.eval (ξ + α₀ x) - f.eval (α₀ x)) := by
          have hsub : ∀ k : Fin s, k.1 ≥ m →
              algebraMap (ZMod p) Fq (a k) * (f.eval (ξ + α k) - f.eval (α k)) = 0 :=
            fun k hk ↦ by simp [a, not_lt.mpr hk]
          rw [← Finset.sum_filter_of_ne (p := fun k : Fin s ↦ k.1 < m)
            (fun k _ hne ↦ by_contra fun hnot ↦ hne (hsub k (not_lt.mp hnot)))]
          refine Finset.sum_nbij'
            (fun k ↦ if hk : k.1 < m then eBox.symm ⟨k.1, hk⟩ else (0, fun _ ↦ 0))
            (fun x ↦ Fin.castLE hm_le_s (eBox x))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eBox x).2⟩)
            (fun k hk ↦ by
              have hkm : k.1 < m := (Finset.mem_filter.mp hk).2
              simp only [hkm, ↓reduceDIte]
              exact Fin.ext (by simp))
            (fun x _ ↦ by
              have hx : (Fin.castLE hm_le_s (eBox x)).1 < m := (eBox x).2
              simp only [hx, ↓reduceDIte,
                show (⟨(Fin.castLE hm_le_s (eBox x)).1, hx⟩ : Fin m) = eBox x from Fin.ext rfl,
                eBox.symm_apply_apply])
            (fun k hk ↦ by
              have hkm : k.1 < m := (Finset.mem_filter.mp hk).2
              simp [a, α, hkm])
        rw [hre]
        exact sum_box_eval_sub_eq_zero B hd1 f hf_deg.le M
          (fun j hj ↦ Finset.le_sup' (fun j ↦ digitSum p j - 1) hj) ha_lt ξ
    have hconst : ∀ ξ : Fq,
        ∑ k : Fin s, a k * thueMorse B (f.eval (ξ + α k)) =
          ∑ k : Fin s, a k * thueMorse B (f.eval (α k)) := fun ξ ↦ by
      have hthue := congrArg (thueMorse B) (hvanish ξ)
      rw [thueMorse_zero, thueMorse_sum] at hthue
      have hterm : ∑ k : Fin s, thueMorse B
            (algebraMap (ZMod p) Fq (a k) * (f.eval (ξ + α k) - f.eval (α k))) =
          ∑ k : Fin s, a k * thueMorse B (f.eval (ξ + α k)) -
            ∑ k : Fin s, a k * thueMorse B (f.eval (α k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Algebra.smul_def, thueMorse_smul, thueMorse_sub, mul_sub]
      rw [hterm, sub_eq_zero] at hthue
      exact hthue
    exact ⟨α, hα_inj, exists_patternSet_eq_empty_of_sum_mul_thueMorse_eq_const B f α a ha_ne _
      hconst⟩

end TheoremArbPart2

section TheoremArbPart3AndDichotomy

/-- Universal emptiness for large pattern length: for any `f : Fq[X]` of degree `d`, strict
`d * r < s`, and any `α : Fin s → Fq` (generalizing the source hypotheses `1 ≤ d < q`,
`Nat.Coprime d q`, `s ≤ q`, and `Function.Injective α`), there exists `c : Fin s → ZMod p` such
that `patternSet B f α c = ∅`. -/
theorem exists_patternSet_eq_empty_of_natDegree_mul_finrank_lt {p r s d : ℕ} [Fact p.Prime]
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X]) (hf : f.natDegree = d)
    (hdrs : d * r < s) {α : Fin s → Fq} :
    ∃ c : Fin s → ZMod p, patternSet B f α c = ∅ := by
  let v : Fin s → (Fin d × Fin r → ZMod p) := fun i (j, t) ↦
    B.repr (dualBasisSum B * (f.comp (X + C (α i))).coeff (j.1 + 1)) t
  have hnot_li : ¬ LinearIndependent (ZMod p) v := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨a, ha_sum, i₀, hi₀⟩ := hnot_li
  have ha_ne : a ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 i₀)
  have hrel : ∀ (j : Fin d) (t : Fin r), ∑ i : Fin s, a i * v i (j, t) = 0 := fun j t ↦ by
    have hpt := congrFun ha_sum (j, t)
    simpa [Finset.sum_apply, smul_eq_mul] using hpt
  have hconst : ∀ ξ : Fq,
      ∑ i : Fin s, a i * thueMorse B (f.eval (ξ + α i)) =
        ∑ i : Fin s, a i * thueMorse B (f.eval (α i)) := fun ξ ↦ by
    have hdiff : ∀ i : Fin s,
        thueMorse B (f.eval (ξ + α i)) - thueMorse B (f.eval (α i)) =
          ∑ j : Fin d, ∑ t : Fin r,
            v i (j, t) * Algebra.trace (ZMod p) Fq (B t * ξ ^ (j.1 + 1)) := fun i ↦ by
      let P : Fq[X] := f.comp (X + C (α i))
      have hP_deg : P.natDegree = d := by
        simp [P, Polynomial.natDegree_comp, hf]
      have hP_eval : P.eval ξ - P.coeff 0 =
          ∑ j : Fin d, P.coeff (j.1 + 1) * ξ ^ (j.1 + 1) := by
        rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < d + 1),
          Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right,
          Fin.sum_univ_eq_sum_range (fun j ↦ P.coeff (j + 1) * ξ ^ (j + 1)) d]
      have hfx : f.eval (ξ + α i) - f.eval (α i) =
          ∑ j : Fin d, P.coeff (j.1 + 1) * ξ ^ (j.1 + 1) := by
        rw [← hP_eval, P.coeff_zero_eq_eval_zero]
        simp [P]
      rw [← thueMorse_sub, hfx, thueMorse_eq_trace_dualBasisSum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdecomp : dualBasisSum B * P.coeff (j.1 + 1) =
          ∑ t : Fin r, v i (j, t) • B t := by
        simp [v, P]
      rw [mul_left_comm, ← mul_assoc, mul_comm (P.coeff (j.1 + 1)) (dualBasisSum B), hdecomp,
        Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
    have hsum0 : ∑ i : Fin s, a i *
        (thueMorse B (f.eval (ξ + α i)) - thueMorse B (f.eval (α i))) = 0 := by
      simp_rw [hdiff, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hpull :
          ∑ i : Fin s, a i * (v i (j, t) * Algebra.trace (ZMod p) Fq (B t * ξ ^ (j.1 + 1))) =
            (∑ i : Fin s, a i * v i (j, t)) *
              Algebra.trace (ZMod p) Fq (B t * ξ ^ (j.1 + 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hpull, hrel j t, zero_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hsum0
    exact hsum0
  exact exists_patternSet_eq_empty_of_sum_mul_thueMorse_eq_const B f α a ha_ne _ hconst

/-- Dichotomy for `1 ≤ d < p`: for `f₀ : (ZMod p)[X]` of degree `d` with `1 ≤ d < p`
(automatically giving `d < q`), the Weil bound holds for all `1 ≤ s ≤ d`, while for `d < s ≤ q`
some injective `α : Fin s → Fq` and pattern `c : Fin s → ZMod p` yield an empty pattern set. -/
theorem dichotomy_card_patternSet_of_natDegree_lt_prime {p r d : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (hd1 : 1 ≤ d) (hdp : d < p)
    (f₀ : (ZMod p)[X]) (hf₀ : f₀.natDegree = d) :
    (∀ {s : ℕ}, 1 ≤ s → s ≤ d → ∀ {α : Fin s → Fq}, Function.Injective α →
        ∀ (c : Fin s → ZMod p),
      |(patternSet B (f₀.map (algebraMap (ZMod p) Fq)) α c).card -
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
        ((d : ℝ) - 1) * Real.sqrt (Fintype.card Fq)) ∧
    (∀ {s : ℕ}, d < s → s ≤ Fintype.card Fq →
      ∃ α : Fin s → Fq, Function.Injective α ∧
        ∃ c : Fin s → ZMod p, patternSet B (f₀.map (algebraMap (ZMod p) Fq)) α c = ∅) := by
  have hp_prime : p.Prime := Fact.out
  have hndvd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd1 hdp
  have hdcop_p : Nat.Coprime d p := (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
  have hdcop : Nat.Coprime d (Fintype.card Fq) := by
    rw [card_fq_eq_pow B]
    exact hdcop_p.pow_right r
  have hf_deg : (f₀.map (algebraMap (ZMod p) Fq)).natDegree = d := by
    simp [hf₀]
  refine ⟨fun {s} hs1 hsd {α} hα c ↦ ?_, fun {s} hds hsq ↦ ?_⟩
  · exact abs_card_patternSet_sub_le_of_coprime B hd1 hdcop _ hf_deg hs1
      (by rwa [Nat.mod_eq_of_lt hdp]) hα c
  · exact exists_patternSet_eq_empty_of_natDegree_lt_s B hd1 f₀ hf₀ hds hsq

end TheoremArbPart3AndDichotomy

section NormalityLimits

/-- Uniform `ε`-convergence for $r$-normality: for fixed `p`, `d` with `1 ≤ d` and `¬ p ∣ d`,
`1 ≤ s ≤ d % p`, and `f₀ : (ZMod p)[X]` of degree `d`, the ratio
`|T(c, A, f₀)| / p^(r - s)` converges uniformly to `1` as `r → ∞`. -/
theorem eventually_abs_card_patternSet_div_sub_one_lt_r {p s d : ℕ} [Fact p.Prime]
    (hd1 : 1 ≤ d) (hndvd : ¬ p ∣ d) (hs1 : 1 ≤ s) (hsd : s ≤ d % p)
    (f₀ : (ZMod p)[X]) (hf₀ : f₀.natDegree = d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in Filter.atTop,
      ∀ {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
        (B : Module.Basis (Fin r) (ZMod p) Fq) {α : Fin s → Fq},
        Function.Injective α → ∀ c : Fin s → ZMod p,
          |((patternSet B (f₀.map (algebraMap (ZMod p) Fq)) α c).card : ℝ) /
              (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| < ε := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hp1_r : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have hsqrt_gt1 : 1 < Real.sqrt p := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    exact hp1_r
  have hinv_lt1 : (Real.sqrt p)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
  have hpow_lim : Filter.Tendsto (fun r : ℕ ↦ ((d : ℝ) - 1) * (p : ℝ) ^ s * ((Real.sqrt p)⁻¹) ^ r)
      Filter.atTop (nhds 0) := by
    have h0 :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.sqrt_nonneg p)) hinv_lt1
    simpa using (tendsto_const_nhds (x := ((d : ℝ) - 1) * (p : ℝ) ^ s)).mul h0
  have hev_err : ∀ᶠ r : ℕ in Filter.atTop,
      ((d : ℝ) - 1) * (p : ℝ) ^ s * ((Real.sqrt p)⁻¹) ^ r < ε :=
    hpow_lim.eventually (gt_mem_nhds hε)
  filter_upwards [hev_err] with r herr
  intro Fq _ _ _ B α hα c
  have hcard : Fintype.card Fq = p ^ r := card_fq_eq_pow B
  have hdcop_p : Nat.Coprime d p := (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
  have hdcop : Nat.Coprime d (Fintype.card Fq) := hcard ▸ hdcop_p.pow_right r
  have hf_deg : (f₀.map (algebraMap (ZMod p) Fq)).natDegree = d := by
    simp [hf₀]
  have hbound := abs_card_patternSet_sub_le_of_coprime B hd1 hdcop _ hf_deg hs1 hsd hα c
  have hprs_pos : (0 : ℝ) < (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := zpow_pos hp_pos_r _
  have hdiv_eq :
      |((patternSet B (f₀.map (algebraMap (ZMod p) Fq)) α c).card : ℝ) /
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| =
        |(patternSet B (f₀.map (algebraMap (ZMod p) Fq)) α c).card -
            (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| /
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by
    rw [← div_self hprs_pos.ne', ← sub_div, abs_div, abs_of_pos hprs_pos]
  have hsqrt_pow : Real.sqrt ((p : ℝ) ^ r) = (Real.sqrt p) ^ r :=
    sqrt_pow (p : ℝ) (Nat.cast_nonneg p) r
  have hrhs_eq :
      ((d : ℝ) - 1) * Real.sqrt (Fintype.card Fq) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) =
        ((d : ℝ) - 1) * (p : ℝ) ^ s * ((Real.sqrt p)⁻¹) ^ r := by
    rw [hcard, Nat.cast_pow, hsqrt_pow, zpow_sub₀ hp_pos_r.ne',
      zpow_natCast, zpow_natCast]
    have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
    have hp_r : (p : ℝ) ^ r = (Real.sqrt p) ^ r * (Real.sqrt p) ^ r := by
      rw [← mul_pow, hsq]
    have hsr_ne : (Real.sqrt p) ^ r ≠ 0 := pow_ne_zero r (by positivity)
    rw [div_div_eq_mul_div, hp_r, inv_pow]
    field_simp [hsr_ne]
  rw [hdiv_eq]
  exact (div_le_div_of_nonneg_right hbound hprs_pos.le).trans_lt (hrhs_eq ▸ herr)

/-- $r$-normality for polynomials over `ZMod p`: for fixed `p`, `d` with `1 ≤ d` and `¬ p ∣ d`,
`1 ≤ s ≤ d % p`, and `f₀ : (ZMod p)[X]` of degree `d`, as `r n → ∞`,
`|(patternSet (B n) ...).card| / p ^ (r n - s) → 1`. -/
theorem tendsto_card_patternSet_div_atTop_r {p s d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d)
    (hndvd : ¬ p ∣ d) (hs1 : 1 ≤ s) (hsd : s ≤ d % p) (f₀ : (ZMod p)[X])
    (hf₀ : f₀.natDegree = d) (r : ℕ → ℕ) (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (Fq : ℕ → Type*) [∀ n, Field (Fq n)] [∀ n, Fintype (Fq n)]
    [∀ n, Algebra (ZMod p) (Fq n)] (B : ∀ n, Module.Basis (Fin (r n)) (ZMod p) (Fq n))
    (α : ∀ n, Fin s → Fq n) (hα : ∀ᶠ n in Filter.atTop, Function.Injective (α n))
    (c : ℕ → Fin s → ZMod p) :
    Filter.Tendsto (fun n ↦
      ((patternSet (B n) (f₀.map (algebraMap (ZMod p) (Fq n))) (α n) (c n)).card : ℝ) /
        (p : ℝ) ^ (((r n : ℕ) : ℤ) - (s : ℤ)))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := hr.eventually (eventually_abs_card_patternSet_div_sub_one_lt_r hd1 hndvd hs1 hsd f₀
    hf₀ hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and hα)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hbound, hinj⟩ := hN n hn
  simpa [Real.dist_eq] using hbound (B n) hinj (c n)

/-- Uniform `ε`-convergence for $p$-normality: for fixed `r, s, d` with
`1 ≤ s ≤ min d ((r - 1) / 2)` and `f₀ : ℤ[X]` of degree `d`, the ratio
`|T(c, A, f₀ mod p)| / p^(r - s)` converges uniformly to `1` as `p → ∞`. -/
theorem eventually_abs_card_patternSet_div_sub_one_lt_p {r s d : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hsr : s ≤ (r - 1) / 2) (f₀ : ℤ[X]) (hf₀ : f₀.natDegree = d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in Filter.atTop,
      ∀ [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
        (B : Module.Basis (Fin r) (ZMod p) Fq) {α : Fin s → Fq},
        Function.Injective α → ∀ c : Fin s → ZMod p,
          |((patternSet B (f₀.map (Int.castRingHom Fq)) α c).card : ℝ) /
              (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| < ε := by
  have hd1 : 1 ≤ d := hs1.trans hsd
  have h2sr : 2 * s ≤ r - 1 := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hsr
    omega
  have hr3 : 3 ≤ r := by omega
  have hr_exp : r + 1 ≤ 2 * (r - s) := by omega
  have hlim : Filter.Tendsto (fun p : ℕ ↦ ((d : ℝ) - 1) * (Real.sqrt p)⁻¹)
      Filter.atTop (nhds 0) := by
    have hsqrt_top : Filter.Tendsto (fun p : ℕ ↦ Real.sqrt p) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv0 : Filter.Tendsto (fun p : ℕ ↦ (Real.sqrt p)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_top
    simpa using (tendsto_const_nhds (x := ((d : ℝ) - 1))).mul hinv0
  have hev_err : ∀ᶠ p : ℕ in Filter.atTop, ((d : ℝ) - 1) * (Real.sqrt p)⁻¹ < ε :=
    hlim.eventually (gt_mem_nhds hε)
  have hev_dp : ∀ᶠ p : ℕ in Filter.atTop, d < p :=
    Filter.eventually_atTop.mpr ⟨d + 1, fun _ h ↦ h⟩
  have hev_lc : ∀ᶠ p : ℕ in Filter.atTop, f₀.leadingCoeff.natAbs < p :=
    Filter.eventually_atTop.mpr ⟨f₀.leadingCoeff.natAbs + 1, fun _ h ↦ h⟩
  filter_upwards [hev_err, hev_dp, hev_lc] with p herr hdp hlc
  intro _ Fq _ _ _ B α hα c
  have hp_prime : p.Prime := Fact.out
  have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  have hf_ne : f₀ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hlead_ne_z : f₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hlead_ndvd : ¬ (p : ℤ) ∣ f₀.leadingCoeff := by
    intro hdvd
    have hdvd_abs : p ∣ f₀.leadingCoeff.natAbs := Int.natCast_dvd.mp hdvd
    have hpos_abs : 0 < f₀.leadingCoeff.natAbs := Int.natAbs_pos.mpr hlead_ne_z
    exact absurd (Nat.le_of_dvd hpos_abs hdvd_abs) (not_le_of_gt hlc)
  have hlead_ne_fq : (Int.castRingHom Fq) f₀.leadingCoeff ≠ 0 := by
    intro h0
    have hcast0 : ((f₀.leadingCoeff : ℤ) : Fq) = 0 := h0
    exact hlead_ndvd ((CharP.intCast_eq_zero_iff Fq p _).mp hcast0)
  have hf_deg : (f₀.map (Int.castRingHom Fq)).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlead_ne_fq, hf₀]
  have hcard : Fintype.card Fq = p ^ r := card_fq_eq_pow B
  have hndvd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd1 hdp
  have hdcop_p : Nat.Coprime d p := (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
  have hdcop : Nat.Coprime d (Fintype.card Fq) := hcard ▸ hdcop_p.pow_right r
  have hsd_mod : s ≤ d % p := by
    rw [Nat.mod_eq_of_lt hdp]
    exact hsd
  have hbound := abs_card_patternSet_sub_le_of_coprime B hd1 hdcop _ hf_deg hs1 hsd_mod hα c
  have hprs_pos : (0 : ℝ) < (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := zpow_pos hp_pos_r _
  have hdiv_eq :
      |((patternSet B (f₀.map (Int.castRingHom Fq)) α c).card : ℝ) /
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| =
        |(patternSet B (f₀.map (Int.castRingHom Fq)) α c).card -
            (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| /
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by
    rw [← div_self hprs_pos.ne', ← sub_div, abs_div, abs_of_pos hprs_pos]
  have hsqrt_pow : Real.sqrt ((p : ℝ) ^ r) = (Real.sqrt p) ^ r :=
    sqrt_pow (p : ℝ) (Nat.cast_nonneg p) r
  have hsqrt_le : Real.sqrt (Fintype.card Fq) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) ≤
      (Real.sqrt p)⁻¹ := by
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos_r
    have hsqrt_ge1 : 1 ≤ Real.sqrt p := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hp_prime.one_lt.le)
    rw [hcard, Nat.cast_pow, hsqrt_pow,
      show ((r : ℤ) - (s : ℤ)) = ((r - s : ℕ) : ℤ) by omega, zpow_natCast]
    have hprs_sqrt : (p : ℝ) ^ (r - s) = (Real.sqrt p) ^ (2 * (r - s)) := by
      rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [hprs_sqrt, ← one_div, div_le_div_iff₀ (pow_pos hsqrt_pos _) hsqrt_pos, one_mul,
      ← pow_succ]
    exact pow_le_pow_right₀ hsqrt_ge1 hr_exp
  have hmul_le :
      ((d : ℝ) - 1) * Real.sqrt (Fintype.card Fq) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) ≤
        ((d : ℝ) - 1) * (Real.sqrt p)⁻¹ := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsqrt_le (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      linarith)
  rw [hdiv_eq]
  exact ((div_le_div_of_nonneg_right hbound hprs_pos.le).trans hmul_le).trans_lt herr

/-- $p$-normality for integer polynomials: for fixed `r, s, d` with `1 ≤ s ≤ min d ((r - 1) / 2)`
and `f₀ : ℤ[X]` of degree `d`, reducing modulo `p n` as `p n → ∞` yields
`|(patternSet (B n) ...).card| / (p n) ^ (r - s) → 1`. -/
theorem tendsto_card_patternSet_div_atTop_p {r s d : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hsr : s ≤ (r - 1) / 2) (f₀ : ℤ[X]) (hf₀ : f₀.natDegree = d) (p : ℕ → ℕ)
    [∀ n, Fact (p n).Prime] (hp : Filter.Tendsto p Filter.atTop Filter.atTop)
    (Fq : ℕ → Type*) [∀ n, Field (Fq n)] [∀ n, Fintype (Fq n)]
    [∀ n, Algebra (ZMod (p n)) (Fq n)] (B : ∀ n, Module.Basis (Fin r) (ZMod (p n)) (Fq n))
    (α : ∀ n, Fin s → Fq n) (hα : ∀ᶠ n in Filter.atTop, Function.Injective (α n))
    (c : ∀ n, Fin s → ZMod (p n)) :
    Filter.Tendsto (fun n ↦
      ((patternSet (B n) (f₀.map (Int.castRingHom (Fq n))) (α n) (c n)).card : ℝ) /
        ((p n : ℝ) ^ ((r : ℤ) - (s : ℤ))))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev :=
    hp.eventually (eventually_abs_card_patternSet_div_sub_one_lt_p hs1 hsd hsr f₀ hf₀ hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and hα)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hbound, hinj⟩ := hN n hn
  simpa [Real.dist_eq] using hbound (B n) hinj (c n)

end NormalityLimits

section Section7Counterexample

/-- On polynomials of the form `f(X) = δ⁻¹ (g(X)^p - g(X) + c₀)`,
`thueMorse B (f.eval (ξ + α i₀))` equals the constant `Algebra.trace (ZMod p) Fq c₀` for all
`ξ : Fq`. -/
theorem thueMorse_eval_eq_trace_of_eq_inv_mul_pow_sub {p r s : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (g : Fq[X]) (c₀ : Fq) {f : Fq[X]}
    (hf : f = C (dualBasisSum B)⁻¹ * (g ^ p - g + C c₀)) (α : Fin s → Fq) (i₀ : Fin s)
    (ξ : Fq) :
    thueMorse B (f.eval (ξ + α i₀)) = Algebra.trace (ZMod p) Fq c₀ := by
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  rw [thueMorse_eq_trace_dualBasisSum, hf]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow]
  rw [← mul_assoc, mul_inv_cancel₀ (dualBasisSum_ne_zero B), one_mul]
  rw [map_add, map_sub, trace_zmod_pow_char p (g.eval (ξ + α i₀)), sub_self, zero_add]

/-- Any pattern `c : Fin s → ZMod p` with `c i₀ ≠ Algebra.trace (ZMod p) Fq c₀` is never
attained by `f(X) = δ⁻¹ (g(X)^p - g(X) + c₀)`. -/
theorem patternSet_eq_empty_of_eq_inv_mul_pow_sub {p r s : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (g : Fq[X]) (c₀ : Fq) {f : Fq[X]}
    (hf : f = C (dualBasisSum B)⁻¹ * (g ^ p - g + C c₀)) (α : Fin s → Fq) {c : Fin s → ZMod p}
    (i₀ : Fin s) (hc : c i₀ ≠ Algebra.trace (ZMod p) Fq c₀) :
    patternSet B f α c = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦ ?_
  have hval := (mem_patternSet B f α c ξ).mp hξ i₀
  rw [thueMorse_eval_eq_trace_of_eq_inv_mul_pow_sub B g c₀ hf α i₀ ξ] at hval
  exact hc hval.symm

/-- For any `1 ≤ s` and `f = δ⁻¹ (g^p - g + c₀)`, some pattern `c : Fin s → ZMod p` has
`patternSet B f α c = ∅`. -/
theorem exists_patternSet_eq_empty_of_eq_inv_mul_pow_sub {p r s : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (hs : 1 ≤ s) (g : Fq[X]) (c₀ : Fq) {f : Fq[X]}
    (hf : f = C (dualBasisSum B)⁻¹ * (g ^ p - g + C c₀)) (α : Fin s → Fq) :
    ∃ c : Fin s → ZMod p, patternSet B f α c = ∅ := by
  let i₀ : Fin s := ⟨0, hs⟩
  refine ⟨fun _ ↦ Algebra.trace (ZMod p) Fq c₀ + 1,
    patternSet_eq_empty_of_eq_inv_mul_pow_sub B g c₀ hf α i₀ ?_⟩
  simp

/-- Concrete non-coprime witness over `GaloisField 2 4` (`p = 2, r = 4, q = 16, d = 2, s = 1`):
for any basis `B` and `α : Fin 1 → GaloisField 2 4`, `f = C (dualBasisSum B)⁻¹ * (X ^ 2 - X)` has
degree `2`, empty pattern set for `![1]`, and `|(patternSet B f α ![1]).card - 8| = 8 > 4`. -/
theorem counterexample_coprime_galoisField_2_4 :
    let Fq := GaloisField 2 4
    let _ : Fintype Fq := Fintype.ofFinite Fq
    ∀ (B : Module.Basis (Fin 4) (ZMod 2) Fq) (α : Fin 1 → Fq),
      let f : Fq[X] := C (dualBasisSum B)⁻¹ * (X ^ 2 - X)
      f.natDegree = 2 ∧ Function.Injective α ∧ (patternSet B f α ![1]).card = 0 ∧
        ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card Fq) <
          |(patternSet B f α ![1]).card - (2 : ℝ) ^ ((4 : ℤ) - (1 : ℤ))| := by
  intro Fq _ B α f
  have hcard : Fintype.card Fq = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    norm_num
  have hinv_ne : (dualBasisSum B)⁻¹ ≠ 0 := inv_ne_zero (dualBasisSum_ne_zero B)
  have hdeg : f.natDegree = 2 := by
    rw [show f = C (dualBasisSum B)⁻¹ * (X ^ 2 - X) from rfl, natDegree_C_mul hinv_ne]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · simp
  have hf_form : f = C (dualBasisSum B)⁻¹ * (X ^ 2 - X + C (0 : Fq)) := by
    simp [f]
  have hempty : patternSet B f α ![1] = ∅ :=
    patternSet_eq_empty_of_eq_inv_mul_pow_sub B X 0 hf_form α 0 (by simp)
  have hcard0 : (patternSet B f α ![1]).card = 0 := by simp [hempty]
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hdeg, fun i j _ ↦ Subsingleton.elim i j, hcard0, ?_⟩
  rw [hdeg, hcard0, hcard]
  norm_num [hsqrt16]

/-- Inhabited witness version of `counterexample_coprime_galoisField_2_4` over
`GaloisField 2 4`. -/
theorem exists_counterexample_coprime_galoisField_2_4 :
    let Fq := GaloisField 2 4
    let _ : Fintype Fq := Fintype.ofFinite Fq
    ∃ (B : Module.Basis (Fin 4) (ZMod 2) Fq) (α : Fin 1 → Fq),
      let f : Fq[X] := C (dualBasisSum B)⁻¹ * (X ^ 2 - X)
      f.natDegree = 2 ∧ Function.Injective α ∧ (patternSet B f α ![1]).card = 0 ∧
        ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card Fq) <
          |(patternSet B f α ![1]).card - (2 : ℝ) ^ ((4 : ℤ) - (1 : ℤ))| := by
  intro Fq _
  have hfin : Module.finrank (ZMod 2) Fq = 4 := galoisField_finrank 2 4 (by decide)
  let B : Module.Basis (Fin 4) (ZMod 2) Fq :=
    (Module.finBasis (ZMod 2) Fq).reindex (finCongr hfin)
  exact ⟨B, ![0], counterexample_coprime_galoisField_2_4 B ![0]⟩

end Section7Counterexample

end Papers.arxiv_2106_12218

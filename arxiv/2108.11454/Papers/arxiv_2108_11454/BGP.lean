module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.AWPP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2108_11454.GPT
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Model of Computation in GPTs: Uniform Circuits and Definition 5 (`BGP`)

This module formalizes the circuit model of computation in Section 3.1 (`main.tex:146-173`) of
Ciarán M. Gilligan-Lee, *"Computation in a general physical setting"* (`arXiv:2108.11454`):

## Main definitions

* `Papers.arxiv_2108_11454.PolyTimeComputableReal`: rational approximation to precision
  `2^(-m)` in time polynomial in `m` (`main.tex:152, 158`).
* `Papers.arxiv_2108_11454.PolyTimeDyadicReal`: dyadic approximation to precision `2^(-m)`.
* `Papers.arxiv_2108_11454.GateSet`: finite gate set `𝒢` with polynomial-time approximable
  matrix entries (Items 1 and 4, `main.tex:149, 152`).
* `Papers.arxiv_2108_11454.UniformCircuitFamily`: polynomially sized uniform circuit family
  and efficient acceptor (`main.tex:147-161`).
* `Papers.arxiv_2108_11454.BGP`: **Definition 5** (`main.tex:166-171`).

## Main results

* `Papers.arxiv_2108_11454.polyTimeComputableReal_iff_dyadic`: exact equivalence of rational
  and dyadic polynomial-time approximability.
* `Papers.arxiv_2108_11454.abs_prod_sub_prod_le`: telescoping bound on product errors.
* `Papers.arxiv_2108_11454.mem_awpp_of_gapP_approx`: reusable cubic-amplification lifting
  theorem into `Cslib.Complexity.AWPP encBits`.
* `Papers.arxiv_2108_11454.ClosedCircuit.prob_eq_sum_paths`: exact Feynman path-sum identity
  for closed circuits in any GPT.
* `Papers.arxiv_2108_11454.computableInPolyTime_all_range` and
  `Papers.arxiv_2108_11454.computableInPolyTime_map_range`: shared range combinators for
  polynomial-time circuit and path-sum verifiers.
-/

public section

namespace Papers.arxiv_2108_11454

open Turing.MultiTapeTM Cslib.Complexity
open scoped BigOperators Matrix

/-! ### Part 1: Polynomial-time rational and dyadic approximation (`main.tex:152, 158`) -/

/-- A real number `r` is polynomial-time rationally approximable (`main.tex:152, 158`) if a
polynomial-time Turing machine, given `m` in unary (representing precision `ε = 2^(-m)` so
`log(1 / ε) = m`), outputs a rational `num m / den m` (`den m > 0`) within `2^(-m)` of `r`. -/
@[expose] def PolyTimeComputableReal (r : ℝ) : Prop :=
  ∃ (num : ℕ → ℤ) (den : ℕ → ℕ),
    ComputableInPolyTime num encUnary encIntBin ∧
    ComputableInPolyTime den encUnary encNat ∧
    (∀ m, 0 < den m) ∧
    ∀ m, |r - (num m : ℝ) / (den m : ℝ)| ≤ (1 / 2 : ℝ) ^ m

/-- A real number `r` is polynomial-time dyadically approximable if a polynomial-time Turing
machine, given `m` in unary, outputs an integer numerator `num m` with
`|r - num m / 2^m| ≤ 2^(-m)`. -/
@[expose] def PolyTimeDyadicReal (r : ℝ) : Prop :=
  ∃ num : ℕ → ℤ,
    ComputableInPolyTime num encUnary encIntBin ∧
    ∀ m, |r - (num m : ℝ) / (2 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m

/-- Every rational number is polynomial-time rationally approximable. -/
theorem PolyTimeComputableReal.of_rat (q : ℚ) : PolyTimeComputableReal (q : ℝ) := by
  refine ⟨fun _ => q.num, fun _ => q.den, ComputableInPolyTime.const q.num,
    ComputableInPolyTime.const q.den, fun _ => q.pos, fun m => ?_⟩
  rw [Rat.cast_def, sub_self, abs_zero]
  positivity

/-- Every integer is polynomial-time rationally approximable. -/
theorem PolyTimeComputableReal.of_int (z : ℤ) : PolyTimeComputableReal (z : ℝ) := by
  simpa using PolyTimeComputableReal.of_rat (z : ℚ)

/-- Helper: rounding a rational `n / q` (`q > 0`) to a dyadic `num' / 2^m` within `2^(-(m+1))`. -/
private theorem round_rat_to_dyadic_err (n : ℤ) (q m : ℕ) (hq : 0 < q) :
    let k : ℕ := (2 * n.natAbs * 2 ^ m + q) / (2 * q)
    let z : ℤ := if decide (n < 0) then -(k : ℤ) else (k : ℤ)
    |(n : ℝ) / (q : ℝ) - (z : ℝ) / (2 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  intro k z
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h2mpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2qpos : 0 < 2 * q := by omega
  have hdiv : (2 * q) * k + (2 * n.natAbs * 2 ^ m + q) % (2 * q) =
      2 * n.natAbs * 2 ^ m + q := Nat.div_add_mod _ _
  have hmod_lt : (2 * n.natAbs * 2 ^ m + q) % (2 * q) < 2 * q := Nat.mod_lt _ h2qpos
  have hdiv_r : (2 : ℝ) * (q : ℝ) * (k : ℝ) +
      (((2 * n.natAbs * 2 ^ m + q) % (2 * q) : ℕ) : ℝ) =
      2 * (n.natAbs : ℝ) * (2 : ℝ) ^ m + (q : ℝ) := by exact_mod_cast hdiv
  have hmod_r_le : (((2 * n.natAbs * 2 ^ m + q) % (2 * q) : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
    exact_mod_cast le_of_lt hmod_lt
  have hmod_r_nonneg : (0 : ℝ) ≤ (((2 * n.natAbs * 2 ^ m + q) % (2 * q) : ℕ) : ℝ) := by
    positivity
  have habs_num : |(n.natAbs : ℝ) * (2 : ℝ) ^ m - (k : ℝ) * (q : ℝ)| ≤ (q : ℝ) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have habs_abs : |(n.natAbs : ℝ) / (q : ℝ) - (k : ℝ) / (2 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    have hEq : (n.natAbs : ℝ) / (q : ℝ) - (k : ℝ) / (2 : ℝ) ^ m =
        ((n.natAbs : ℝ) * (2 : ℝ) ^ m - (k : ℝ) * (q : ℝ)) / ((q : ℝ) * (2 : ℝ) ^ m) := by
      field_simp
    rw [hEq, abs_div, abs_of_pos (mul_pos hqpos h2mpos)]
    calc |(n.natAbs : ℝ) * (2 : ℝ) ^ m - (k : ℝ) * (q : ℝ)| / ((q : ℝ) * (2 : ℝ) ^ m)
        ≤ ((q : ℝ) / 2) / ((q : ℝ) * (2 : ℝ) ^ m) :=
          div_le_div_of_nonneg_right habs_num (le_of_lt (mul_pos hqpos h2mpos))
      _ = (1 / 2 : ℝ) ^ (m + 1) := by
          rw [pow_succ, one_div, inv_pow]
          field_simp
  by_cases hneg : n < 0
  · have hcast : (n : ℝ) = -(n.natAbs : ℝ) := by
      have h1 : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      have h2 : (n.natAbs : ℝ) = -(n : ℝ) := by
        rw [← Int.cast_natCast, h1, Int.cast_neg]
      linarith
    have hz : (z : ℝ) = -(k : ℝ) := by simp [z, hneg]
    rw [hcast, hz]
    have hflip : -(n.natAbs : ℝ) / (q : ℝ) - -(k : ℝ) / (2 : ℝ) ^ m =
        -((n.natAbs : ℝ) / (q : ℝ) - (k : ℝ) / (2 : ℝ) ^ m) := by ring
    rw [hflip, abs_neg]
    exact habs_abs
  · have hcast : (n : ℝ) = (n.natAbs : ℝ) := by
      have h1 : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (not_lt.mp hneg)
      conv_lhs => rw [← h1]
      simp
    have hz : (z : ℝ) = (k : ℝ) := by simp [z, hneg]
    rw [hcast, hz]
    exact habs_abs

/-- **Rational-to-dyadic reduction**: every polynomial-time rationally approximable real number
admits a polynomial-time dyadic approximation. -/
theorem PolyTimeComputableReal.toDyadic {r : ℝ} (hr : PolyTimeComputableReal r) :
    PolyTimeDyadicReal r := by
  rcases hr with ⟨num, den, hnum, hden, hden_pos, herr⟩
  let num1 : ℕ → ℤ := fun m => num (m + 1)
  let den1 : ℕ → ℕ := fun m => den (m + 1)
  have hsucc : ComputableInPolyTime (fun m : ℕ => m + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hnum1 : ComputableInPolyTime num1 encUnary encIntBin := hnum.comp hsucc
  have hden1 : ComputableInPolyTime den1 encUnary encNat := hden.comp hsucc
  have hsign : ComputableInPolyTime (fun m => decide (num1 m < 0)) encUnary encBool :=
    ComputableInPolyTime.intBin_isNeg.comp hnum1
  have habs : ComputableInPolyTime (fun m => (num1 m).natAbs) encUnary encNat :=
    ComputableInPolyTime.intBin_natAbs.comp hnum1
  have h2m : ComputableInPolyTime (fun m : ℕ => 2 ^ m) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow
  have h2abs : ComputableInPolyTime (fun m => 2 * (num1 m).natAbs) encUnary encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod habs)
  have htop : ComputableInPolyTime (fun m => 2 * (num1 m).natAbs * 2 ^ m + den1 m)
      encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp (h2abs.prod h2m)) hden1
  have hbot : ComputableInPolyTime (fun m => 2 * den1 m) encUnary encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hden1)
  have hmag : ComputableInPolyTime
      (fun m => (2 * (num1 m).natAbs * 2 ^ m + den1 m) / (2 * den1 m)) encUnary encNat :=
    ComputableInPolyTime.binary_div' htop hbot
  refine ⟨fun m => if decide (num1 m < 0) then
      -(((2 * (num1 m).natAbs * 2 ^ m + den1 m) / (2 * den1 m) : ℕ) : ℤ)
    else (((2 * (num1 m).natAbs * 2 ^ m + den1 m) / (2 * den1 m) : ℕ) : ℤ),
    ComputableInPolyTime.intBin_signMagnitude' hsign hmag, fun m => ?_⟩
  have h1 := herr (m + 1)
  have h2 := round_rat_to_dyadic_err (num1 m) (den1 m) m (hden_pos (m + 1))
  have htri : |r - ((if decide (num1 m < 0) then
      -(((2 * (num1 m).natAbs * 2 ^ m + den1 m) / (2 * den1 m) : ℕ) : ℤ)
    else (((2 * (num1 m).natAbs * 2 ^ m + den1 m) / (2 * den1 m) : ℕ) : ℤ) : ℤ) : ℝ) /
      (2 : ℝ) ^ m| ≤
      |r - (num1 m : ℝ) / (den1 m : ℝ)| +
      |(num1 m : ℝ) / (den1 m : ℝ) - ((if decide (num1 m < 0) then
      -(((2 * (num1 m).natAbs * 2 ^ m + den1 m) / (2 * den1 m) : ℕ) : ℤ)
    else (((2 * (num1 m).natAbs * 2 ^ m + den1 m) / (2 * den1 m) : ℕ) : ℤ) : ℤ) : ℝ) /
      (2 : ℝ) ^ m| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (r - (num1 m : ℝ) / (den1 m : ℝ))
      ((num1 m : ℝ) / (den1 m : ℝ) - ((if decide (num1 m < 0) then
      -(((2 * (num1 m).natAbs * 2 ^ m + den1 m) / (2 * den1 m) : ℕ) : ℤ)
    else (((2 * (num1 m).natAbs * 2 ^ m + den1 m) / (2 * den1 m) : ℕ) : ℤ) : ℤ) : ℝ) /
      (2 : ℝ) ^ m)
  have hpow : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
    rw [pow_succ]; ring
  linarith

/-- Every polynomial-time dyadically approximable real number is polynomial-time rationally
approximable. -/
theorem PolyTimeDyadicReal.toComputable {r : ℝ} (hr : PolyTimeDyadicReal r) :
    PolyTimeComputableReal r := by
  rcases hr with ⟨num, hnum, herr⟩
  refine ⟨num, fun m => 2 ^ m, hnum, ComputableInPolyTime.binary_two_pow,
    fun m => by positivity, fun m => by simpa using herr m⟩

/-- Equivalence of polynomial-time rational and dyadic approximability. -/
theorem polyTimeComputableReal_iff_dyadic (r : ℝ) :
    PolyTimeComputableReal r ↔ PolyTimeDyadicReal r :=
  ⟨PolyTimeComputableReal.toDyadic, PolyTimeDyadicReal.toComputable⟩

/-- Combining finitely many polynomial-time dyadic approximators indexed by `Fin K` into a
single polynomial-time approximator on `ℕ × ℕ` (vanishing for indices `≥ K`). -/
theorem polyTimeDyadic_of_fin_table {K : ℕ} (f : Fin K → ℝ)
    (hf : ∀ k : Fin K, PolyTimeDyadicReal (f k)) :
    ∃ num : ℕ × ℕ → ℤ,
      ComputableInPolyTime num (encPair encUnary encUnary) encIntBin ∧
      (∀ (k : Fin K) (m : ℕ), |f k - (num (k.val, m) : ℝ) / (2 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m) ∧
      (∀ (k m : ℕ), K ≤ k → num (k, m) = 0) := by
  induction K with
  | zero =>
    refine ⟨fun _ => 0, ComputableInPolyTime.const 0, fun k => k.elim0, fun _ _ _ => rfl⟩
  | succ K ih =>
    rcases ih (fun k => f k.castSucc) (fun k => hf k.castSucc) with
      ⟨numTail, hTailPoly, hTailErr, hTailZero⟩
    rcases hf (Fin.last K) with ⟨numLast, hLastPoly, hLastErr⟩
    let num : ℕ × ℕ → ℤ := fun p =>
      if p.1 == K then numLast p.2 else numTail p
    have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == K)
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.fst encUnary encUnary)
        (ComputableInPolyTime.const K)
    have hLast : ComputableInPolyTime (fun p : ℕ × ℕ => numLast p.2)
        (encPair encUnary encUnary) encIntBin :=
      hLastPoly.comp (ComputableInPolyTime.snd encUnary encUnary)
    refine ⟨num, ComputableInPolyTime.ite' hcond hLast hTailPoly, fun k m => ?_, fun k m hk => ?_⟩
    · by_cases hEq : k.val = K
      · have hkLast : k = Fin.last K := Fin.ext hEq
        subst hkLast
        simp only [num, Fin.val_last, beq_self_eq_true, ↓reduceIte]
        exact hLastErr m
      · have hlt : k.val < K := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hEq
        have hkCast : k = (⟨k.val, hlt⟩ : Fin K).castSucc := rfl
        have hbeq : (k.val == K) = false := beq_false_of_ne hEq
        simp only [num, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [hkCast]
        exact hTailErr ⟨k.val, hlt⟩ m
    · have hne : k ≠ K := by omega
      have hbeq : (k == K) = false := beq_false_of_ne hne
      simp only [num, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact hTailZero k m (by omega)

/-! ### Part 2: Telescoping product bound and cubic amplification into `AWPP` -/

/-- Telescoping bound on the difference of two `L`-fold real products whose factors all satisfy
`|a t|, |b t| ≤ C` (`1 ≤ C`) and `|a t - b t| ≤ δ`. -/
theorem abs_prod_sub_prod_le {L : ℕ} {a b : ℕ → ℝ} {C δ : ℝ}
    (hC : 1 ≤ C) (ha : ∀ t < L, |a t| ≤ C) (hb : ∀ t < L, |b t| ≤ C)
    (hdiff : ∀ t < L, |a t - b t| ≤ δ) :
    |∏ t ∈ Finset.range L, a t - ∏ t ∈ Finset.range L, b t| ≤ (L : ℝ) * C ^ L * δ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hC0 : 0 ≤ C := by linarith
    have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hdiff L (Nat.lt_succ_self L))
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hsplit : (∏ x ∈ Finset.range L, a x) * a L - (∏ x ∈ Finset.range L, b x) * b L =
        ((∏ x ∈ Finset.range L, a x) - (∏ x ∈ Finset.range L, b x)) * a L +
        (∏ x ∈ Finset.range L, b x) * (a L - b L) := by ring
    rw [hsplit]
    have htri := abs_add_le
      (((∏ x ∈ Finset.range L, a x) - (∏ x ∈ Finset.range L, b x)) * a L)
      ((∏ x ∈ Finset.range L, b x) * (a L - b L))
    rw [abs_mul, abs_mul] at htri
    have hih := ih (fun t ht => ha t (Nat.lt_succ_of_lt ht))
      (fun t ht => hb t (Nat.lt_succ_of_lt ht))
      (fun t ht => hdiff t (Nat.lt_succ_of_lt ht))
    have hprod_b : |∏ x ∈ Finset.range L, b x| ≤ C ^ L := by
      rw [Finset.abs_prod]
      calc ∏ x ∈ Finset.range L, |b x|
          ≤ ∏ _x ∈ Finset.range L, C := by
            gcongr with t ht
            exact hb t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))
        _ = C ^ L := by simp
    have h1 : |∏ x ∈ Finset.range L, a x - ∏ x ∈ Finset.range L, b x| * |a L| ≤
        ((L : ℝ) * C ^ L * δ) * C :=
      mul_le_mul hih (ha L (Nat.lt_succ_self L)) (abs_nonneg _) (by positivity)
    have h2 : |∏ x ∈ Finset.range L, b x| * |a L - b L| ≤ C ^ L * δ :=
      mul_le_mul hprod_b (hdiff L (Nat.lt_succ_self L)) (abs_nonneg _) (by positivity)
    have h3 : C ^ L * δ ≤ C ^ (L + 1) * δ := by
      have hpow : C ^ L ≤ C ^ (L + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg hC0 L]
      exact mul_le_mul_of_nonneg_right hpow hδ0
    have h4 : ((L : ℝ) * C ^ L * δ) * C + C ^ (L + 1) * δ =
        ((L + 1 : ℕ) : ℝ) * C ^ (L + 1) * δ := by
      push_cast; rw [pow_succ]; ring
    linarith

/-- Cubic amplification polynomial `Q(y) = 3 y^2 - 2 y^3`, mapping `[-1/64, 65/64]` into
`[0, 1]` while restoring `[2/3, 1]` on `[125/192, 65/64]` and `[0, 1/3]` on `[-1/64, 67/192]`. -/
private def cubicAmp (y : ℝ) : ℝ := 3 * y ^ 2 - 2 * y ^ 3

private theorem cubicAmp_bounds {y : ℝ} (hlo : -(1 / 64 : ℝ) ≤ y) (hhi : y ≤ 65 / 64) :
    0 ≤ cubicAmp y ∧ cubicAmp y ≤ 1 := by
  constructor
  · have hfac : cubicAmp y = y ^ 2 * (3 - 2 * y) := by unfold cubicAmp; ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg y) (by linarith)
  · have hfac : 1 - cubicAmp y = (1 - y) ^ 2 * (1 + 2 * y) := by unfold cubicAmp; ring
    have hnn : 0 ≤ 1 - cubicAmp y := by
      rw [hfac]; exact mul_nonneg (sq_nonneg _) (by linarith)
    linarith

private theorem cubicAmp_ge_two_thirds {y : ℝ} (hlo : 125 / 192 ≤ y) (hhi : y ≤ 65 / 64) :
    (2 / 3 : ℝ) ≤ cubicAmp y := by
  by_cases hy1 : y ≤ 1
  · have hmono : cubicAmp y - cubicAmp (5 / 8) =
        (y - 5 / 8) * (3 * (y + 5 / 8) - 2 * (y ^ 2 + 5 / 8 * y + (5 / 8) ^ 2)) := by
      unfold cubicAmp; ring
    have hge : (5 / 8 : ℝ) ≤ y := by linarith
    have hpos : 0 ≤ 3 * (y + 5 / 8) - 2 * (y ^ 2 + 5 / 8 * y + (5 / 8) ^ 2) := by
      nlinarith
    have h58 : (2 / 3 : ℝ) ≤ cubicAmp (5 / 8) := by unfold cubicAmp; norm_num
    nlinarith
  · have h1 : 1 ≤ y := le_of_not_ge hy1
    have hfac : 1 - cubicAmp y = (y - 1) ^ 2 * (1 + 2 * y) := by unfold cubicAmp; ring
    have hsq : (y - 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith
    have hlin : 1 + 2 * y ≤ 4 := by linarith
    have hprod : (y - 1) ^ 2 * (1 + 2 * y) ≤ (1 / 64 : ℝ) ^ 2 * 4 := by
      nlinarith [sq_nonneg (y - 1)]
    linarith [hfac, hprod, (by norm_num : (1 / 64 : ℝ) ^ 2 * 4 ≤ 1 / 3)]

private theorem cubicAmp_le_one_third {y : ℝ} (hlo : -(1 / 64 : ℝ) ≤ y) (hhi : y ≤ 67 / 192) :
    cubicAmp y ≤ (1 / 3 : ℝ) := by
  have hsym : cubicAmp (1 - y) = 1 - cubicAmp y := by unfold cubicAmp; ring
  have hge := cubicAmp_ge_two_thirds (y := 1 - y) (by linarith) (by linarith)
  linarith

/-- **Reusable cubic-amplification lifting theorem into `AWPP`**:
any language `L` whose acceptance probability `p ∈ [0, 1]` (with gap `2/3` vs `1/3`) is
approximated within `1 / 64` by `g x / 2^(r x)` for `g ∈ GapP encBits` and poly-time unary
`r : List Bool → ℕ` belongs to `Cslib.Complexity.AWPP encBits`. -/
theorem mem_awpp_of_gapP_approx {L : Set (List Bool)} {g : List Bool → ℤ} {r : List Bool → ℕ}
    (hg : g ∈ GapP encBits)
    (hr : ComputableInPolyTime r encBits encUnary)
    (happrox : ∀ x, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      |p - (g x : ℝ) / (2 : ℝ) ^ (r x)| ≤ (1 / 64 : ℝ) ∧
      (x ∈ L → (2 / 3 : ℝ) ≤ p) ∧
      (x ∉ L → p ≤ (1 / 3 : ℝ))) :
    L ∈ AWPP encBits := by
  have hpow2 : (fun x => (2 : ℤ) ^ (r x)) ∈ GapP encBits :=
    GapP.pow_mem_polyTime (GapP.natCast_mem 2) hr
  have hg2 : (fun x => g x ^ 2) ∈ GapP encBits := GapP.pow_mem hg 2
  have hg3 : (fun x => g x ^ 3) ∈ GapP encBits := GapP.pow_mem hg 3
  have hterm1 : (fun x => (3 : ℤ) * ((2 : ℤ) ^ r x * g x ^ 2)) ∈ GapP encBits :=
    GapP.mul_mem (GapP.natCast_mem 3) (GapP.mul_mem hpow2 hg2)
  have hterm2 : (fun x => (2 : ℤ) * g x ^ 3) ∈ GapP encBits :=
    GapP.mul_mem (GapP.natCast_mem 2) hg3
  let gAmp : List Bool → ℤ := fun x =>
    (3 : ℤ) * ((2 : ℤ) ^ r x * g x ^ 2) - (2 : ℤ) * g x ^ 3
  have hgAmp : gAmp ∈ GapP encBits := GapP.sub_mem' hterm1 hterm2
  have h3r : ComputableInPolyTime (fun x => 3 * r x) encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hr
  refine mem_AWPP_of_polyTime_exponent hgAmp h3r fun x => ?_
  rcases happrox x with ⟨p, hp0, hp1, herr, hyes, hno⟩
  set y : ℝ := (g x : ℝ) / (2 : ℝ) ^ (r x)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (r x) := by positivity
  have h23r_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * r x) := by positivity
  have hQ_eq : (gAmp x : ℝ) / (2 : ℝ) ^ (3 * r x) = cubicAmp y := by
    simp only [gAmp, cubicAmp, y]
    push_cast
    rw [show (2 : ℝ) ^ (3 * r x) = ((2 : ℝ) ^ r x) ^ 3 by rw [mul_comm, pow_mul]]
    field_simp [ne_of_gt h2r_pos]
  have hy_lo : -(1 / 64 : ℝ) ≤ y := by linarith [(abs_le.mp herr).2]
  have hy_hi : y ≤ 65 / 64 := by linarith [(abs_le.mp herr).1]
  have hQ01 := cubicAmp_bounds hy_lo hy_hi
  refine ⟨⟨?_, ?_⟩, fun hx => ?_, fun hx => ?_⟩
  · have hnn : (0 : ℝ) ≤ (gAmp x : ℝ) / (2 : ℝ) ^ (3 * r x) := hQ_eq.symm ▸ hQ01.1
    have hnn' : (0 : ℝ) ≤ (gAmp x : ℝ) := by
      have := mul_nonneg hnn (le_of_lt h23r_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt h23r_pos)] at this
    exact_mod_cast hnn'
  · have hle : (gAmp x : ℝ) / (2 : ℝ) ^ (3 * r x) ≤ 1 := hQ_eq.symm ▸ hQ01.2
    have hle' : (gAmp x : ℝ) ≤ (2 : ℝ) ^ (3 * r x) := (div_le_one h23r_pos).mp hle
    exact_mod_cast hle'
  · have hy_yes : 125 / 192 ≤ y := by linarith [hyes hx, (abs_le.mp herr).2]
    have hQ := cubicAmp_ge_two_thirds hy_yes hy_hi
    have hle : (2 / 3 : ℝ) ≤ (gAmp x : ℝ) / (2 : ℝ) ^ (3 * r x) := hQ_eq.symm ▸ hQ
    have hmul : 2 * (2 : ℝ) ^ (3 * r x) ≤ 3 * (gAmp x : ℝ) := by
      have := (le_div_iff₀ h23r_pos).mp hle
      linarith
    exact_mod_cast hmul
  · have hy_no : y ≤ 67 / 192 := by linarith [hno hx, (abs_le.mp herr).1]
    have hQ := cubicAmp_le_one_third hy_lo hy_no
    have hle : (gAmp x : ℝ) / (2 : ℝ) ^ (3 * r x) ≤ 1 / 3 := hQ_eq.symm ▸ hQ
    have hmul : 3 * (gAmp x : ℝ) ≤ (2 : ℝ) ^ (3 * r x) := by
      have := (div_le_iff₀ h23r_pos).mp hle
      linarith
    exact_mod_cast hmul

/-! ### Part 3: Feynman path-sum identity for `ClosedCircuit` -/

namespace ClosedCircuit

variable {Sys : Type*} {dim : List Sys → ℕ}

/-- Prefix path-sum identity: `evalPrefix z k hk (fun _ => 1) j` equals the sum over all
intermediate basis trajectories `p : (t : Fin k) → Fin (dim (wires ⟨t, _⟩))` of the product of
layer matrix entries ending at coordinate `j`. -/
private theorem evalPrefix_eq_sum_paths (C : ClosedCircuit dim) (hdim : dim [] = 1)
    (z : C.Outcome) :
    ∀ (k : ℕ) (hk : k ≤ C.len) (j : Fin (dim (C.wires ⟨k, Nat.lt_succ_of_le hk⟩))),
      C.evalPrefix z k hk (fun _ => 1) j =
        ∑ p : (t : Fin k) → Fin (dim (C.wires ⟨t.val, by omega⟩)),
          ∏ t : Fin k,
            C.layerMat ⟨t.val, by omega⟩ (z ⟨t.val, by omega⟩)
              (if hlt : t.val + 1 < k then
                p ⟨t.val + 1, hlt⟩
              else
                j.cast (congrArg (fun idx => dim (C.wires idx))
                  (Fin.ext (show k = t.val + 1 by omega))))
              (p t)
  | 0, _, j => by
    rw [evalPrefix_zero]
    simp
  | k + 1, hk, j => by
    rw [evalPrefix_succ, Matrix.mulVec, dotProduct]
    have hih := evalPrefix_eq_sum_paths C hdim z k (Nat.le_of_lt hk)
    simp_rw [hih, Finset.mul_sum]
    let e : ((t : Fin (k + 1)) → Fin (dim (C.wires ⟨t.val, by omega⟩))) ≃
        Fin (dim (C.wires ⟨k, by omega⟩)) ×
        ((t : Fin k) → Fin (dim (C.wires ⟨t.val, by omega⟩))) :=
      { toFun := fun p => (p (Fin.last k), fun t => p t.castSucc)
        invFun := fun iq => fun t =>
          if hlt : t.val < k then iq.2 ⟨t.val, hlt⟩
          else iq.1.cast (congrArg (fun idx => dim (C.wires idx))
            (Fin.ext (show k = t.val by omega)))
        left_inv := fun p => by
          funext t
          by_cases hlt : t.val < k
          · simp only [hlt, ↓reduceDIte]; rfl
          · simp only [hlt, ↓reduceDIte]
            have ht : t = Fin.last k := Fin.ext (show t.val = k by omega)
            subst ht; rfl
        right_inv := fun ⟨i, q⟩ => by
          apply Prod.ext
          · simp [Fin.last]
          · funext t
            simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte] }
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv e _ _ fun p => ?_
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, e]
      rfl
    · refine Finset.prod_congr rfl fun t _ => ?_
      have hlt1 : t.val + 1 < k + 1 := Nat.succ_lt_succ t.isLt
      simp only [Fin.val_castSucc, hlt1, ↓reduceDIte, e]
      by_cases hlt : t.val + 1 < k
      · simp only [hlt, ↓reduceDIte]; rfl
      · simp only [hlt, ↓reduceDIte]
        have hlast : (⟨t.val + 1, hlt1⟩ : Fin (k + 1)) = Fin.last k :=
          Fin.ext (show t.val + 1 = k by omega)
        congr 1
        refine Fin.ext ?_
        simp only [Fin.val_cast]
        exact congrArg (fun idx => (p idx).val) hlast

/-- **Feynman path-sum identity for closed circuits**: the outcome probability `C.prob hdim z`
equals the sum over all intermediate basis trajectories
`p : (t : Fin (C.len + 1)) → Fin (dim (C.wires t))` of the product of matrix entries along `p`. -/
theorem prob_eq_sum_paths (C : ClosedCircuit dim) (hdim : dim [] = 1) (z : C.Outcome) :
    C.prob hdim z =
      ∑ p : (t : Fin (C.len + 1)) → Fin (dim (C.wires t)),
        ∏ t : Fin C.len, C.layerMat t (z t) (p t.succ) (p t.castSucc) := by
  rw [prob_eq_evalPrefix, evalPrefix_eq_sum_paths C hdim z C.len le_rfl]
  have hdim_last : dim (C.wires (Fin.last C.len)) = 1 := by rw [C.wires_end, hdim]
  let j0 : Fin (dim (C.wires (Fin.last C.len))) := ⟨0, by rw [hdim_last]; exact Nat.zero_lt_one⟩
  have huniq : ∀ x : Fin (dim (C.wires (Fin.last C.len))), x = j0 := fun x => by
    have hx : x.val < 1 := by simpa [hdim_last] using x.isLt
    exact Fin.ext (by omega)
  let e : ((t : Fin C.len) → Fin (dim (C.wires ⟨t.val, by omega⟩))) ≃
      ((t : Fin (C.len + 1)) → Fin (dim (C.wires t))) :=
    { toFun := fun p t =>
        if hlt : t.val < C.len then p ⟨t.val, hlt⟩
        else j0.cast (congrArg (fun idx => dim (C.wires idx))
          (Fin.ext (show C.len = t.val by omega)))
      invFun := fun q t => q t.castSucc
      left_inv := fun p => by
        funext t
        simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte]
      right_inv := fun q => by
        funext t
        by_cases hlt : t.val < C.len
        · simp only [hlt, ↓reduceDIte]; rfl
        · simp only [hlt, ↓reduceDIte]
          have ht : t = Fin.last C.len := Fin.ext (show t.val = C.len by omega)
          subst ht
          exact (huniq (q (Fin.last C.len))).symm }
  refine Fintype.sum_equiv e _ _ fun p => ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases hlt : t.val + 1 < C.len
  · simp only [hlt, ↓reduceDIte, e, Equiv.coe_fn_mk, Fin.val_succ, Fin.val_castSucc, t.isLt]
  · simp only [hlt, ↓reduceDIte, e, Equiv.coe_fn_mk, Fin.val_succ, Fin.val_castSucc, t.isLt]
    rfl

end ClosedCircuit

/-! ### Part 4: Finite gate sets, uniform circuit families, and Definition 5 (`BGP`) -/

/-- Classical description of one foliated circuit layer `(leftSys, gateIdx, rightSys)`:
`gateIdx` acts on the middle wires while identities act on `leftSys` and `rightSys`. -/
abbrev LayerDesc : Type := List ℕ × ℕ × List ℕ

/-- Polynomial-time encoding of a classical layer description using unary wire/gate indices
(since a finite gate set has a constant number of gates and primitive system types). -/
@[expose] def encLayerDesc : LayerDesc ↪ List Bool :=
  encPair (encList encUnary) (encPair encUnary (encList encUnary))

/-- Constructing a `LayerDesc` from polynomial-time components is polynomial-time computable. -/
theorem computableInPolyTime_layerDesc {γ : Type} {enc : γ ↪ List Bool}
    {l : γ → List ℕ} {g : γ → ℕ} {r : γ → List ℕ}
    (hl : ComputableInPolyTime l enc (encList encUnary))
    (hg : ComputableInPolyTime g enc encUnary)
    (hr : ComputableInPolyTime r enc (encList encUnary)) :
    ComputableInPolyTime (fun c => (l c, g c, r c)) enc encLayerDesc := by
  unfold encLayerDesc
  have h2 : ComputableInPolyTime (fun c => (g c, r c))
      enc (encPair encUnary (encList encUnary)) :=
    ComputableInPolyTime.pair hg hr
  exact ComputableInPolyTime.pair hl h2

/-- Foliated layer transformation `I_{left} ⊗ T ⊗ I_{right}` in an arbitrary `GPT`. -/
@[expose] def GPT.layerTransf (G : GPT) (left right : List G.Sys)
    {inS outS : List G.Sys}
    (T : Matrix (Fin (G.dim outS)) (Fin (G.dim inS)) ℝ) :
    Matrix (Fin (G.dim (left ++ (outS ++ right))))
      (Fin (G.dim (left ++ (inS ++ right)))) ℝ :=
  G.parTransf (1 : Matrix (Fin (G.dim left)) (Fin (G.dim left)) ℝ)
    (G.parTransf T (1 : Matrix (Fin (G.dim right)) (Fin (G.dim right)) ℝ))

/-- Entrywise formula for `GPT.layerTransf` as nested parallel composition with identities. -/
theorem GPT.layerTransf_apply (G : GPT) (left right : List G.Sys)
    {inS outS : List G.Sys}
    (T : Matrix (Fin (G.dim outS)) (Fin (G.dim inS)) ℝ)
    (i : Fin (G.dim (left ++ (outS ++ right))))
    (j : Fin (G.dim (left ++ (inS ++ right)))) :
    G.layerTransf left right T i j =
      G.parTransf (1 : Matrix (Fin (G.dim left)) (Fin (G.dim left)) ℝ)
        (G.parTransf T (1 : Matrix (Fin (G.dim right)) (Fin (G.dim right)) ℝ)) i j := rfl

/-- A finite gate set `𝒢` in a GPT `G`, capturing Items 1 and 4 of Section 3.1
(`main.tex:149, 152, 154, 158`): finitely many primitive system types, finitely many
operational instruments of `G`, and polynomial-time rational approximability of every matrix
entry in `log(1 / ε)`. -/
structure GateSet (G : GPT) where
  /-- Number of distinct primitive system types appearing in the gate set. -/
  numSys : ℕ
  /-- The finite family of primitive system types. -/
  sys : Fin numSys → G.Sys
  /-- Number of gates (devices) in the finite gate set `𝒢`. -/
  numGates : ℕ
  /-- Input system types of each gate. -/
  inSys : Fin numGates → List (Fin numSys)
  /-- Output system types of each gate. -/
  outSys : Fin numGates → List (Fin numSys)
  /-- Number of classical pointer outcomes of each gate. -/
  outcomes : Fin numGates → ℕ
  /-- Matrix representation of each outcome of each gate in the fixed basis. -/
  inst : (g : Fin numGates) → Fin (outcomes g) →
    Matrix (Fin (G.dim ((outSys g).map sys))) (Fin (G.dim ((inSys g).map sys))) ℝ
  /-- Every gate is an operational instrument of `G`. -/
  inst_mem : ∀ g, inst g ∈ G.Instruments ((inSys g).map sys) ((outSys g).map sys) (outcomes g)
  /-- Item 4 (`main.tex:152, 158`): every matrix entry is rational-approximable to precision `ε`
  in time polynomial in `log(1 / ε)`. -/
  entry_computable : ∀ g r i j, PolyTimeComputableReal (inst g r i j)

namespace GateSet

variable {G : GPT} (gates : GateSet G)

/-- Map a list of validated system indices to composite systems of `G`. -/
@[expose] def mapSys (l : List ℕ) (hl : ∀ s ∈ l, s < gates.numSys) : List G.Sys :=
  l.attach.map fun ⟨s, hs⟩ => gates.sys ⟨s, hl s hs⟩

/-- Length of `mapSys l hl` equals `l.length`. -/
theorem mapSys_length (l : List ℕ) (hl : ∀ s ∈ l, s < gates.numSys) :
    (gates.mapSys l hl).length = l.length := by
  simp [mapSys]

/-- Indexing into `mapSys l hl` returns `gates.sys ⟨l[i], _⟩`. -/
theorem mapSys_getElem (l : List ℕ) (hl : ∀ s ∈ l, s < gates.numSys)
    (i : ℕ) (hi : i < l.length) :
    (gates.mapSys l hl)[i]'(by rw [mapSys_length]; exact hi) =
      gates.sys ⟨l[i], hl l[i] (List.getElem_mem hi)⟩ := by
  simp [mapSys]

/-- Mapping over an appended list of validated system indices distributes over `++`. -/
theorem mapSys_append (l₁ l₂ : List ℕ) (h₁ : ∀ s ∈ l₁, s < gates.numSys)
    (h₂ : ∀ s ∈ l₂, s < gates.numSys) (h₁₂ : ∀ s ∈ l₁ ++ l₂, s < gates.numSys) :
    gates.mapSys (l₁ ++ l₂) h₁₂ = gates.mapSys l₁ h₁ ++ gates.mapSys l₂ h₂ := by
  induction l₁ with
  | nil => simp [mapSys]
  | cons a l₁ ih =>
    simp only [List.cons_append, mapSys, List.attach_cons, List.map_cons, List.map_map]
    congr 1
    exact ih (fun s hs => h₁ s (List.mem_cons_of_mem a hs))
      (fun s hs => h₁₂ s (List.mem_cons_of_mem a hs))

/-- Mapping `Fin.val` indices via `mapSys` recovers `l.map gates.sys`. -/
theorem mapSys_map_val (l : List (Fin gates.numSys))
    (hl : ∀ s ∈ l.map Fin.val, s < gates.numSys) :
    gates.mapSys (l.map Fin.val) hl = l.map gates.sys := by
  apply List.ext_getElem
  · simp [mapSys]
  · intro i hi1 hi2
    simp [mapSys]

/-- Validity predicate for a single classical layer description `d = (left, g, right)`. -/
@[expose] def ValidLayer (d : LayerDesc) : Prop :=
  d.2.1 < gates.numGates ∧
  (∀ s ∈ d.1, s < gates.numSys) ∧
  (∀ s ∈ d.2.2, s < gates.numSys)

/-- Input composite system of a validated layer description. -/
@[expose] def layerInSys (d : LayerDesc) (hd : gates.ValidLayer d) : List G.Sys :=
  gates.mapSys d.1 hd.2.1 ++
    ((gates.inSys ⟨d.2.1, hd.1⟩).map gates.sys ++ gates.mapSys d.2.2 hd.2.2)

/-- Append decomposition of `layerInSys`. -/
theorem layerInSys_eq_append (d : LayerDesc) (hd : gates.ValidLayer d) :
    gates.layerInSys d hd =
      gates.mapSys d.1 hd.2.1 ++
        ((gates.inSys ⟨d.2.1, hd.1⟩).map gates.sys ++ gates.mapSys d.2.2 hd.2.2) := rfl

/-- Output composite system of a validated layer description. -/
@[expose] def layerOutSys (d : LayerDesc) (hd : gates.ValidLayer d) : List G.Sys :=
  gates.mapSys d.1 hd.2.1 ++
    ((gates.outSys ⟨d.2.1, hd.1⟩).map gates.sys ++ gates.mapSys d.2.2 hd.2.2)

/-- Append decomposition of `layerOutSys`. -/
theorem layerOutSys_eq_append (d : LayerDesc) (hd : gates.ValidLayer d) :
    gates.layerOutSys d hd =
      gates.mapSys d.1 hd.2.1 ++
        ((gates.outSys ⟨d.2.1, hd.1⟩).map gates.sys ++ gates.mapSys d.2.2 hd.2.2) := rfl

/-- Foliated layer transformation matrix of a validated layer description and outcome `r`. -/
@[expose] def layerMat (d : LayerDesc) (hd : gates.ValidLayer d)
    (r : Fin (gates.outcomes ⟨d.2.1, hd.1⟩)) :
    Matrix (Fin (G.dim (gates.layerOutSys d hd)))
      (Fin (G.dim (gates.layerInSys d hd))) ℝ :=
  G.layerTransf (gates.mapSys d.1 hd.2.1) (gates.mapSys d.2.2 hd.2.2)
    (gates.inst ⟨d.2.1, hd.1⟩ r)

/-- Entrywise characterization of `GateSet.layerMat` via `GPT.layerTransf`. -/
theorem layerMat_apply (d : LayerDesc) (hd : gates.ValidLayer d)
    (r : Fin (gates.outcomes ⟨d.2.1, hd.1⟩))
    (i : Fin (G.dim (gates.layerOutSys d hd)))
    (j : Fin (G.dim (gates.layerInSys d hd))) :
    gates.layerMat d hd r i j =
      G.layerTransf (gates.mapSys d.1 hd.2.1) (gates.mapSys d.2.2 hd.2.2)
        (gates.inst ⟨d.2.1, hd.1⟩ r) i j := rfl

/-- Validity predicate for a closed classical circuit description `ds : List LayerDesc`:
every layer is valid, consecutive wire lists match, and the circuit starts and ends on `[]`. -/
@[expose] def ValidDesc (ds : List LayerDesc) : Prop :=
  ∃ (hL : ∀ t : Fin ds.length, gates.ValidLayer (ds.get t)),
    (∀ h0 : 0 < ds.length, gates.layerInSys (ds.get ⟨0, h0⟩) (hL ⟨0, h0⟩) = []) ∧
    (∀ (t : ℕ) (ht : t + 1 < ds.length),
      gates.layerOutSys (ds.get ⟨t, by omega⟩) (hL ⟨t, by omega⟩) =
        gates.layerInSys (ds.get ⟨t + 1, ht⟩) (hL ⟨t + 1, ht⟩)) ∧
    (∀ hlast : 0 < ds.length,
      gates.layerOutSys (ds.get ⟨ds.length - 1, by omega⟩)
        (hL ⟨ds.length - 1, by omega⟩) = [])

/-- Construct the operational `ClosedCircuit G.dim` determined by a valid classical circuit
description `ds : List LayerDesc`. -/
@[expose] noncomputable def buildCircuit (ds : List LayerDesc) (hds : gates.ValidDesc ds) :
    ClosedCircuit G.dim := by
  classical
  have hL : ∀ t : Fin ds.length, gates.ValidLayer (ds.get t) := hds.choose
  have hspec := hds.choose_spec
  let wires : Fin (ds.length + 1) → List G.Sys := fun t =>
    if hlt : t.val < ds.length then gates.layerInSys (ds.get ⟨t.val, hlt⟩) (hL ⟨t.val, hlt⟩)
    else []
  have hstart : wires 0 = [] := by
    dsimp only [wires]
    by_cases h0 : 0 < ds.length
    · simp only [Fin.val_zero, h0, ↓reduceDIte]
      exact hspec.1 h0
    · simp only [Fin.val_zero, h0, ↓reduceDIte]
  have hend : wires (Fin.last ds.length) = [] := by
    simp [wires]
  have hsucc : ∀ t : Fin ds.length,
      gates.layerOutSys (ds.get t) (hL t) = wires t.succ := fun t => by
    dsimp only [wires]
    by_cases hlt : t.val + 1 < ds.length
    · simp only [Fin.val_succ, hlt, ↓reduceDIte]
      exact hspec.2.1 t.val hlt
    · simp only [Fin.val_succ, hlt, ↓reduceDIte]
      have ht : t.val = ds.length - 1 := by omega
      have hpos : 0 < ds.length := by omega
      have hfin : t = ⟨ds.length - 1, by omega⟩ := Fin.ext ht
      rw [hfin]
      exact hspec.2.2 hpos
  exact
    { len := ds.length
      wires := wires
      wires_start := hstart
      wires_end := hend
      outcomes := fun t => gates.outcomes ⟨(ds.get t).2.1, (hL t).1⟩
      layerMat := fun t r =>
        let M := gates.layerMat (ds.get t) (hL t) r
        let hcastIn : wires t.castSucc = gates.layerInSys (ds.get t) (hL t) := by
          simp [wires, t.isLt]
        (hsucc t) ▸ (hcastIn.symm ▸ M) }

/-- The length of `buildCircuit ds hds` equals `ds.length`. -/
@[simp]
theorem buildCircuit_len (ds : List LayerDesc) (hds : gates.ValidDesc ds) :
    (gates.buildCircuit ds hds).len = ds.length := rfl

/-- Outcome count of layer `t` in `buildCircuit ds hds`. -/
theorem buildCircuit_outcomes (ds : List LayerDesc) (hds : gates.ValidDesc ds)
    (t : Fin ds.length) :
    (gates.buildCircuit ds hds).outcomes t =
      gates.outcomes ⟨(ds.get t).2.1, (hds.choose t).1⟩ := rfl

/-- The wire list of `buildCircuit ds hds` at `t < ds.length` equals `layerInSys`. -/
theorem buildCircuit_wires_lt (ds : List LayerDesc) (hds : gates.ValidDesc ds)
    (t : Fin ds.length) (ht : gates.ValidLayer (ds.get t)) :
    (gates.buildCircuit ds hds).wires t.castSucc = gates.layerInSys (ds.get t) ht := by
  simp [buildCircuit]

/-- The wire list of `buildCircuit ds hds` at `t + 1` equals `layerOutSys`. -/
theorem buildCircuit_wires_succ (ds : List LayerDesc) (hds : gates.ValidDesc ds)
    (t : Fin ds.length) (ht : gates.ValidLayer (ds.get t)) :
    (gates.buildCircuit ds hds).wires t.succ = gates.layerOutSys (ds.get t) ht := by
  have hspec := hds.choose_spec
  dsimp only [buildCircuit]
  by_cases hlt : t.val + 1 < ds.length
  · simp only [Fin.val_succ, hlt, ↓reduceDIte]
    exact (hspec.2.1 t.val hlt).symm
  · simp only [Fin.val_succ, hlt, ↓reduceDIte]
    have hpos : 0 < ds.length := by omega
    have hfin : t = ⟨ds.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ :=
      Fin.ext (show t.val = ds.length - 1 by omega)
    have hlast := (hspec.2.2 hpos).symm
    have hcongr : ∀ {u v : Fin ds.length} (h : u = v)
        (hu : gates.ValidLayer (ds.get u)) (hv : gates.ValidLayer (ds.get v)),
        gates.layerOutSys (ds.get u) hu = gates.layerOutSys (ds.get v) hv := by
      intro u v h _ _; subst h; rfl
    exact hlast.trans (hcongr hfin.symm _ ht)

/-- Numerical entry equality for `buildCircuit`'s layer matrices (eliminating dependent casts). -/
theorem buildCircuit_layerMat_entry (ds : List LayerDesc) (hds : gates.ValidDesc ds)
    (t : Fin ds.length) (ht : gates.ValidLayer (ds.get t))
    (r : Fin ((gates.buildCircuit ds hds).outcomes t))
    (i : Fin (G.dim ((gates.buildCircuit ds hds).wires t.succ)))
    (j : Fin (G.dim ((gates.buildCircuit ds hds).wires t.castSucc))) :
    (gates.buildCircuit ds hds).layerMat t r i j =
      gates.layerMat (ds.get t) ht
        (r.cast rfl)
        (i.cast (congrArg G.dim (gates.buildCircuit_wires_succ ds hds t ht)))
        (j.cast (congrArg G.dim (gates.buildCircuit_wires_lt ds hds t ht))) := by
  have hcast : ∀ {a₁ a₂ b₁ b₂ : List G.Sys} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (M : Matrix (Fin (G.dim b₁)) (Fin (G.dim a₁)) ℝ)
      (i' : Fin (G.dim b₂)) (j' : Fin (G.dim a₂)),
      (hb ▸ (ha ▸ M)) i' j' = M (i'.cast (congrArg G.dim hb.symm))
        (j'.cast (congrArg G.dim ha.symm)) := by
    intro a₁ a₂ b₁ b₂ ha hb M i' j'
    subst ha; subst hb; rfl
  let r' : Fin (gates.outcomes ⟨(ds.get t).2.1, (hds.choose t).1⟩) := r
  exact hcast
    (show gates.layerInSys (ds.get t) (hds.choose t) = (gates.buildCircuit ds hds).wires t.castSucc
      from (gates.buildCircuit_wires_lt ds hds t (hds.choose t)).symm)
    (show gates.layerOutSys (ds.get t) (hds.choose t) = (gates.buildCircuit ds hds).wires t.succ
      from (gates.buildCircuit_wires_succ ds hds t (hds.choose t)).symm)
    (gates.layerMat (ds.get t) (hds.choose t) r') i j

end GateSet

/-- A polynomially sized uniform circuit family in a GPT `G`, together with a polynomial-time
classical acceptance predicate (`main.tex:147-161`). -/
structure UniformCircuitFamily (G : GPT) where
  /-- Item 1 & Item 4: finite gate set with polynomial-time approximable matrix entries. -/
  gates : GateSet G
  /-- Item 3: polynomial-time Turing machine producing the classical circuit description `C_x`. -/
  desc : List Bool → List LayerDesc
  /-- Polynomial-time computability of the circuit description generator. -/
  desc_polyTime : ComputableInPolyTime desc encBits (encList encLayerDesc)
  /-- Item 2: the number of gates (layers) in `C_x` is bounded by a polynomial in `|x|`. -/
  len_poly : ∃ p : Polynomial ℕ, ∀ x, (desc x).length ≤ p.eval x.length
  /-- Every generated description is a valid closed circuit over `gates`. -/
  desc_valid : ∀ x, gates.ValidDesc (desc x)
  /-- Every circuit `C_x` in the family is operationally allowed in `G`. -/
  circuit_allowed : ∀ x, G.AllowedCircuit (gates.buildCircuit (desc x) (desc_valid x))
  /-- Polynomial-time classical acceptor `a(x, z)` (`main.tex:160`: `true` = accept). -/
  acceptor : List Bool × List ℕ → Bool
  /-- Polynomial-time computability of the acceptor on `(x, outcomeList z)`. -/
  acceptor_polyTime :
    ComputableInPolyTime acceptor (encPair encBits (encList encUnary)) encBool

namespace UniformCircuitFamily

variable {G : GPT} (F : UniformCircuitFamily G)

/-- The closed circuit `C_x` produced for input `x`. -/
@[expose] noncomputable def circuit (x : List Bool) : ClosedCircuit G.dim :=
  F.gates.buildCircuit (F.desc x) (F.desc_valid x)

/-- The length of `F.circuit x` equals `(F.desc x).length`. -/
theorem circuit_len (x : List Bool) : (F.circuit x).len = (F.desc x).length := rfl

/-- Outcome count of layer `t` in `F.circuit x`. -/
theorem circuit_outcomes (x : List Bool) (t : Fin (F.circuit x).len) :
    (F.circuit x).outcomes t =
      F.gates.outcomes ⟨((F.desc x).get t).2.1, ((F.desc_valid x).choose t).1⟩ := rfl

/-- Encode an outcome string `z : (F.circuit x).Outcome` as `List ℕ`. -/
noncomputable def outcomeList (x : List Bool) (z : (F.circuit x).Outcome) : List ℕ :=
  List.ofFn fun t => (z t).val

/-- Length of `outcomeList` equals the length of the circuit. -/
@[simp]
theorem length_outcomeList (x : List Bool) (z : (F.circuit x).Outcome) :
    (F.outcomeList x z).length = (F.circuit x).len := by
  simp [outcomeList]

/-- Indexing into `outcomeList` recovers `(z t).val`. -/
@[simp]
theorem getElem_outcomeList (x : List Bool) (z : (F.circuit x).Outcome)
    (i : ℕ) (hi : i < (F.outcomeList x z).length) :
    (F.outcomeList x z)[i] = (z ⟨i, by simpa [outcomeList] using hi⟩).val := by
  simp [outcomeList]

/-- Total acceptance probability `P_x(accept) = ∑_{z : a(z) accepts} P(z)` (`main.tex:160-161`). -/
noncomputable def acceptProb (x : List Bool) : ℝ :=
  ∑ z : (F.circuit x).Outcome,
    if F.acceptor (x, F.outcomeList x z) then (F.circuit x).prob G.dim_nil z else 0

/-- Unfolding lemma for `UniformCircuitFamily.acceptProb`. -/
theorem acceptProb_eq (x : List Bool) :
    F.acceptProb x = ∑ z : (F.circuit x).Outcome,
      if F.acceptor (x, F.outcomeList x z) then (F.circuit x).prob G.dim_nil z else 0 := by
  simp [acceptProb]

/-- Acceptance probability of any allowed circuit family lies in `[0, 1]`. -/
theorem acceptProb_mem_Icc (x : List Bool) :
    0 ≤ F.acceptProb x ∧ F.acceptProb x ≤ 1 := by
  have hA := F.circuit_allowed x
  constructor
  · refine Finset.sum_nonneg fun z _ => ?_
    split_ifs
    · exact G.allowed_prob_nonneg hA z
    · exact le_rfl
  · calc F.acceptProb x
        ≤ ∑ z : (F.circuit x).Outcome, (F.circuit x).prob G.dim_nil z := by
          refine Finset.sum_le_sum fun z _ => ?_
          split_ifs
          · exact le_rfl
          · exact G.allowed_prob_nonneg hA z
      _ = 1 := G.allowed_prob_sum_one hA

end UniformCircuitFamily

/-- **Definition 5 (`BGP`, `main.tex:166-171`)**: a language `L ⊆ {0, 1}*` belongs to `BGP G`
if there exists a polynomially sized uniform circuit family in `G` and an efficient acceptor
such that `x ∈ L` is accepted with probability `≥ 2/3` and `x ∉ L` with probability `≤ 1/3`. -/
@[expose] def BGP (G : GPT) : Set (Set (List Bool)) :=
  {L | ∃ F : UniformCircuitFamily G,
    (∀ x ∈ L, (2 / 3 : ℝ) ≤ F.acceptProb x) ∧
    (∀ x ∉ L, F.acceptProb x ≤ (1 / 3 : ℝ))}

/-- Membership characterization for `BGP G` (`Definition 5`). -/
theorem mem_BGP {G : GPT} {L : Set (List Bool)} :
    L ∈ BGP G ↔ ∃ F : UniformCircuitFamily G,
      (∀ x ∈ L, (2 / 3 : ℝ) ≤ F.acceptProb x) ∧
      (∀ x ∉ L, F.acceptProb x ≤ (1 / 3 : ℝ)) :=
  Iff.rfl

/-! ### Part 5: Shared polynomial-time and bitstring-slicing helpers -/

/-- Extract the unsigned binary value of `width` bits of `w` starting at offset `start`. -/
@[expose] def sliceVal (w : List Bool) (start width : ℕ) : ℕ :=
  Cslib.BitString.binaryValue ((w.drop start).take width)

/-- `sliceVal w start width` is always strictly less than `2 ^ width`. -/
theorem sliceVal_lt_two_pow (w : List Bool) (start width : ℕ) :
    sliceVal w start width < 2 ^ width := by
  unfold sliceVal
  have hlen : ((w.drop start).take width).length ≤ width := List.length_take_le _ _
  exact lt_of_lt_of_le (Cslib.BitString.binaryValue_lt_two_pow _)
    (Nat.pow_le_pow_right (by norm_num) hlen)

/-- Slicing a prefix of `a ++ b` contained within `a` depends only on `a`. -/
theorem sliceVal_append_left {a b : List Bool} {start width : ℕ}
    (h : start + width ≤ a.length) :
    sliceVal (a ++ b) start width = sliceVal a start width := by
  unfold sliceVal
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  rw [List.length_drop]; omega

/-- Slicing `a ++ b` starting at `a.length + offset` slices `b` at `offset`. -/
theorem sliceVal_append_right (a b : List Bool) (offset width : ℕ) :
    sliceVal (a ++ b) (a.length + offset) width = sliceVal b offset width := by
  unfold sliceVal
  rw [← List.drop_drop, List.drop_left' rfl]

/-- `sliceVal` is computable in polynomial time (producing `encNat`). -/
theorem computableInPolyTime_sliceVal {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} {start width : α → ℕ}
    (hw : ComputableInPolyTime w enc encBits)
    (hstart : ComputableInPolyTime start enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (fun a => sliceVal (w a) (start a) (width a)) enc encNat :=
  ComputableInPolyTime.bitsBinaryValue.comp
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw hstart) hwidth)

/-- Slicing a concatenated list of equal-width chunks recovers chunk `t`. -/
theorem drop_take_flatten_fixedWidth {n width : ℕ} (f : Fin n → List Bool)
    (hlen : ∀ i : Fin n, (f i).length = width) (t : Fin n) :
    (((List.ofFn f).flatten.drop (t.val * width)).take width) = f t := by
  induction n with
  | zero => exact t.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ t
    · simp only [Fin.val_zero, zero_mul, List.drop_zero]
      rw [List.take_left' (hlen 0)]
    · intro i
      have hstep : i.succ.val * width = (f 0).length + i.val * width := by
        rw [hlen 0, Fin.val_succ, Nat.add_mul, Nat.one_mul, add_comm]
      rw [hstep, ← List.drop_drop, List.drop_left' rfl]
      exact ih (fun j => f j.succ) (fun j => hlen j.succ) i

/-- Slicing the `t`-th fixed-width binary word from a flattened table recovers `f t`. -/
theorem sliceVal_flatten_binaryWord {n w : ℕ} (f : Fin n → ℕ) (hf : ∀ s, f s < 2 ^ w)
    (t : Fin n) :
    sliceVal ((List.ofFn fun s : Fin n => Cslib.BitString.binaryWord w (f s)).flatten)
      (t.val * w) w = f t := by
  unfold sliceVal
  rw [drop_take_flatten_fixedWidth _ (fun s => Cslib.BitString.length_binaryWord (hf s)) t,
    Cslib.BitString.binaryValue_binaryWord]

/-- Total length of `n` concatenated chunks each of width `width` is `n * width`. -/
theorem length_flatten_fixedWidth {n width : ℕ} (f : Fin n → List Bool)
    (hlen : ∀ i : Fin n, (f i).length = width) :
    (List.ofFn f).flatten.length = n * width := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hlen 0,
      ih (fun j => f j.succ) (fun j => hlen j.succ), Nat.succ_mul, add_comm]

/-- Two bitstrings of length `n * width` with identical `width`-bit chunks are equal. -/
theorem list_eq_of_slice_eq {n width : ℕ} {u v : List Bool}
    (hu : u.length = n * width) (hv : v.length = n * width)
    (hslice : ∀ t : Fin n, (u.drop (t.val * width)).take width =
      (v.drop (t.val * width)).take width) :
    u = v := by
  induction n generalizing u v with
  | zero =>
    simp only [zero_mul, List.length_eq_zero_iff] at hu hv
    rw [hu, hv]
  | succ n ih =>
    have hsplit : ∀ w : List Bool, w = w.take width ++ w.drop width := fun w =>
      (List.take_append_drop width w).symm
    rw [hsplit u, hsplit v]
    have h0 := hslice 0
    simp only [Fin.val_zero, zero_mul, List.drop_zero] at h0
    rw [h0]
    congr 1
    refine ih (u := u.drop width) (v := v.drop width) ?_ ?_ ?_
    · rw [List.length_drop, hu, Nat.succ_mul]; omega
    · rw [List.length_drop, hv, Nat.succ_mul]; omega
    · intro t
      have ht := hslice t.succ
      rw [Fin.val_succ, Nat.add_mul, Nat.one_mul, add_comm,
        ← List.drop_drop, ← List.drop_drop] at ht
      exact ht

/-- Convert any polynomial-time unary natural function to binary `encNat`. -/
theorem computableInPolyTime_unary_to_binary {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime f enc encNat :=
  (ComputableInPolyTime.intBin_toNat.comp
    (ComputableInPolyTime.intBin_natCast_unary.comp hf)).of_enc_eq fun a => by
    simp

/-- Polynomial-time binary equality test on `encNat`. -/
theorem computableInPolyTime_binary_eq' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) enc encBool := by
  have hne := ComputableInPolyTime.decide_ne hf hg
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool :=
    ComputableInPolyTime.of_finite _
  exact (hnot.comp hne).of_enc_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

/-- Polynomial-time unary `<` test on `encUnary`. -/
theorem computableInPolyTime_unary_lt' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a => decide (f a < g a)) enc encBool :=
  ComputableInPolyTime.binary_lt'
    (computableInPolyTime_unary_to_binary hf)
    (computableInPolyTime_unary_to_binary hg)

/-- Polynomial-time binary product of a list of binary natural numbers. -/
theorem computableInPolyTime_binary_prod :
    ComputableInPolyTime (List.prod : List ℕ → ℕ) (encList encNat) encNat := by
  have hmap : ComputableInPolyTime (List.map (fun n : ℕ => (n : ℤ)))
      (encList encNat) (encList encIntBin) :=
    ComputableInPolyTime.map ComputableInPolyTime.intBin_natCast
  have hprod : ComputableInPolyTime (fun l : List ℕ => ((l.map fun n : ℕ => (n : ℤ)).prod).toNat)
      (encList encNat) encNat :=
    ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_prod.comp hmap)
  refine hprod.of_enc_eq fun l => ?_
  congr 1
  have hcast : ∀ xs : List ℕ, (xs.map fun n : ℕ => (n : ℤ)).prod = (xs.prod : ℤ) := by
    intro xs
    induction xs with
    | nil => simp
    | cons b bs ihb => simp only [List.map_cons, List.prod_cons, ihb, Nat.cast_mul]
  rw [hcast l, Int.toNat_natCast]

/-- Polynomial-time `List.all` on `List.range (n a)`. -/
theorem computableInPolyTime_all_range {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {test : α × ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (htest : ComputableInPolyTime test (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun a => (List.range (n a)).all fun t => test (a, t)) enc encBool :=
  ComputableInPolyTime.allWith htest ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hn)

/-- Polynomial-time `List.map` over `List.range (n a)`. -/
theorem computableInPolyTime_map_range {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {n : α → ℕ} {f : α × ℕ → β}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f (encPair enc encUnary) encB) :
    ComputableInPolyTime (fun a => (List.range (n a)).map fun t => f (a, t))
      enc (encList encB) :=
  ComputableInPolyTime.mapWith hf ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hn)

end Papers.arxiv_2108_11454

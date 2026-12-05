module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, "A simple evaluation of a
   theta value and the Kronecker limit formula", arXiv:2107.07245,
   https://arxiv.org/abs/2107.07245. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import TauCeti.NumberTheory.LSeries.ZetaMul

/-!
# Auxiliary Results: Jacobi Triple Product and Sum-of-Two-Squares Divisor Formula

Section 2 (`\label{auxres}`) of Fernando Chamizo, *A simple evaluation of a theta value and the
Kronecker limit formula* (`arXiv:2107.07245`, July 2021), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07245.chi4`: the primitive nontrivial Dirichlet character modulo `4`.
* `Papers.arxiv_2107_07245.jacobiTripleProduct_unitDisk`: specialized Jacobi triple product
  identity on `‖q‖ < 1` (`\label{triple}`).
* `Papers.arxiv_2107_07245.sumTwoSquaresCount`: representation count `r(n)` for `x² + y²` via
  `TauCeti.BinaryQuadraticForm.reprCount ⟨1, 0, 1⟩ n`.
* `Papers.arxiv_2107_07245.sumTwoSquares_erratum_counterexample`: concrete disproof at `n = 2`
  and `n = 3` of the literal typo `4 ∑_{d ∣ n} χ(n)` in `main.tex`.
* `Papers.arxiv_2107_07245.sumTwoSquares_eq_four_mul_sum_divisors`: repaired divisor-sum
  identity `r(n) = 4 ∑_{d ∣ n} χ(d)` for `1 ≤ n` (`\label{rn}`).
* `Papers.arxiv_2107_07245.hasSum_sumTwoSquares_div_cpow`,
  `Papers.arxiv_2107_07245.tsum_sumTwoSquares_mul_cpow_neg`: Dirichlet series identity
  `∑_{n=1}^∞ r(n) n^{-s} = 4 ζ(s) L(s, χ)` for `1 < Re s` (`\label{rn}`).

## Source correspondence

* `main.tex` (`arXiv:2107.07245`):
  * Lemma 2.1 (`\label{triple}`): `jacobiTripleProduct_unitDisk`.
  * Lemma 2.2 (`\label{rn}`): `sumTwoSquares_eq_four_mul_sum_divisors`,
    `hasSum_sumTwoSquares_div_cpow`, `tsum_sumTwoSquares_mul_cpow_neg`.

## Formalization notes

* Line 161 of `main.tex` (Lemma 2.2, `\label{rn}`) writes `r(n)=4\sum_{d\mid n}\chi(n)` with
  `χ(n)` in place of `χ(d)`; see `sumTwoSquares_erratum_counterexample` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2107_07245

open Complex Filter Topology
open scoped BigOperators ArithmeticFunction.zeta

/-! ### Dirichlet character modulo 4 -/

/-- The nontrivial Dirichlet character modulo `4` with complex values, lifted from `ZMod.χ₄`. -/
noncomputable def chi4 : DirichletCharacter ℂ 4 where
  toFun x := (ZMod.χ₄ x : ℂ)
  map_one' := by simp
  map_mul' a b := by rw [map_mul, Int.cast_mul]
  map_nonunit' a ha := by simp [ZMod.χ₄.map_nonunit ha]

/-- Evaluation of `chi4` on elements of `ZMod 4`. -/
@[simp]
theorem chi4_apply (x : ZMod 4) : chi4 x = (ZMod.χ₄ x : ℂ) := rfl

/-- Evaluation of `chi4` at a natural number `n`. -/
@[simp]
theorem chi4_natCast (n : ℕ) : chi4 n = (ZMod.χ₄ n : ℂ) := rfl

/-- Evaluation of `chi4` at an integer `n`. -/
@[simp]
theorem chi4_intCast (n : ℤ) : chi4 n = (ZMod.χ₄ n : ℂ) := rfl

/-- `chi4` vanishes at `0 : ℕ`. -/
theorem chi4_zero_nat : chi4 (0 : ℕ) = 0 := by
  simp

/-- `chi4` is nontrivial. -/
theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 := congr_arg (fun χ : DirichletCharacter ℂ 4 ↦ (χ (3 : ZMod 4)).re) h
  have h3u : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply h3u] at h3
  norm_num [chi4_apply, ZMod.χ₄] at h3

/-- Explicit formula for `chi4 n` for `n : ℕ`: `0` for even `n`, `(-1) ^ (n / 2)` for odd `n`. -/
theorem chi4_eq_if_mod_four (n : ℕ) :
    chi4 n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [chi4_natCast, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

/-- For odd `n : ℕ`, `chi4 n = (-1) ^ (n / 2)` (matching `(-1) ^ ((n - 1) / 2)`). -/
theorem chi4_eq_neg_one_pow {n : ℕ} (hn : n % 2 = 1) : chi4 n = (-1 : ℂ) ^ (n / 2) := by
  rw [chi4_natCast, ZMod.χ₄_eq_neg_one_pow hn]
  push_cast
  rfl

/-! ### Lemma 2.1 (`\label{triple}`): Specialized Jacobi triple product on `‖q‖ < 1` -/

/-- **Lemma 2.1 (`\label{triple}`)**: For `‖q‖ < 1` in any complete normed field `𝕜`,
$\sum_{n \in \mathbb{Z}} q^{n^2} = \prod_{n=1}^{\infty} (1 - q^{2n})(1 + q^{2n-1})^2$. -/
theorem jacobiTripleProduct_unitDisk {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (n ^ 2)) =
      ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have htsum : (∑' n : ℤ, q ^ (n ^ 2)) = ∑' n : ℤ, q ^ (n.natAbs ^ 2) := by
    refine tsum_congr fun n ↦ ?_
    have hexp : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    rw [hexp, zpow_natCast]
  rw [htsum, QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hq,
    QSeries.qPochhammerInf_eq_tprod (-q) hq2, QSeries.qPochhammerInf_eq_tprod (q ^ 2) hq2]
  have hm_even : Multipliable (fun n : ℕ ↦ 1 - q ^ (2 * (n + 1))) := by
    refine (TauCeti.multipliable_one_sub_pow_mul hq2 (1 : 𝕜)).congr fun n ↦ ?_
    rw [mul_one, ← pow_mul]
  have hm_odd : Multipliable (fun n : ℕ ↦ 1 + q ^ (2 * n + 1)) := by
    refine multipliable_one_add_of_summable ?_
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded fun n ↦ ?_
    rw [norm_norm, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have heq_even : (∏' n : ℕ, (1 - q ^ 2 * (q ^ 2) ^ n)) =
      ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) := by
    congr 1
    ext n
    rw [← pow_mul, mul_add, mul_one, pow_add]
    ring
  have heq_odd : (∏' n : ℕ, (1 - (-q) * (q ^ 2) ^ n)) =
      ∏' n : ℕ, (1 + q ^ (2 * n + 1)) := by
    congr 1
    ext n
    rw [← pow_mul, pow_add, pow_one]
    ring
  rw [heq_even, heq_odd]
  have hp_odd : HasProd (fun n : ℕ ↦ 1 + q ^ (2 * n + 1))
      (∏' n : ℕ, (1 + q ^ (2 * n + 1))) := hm_odd.hasProd
  have hp_even : HasProd (fun n : ℕ ↦ 1 - q ^ (2 * (n + 1)))
      (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) := hm_even.hasProd
  have hp_sq : HasProd (fun n : ℕ ↦ (1 + q ^ (2 * n + 1)) ^ 2)
      ((∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2) := by
    simpa [sq] using hp_odd.mul hp_odd
  have hp_all := hp_even.mul hp_sq
  rw [hp_all.tprod_eq]
  ring

/-! ### Lemma 2.2 (`\label{rn}`): Representations as a sum of two squares -/

/-- The number `r(n)` of integer pairs `(x, y) ∈ ℤ²` with `x² + y² = n`. -/
def sumTwoSquaresCount (n : ℕ) : ℕ :=
  (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n

/-- Definitional unfolding of `sumTwoSquaresCount`. -/
theorem sumTwoSquaresCount_def (n : ℕ) :
    sumTwoSquaresCount n = (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n := rfl

/-- Membership characterization for the representation shell of `x² + y²`. -/
theorem mem_reprShell_twoSquares {n : ℕ} {v : ℤ × ℤ} :
    v ∈ (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprShell n ↔
      v.1 ^ 2 + v.2 ^ 2 = (n : ℤ) := by
  have ha : (0 : ℤ) < (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).a := by decide
  have hD : (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).discrim < 0 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
    TauCeti.BinaryQuadraticForm.eval_mk]
  simp

/-- Equivalence between `TauCeti.kroneckerSym (-4) d` and `ZMod.χ₄ d` for natural numbers `d`. -/
theorem kroneckerSym_neg_four_eq_chi4 (d : ℕ) :
    TauCeti.kroneckerSym (-4) d = ZMod.χ₄ d := by
  have hmod : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
  rw [TauCeti.kroneckerSym_mod_right hmod (d : ℤ),
    show (-4 : ℤ) = -(4 : ℤ) by decide, Int.emod_neg,
    show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, ← Int.natCast_mod d 4, ZMod.χ₄_nat_mod_four d]
  have hd : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hd with h | h | h | h <;> rw [h]
  · simp [ZMod.χ₄]
  · simp [ZMod.χ₄]
  · simp only [Nat.cast_ofNat, TauCeti.kroneckerSym_two_right, ZMod.χ₈, ZMod.χ₄]
    decide
  · rw [TauCeti.kroneckerSym_eq_jacobiSym (-(4 : ℕ) : ℤ) (by decide : Odd 3)]
    norm_num [ZMod.χ₄]
    rw [jacobiSym.mod_left]
    norm_num
    rw [jacobiSym.at_two (by decide : Odd 3)]
    decide

/-- **Source erratum witness for Lemma 2.2 (`\label{rn}`, `main.tex` line 161)**:
the literal printed formula `r(n) = 4 ∑_{d ∣ n} χ(n)` fails at `n = 2` (`r(2) = 4` vs `0`) and at
`n = 3` (`r(3) = 0` vs `-8`). -/
theorem sumTwoSquares_erratum_counterexample :
    (sumTwoSquaresCount 2 : ℤ) ≠ 4 * ∑ _d ∈ (2 : ℕ).divisors, ZMod.χ₄ (2 : ℕ) ∧
      (sumTwoSquaresCount 3 : ℤ) ≠ 4 * ∑ _d ∈ (3 : ℕ).divisors, ZMod.χ₄ (3 : ℕ) := by
  have h2 := TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one (n := 2) (by decide)
  have h3 := TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one (n := 3) (by decide)
  have hk2 : 4 * ∑ d ∈ (2 : ℕ).divisors, TauCeti.kroneckerSym (-4) d = 4 := by
    simp_rw [kroneckerSym_neg_four_eq_chi4]
    decide
  have hk3 : 4 * ∑ d ∈ (3 : ℕ).divisors, TauCeti.kroneckerSym (-4) d = 0 := by
    simp_rw [kroneckerSym_neg_four_eq_chi4]
    decide
  have hr2 : (sumTwoSquaresCount 2 : ℤ) = 4 := by
    rw [sumTwoSquaresCount_def, h2, hk2]
  have hr3 : (sumTwoSquaresCount 3 : ℤ) = 0 := by
    rw [sumTwoSquaresCount_def, h3, hk3]
  have hbad2 : 4 * ∑ _d ∈ (2 : ℕ).divisors, ZMod.χ₄ (2 : ℕ) = 0 := by decide
  have hbad3 : 4 * ∑ _d ∈ (3 : ℕ).divisors, ZMod.χ₄ (3 : ℕ) = -8 := by decide
  omega

/-- **Lemma 2.2 (`\label{rn}`, repaired divisor-sum formula)**: for every positive integer `n ≥ 1`,
$r(n) = 4 \sum_{d \mid n} \chi(d)$. -/
theorem sumTwoSquares_eq_four_mul_sum_divisors {n : ℕ} (hn : 1 ≤ n) :
    (sumTwoSquaresCount n : ℤ) = 4 * ∑ d ∈ n.divisors, ZMod.χ₄ d := by
  rw [sumTwoSquaresCount_def, TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one hn]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ kroneckerSym_neg_four_eq_chi4 d

/-- The arithmetic-function bridge: `(sumTwoSquaresCount n : ℂ) = 4 * chi4.zetaMul n` for
`n ≥ 1`. -/
private theorem sumTwoSquaresCount_eq_four_mul_zetaMul {n : ℕ} (hn : n ≠ 0) :
    (sumTwoSquaresCount n : ℂ) = 4 * chi4.zetaMul n := by
  have h := sumTwoSquares_eq_four_mul_sum_divisors (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))
  have hc : ((sumTwoSquaresCount n : ℤ) : ℂ) =
      (4 * ∑ d ∈ n.divisors, ZMod.χ₄ d : ℤ) := by
    exact_mod_cast h
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_sum] at hc
  rw [hc, DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
  rw [← chi4.apply_eq_toArithmeticFunction_apply hd0, chi4_natCast]

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun m := m - 1
  left_inv _ := rfl
  right_inv m := Subtype.ext (by
    change (m : ℕ) - 1 + 1 = (m : ℕ)
    exact Nat.sub_add_cancel m.pos)

/-- **Lemma 2.2 (`\label{rn}`, `HasSum` Dirichlet-series identity)**: for `1 < Re s`,
$\sum_{n=1}^{\infty} r(n) n^{-s} = 4 \zeta(s) L(s, \chi)$. -/
theorem hasSum_sumTwoSquares_div_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ+ ↦ (sumTwoSquaresCount n : ℂ) / (n : ℂ) ^ s)
      (4 * riemannZeta s * DirichletCharacter.LFunction chi4 s) := by
  have hL : LSeriesHasSum (chi4.zetaMul ·) s
      (riemannZeta s * DirichletCharacter.LFunction chi4 s) :=
    chi4.LSeriesHasSum_zetaMul hs
  have h4 : HasSum (fun n : ℕ ↦ 4 * LSeries.term (chi4.zetaMul ·) s n)
      (4 * (riemannZeta s * DirichletCharacter.LFunction chi4 s)) :=
    hL.mul_left 4
  have heq : (fun n : ℕ ↦ 4 * LSeries.term (chi4.zetaMul ·) s n) =
      fun n : ℕ ↦ LSeries.term (fun k ↦ (sumTwoSquaresCount k : ℂ)) s n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn]
      rw [sumTwoSquaresCount_eq_four_mul_zetaMul hn, mul_div_assoc]
  rw [heq, ← mul_assoc] at h4
  have h4' := (hasSum_nat_add_iff' 1).mpr h4
  simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero] at h4'
  have h4'' : HasSum ((fun n : ℕ+ ↦ (sumTwoSquaresCount n : ℂ) / (n : ℂ) ^ s) ∘ natEquivPNat)
      (4 * riemannZeta s * DirichletCharacter.LFunction chi4 s) := by
    refine h4'.congr_fun fun k ↦ ?_
    change (sumTwoSquaresCount (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s =
      LSeries.term (fun m ↦ (sumTwoSquaresCount m : ℂ)) s (k + 1)
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
  exact natEquivPNat.hasSum_iff.mp h4''

/-- **Lemma 2.2 (`\label{rn}`, `tsum` form)**: for `1 < Re s`,
$\sum_{n=1}^{\infty} r(n) n^{-s} = 4 \zeta(s) L(s, \chi)$. -/
theorem tsum_sumTwoSquares_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ+, (sumTwoSquaresCount n : ℂ) * (n : ℂ) ^ (-s)) =
      4 * riemannZeta s * DirichletCharacter.LFunction chi4 s := by
  have hs' : HasSum (fun n : ℕ+ ↦ (sumTwoSquaresCount n : ℂ) * (n : ℂ) ^ (-s))
      (4 * riemannZeta s * DirichletCharacter.LFunction chi4 s) := by
    refine (hasSum_sumTwoSquares_div_cpow hs).congr_fun fun n ↦ ?_
    rw [div_eq_mul_inv, cpow_neg]
  exact hs'.tsum_eq

/-- For `1 < Re s`, `DirichletCharacter.LFunction chi4 s = ∑' n : ℕ+, chi4 n * (n : ℂ) ^ (-s)`. -/
theorem LFunction_chi4_eq_tsum_pnat {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction chi4 s = ∑' n : ℕ+, chi4 n * (n : ℂ) ^ (-s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries chi4 hs]
  have hsum : LSeriesHasSum (chi4 ·) s (LSeries (chi4 ·) s) :=
    (ZMod.LSeriesSummable_of_one_lt_re chi4 hs).LSeriesHasSum
  have h1 := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero] at h1
  have h1' : HasSum ((fun n : ℕ+ ↦ chi4 n * (n : ℂ) ^ (-s)) ∘ natEquivPNat)
      (LSeries (chi4 ·) s) := by
    refine h1.congr_fun fun k ↦ ?_
    change chi4 (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-s) =
      LSeries.term (fun m ↦ chi4 m) s (k + 1)
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), div_eq_mul_inv, cpow_neg]
  exact (natEquivPNat.hasSum_iff.mp h1').tsum_eq.symm

end Papers.arxiv_2107_07245

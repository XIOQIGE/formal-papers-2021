module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqin Qian, Xiwang Cao, Wei Lu, Patrick
   Sole, "A new method for constructing linear codes with small hulls", arXiv:2103.10874 (v1),
   https://arxiv.org/abs/2103.10874. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SmallHull
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2103_10874.CharacterSums
public import Papers.arxiv_2103_10874.CodeConstruction
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Constructions of Linear Codes with One-Dimensional Hull

This module formalizes the general one-dimensional Euclidean hull constructions from Section 5 of
Qian, Cao, Lu, and Solé (`arXiv:2103.10874v1`), together with a concrete counterexample to the
unconditioned odd-quotient theorem in even characteristic `r = 2`, a general hull-generator
characterization for systematic codes `C_{(φ, v)}` with `v ^ 2 = -1`, and general minimum-distance
reduction helpers for invertible systematic parity blocks.

## Main declarations

- `Papers.arxiv_2103_10874.sub_one_eq_card_units`,
  `Papers.arxiv_2103_10874.natCast_card_ne_zero`,
  `Papers.arxiv_2103_10874.card_galoisField_two_three`:
  unit-group cardinality and prime-power cast helpers.
- `Papers.arxiv_2103_10874.oneDimHull_charTwo_eigenvalue_zero`,
  `Papers.arxiv_2103_10874.oneDimHull_charTwo_eigenvalue_ne_zero`,
  `Papers.arxiv_2103_10874.isOneDimHull_charTwo`:
  characteristic-two (`p = 2`, `v = 1`) eigenvalue formulas and one-dimensional hull construction.
- `Papers.arxiv_2103_10874.quarter_pow_sq_eq_neg_one`,
  `Papers.arxiv_2103_10874.mulHomOfPrimRoots_neg_one_of_odd_div`,
  `Papers.arxiv_2103_10874.mulHomOfPrimRoots_neg_one_of_even_div`,
  `Papers.arxiv_2103_10874.oneDimHull_eigenvalue_zero_of_sq_eq_neg_one`,
  `Papers.arxiv_2103_10874.oneDimHull_oddDiv_eigenvalue_ne_zero`,
  `Papers.arxiv_2103_10874.oneDimHull_evenDiv_eigenvalue_ne_zero`:
  odd-characteristic (`4 ∣ q - 1`, `v = β ^ ((q - 1) / 4)`) sign and eigenvalue formulas.
- `Papers.arxiv_2103_10874.isOneDimHull_of_odd_div`,
  `Papers.arxiv_2103_10874.theorem_5_3_counterexample`:
  repaired odd-quotient one-dimensional hull theorem (`Odd r`) and concrete `r = 2` counterexample
  over `E = GaloisField 2 3` and `F = ZMod 29` with two-dimensional hull.
- `Papers.arxiv_2103_10874.isOneDimHull_of_even_div`,
  `Papers.arxiv_2103_10874.isOneDimHull_of_even_div_of_map_card_ne_one`:
  even-quotient one-dimensional hull theorem and Frobenius criterion `φ(q) ≠ 1`.
- `Papers.arxiv_2103_10874.hullGenerator`,
  `Papers.arxiv_2103_10874.hullGenerator_inl`,
  `Papers.arxiv_2103_10874.hullGenerator_inr`,
  `Papers.arxiv_2103_10874.hullGenerator_mem_hull`,
  `Papers.arxiv_2103_10874.hull_eq_span_hullGenerator`:
  explicit hull generator `(1, …, 1, v, …, v)` and exact hull minimum distance `2 * |E|`.
- `Papers.arxiv_2103_10874.le_hammingMinDist_of_invertible_block`,
  `Papers.arxiv_2103_10874.det2`, `Papers.arxiv_2103_10874.det2_apply`,
  `Papers.arxiv_2103_10874.card_zero_vecMul_two_le`,
  `Papers.arxiv_2103_10874.cross3`, `Papers.arxiv_2103_10874.cross3_zero`,
  `Papers.arxiv_2103_10874.cross3_one`, `Papers.arxiv_2103_10874.cross3_two`,
  `Papers.arxiv_2103_10874.card_zero_vecMul_le_of_cross3`:
  invertible-block and low-weight zero-count minimum-distance helpers.

## Source correspondence

`新建文件夹/qianhullcodes.tex` (`arXiv:2103.10874v1`):
- Section 5.1: `oneDimHull_charTwo_eigenvalue_zero`,
  `oneDimHull_charTwo_eigenvalue_ne_zero`.
- Section 5.1, Theorem 5.1: `isOneDimHull_charTwo`.
- Section 5.2 (quarter-power root and signs): `quarter_pow_sq_eq_neg_one`,
  `mulHomOfPrimRoots_neg_one_of_odd_div`, `mulHomOfPrimRoots_neg_one_of_even_div`.
- Section 5.2 (`\label{eq4}` and `\label{eq5}`): `oneDimHull_eigenvalue_zero_of_sq_eq_neg_one`,
  `oneDimHull_oddDiv_eigenvalue_ne_zero`, `oneDimHull_evenDiv_eigenvalue_ne_zero`.
- Section 5.2, Theorem 5.3 (`\label{thm1}`, repaired with `Odd r` and counterexample for `r = 2`):
  `isOneDimHull_of_odd_div`, `theorem_5_3_counterexample`.
- Section 5.2, Theorem 5.6: `isOneDimHull_of_even_div`.
- Section 5.2, Corollary 5.7: `isOneDimHull_of_even_div_of_map_card_ne_one`.
- Section 5 examples (hull generator and distance bounds): `hullGenerator`,
  `hullGenerator_mem_hull`, `hull_eq_span_hullGenerator`,
  `le_hammingMinDist_of_invertible_block`, `det2`, `card_zero_vecMul_two_le`,
  `cross3`, `card_zero_vecMul_le_of_cross3`.

## Formalization Notes

In `arXiv:2103.10874v1`, Section 5.2, Theorem 5.3 states the odd-quotient
one-dimensional hull criterion for an arbitrary prime $r$ without assuming $r$ is odd. The sign
derivation $\varphi(-1) = \varphi(\alpha^{(r^m - 1)/2}) = (-1)^{(r^m - 1)/N}$ requires $r$ to be
odd so that $2 \mid (r^m - 1)$ and $-1 \neq 1$ in $\mathbb{F}_{r^m}$. When $r = 2$, $-1 = 1$ in
$\mathbb{F}_{2^m}$, hence $\varphi(-1) = 1$ and the eigenvalues follow the even-quotient formula
$-1 + (2v + g(\varphi, \chi_a)) g(\varphi, \chi_a)$, which can equal $-1$ at a nonzero $a$. At
$r = 2, m = 3, N = 7, p = q = 29$ with $E = \mathbb{F}_8$, $F = \mathbb{F}_{29}$, $\beta = 3$, and
$\alpha$ a root of $X^3 + X + 1$, every stated hypothesis of Theorem 5.3 holds, yet the Euclidean
hull of $C_{(\varphi, \beta^7)}$ has dimension $2$ (`theorem_5_3_counterexample`). Adding `Odd r`
repairs the statement (`isOneDimHull_of_odd_div`).
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2103_10874

local instance instFactPrimeTwoOneDim : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeTwentyNineOneDim : Fact (Nat.Prime 29) := ⟨by decide⟩
/-- Local `Fintype` instance on `GaloisField p n`. -/
local instance instFintypeGaloisFieldOneDim (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fintype (GaloisField p n) := Fintype.ofFinite _
/-- Local classical `DecidableEq` instance on `GaloisField p n`. -/
local instance instDecidableEqGaloisFieldOneDim (p : ℕ) [Fact p.Prime] (n : ℕ) :
    DecidableEq (GaloisField p n) := Classical.decEq _

/-!
### Cardinality and Cast Helpers
-/

/-- For any finite field `L` of cardinality `n`, `n - 1` equals the cardinality of `Lˣ`. -/
theorem sub_one_eq_card_units {L : Type*} [Field L] [Fintype L] [Fintype Lˣ]
    {n : ℕ} (hL : Fintype.card L = n) : n - 1 = Fintype.card Lˣ := by
  classical
  have h : Fintype.card Lˣ = Fintype.card L - 1 := by convert Fintype.card_units L
  omega

/-- The cardinality of `GaloisField 2 3` equals `2 ^ 3`. -/
theorem card_galoisField_two_three : Fintype.card (GaloisField 2 3) = 2 ^ 3 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]

/-- In a finite field `E` of cardinality `r ^ m` (`r` prime, `0 < m`), the natural cast of
`q = |F|` is nonzero whenever `F` has prime characteristic `p ≠ r`. -/
theorem natCast_card_ne_zero {E F : Type*} [Field E] [Fintype E] [Field F] [Fintype F]
    {r m p q : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hp : p.Prime) (hF : Fintype.card F = q) [CharP F p] (hpr : p ≠ r) :
    (q : E) ≠ 0 := by
  obtain ⟨p', hcp', n, _, hn⟩ := FiniteField.card' F
  have hp_eq : p' = p := CharP.eq F hcp' ‹CharP F p›
  have hq : q = p ^ (n : ℕ) := hF.symm.trans (hp_eq ▸ hn)
  let _ : CharP E r := charP_of_card_eq_prime_pow hr hm hE
  let _ : NeZero (p : E) := neZero_natCast_of_prime_ne E hr hp hpr.symm
  rw [hq, Nat.cast_pow]
  exact pow_ne_zero (n : ℕ) (NeZero.ne (p : E))

private lemma odd_of_four_dvd_sub_one {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q) (h4q : 4 ∣ q - 1) : Odd q := by
  have hq2 : 1 < q := hF ▸ Fintype.one_lt_card
  obtain ⟨k, hk⟩ := h4q
  exact ⟨2 * k, by omega⟩

private lemma odd_of_even_div_sub_one {E : Type*} [Field E] [Fintype E] {r m N : ℕ}
    (hm : 0 < m) (hE : Fintype.card E = r ^ m) (hNr : N ∣ r ^ m - 1)
    (heven : Even ((r ^ m - 1) / N)) :
    Odd r := by
  have h1lt : 1 < r ^ m := hE ▸ Fintype.one_lt_card
  obtain ⟨t, ht⟩ := heven
  have hrm_sub : r ^ m - 1 = 2 * (N * t) := by
    calc r ^ m - 1 = N * ((r ^ m - 1) / N) := (Nat.mul_div_cancel' hNr).symm
      _ = N * (t + t) := by rw [ht]
      _ = 2 * (N * t) := by ring
  have hrm_odd : Odd (r ^ m) := ⟨N * t, by omega⟩
  by_contra hnot
  have hr_even : Even r := Nat.not_odd_iff_even.mp hnot
  obtain ⟨s, hs⟩ := hr_even
  have h2dvd : 2 ∣ r ^ m := by
    have h2r : 2 ∣ r := ⟨s, by omega⟩
    exact dvd_pow h2r hm.ne'
  obtain ⟨u, hu⟩ := h2dvd
  obtain ⟨v, hv⟩ := hrm_odd
  omega

private lemma gaussPairSum_ne_zero_of_card_eq {r m : ℕ} [NeZero r] (hr : r.Prime)
    {E K : Type*} [Field E] [Fintype E] [Algebra (ZMod r) E] [Field K]
    (hE : Fintype.card E = r ^ m) (hrK : (r : K) ≠ 0)
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) {φK : Eˣ →* Kˣ} (hφK : φK ≠ 1)
    {a : E} (ha : a ≠ 0) :
    gaussPairSum φK (traceAddChar r ζ hζ a) ≠ 0 := by
  intro hg0
  have hχ : traceAddChar r ζ hζ a ≠ 1 := (traceAddChar_ne_one_iff hr ζ hζ a).mpr ha
  have hprod := gaussPairSum_mul_conj_of_card_eq hE hφK hχ
  rw [hg0, zero_mul] at hprod
  exact pow_ne_zero m hrK hprod.symm

/-!
### Characteristic Two (`p = 2`, `v = 1`)
-/

/-- In characteristic `2`, when `φ ≠ 1`, the eigenvalue of `P * Pᵀ` at `a = 0` for `v = 1`
equals `-1`. -/
theorem oneDimHull_charTwo_eigenvalue_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [CharP F 2] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) :
    codeMatrixEigenvalue r ζ hζ φ 1 0 = -1 := by
  let _ : CharP K 2 := charP_of_injective_algebraMap' F 2
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [codeMatrixEigenvalue_zero_of_ne_one r ζ hζ φ 1 hφ, map_one, one_pow]
  linear_combination h2

/-- In characteristic `2`, for any `a : E` and `v = 1`, the eigenvalue of `P * Pᵀ` at `a` equals
`-1 + g(φ_K, χ_a) ^ 2`. -/
theorem oneDimHull_charTwo_eigenvalue_ne_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [CharP F 2] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (a : E) :
    codeMatrixEigenvalue r ζ hζ φ 1 a =
      -1 + (gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)) ^ 2 := by
  let _ : CharP K 2 := charP_of_injective_algebraMap' F 2
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hsq : ((φ (-1) : Fˣ) : F) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
  have hφm1 : ((φ (-1) : Fˣ) : F) = 1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact h1
    · linear_combination hm1 - h2F
  rw [codeMatrixEigenvalue_def, liftMulHom_apply, hφm1, map_one]
  linear_combination (1 + gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ a)) * h2K

/-- In characteristic `2`, for odd prime `r`, `0 < m`, `1 < N`, `N ∣ r ^ m - 1`, and `N ∣ q - 1`,
the systematic code `systematicCode φ 1` over `F` has a one-dimensional Euclidean hull. -/
theorem isOneDimHull_charTwo {E F : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field F] [Fintype F] [Fintype Fˣ] [CharP F 2] {r m N q : ℕ}
    (hr : r.Prime) (hrodd : Odd r) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1) (hF : Fintype.card F = q) (hNq : N ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1)) :
    (systematicCode
      (mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq)
      1).IsOneDimHull := by
  let φ := mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq
  have hφ : φ ≠ 1 := ne_one_mulHomOfPrimRoots hα hβ _ _ hNr hNq hN
  have h2r : 2 ≠ r := by
    intro h
    rw [← h] at hrodd
    obtain ⟨k, hk⟩ := hrodd
    omega
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let _ : CharP E r := charP_of_card_eq_prime_pow hr hm hE
  let _ : Algebra (ZMod r) E := ZMod.algebra E r
  let _ : NeZero (r : F) := neZero_natCast_of_prime_ne F Nat.prime_two hr h2r
  let K := AlgebraicClosure F
  let ζ := canonicalPrimRoot F r
  have hζ : IsPrimitiveRoot ζ r := isPrimitiveRoot_canonicalPrimRoot F r
  refine isOneDimHull_systematicCode_of_unique_eigenvalue hr ζ hζ φ 1
    ⟨0, oneDimHull_charTwo_eigenvalue_zero r ζ hζ φ hφ, fun a ha ↦ ?_⟩
  by_contra ha0
  dsimp only at ha
  rw [oneDimHull_charTwo_eigenvalue_ne_zero] at ha
  have hg0 : gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ a) = 0 := by
    have hsq0 : (gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ a)) ^ 2 = 0 := by
      linear_combination ha
    exact sq_eq_zero_iff.mp hsq0
  have hrK : (r : K) ≠ 0 := by
    rw [← map_natCast (algebraMap F K)]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap F K).injective
      (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (r : F)))
  exact gaussPairSum_ne_zero_of_card_eq hr hE hrK ζ hζ ((liftMulHom_ne_one_iff φ).mpr hφ) ha0 hg0

/-!
### Odd Characteristic (`4 ∣ q - 1`, `v = β ^ ((q - 1) / 4)`)
-/

/-- In a finite field `F` of cardinality `q` with `4 ∣ q - 1` and primitive generator `β : Fˣ`,
the quarter power `β ^ ((q - 1) / 4)` squares to `-1` in `F`. -/
theorem quarter_pow_sq_eq_neg_one {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q) (h4q : 4 ∣ q - 1) {β : Fˣ} (hβ : IsPrimitiveRoot β (q - 1)) :
    ((β ^ ((q - 1) / 4) : Fˣ) : F) ^ 2 = -1 := by
  classical
  have hq : Odd q := odd_of_four_dvd_sub_one hF h4q
  have hF_odd : Odd (Fintype.card F) := hF ▸ hq
  have hm' : q - 1 = Fintype.card Fˣ := sub_one_eq_card_units hF
  have hβ' : IsPrimitiveRoot β (Fintype.card Fˣ) := hm' ▸ hβ
  have hexp : (q - 1) / 4 * 2 = Fintype.card Fˣ / 2 := by
    obtain ⟨k, hk⟩ := h4q
    rw [← hm', hk]
    omega
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, hexp, generator_pow_half_eq_neg_one hF_odd hβ',
    Units.val_neg, Units.val_one]

/-- When `r` and `q` are odd and `(r ^ m - 1) / N` is odd, `mulHomOfPrimRoots` maps `-1` to
`-1`. -/
theorem mulHomOfPrimRoots_neg_one_of_odd_div {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype F] [Fintype Fˣ] {r m q : ℕ}
    (hE : Fintype.card E = r ^ m) (hr : Odd r) (hF : Fintype.card F = q) (hq : Odd q)
    {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') (hodd : Odd ((r ^ m - 1) / N)) :
    mulHomOfPrimRoots hα hβ hk hm' hNk hNm (-1) = -1 := by
  rw [mulHomOfPrimRoots_neg_one hE hr hF hq hα hβ hk hm' hNk hNm]
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hodd.neg_one_pow]

/-- When `0 < m`, `q` is odd, and `(r ^ m - 1) / N` is even (which forces `r` to be odd),
`mulHomOfPrimRoots` maps `-1` to `1`. -/
theorem mulHomOfPrimRoots_neg_one_of_even_div {E F : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    [Field F] [Fintype F] [Fintype Fˣ] {r m q : ℕ}
    (hm : 0 < m) (hE : Fintype.card E = r ^ m) (hF : Fintype.card F = q) (hq : Odd q)
    {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') (heven : Even ((r ^ m - 1) / N)) :
    mulHomOfPrimRoots hα hβ hk hm' hNk hNm (-1) = 1 := by
  have hk_eq : k = r ^ m - 1 := hk.trans (sub_one_eq_card_units hE).symm
  have hr : Odd r := odd_of_even_div_sub_one hm hE (hk_eq ▸ hNk) heven
  rw [mulHomOfPrimRoots_neg_one hE hr hF hq hα hβ hk hm' hNk hNm]
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, heven.neg_one_pow]

/-- Whenever `φ ≠ 1` and `v ^ 2 = -1`, the eigenvalue of `P * Pᵀ` at `a = 0` equals `-1`. -/
theorem oneDimHull_eigenvalue_zero_of_sq_eq_neg_one (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F)
    (hφ : φ ≠ 1) (hv : v ^ 2 = -1) :
    codeMatrixEigenvalue r ζ hζ φ v 0 = -1 := by
  rw [codeMatrixEigenvalue_zero_of_ne_one r ζ hζ φ v hφ, ← map_pow, hv, map_neg, map_one]

/-- When `v ^ 2 = -1` and `φ (-1) = -1`, the eigenvalue of `P * Pᵀ` at `a : E` equals
`-1 - g(φ_K, χ_a) ^ 2`. -/
theorem oneDimHull_oddDiv_eigenvalue_ne_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F)
    (hv : v ^ 2 = -1) (hφm1 : φ (-1) = -1) (a : E) :
    codeMatrixEigenvalue r ζ hζ φ v a =
      -1 - (gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)) ^ 2 := by
  rw [codeMatrixEigenvalue_def, liftMulHom_apply, hφm1, Units.val_neg, Units.val_one,
    map_neg, map_one, ← map_pow, hv, map_neg, map_one]
  ring

/-- When `v ^ 2 = -1` and `φ (-1) = 1`, the eigenvalue of `P * Pᵀ` at `a : E` equals
`-1 + (2 * v_K + g(φ_K, χ_a)) * g(φ_K, χ_a)`. -/
theorem oneDimHull_evenDiv_eigenvalue_ne_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (v : F)
    (hv : v ^ 2 = -1) (hφm1 : φ (-1) = 1) (a : E) :
    codeMatrixEigenvalue r ζ hζ φ v a =
      -1 + (2 * algebraMap F K v + gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)) *
        gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a) := by
  rw [codeMatrixEigenvalue_def, liftMulHom_apply, hφm1, Units.val_one, map_one,
    ← map_pow, hv, map_neg, map_one]
  ring

/-- Repaired odd-quotient one-dimensional hull construction: for odd prime `r`, `0 < m`, `1 < N`,
`N ∣ r ^ m - 1`, prime `p ≠ r`, `N ∣ q - 1`, `4 ∣ q - 1`, and odd `(r ^ m - 1) / N`, the
systematic code `systematicCode φ (β ^ ((q - 1) / 4))` has a one-dimensional Euclidean hull. -/
theorem isOneDimHull_of_odd_div {E F : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field F] [Fintype F] [Fintype Fˣ] {r m N p q : ℕ}
    (hr : r.Prime) (hrodd : Odd r) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1) (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (hF : Fintype.card F = q) (hNq : N ∣ q - 1) (h4q : 4 ∣ q - 1)
    (hodd : Odd ((r ^ m - 1) / N))
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1)) :
    (systematicCode
      (mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq)
      ((β ^ ((q - 1) / 4) : Fˣ) : F)).IsOneDimHull := by
  let φ := mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq
  let v : F := ((β ^ ((q - 1) / 4) : Fˣ) : F)
  have hq : Odd q := odd_of_four_dvd_sub_one hF h4q
  have hv : v ^ 2 = -1 := quarter_pow_sq_eq_neg_one hF h4q hβ
  have hφ : φ ≠ 1 := ne_one_mulHomOfPrimRoots hα hβ _ _ hNr hNq hN
  have hφm1 : φ (-1) = -1 :=
    mulHomOfPrimRoots_neg_one_of_odd_div hE hrodd hF hq hα hβ _ _ hNr hNq hodd
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let _ : CharP E r := charP_of_card_eq_prime_pow hr hm hE
  let _ : Algebra (ZMod r) E := ZMod.algebra E r
  let _ : NeZero (r : F) := neZero_natCast_of_prime_ne F hp hr hpr
  let K := AlgebraicClosure F
  let ζ := canonicalPrimRoot F r
  have hζ : IsPrimitiveRoot ζ r := isPrimitiveRoot_canonicalPrimRoot F r
  refine isOneDimHull_systematicCode_of_unique_eigenvalue hr ζ hζ φ v
    ⟨0, oneDimHull_eigenvalue_zero_of_sq_eq_neg_one r ζ hζ φ v hφ hv, fun a ha ↦ ?_⟩
  by_contra ha0
  dsimp only at ha
  rw [oneDimHull_oddDiv_eigenvalue_ne_zero r ζ hζ φ v hv hφm1] at ha
  have hg0 : gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ a) = 0 := by
    have hsq0 : (gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ a)) ^ 2 = 0 := by
      linear_combination -ha
    exact sq_eq_zero_iff.mp hsq0
  have hrK : (r : K) ≠ 0 := by
    rw [← map_natCast (algebraMap F K)]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap F K).injective
      (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (r : F)))
  exact gaussPairSum_ne_zero_of_card_eq hr hE hrK ζ hζ ((liftMulHom_ne_one_iff φ).mpr hφ) ha0 hg0

/-!
### Concrete Counterexample for `r = 2` (`E = GaloisField 2 3`, `F = ZMod 29`, `N = 7`)
-/

private def gf8Bits : Fin 8 → ZMod 2 × ZMod 2 × ZMod 2
  | 0 => (0, 0, 0)
  | 1 => (1, 0, 0)
  | 2 => (0, 1, 0)
  | 3 => (0, 0, 1)
  | 4 => (1, 1, 0)
  | 5 => (0, 1, 1)
  | 6 => (1, 1, 1)
  | 7 => (1, 0, 1)

private def gf8AddIdx : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 4, 7, 2, 6, 5, 3],
    ![2, 4, 0, 5, 1, 3, 7, 6],
    ![3, 7, 5, 0, 6, 2, 4, 1],
    ![4, 2, 1, 6, 0, 7, 3, 5],
    ![5, 6, 3, 2, 7, 0, 1, 4],
    ![6, 5, 7, 4, 3, 1, 0, 2],
    ![7, 3, 6, 1, 5, 4, 2, 0]]

private def counterexampleParity : Matrix (Fin 8) (Fin 8) (ZMod 29) :=
  Matrix.of fun i j ↦
    let k := gf8AddIdx i j
    if k = 0 then (12 : ZMod 29) else (23 : ZMod 29) ^ (k.val - 1)

private def counterexampleInv6 : Matrix (Fin 6) (Fin 6) (ZMod 29) :=
  ![![7, 12, 24, 17, 7, 24],
    ![12, 27, 7, 19, 26, 15],
    ![24, 7, 7, 24, 12, 17],
    ![17, 19, 24, 10, 15, 7],
    ![7, 26, 12, 15, 27, 19],
    ![24, 15, 17, 7, 19, 10]]

private lemma gf8Bits_add : ∀ i j : Fin 8, gf8Bits i + gf8Bits j = gf8Bits (gf8AddIdx i j) := by
  decide

private lemma counterexample_ker_finrank :
    Module.finrank (ZMod 29)
      (LinearMap.ker (1 + counterexampleParity * counterexampleParityᵀ).mulVecLin) = 2 := by
  let M : Matrix (Fin 8) (Fin 8) (ZMod 29) := 1 + counterexampleParity * counterexampleParityᵀ
  let v₁ : Fin 8 → ZMod 29 := ![1, 1, 0, 0, 0, 1, 1, 0]
  let v₂ : Fin 8 → ZMod 29 := ![0, 0, 1, 1, 1, 0, 0, 1]
  have hv₁ : M *ᵥ v₁ = 0 := by decide
  have hv₂ : M *ᵥ v₂ = 0 := by decide
  let A : Matrix (Fin 6) (Fin 6) (ZMod 29) :=
    M.submatrix (Fin.castAdd 2) (Fin.castAdd 2)
  have hBA : counterexampleInv6 * A = 1 := by decide
  let b : Fin 2 → LinearMap.ker M.mulVecLin :=
    ![⟨v₁, LinearMap.mem_ker.mpr hv₁⟩, ⟨v₂, LinearMap.mem_ker.mpr hv₂⟩]
  have hb_li : LinearIndependent (ZMod 29) b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hfun : c 0 • v₁ + c 1 • v₂ = 0 := by
      have := congrArg Subtype.val hc
      simpa [b, Fin.sum_univ_two] using this
    fin_cases i
    · simpa [v₁, v₂] using congrFun hfun 0
    · simpa [v₁, v₂] using congrFun hfun 2
  have hb_span : ⊤ ≤ Submodule.span (ZMod 29) (Set.range b) := by
    rintro ⟨w, hw⟩ _
    have hMw : M *ᵥ w = 0 := LinearMap.mem_ker.mp hw
    let u : Fin 8 → ZMod 29 := w - w 6 • v₁ - w 7 • v₂
    have hMu : M *ᵥ u = 0 := by
      simp [u, Matrix.mulVec_sub, Matrix.mulVec_smul, hMw, hv₁, hv₂]
    have hu6 : u 6 = 0 := by
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change w 6 - w 6 * 1 - w 7 * 0 = 0
      ring
    have hu7 : u 7 = 0 := by
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change w 7 - w 6 * 0 - w 7 * 1 = 0
      ring
    let u6 : Fin 6 → ZMod 29 := fun j ↦ u (Fin.castAdd 2 j)
    have hAu6 : A *ᵥ u6 = 0 := by
      ext i
      have hi := congrFun hMu (Fin.castAdd 2 i)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A, u6, Matrix.submatrix_apply] at hi ⊢
      rw [Fin.sum_univ_eight] at hi
      rw [Fin.sum_univ_six]
      simpa [hu6, hu7] using hi
    have hu6_zero : u6 = 0 := by
      calc u6 = (1 : Matrix (Fin 6) (Fin 6) (ZMod 29)) *ᵥ u6 := (Matrix.one_mulVec u6).symm
        _ = (counterexampleInv6 * A) *ᵥ u6 := by rw [hBA]
        _ = counterexampleInv6 *ᵥ (A *ᵥ u6) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hAu6, Matrix.mulVec_zero]
    have hu_zero : u = 0 := by
      ext j
      fin_cases j
      · exact congrFun hu6_zero 0
      · exact congrFun hu6_zero 1
      · exact congrFun hu6_zero 2
      · exact congrFun hu6_zero 3
      · exact congrFun hu6_zero 4
      · exact congrFun hu6_zero 5
      · exact hu6
      · exact hu7
    have hw_eq : (⟨w, hw⟩ : LinearMap.ker M.mulVecLin) = w 6 • b 0 + w 7 • b 1 := by
      ext j
      have hj := congrFun hu_zero j
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      simp only [Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination hj
    rw [hw_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let bas := Module.Basis.mk hb_li hb_span
  rw [Module.finrank_eq_card_basis bas, Fintype.card_fin]

private lemma exists_root_cubic_gf8 :
    ∃ a : GaloisField 2 3, a ^ 3 + a + 1 = 0 := by
  let E := GaloisField 2 3
  have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have h2P : (2 : E[X]) = 0 := by
    rw [← Polynomial.C_ofNat, h2E, map_zero]
  have hcard : Nat.card E = 8 := GaloisField.card 2 3 (by decide)
  have hsplits : Splits (X ^ 8 - X : E[X]) := by
    have h := Polynomial.splits_X_pow_nat_card_sub_X (K := E)
    rwa [hcard] at h
  have hfac : (X ^ 8 - X : E[X]) = (X ^ 3 + X + 1) * (X ^ 5 + X ^ 3 + X ^ 2 + X) := by
    linear_combination -(X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * h2P
  have hne : (X ^ 8 - X : E[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by decide)
  have hdvd : (X ^ 3 + X + 1 : E[X]) ∣ (X ^ 8 - X : E[X]) := ⟨X ^ 5 + X ^ 3 + X ^ 2 + X, hfac⟩
  have hsp3 : Splits (X ^ 3 + X + 1 : E[X]) := hsplits.of_dvd hne hdvd
  have hdeg : (X ^ 3 + X + 1 : E[X]).degree ≠ 0 := by
    have hnd : (X ^ 3 + X + 1 : E[X]).natDegree = 3 := by compute_degree!
    intro h0
    rw [Polynomial.degree_eq_natDegree (by
      intro hz; rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd] at h0
    exact absurd h0 (by decide)
  obtain ⟨a, ha⟩ := hsp3.exists_eval_eq_zero hdeg
  refine ⟨a, ?_⟩
  simpa using ha

private lemma isPrimitiveRoot_three_zmod29 :
    IsPrimitiveRoot (Units.mk0 (3 : ZMod 29) (by decide)) (29 - 1) := by
  let β : (ZMod 29)ˣ := Units.mk0 (3 : ZMod 29) (by decide)
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hord : orderOf β = 28 := by
    have hdvd : orderOf β ∣ 28 := orderOf_dvd_of_pow_eq_one (by decide)
    have hle : orderOf β ≤ 28 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf β := orderOf_pos β
    have hne : ∀ d ∈ ({1, 2, 4, 7, 14} : Finset ℕ), β ^ d ≠ 1 := by decide
    have hnot : orderOf β ∉ ({1, 2, 4, 7, 14} : Finset ℕ) := fun hmem ↦
      hne (orderOf β) hmem (pow_orderOf_eq_one β)
    have hcases : ∀ n : Fin 29, 0 < n.val → n.val ∣ 28 →
        n.val = 28 ∨ n.val ∈ ({1, 2, 4, 7, 14} : Finset ℕ) := by decide
    exact (hcases ⟨orderOf β, by omega⟩ hpos hdvd).resolve_right hnot
  change 28 ∣ l
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hl

/-- Counterexample in characteristic `r = 2` showing that omitting `Odd r` from the odd-quotient
one-dimensional hull criterion fails: over `E = GaloisField 2 3` and `F = ZMod 29` with `N = 7`,
`β = 3`, and `α` a root of `X ^ 3 + X + 1`, all remaining hypotheses hold, yet the Euclidean hull
of `systematicCode φ (β ^ 7)` has dimension `2` and is not one-dimensional. -/
theorem theorem_5_3_counterexample :
    ∃ (α : (GaloisField 2 3)ˣ) (β : (ZMod 29)ˣ)
      (hα : IsPrimitiveRoot α (2 ^ 3 - 1)) (hβ : IsPrimitiveRoot β (29 - 1)),
      Nat.Prime 2 ∧ 0 < 3 ∧ Fintype.card (GaloisField 2 3) = 2 ^ 3 ∧
      1 < 7 ∧ 7 ∣ 2 ^ 3 - 1 ∧ Nat.Prime 29 ∧ 29 ≠ 2 ∧
      Fintype.card (ZMod 29) = 29 ∧ 7 ∣ 29 - 1 ∧ 4 ∣ 29 - 1 ∧
      Odd ((2 ^ 3 - 1) / 7) ∧
      let φ := mulHomOfPrimRoots hα hβ
        (sub_one_eq_card_units card_galoisField_two_three)
        (sub_one_eq_card_units (ZMod.card 29))
        (by decide : 7 ∣ 2 ^ 3 - 1) (by decide : 7 ∣ 29 - 1)
      let v : ZMod 29 := ((β ^ ((29 - 1) / 4) : (ZMod 29)ˣ) : ZMod 29)
      Module.finrank (ZMod 29) (systematicCode φ v).hull = 2 ∧
        ¬ (systematicCode φ v).IsOneDimHull := by
  let E := GaloisField 2 3
  obtain ⟨a, ha⟩ := exists_root_cubic_gf8
  have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz] at ha
    exact one_ne_zero (by linear_combination ha)
  have ha1 : a ≠ 1 := by
    intro h1
    rw [h1] at ha
    exact one_ne_zero (by linear_combination ha - h2E)
  let α : Eˣ := Units.mk0 a ha0
  have ha3 : a ^ 3 = a + 1 := by linear_combination ha - (a + 1) * h2E
  have ha4 : a ^ 4 = a ^ 2 + a := by linear_combination a * ha3
  have ha5 : a ^ 5 = a ^ 2 + a + 1 := by linear_combination a * ha4 + ha3
  have ha6 : a ^ 6 = a ^ 2 + 1 := by linear_combination a * ha5 + ha3 + a * h2E
  have ha7 : a ^ 7 = 1 := by linear_combination a * ha6 + ha3 + a * h2E
  have hα7 : α ^ 7 = 1 := Units.ext (by simpa [α] using ha7)
  have hα1 : α ≠ 1 := fun h ↦ ha1 (congrArg Units.val h)
  have hα : IsPrimitiveRoot α (2 ^ 3 - 1) := by
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hord : orderOf α = 7 := orderOf_eq_prime hα7 hα1
    exact IsPrimitiveRoot.iff_orderOf.mpr hord
  let β : (ZMod 29)ˣ := Units.mk0 (3 : ZMod 29) (by decide)
  have hβ : IsPrimitiveRoot β (29 - 1) := isPrimitiveRoot_three_zmod29
  let φ := mulHomOfPrimRoots hα hβ
    (sub_one_eq_card_units card_galoisField_two_three)
    (sub_one_eq_card_units (ZMod.card 29))
    (by decide : 7 ∣ 2 ^ 3 - 1) (by decide : 7 ∣ 29 - 1)
  let v : ZMod 29 := ((β ^ ((29 - 1) / 4) : (ZMod 29)ˣ) : ZMod 29)
  have hv_val : v = 12 := by decide
  have hφ_pow : ∀ k : ℕ, (φ (α ^ k) : ZMod 29) = (23 : ZMod 29) ^ k := by
    intro k
    rw [mulHomOfPrimRoots_apply_pow, Units.val_pow_eq_pow_val]
    have hu : ((β ^ ((29 - 1) / 7) : (ZMod 29)ˣ) : ZMod 29) = 23 := by decide
    rw [hu]
  let eFun : Fin 8 → E := ![0, 1, a, a ^ 2, a ^ 3, a ^ 4, a ^ 5, a ^ 6]
  have heFun_pow : ∀ i : Fin 8, i ≠ 0 → eFun i = ((α ^ (i.val - 1) : Eˣ) : E) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [eFun]
    · simp [eFun, α]
    · simp [eFun, α]
    · simp [eFun, α]
    · simp [eFun, α]
    · simp [eFun, α]
    · simp [eFun, α]
  have heFun_inj : Function.Injective eFun := by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · rw [hi, heFun_pow j hj] at hij
      exact absurd hij.symm (Units.ne_zero _)
    · rw [hj, heFun_pow i hi] at hij
      exact absurd hij (Units.ne_zero _)
    · rw [heFun_pow i hi, heFun_pow j hj] at hij
      have hu : α ^ (i.val - 1) = α ^ (j.val - 1) := Units.ext hij
      have hlti : i.val - 1 < 7 := by omega
      have hltj : j.val - 1 < 7 := by omega
      have heq : i.val - 1 = j.val - 1 :=
        hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hlti))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hltj)) hu
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      exact Fin.ext (by omega)
  let e : Fin 8 ≃ E :=
    Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card eFun).mpr
      ⟨heFun_inj, by rw [Fintype.card_fin, card_galoisField_two_three]; decide⟩)
  let c2 : ZMod 2 →+* E := ZMod.castHom dvd_rfl E
  have he_bits : ∀ i : Fin 8,
      e i = c2 (gf8Bits i).1 + c2 (gf8Bits i).2.1 * a + c2 (gf8Bits i).2.2 * a ^ 2 := by
    intro i
    fin_cases i <;>
      simp [e, eFun, gf8Bits, c2, ha3, ha4, ha5, ha6] <;> ring
  have he_sub : ∀ i j : Fin 8, e j - e i = e (gf8AddIdx i j) := by
    intro i j
    have hsub_add : e j - e i = e i + e j := by linear_combination -e i * h2E
    rw [hsub_add, he_bits i, he_bits j, he_bits (gf8AddIdx i j), ← gf8Bits_add i j]
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  have hP : (codeMatrix φ v).submatrix e e = counterexampleParity := by
    ext i j
    simp only [Matrix.submatrix_apply, codeMatrix_apply, he_sub i j, counterexampleParity,
      Matrix.of_apply]
    by_cases hk : gf8AddIdx i j = 0
    · simp only [hk, ↓reduceIte]
      change codeMatrixEntry φ v (eFun 0) = 12
      simp [eFun, hv_val]
    · simp only [hk, ↓reduceIte]
      have hpow : e (gf8AddIdx i j) = ((α ^ ((gf8AddIdx i j).val - 1) : Eˣ) : E) :=
        heFun_pow (gf8AddIdx i j) hk
      rw [hpow, codeMatrixEntry_units, hφ_pow]
  have hfinrank : Module.finrank (ZMod 29) (systematicCode φ v).hull = 2 := by
    have hidx : Module.finrank (ZMod 29) (systematicCodeIndexed φ v e).hull =
        Module.finrank (ZMod 29) (systematicCode φ v).hull := by
      rw [systematicCodeIndexed_eq_reindex, Submodule.hull_reindex]
      exact (TauCeti.isPermutationEquivalent_reindex _ _).finrank_eq
    rw [← hidx, systematicCodeIndexed_def, hP, Matrix.finrank_hull_generatedBy_one_fromCols,
      counterexample_ker_finrank]
  have hnot : ¬ (systematicCode φ v).IsOneDimHull := by
    rw [Submodule.isOneDimHull_def, hfinrank]
    decide
  exact ⟨α, β, hα, hβ, Nat.prime_two, by decide, card_galoisField_two_three, by decide,
    by decide, by decide, by decide, ZMod.card 29, by decide, by decide, by decide,
    hfinrank, hnot⟩

/-!
### Even Quotient (`2 ∣ (r ^ m - 1) / N`) and Frobenius Criterion
-/

/-- Even-quotient one-dimensional hull construction: when `(r ^ m - 1) / N` is even and
`2 * v_K + g(φ_K, χ_a) ≠ 0` for all `a ≠ 0` in `E`, `systematicCode φ (β ^ ((q - 1) / 4))` has a
one-dimensional Euclidean hull. -/
theorem isOneDimHull_of_even_div {E F K : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field F] [Fintype F] [Fintype Fˣ] [Field K] [Algebra F K]
    {r m N p q : ℕ} [NeZero r] [Algebra (ZMod r) E]
    (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1) (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (hF : Fintype.card F = q) (hNq : N ∣ q - 1) (h4q : 4 ∣ q - 1)
    (heven : Even ((r ^ m - 1) / N))
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1)) (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    (hcond : ∀ a : E, a ≠ 0 →
      2 * algebraMap F K ((β ^ ((q - 1) / 4) : Fˣ) : F) +
        gaussPairSum (liftMulHom
          (mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq))
          (traceAddChar r ζ hζ a) ≠ 0) :
    (systematicCode
      (mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq)
      ((β ^ ((q - 1) / 4) : Fˣ) : F)).IsOneDimHull := by
  let φ := mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq
  let v : F := ((β ^ ((q - 1) / 4) : Fˣ) : F)
  have hq : Odd q := odd_of_four_dvd_sub_one hF h4q
  have hv : v ^ 2 = -1 := quarter_pow_sq_eq_neg_one hF h4q hβ
  have hφ : φ ≠ 1 := ne_one_mulHomOfPrimRoots hα hβ _ _ hNr hNq hN
  have hφm1 : φ (-1) = 1 :=
    mulHomOfPrimRoots_neg_one_of_even_div hm hE hF hq hα hβ _ _ hNr hNq heven
  let _ : NeZero (r : F) := neZero_natCast_of_prime_ne F hp hr hpr
  refine isOneDimHull_systematicCode_of_unique_eigenvalue hr ζ hζ φ v
    ⟨0, oneDimHull_eigenvalue_zero_of_sq_eq_neg_one r ζ hζ φ v hφ hv, fun a ha ↦ ?_⟩
  by_contra ha0
  dsimp only at ha
  rw [oneDimHull_evenDiv_eigenvalue_ne_zero r ζ hζ φ v hv hφm1] at ha
  have hmul0 :
      (2 * algebraMap F K v + gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ a)) *
        gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ a) = 0 := by
    linear_combination ha
  rcases mul_eq_zero.mp hmul0 with hsum0 | hg0
  · exact hcond a ha0 hsum0
  · have hrK : (r : K) ≠ 0 := by
      rw [← map_natCast (algebraMap F K)]
      exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap F K).injective
        (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (r : F)))
    exact gaussPairSum_ne_zero_of_card_eq hr hE hrK ζ hζ
      ((liftMulHom_ne_one_iff φ).mpr hφ) ha0 hg0

/-- Frobenius criterion for the even-quotient one-dimensional hull construction: when
`(r ^ m - 1) / N` is even, `p` is a prime with `p ≠ r`, `4 ∣ q - 1` (so `p` and `q` are odd), and
`φ(q) ≠ 1`, the systematic code `systematicCode φ (β ^ ((q - 1) / 4))` has a one-dimensional
Euclidean hull. -/
theorem isOneDimHull_of_even_div_of_map_card_ne_one {E F : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Field F] [Fintype F] [Fintype Fˣ] {r m N p q : ℕ}
    (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1) (hp : p.Prime) [CharP F p]
    (hpr : p ≠ r) (hF : Fintype.card F = q) (hNq : N ∣ q - 1) (h4q : 4 ∣ q - 1)
    (heven : Even ((r ^ m - 1) / N))
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1))
    (hq_ne : (mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq
      (Units.mk0 (q : E) (natCast_card_ne_zero hr hm hE hp hF hpr)) : F) ≠ 1) :
    (systematicCode
      (mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq)
      ((β ^ ((q - 1) / 4) : Fˣ) : F)).IsOneDimHull := by
  let φ := mulHomOfPrimRoots hα hβ (sub_one_eq_card_units hE) (sub_one_eq_card_units hF) hNr hNq
  let v : F := ((β ^ ((q - 1) / 4) : Fˣ) : F)
  let uq : Eˣ := Units.mk0 (q : E) (natCast_card_ne_zero hr hm hE hp hF hpr)
  have hφ : φ ≠ 1 := ne_one_mulHomOfPrimRoots hα hβ _ _ hNr hNq hN
  have hφN : φ ^ N = 1 := pow_order_mulHomOfPrimRoots hα hβ _ _ hNr hNq
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let _ : CharP E r := charP_of_card_eq_prime_pow hr hm hE
  let _ : Algebra (ZMod r) E := ZMod.algebra E r
  let _ : NeZero (r : F) := neZero_natCast_of_prime_ne F hp hr hpr
  let K := AlgebraicClosure F
  let _ : CharP K p := charP_of_injective_algebraMap' F p
  let ζ := canonicalPrimRoot F r
  have hζ : IsPrimitiveRoot ζ r := isPrimitiveRoot_canonicalPrimRoot F r
  refine isOneDimHull_of_even_div hr hm hE hN hNr hp hpr hF hNq h4q heven hα hβ ζ hζ
    fun a ha0 h0 ↦ ?_
  let φK : Eˣ →* Kˣ := liftMulHom (K := K) φ
  let g : K := gaussPairSum φK (traceAddChar r ζ hζ a)
  have hg_eq : g = algebraMap F K (-2 * v) := by
    have hmap : algebraMap F K (-2 * v) = -(2 * algebraMap F K v) := by
      simp [map_mul, map_neg, map_ofNat]
    rw [hmap]
    linear_combination h0
  have hg_pow_eq : g ^ q = g := by
    rw [hg_eq, ← map_pow, ← hF, FiniteField.pow_card]
  obtain ⟨p', hcp', n, _, hn⟩ := FiniteField.card' F
  have hp_eq : p' = p := CharP.eq F hcp' ‹CharP F p›
  have hq_pow : q = p ^ (n : ℕ) := hF.symm.trans (hp_eq ▸ hn)
  have hφKN : φK ^ N = 1 := by
    ext x
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val, liftMulHom_apply,
      ← map_pow, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hφN,
      MonoidHom.one_apply, Units.val_one, map_one, Units.val_one]
  have hφK_pow : φK ^ q = φK := by
    have hq1 : 1 ≤ q := hF ▸ Fintype.card_pos
    obtain ⟨k, hk⟩ := hNq
    have hq_eq : q = N * k + 1 := by omega
    rw [hq_eq, pow_add, pow_mul, pow_one, hφKN, one_pow, one_mul]
  have hg_frob : g ^ q = ((φK⁻¹ uq : Kˣ) : K) * g := by
    dsimp only [g]
    rw [hq_pow, gaussPairSum_pow_prime_pow hp, ← hq_pow, hφK_pow, traceAddChar_pow,
      mul_comm (q : E) a]
    exact gaussPairSum_traceAddChar_mul r ζ hζ φK a uq
  have hrK : (r : K) ≠ 0 := by
    rw [← map_natCast (algebraMap F K)]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap F K).injective
      (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (r : F)))
  have hg_ne : g ≠ 0 :=
    gaussPairSum_ne_zero_of_card_eq hr hE hrK ζ hζ ((liftMulHom_ne_one_iff φ).mpr hφ) ha0
  have hinv_eq : ((φK⁻¹ uq : Kˣ) : K) = 1 := by
    have hmul : ((φK⁻¹ uq : Kˣ) : K) * g = 1 * g := by
      rw [one_mul, ← hg_frob, hg_pow_eq]
    exact mul_right_cancel₀ hg_ne hmul
  have hval1 : ((φK uq : Kˣ) : K) = 1 := by
    have hprod : ((φK uq : Kˣ) : K) * ((φK⁻¹ uq : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, MonoidHom.inv_apply, mul_inv_cancel, Units.val_one]
    rw [hinv_eq, mul_one] at hprod
    exact hprod
  rw [liftMulHom_apply, ← map_one (algebraMap F K)] at hval1
  exact hq_ne ((algebraMap F K).injective hval1)

/-!
### General Hull-Generator Characterization
-/

/-- The constant-block candidate hull generator `(1, …, 1, v, …, v) : E ⊕ E → F`. -/
def hullGenerator {E F : Type*} [One F] (v : F) : E ⊕ E → F :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ v)

/-- Evaluation of `hullGenerator` on left coordinates. -/
@[simp]
theorem hullGenerator_inl {E F : Type*} [One F] (v : F) (x : E) :
    hullGenerator v (Sum.inl x) = 1 :=
  rfl

/-- Evaluation of `hullGenerator` on right coordinates. -/
@[simp]
theorem hullGenerator_inr {E F : Type*} [One F] (v : F) (x : E) :
    hullGenerator v (Sum.inr x) = v :=
  rfl

private lemma sum_codeMatrixEntry_eq {E F : Type*} [Field E] [Fintype E] [Field F]
    {φ : Eˣ →* Fˣ} (hφ : φ ≠ 1) (v : F) :
    ∑ z : E, codeMatrixEntry φ v z = v := by
  classical
  have h1 : ∑ z : E, codeMatrixEntry φ v z =
      codeMatrixEntry φ v 0 + ∑ z ∈ Finset.univ.erase (0 : E), codeMatrixEntry φ v z :=
    (Finset.add_sum_erase Finset.univ (codeMatrixEntry φ v) (Finset.mem_univ (0 : E))).symm
  have h2 : ∑ u : Eˣ, codeMatrixEntry φ v (u : E) =
      ∑ z ∈ Finset.univ.erase (0 : E), codeMatrixEntry φ v z := by
    refine Finset.sum_bij (fun u _ ↦ (u : E)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u _
      exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hz0, _⟩
      exact ⟨Units.mk0 z hz0, Finset.mem_univ _, rfl⟩
  rw [h1, ← h2, codeMatrixEntry_zero]
  simp only [codeMatrixEntry_units, sum_units_mulHom_of_ne_one hφ, add_zero]

/-- Whenever `φ ≠ 1` and `v ^ 2 = -1`, the vector `hullGenerator v` belongs to the Euclidean hull
of `systematicCode φ v`. -/
theorem hullGenerator_mem_hull {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F]
    {φ : Eˣ →* Fˣ} (hφ : φ ≠ 1) {v : F} (hv : v ^ 2 = -1) :
    hullGenerator (E := E) v ∈ (systematicCode φ v).hull := by
  let a : E → F := fun _ ↦ 1
  let P : Matrix E E F := codeMatrix φ v
  have hPa : P *ᵥ a = v • a := by
    ext x
    simp only [Matrix.mulVec, dotProduct, P, codeMatrix_apply, a, mul_one, Pi.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_equiv (Equiv.subRight x) (fun i ↦ codeMatrixEntry φ v (i - x))
      (codeMatrixEntry φ v) (fun _ ↦ rfl)]
    exact sum_codeMatrixEntry_eq hφ v
  have hPTa : Pᵀ *ᵥ a = v • a := by
    ext x
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, P, codeMatrix_apply, a, mul_one,
      Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_equiv (Equiv.subLeft x) (fun i ↦ codeMatrixEntry φ v (x - i))
      (codeMatrixEntry φ v) (fun _ ↦ rfl)]
    exact sum_codeMatrixEntry_eq hφ v
  have hgen : a ᵥ* Matrix.fromCols (1 : Matrix E E F) P = hullGenerator v := by
    ext (x | y)
    · simp [Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inl, Matrix.one_apply, a]
    · simp only [Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inr, P, codeMatrix_apply, a,
        one_mul, hullGenerator_inr]
      rw [Fintype.sum_equiv (Equiv.subLeft y) (fun i ↦ codeMatrixEntry φ v (y - i))
        (codeMatrixEntry φ v) (fun _ ↦ rfl)]
      exact sum_codeMatrixEntry_eq hφ v
  rw [← hgen, systematicCode_def, Matrix.vecMul_one_fromCols_mem_hull_iff]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hPTa, Matrix.mulVec_smul,
    hPa, smul_smul, ← sq, hv, neg_one_smul, add_neg_cancel]

/-- Whenever `φ ≠ 1`, `v ^ 2 = -1`, and `systematicCode φ v` has a one-dimensional Euclidean hull,
its hull is spanned by `hullGenerator v` and has minimum Hamming distance `2 * Fintype.card E`. -/
theorem hull_eq_span_hullGenerator {E F : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field F] [DecidableEq F] {φ : Eˣ →* Fˣ} (hφ : φ ≠ 1) {v : F} (hv : v ^ 2 = -1)
    (h1 : (systematicCode φ v).IsOneDimHull) :
    (systematicCode φ v).hull = Submodule.span F {hullGenerator (E := E) v} ∧
      ((systematicCode φ v).hull : Set (E ⊕ E → F)).hammingMinDist = 2 * Fintype.card E := by
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, zero_pow two_ne_zero] at hv
    exact neg_ne_zero.mpr one_ne_zero hv.symm
  have hgen_ne : hullGenerator (E := E) v ≠ 0 := by
    intro hz
    have h0 := congrFun hz (Sum.inl (0 : E))
    simp at h0
  have hspan_le : Submodule.span F {hullGenerator (E := E) v} ≤ (systematicCode φ v).hull :=
    Submodule.span_singleton_le_iff_mem _ _ |>.mpr (hullGenerator_mem_hull hφ hv)
  have hfin_span : Module.finrank F (Submodule.span F {hullGenerator (E := E) v}) = 1 :=
    finrank_span_singleton hgen_ne
  have hEq : (systematicCode φ v).hull = Submodule.span F {hullGenerator (E := E) v} :=
    (Submodule.eq_of_le_of_finrank_eq hspan_le (hfin_span.trans h1.symm)).symm
  have hnorm_smul : ∀ c : F, c ≠ 0 → hammingNorm (c • hullGenerator (E := E) v) =
      2 * Fintype.card E := by
    intro c hc
    have hflt : (Finset.univ.filter fun x : E ⊕ E ↦ (c • hullGenerator v) x ≠ 0) = Finset.univ := by
      ext (x | x)
      · simp [hc]
      · simp [hc, hv0]
    rw [hammingNorm, hflt, Finset.card_univ, Fintype.card_sum, two_mul]
  have hbot : (systematicCode φ v).hull.toAddSubgroup ≠ ⊥ := by
    intro h
    have hmem : hullGenerator (E := E) v ∈ (systematicCode φ v).hull.toAddSubgroup :=
      hullGenerator_mem_hull hφ hv
    rw [h, AddSubgroup.mem_bot] at hmem
    exact hgen_ne hmem
  have hdist : ((systematicCode φ v).hull : Set (E ⊕ E → F)).hammingMinDist =
      2 * Fintype.card E := by
    apply le_antisymm
    · have hle := Set.hammingMinDist_le_hammingNorm
        (C := ((systematicCode φ v).hull : Set (E ⊕ E → F)))
        (Submodule.zero_mem _) (hullGenerator_mem_hull hφ hv) hgen_ne
      have h1norm : hammingNorm (hullGenerator (E := E) v) = 2 * Fintype.card E := by
        simpa using hnorm_smul 1 one_ne_zero
      exact h1norm ▸ hle
    · change 2 * Fintype.card E ≤
        ((systematicCode φ v).hull.toAddSubgroup : Set (E ⊕ E → F)).hammingMinDist
      rw [Set.le_hammingMinDist_iff_hammingNorm hbot]
      intro w hw hw0
      change w ∈ (systematicCode φ v).hull at hw
      rw [hEq, Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      have hc : c ≠ 0 := fun hc0 ↦ hw0 (by simp [hc0])
      exact (hnorm_smul c hc).ge
  exact ⟨hEq, hdist⟩

/-!
### Invertible-Block and Cross-Product Minimum-Distance Helpers
-/

private lemma hammingNorm_sumElim {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F]
    (a b : ι → F) : hammingNorm (Sum.elim a b) = hammingNorm a + hammingNorm b := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Minimum Hamming distance lower bound for a systematic code `[I | P]` with an invertible parity
block `P * Q = 1`: if every nonzero message `a` of weight `≤ s` gives `d ≤ wt(a) + wt(a ᵥ* P)`,
every nonzero vector `b` of weight `≤ s` gives `d ≤ wt(b) + wt(b ᵥ* Q)`, and `d ≤ 2 * (s + 1)`,
then the code has minimum distance at least `d`. -/
theorem le_hammingMinDist_of_invertible_block {ι F : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Field F] [DecidableEq F]
    (P Q : Matrix ι ι F) (hPQ : P * Q = 1) (d s : ℕ) (hd : d ≤ 2 * (s + 1))
    (hP : ∀ a : ι → F, a ≠ 0 → hammingNorm a ≤ s → d ≤ hammingNorm a + hammingNorm (a ᵥ* P))
    (hQ : ∀ b : ι → F, b ≠ 0 → hammingNorm b ≤ s → d ≤ hammingNorm b + hammingNorm (b ᵥ* Q)) :
    d ≤ ((Matrix.fromCols (1 : Matrix ι ι F) P).generatedBy : Set (ι ⊕ ι → F)).hammingMinDist := by
  let G : Matrix ι (ι ⊕ ι) F := Matrix.fromCols (1 : Matrix ι ι F) P
  have hbot : G.generatedBy.toAddSubgroup ≠ ⊥ := by
    intro h
    let i₀ : ι := Classical.arbitrary ι
    let a : ι → F := Pi.single i₀ 1
    have hmem : a ᵥ* G ∈ G.generatedBy.toAddSubgroup := Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    rw [h, AddSubgroup.mem_bot] at hmem
    have h0 := congrFun hmem (Sum.inl i₀)
    simp [G, Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inl, Matrix.one_apply, a] at h0
  change d ≤ (G.generatedBy.toAddSubgroup : Set (ι ⊕ ι → F)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm hbot]
  intro w hw hw0
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
  have hvec : a ᵥ* G = Sum.elim a (a ᵥ* P) := by
    ext (i | j)
    · simp [G, Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inl, Matrix.one_apply]
    · simp [G, Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inr]
  have ha0 : a ≠ 0 := by
    intro hz
    exact hw0 (by simp [hz])
  set b : ι → F := a ᵥ* P
  have hbQ : b ᵥ* Q = a := by
    rw [Matrix.vecMul_vecMul, hPQ, Matrix.vecMul_one]
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hz, Matrix.zero_vecMul] at hbQ
    exact ha0 hbQ.symm
  rw [hvec, hammingNorm_sumElim]
  by_cases ha_le : hammingNorm a ≤ s
  · exact hP a ha0 ha_le
  · by_cases hb_le : hammingNorm b ≤ s
    · have h := hQ b hb0 hb_le
      rw [hbQ] at h
      omega
    · omega

/-- The `2 × 2` determinant `u 0 * v 1 - u 1 * v 0` of two vectors in `Fin 2 → F`. -/
def det2 {F : Type*} [Ring F] (u v : Fin 2 → F) : F :=
  u 0 * v 1 - u 1 * v 0

/-- Unfolding formula for `det2`. -/
@[simp]
theorem det2_apply {F : Type*} [Ring F] (u v : Fin 2 → F) :
    det2 u v = u 0 * v 1 - u 1 * v 0 :=
  rfl

/-- Upper bound on the number of zero entries of `v ᵥ* M` for a `2`-row matrix `M` over a field `F`:
it suffices to bound the number of zero columns of `M` and, for each nonzero column `M.col a`, the
number of columns `M.col k` with `det2 (M.col a) (M.col k) = 0`. -/
theorem card_zero_vecMul_two_le {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (M : Matrix (Fin 2) ι F) (m : ℕ)
    (h0 : (Finset.univ.filter fun k ↦ M.col k = 0).card ≤ m)
    (h1 : ∀ a : ι, M.col a ≠ 0 →
      (Finset.univ.filter fun k ↦ det2 (M.col a) (M.col k) = 0).card ≤ m)
    (v : Fin 2 → F) (hv : v ≠ 0) :
    (Finset.univ.filter fun k ↦ (v ᵥ* M) k = 0).card ≤ m := by
  let Z : Finset ι := Finset.univ.filter fun k ↦ (v ᵥ* M) k = 0
  by_cases hall : ∀ k ∈ Z, M.col k = 0
  · refine (Finset.card_le_card ?_).trans h0
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hall k hk⟩
  · push Not at hall
    obtain ⟨a, haZ, ha0⟩ := hall
    refine (Finset.card_le_card ?_).trans (h1 a ha0)
    intro k hkZ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    have hva : v 0 * M.col a 0 + v 1 * M.col a 1 = 0 := by
      simpa [Z, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.col_apply] using
        (Finset.mem_filter.mp haZ).2
    have hvk : v 0 * M.col k 0 + v 1 * M.col k 1 = 0 := by
      simpa [Z, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.col_apply] using
        (Finset.mem_filter.mp hkZ).2
    have hm0 : v 0 * det2 (M.col a) (M.col k) = 0 := by
      dsimp only [det2]
      linear_combination M.col k 1 * hva - M.col a 1 * hvk
    have hm1 : v 1 * det2 (M.col a) (M.col k) = 0 := by
      dsimp only [det2]
      linear_combination M.col a 0 * hvk - M.col k 0 * hva
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        apply hv
        ext i
        fin_cases i <;> assumption
      exact (mul_eq_zero.mp hm1).resolve_left hv1
    · exact (mul_eq_zero.mp hm0).resolve_left hv0

/-- The 3-dimensional cross product `(u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2,
u 0 * v 1 - u 1 * v 0)` on `Fin 3 → F`. -/
def cross3 {F : Type*} [Ring F] (u v : Fin 3 → F) : Fin 3 → F :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Zeroth coordinate of `cross3`. -/
@[simp]
theorem cross3_zero {F : Type*} [Ring F] (u v : Fin 3 → F) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 :=
  rfl

/-- First coordinate of `cross3`. -/
@[simp]
theorem cross3_one {F : Type*} [Ring F] (u v : Fin 3 → F) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 :=
  rfl

/-- Second coordinate of `cross3`. -/
@[simp]
theorem cross3_two {F : Type*} [Ring F] (u v : Fin 3 → F) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 :=
  rfl

/-- Upper bound on the number of zero entries of `v ᵥ* M` for a `3`-row matrix `M` over a field `F`:
it suffices to bound the zero columns of `M`, the collinear column sets `cross3 (M.col a) (M.col k)
= 0`, and the orthogonal column sets `cross3 (M.col a) (M.col b) ⬝ᵥ M.col k = 0`. -/
theorem card_zero_vecMul_le_of_cross3 {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (M : Matrix (Fin 3) ι F) (m : ℕ)
    (h0 : (Finset.univ.filter fun k ↦ M.col k = 0).card ≤ m)
    (h1 : ∀ a : ι, M.col a ≠ 0 →
      (Finset.univ.filter fun k ↦ cross3 (M.col a) (M.col k) = 0).card ≤ m)
    (h2 : ∀ a b : ι, cross3 (M.col a) (M.col b) ≠ 0 →
      (Finset.univ.filter fun k ↦ cross3 (M.col a) (M.col b) ⬝ᵥ M.col k = 0).card ≤ m)
    (v : Fin 3 → F) (hv : v ≠ 0) :
    (Finset.univ.filter fun k ↦ (v ᵥ* M) k = 0).card ≤ m := by
  let Z : Finset ι := Finset.univ.filter fun k ↦ (v ᵥ* M) k = 0
  by_cases hall0 : ∀ k ∈ Z, M.col k = 0
  · refine (Finset.card_le_card ?_).trans h0
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hall0 k hk⟩
  · push Not at hall0
    obtain ⟨a, haZ, ha0⟩ := hall0
    by_cases hall1 : ∀ k ∈ Z, cross3 (M.col a) (M.col k) = 0
    · refine (Finset.card_le_card ?_).trans (h1 a ha0)
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hall1 k hk⟩
    · push Not at hall1
      obtain ⟨b, hbZ, hab⟩ := hall1
      let x : Fin 3 → F := M.col a
      let y : Fin 3 → F := M.col b
      let w : Fin 3 → F := cross3 x y
      have hva : v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0 := by
        simpa [Z, x, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.col_apply] using
          (Finset.mem_filter.mp haZ).2
      have hvb : v 0 * y 0 + v 1 * y 1 + v 2 * y 2 = 0 := by
        simpa [Z, y, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.col_apply] using
          (Finset.mem_filter.mp hbZ).2
      have hprop01 : v 0 * w 1 = v 1 * w 0 := by
        dsimp only [w, cross3_zero, cross3_one]
        linear_combination x 2 * hvb - y 2 * hva
      have hprop02 : v 0 * w 2 = v 2 * w 0 := by
        dsimp only [w, cross3_zero, cross3_two]
        linear_combination y 1 * hva - x 1 * hvb
      have hprop12 : v 1 * w 2 = v 2 * w 1 := by
        dsimp only [w, cross3_one, cross3_two]
        linear_combination x 0 * hvb - y 0 * hva
      have hprop : ∀ i j : Fin 3, v j * w i = v i * w j := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact hprop01 | exact hprop01.symm | exact hprop02 |
            exact hprop02.symm | exact hprop12 | exact hprop12.symm
      have hw_ex : ∃ i : Fin 3, w i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hab (funext hall)
      obtain ⟨i, hwi⟩ := hw_ex
      let c : F := v i * (w i)⁻¹
      have hvc : v = c • w := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, c]
        have hmul : v j * w i = v i * w j := hprop i j
        calc v j = v j * w i * (w i)⁻¹ := by rw [mul_inv_cancel_right₀ hwi]
          _ = v i * w j * (w i)⁻¹ := by rw [hmul]
          _ = v i * (w i)⁻¹ * w j := by ring
      have hc0 : c ≠ 0 := fun hc ↦ hv (by simp [hvc, hc])
      refine (Finset.card_le_card ?_).trans (h2 a b hab)
      intro k hkZ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      have hvk : v ⬝ᵥ M.col k = 0 := by
        simpa [Z, Matrix.vecMul, dotProduct, Matrix.col_apply] using (Finset.mem_filter.mp hkZ).2
      rw [hvc, smul_dotProduct, smul_eq_mul] at hvk
      exact (mul_eq_zero.mp hvk).resolve_left hc0

end Papers.arxiv_2103_10874

end

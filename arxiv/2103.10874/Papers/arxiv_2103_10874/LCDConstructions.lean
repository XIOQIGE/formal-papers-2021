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

public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.InformationTheory.Coding.SmallHull
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2103_10874.CharacterSums
public import Papers.arxiv_2103_10874.CodeConstruction
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Constructions of LCD Linear Codes from Finite-Field Character Sums

This module formalizes the general theory of Section 4 of Qian, Cao, Lu, and Solé
(`arXiv:2103.10874v1`), developing two families of systematic linear complementary dual (LCD)
codes over $\mathbb{F}_q$ from multiplicative and additive finite-field homomorphisms, together
with shared systematic-code weight, duality, and permutation-equivalence helpers used by the
concrete examples in `LCDExamples.lean` and `LCDExampleB.lean`.

## Main declarations

- `Papers.arxiv_2103_10874.card_units_sub_one`,
  `Papers.arxiv_2103_10874.card_galoisField_two_two`,
  `Papers.arxiv_2103_10874.card_galoisField_five_two`,
  `Papers.arxiv_2103_10874.galoisField_two_two_primRoot_sq`,
  `Papers.arxiv_2103_10874.exists_primRoot_galoisField_two_two`,
  `Papers.arxiv_2103_10874.natCast_prime_pow_ne_zero`,
  `Papers.arxiv_2103_10874.natCast_pow_ne_zero_of_card_eq`,
  `Papers.arxiv_2103_10874.isPrimitiveRoot_of_pow_eq_one`:
  finite-field cardinality, primitive-root, and nonvanishing prime-power cast helpers.
- `Papers.arxiv_2103_10874.constructionA_eigenvalue_zero`,
  `Papers.arxiv_2103_10874.constructionA_eigenvalue_ne_zero`,
  `Papers.arxiv_2103_10874.lcd_constructionA_of_dvd_prime_pow_sub`,
  `Papers.arxiv_2103_10874.lcd_constructionA_of_card_sq`,
  `Papers.arxiv_2103_10874.lcd_constructionA_of_dvd_prime_pow_add`,
  `Papers.arxiv_2103_10874.lcd_constructionA_of_not_dvd_pow_sub`,
  `Papers.arxiv_2103_10874.lcd_constructionA_of_not_dvd_pow_sub_char`:
  Construction A ($v = 0$) eigenvalues and sufficient LCD conditions for $[2r^m, r^m]_q$ codes.
- `Papers.arxiv_2103_10874.constructionBPoly`,
  `Papers.arxiv_2103_10874.constructionBPoly_zero`,
  `Papers.arxiv_2103_10874.constructionBPoly_of_ne_zero`,
  `Papers.arxiv_2103_10874.eval_constructionBPoly`,
  `Papers.arxiv_2103_10874.exists_eval_constructionBPoly_ne_neg_one`,
  `Papers.arxiv_2103_10874.exists_lcd_constructionB`:
  Construction B ($v \in \mathbb{F}_q$) eigenvalue polynomials $f_a(X)$, root-counting bound,
  and existence of $[2r^m, r^m]_q$ LCD codes whenever $q > 2(N + 1)$.
- `Papers.arxiv_2103_10874.hammingNorm_vecMul_one_fromCols`,
  `Papers.arxiv_2103_10874.euclideanDual_generatedBy_one_fromCols`,
  `Papers.arxiv_2103_10874.isMonomialEquivalent_euclideanDual_of_transpose_eq`,
  `Papers.arxiv_2103_10874.isPermutationEquivalent_euclideanDual_of_transpose_eq_neg`,
  `Papers.arxiv_2103_10874.isLCD_iff_of_isPermutationEquivalent`,
  `Papers.arxiv_2103_10874.systematicCode_perm_submatrix`,
  `Papers.arxiv_2103_10874.sum_eq_sum_filter_ne_zero`,
  `Papers.arxiv_2103_10874.hammingMinDist_systematicCode_eq`:
  shared systematic-code weight, duality, LCD invariance, and reindexing helpers.

## Source correspondence

`新建文件夹/qianhullcodes.tex` (`arXiv:2103.10874v1`):
- Section 4, Construction A: `constructionA_eigenvalue_zero`,
  `constructionA_eigenvalue_ne_zero`.
- Section 4, Theorem 4.1: `lcd_constructionA_of_dvd_prime_pow_sub`,
  `lcd_constructionA_of_card_sq`, `lcd_constructionA_of_dvd_prime_pow_add`.
- Section 4, Corollary 4.4: `lcd_constructionA_of_not_dvd_pow_sub`,
  `lcd_constructionA_of_not_dvd_pow_sub_char`.
- Section 4, Construction B: `constructionBPoly`, `constructionBPoly_zero`,
  `constructionBPoly_of_ne_zero`, `eval_constructionBPoly`.
- Section 4, Lemma 4.5: `exists_eval_constructionBPoly_ne_neg_one`.
- Section 4, Theorem 4.6: `exists_lcd_constructionB`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2103_10874

scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Scoped `Fintype` instance on `GaloisField p n`. -/
scoped instance instFintypeGaloisField (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fintype (GaloisField p n) := Fintype.ofFinite _
/-- Scoped classical `DecidableEq` instance on `GaloisField p n`. -/
scoped instance instDecidableEqGaloisField (p : ℕ) [Fact p.Prime] (n : ℕ) :
    DecidableEq (GaloisField p n) := Classical.decEq _

/-!
### Finite-Field Cardinality, Primitive-Root, and Nonvanishing Cast Helpers
-/

/-- For any finite field `L` of cardinality `n`, `n - 1 = Fintype.card Lˣ`. -/
theorem card_units_sub_one {L : Type*} [Field L] [Fintype L] [Fintype Lˣ]
    {n : ℕ} (hL : Fintype.card L = n) : n - 1 = Fintype.card Lˣ := by
  classical
  have h : Fintype.card Lˣ = Fintype.card L - 1 := by convert Fintype.card_units L
  omega

/-- Cardinality of `GaloisField 2 2`: equals `4`. -/
theorem card_galoisField_two_two : Fintype.card (GaloisField 2 2) = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  rfl

/-- Cardinality of `GaloisField 5 2`: equals `25`. -/
theorem card_galoisField_five_two : Fintype.card (GaloisField 5 2) = 25 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 5 2 (by decide)]
  rfl

/-- A commutative monoid element `x` with `x ^ k = 1` (`0 < k`) and `x ^ d ≠ 1` for every
`1 ≤ d < k` is a primitive `k`-th root of unity. -/
theorem isPrimitiveRoot_of_pow_eq_one {M : Type*} [CommMonoid M]
    (x : M) {k : ℕ} (hk : 0 < k) (hk1 : x ^ k = 1)
    (hlt : ∀ d ∈ Finset.Ico 1 k, x ^ d ≠ 1) : IsPrimitiveRoot x k := by
  classical
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hk1, fun l hl ↦ ?_⟩
  have hord_dvd : orderOf x ∣ k := orderOf_dvd_of_pow_eq_one hk1
  have hord_pos : 0 < orderOf x :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hk1⟩)
  have hord_le : orderOf x ≤ k := Nat.le_of_dvd hk hord_dvd
  have hord_eq : orderOf x = k := by
    by_contra hne
    exact hlt (orderOf x) (Finset.mem_Ico.mpr ⟨hord_pos, lt_of_le_of_ne hord_le hne⟩)
      (pow_orderOf_eq_one x)
  exact hord_eq ▸ orderOf_dvd_iff_pow_eq_one.mpr hl

/-- Every primitive cube root of unity in `GaloisField 2 2` satisfies `β ^ 2 + β + 1 = 0`. -/
theorem galoisField_two_two_primRoot_sq {β : (GaloisField 2 2)ˣ}
    (hβ : IsPrimitiveRoot β (4 - 1)) :
    (β : GaloisField 2 2) ^ 2 + (β : GaloisField 2 2) + 1 = 0 := by
  have hpow : (β : GaloisField 2 2) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hβ.pow_eq_one, Units.val_one]
  have hne : (β : GaloisField 2 2) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hβ.ne_one (by decide) (Units.ext h))
  exact (mul_eq_zero.mp (by linear_combination hpow :
    ((β : GaloisField 2 2) - 1) *
      ((β : GaloisField 2 2) ^ 2 + (β : GaloisField 2 2) + 1) = 0)).resolve_left hne

/-- Existence of a primitive element of `(GaloisField 2 2)ˣ` of order `3`. -/
theorem exists_primRoot_galoisField_two_two :
    ∃ β : (GaloisField 2 2)ˣ, IsPrimitiveRoot β (4 - 1) := by
  have hcard : Fintype.card (GaloisField 2 2)ˣ = 3 := by
    rw [Fintype.card_units, card_galoisField_two_two]
  have hlt : 1 < Fintype.card (GaloisField 2 2)ˣ := by omega
  obtain ⟨β, hβ_ne⟩ := Fintype.exists_ne_of_one_lt_card hlt (1 : (GaloisField 2 2)ˣ)
  have hβ_pow : β ^ 3 = 1 := by rw [← hcard]; exact pow_card_eq_one
  refine ⟨β, isPrimitiveRoot_of_pow_eq_one β (by decide) hβ_pow fun d hd hpowd ↦ ?_⟩
  have hd_le : d < 3 := (Finset.mem_Ico.mp hd).2
  have hd_pos : 0 < d := (Finset.mem_Ico.mp hd).1
  rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
  · exact hβ_ne (by simpa using hpowd)
  · exact hβ_ne (by
      calc β = β ^ 3 * β := by rw [hβ_pow, one_mul]
        _ = (β ^ 2) ^ 2 := by rw [← pow_succ, ← pow_mul]
        _ = 1 := by rw [hpowd, one_pow])

/-- In a finite field `E` of cardinality `r ^ m` (`r` prime, `0 < m`), the natural cast of
`p ^ k` is nonzero for any prime `p ≠ r` and `k : ℕ`. -/
theorem natCast_prime_pow_ne_zero {E : Type*} [Field E] [Fintype E] {r m p : ℕ}
    (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hp : p.Prime) (hpr : p ≠ r) (k : ℕ) : ((p ^ k : ℕ) : E) ≠ 0 := by
  let _ : CharP E r := charP_of_card_eq_prime_pow hr hm hE
  let _ : NeZero (p : E) := neZero_natCast_of_prime_ne E hr hp hpr.symm
  rw [Nat.cast_pow]
  exact pow_ne_zero k (NeZero.ne (p : E))

/-- In a finite field `E` of cardinality `r ^ m` (`r` prime, `0 < m`), the natural cast of
`q ^ k` is nonzero whenever `q = |F|` for a finite field `F` of characteristic `p ≠ r`. -/
theorem natCast_pow_ne_zero_of_card_eq {E : Type*} [Field E] [Fintype E] {r m p q : ℕ}
    (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hp : p.Prime) {F : Type*} [Field F] [Fintype F] [CharP F p]
    (hF : Fintype.card F = q) (hpr : p ≠ r) (k : ℕ) : ((q ^ k : ℕ) : E) ≠ 0 := by
  obtain ⟨p', hcp', n, _, hn⟩ := FiniteField.card' F
  have hp_eq : p' = p := CharP.eq F hcp' ‹CharP F p›
  have hq : q = p ^ (n : ℕ) := hF.symm.trans (hp_eq ▸ hn)
  rw [hq, ← pow_mul]
  exact natCast_prime_pow_ne_zero hr hm hE hp hpr ((n : ℕ) * k)

private lemma neg_one_pow_prime_pow {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    (s : ℕ) : (-1 : K) ^ (p ^ s) = -1 := by
  rcases hp.eq_two_or_odd with hp2 | hodd
  · let _ : CharP K 2 := hp2 ▸ ‹CharP K p›
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hm1 : (-1 : K) = 1 := by linear_combination -h2
    rw [hm1, one_pow]
  · exact (Nat.odd_iff.mpr hodd).pow.neg_one_pow

private lemma with_algebraicClosure_primRoot
    {E F : Type*} [Field E] [Fintype E] [Field F]
    {r m p : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hp : p.Prime) [CharP F p] (hpr : p ≠ r) {P : Prop}
    (h : ∀ [NeZero r] [Algebra (ZMod r) E] [CharP (AlgebraicClosure F) p]
      (ζ : (AlgebraicClosure F)ˣ), IsPrimitiveRoot ζ r → P) : P := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let _ : CharP E r := charP_of_card_eq_prime_pow hr hm hE
  let _ : Algebra (ZMod r) E := ZMod.algebra E r
  let _ : NeZero (r : F) := neZero_natCast_of_prime_ne F hp hr hpr
  let _ : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap' F p
  exact h (canonicalPrimRoot F r) (isPrimitiveRoot_canonicalPrimRoot F r)

/-!
### Construction A (`v = 0`): Eigenvalues and Sufficient LCD Conditions
-/

/-- Construction A eigenvalue at `a = 0`: when `1 < N`, `λ_0 = 0`. -/
theorem constructionA_eigenvalue_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Fintype Eˣ] [Algebra (ZMod r) E]
    [Field F] [Fintype Fˣ] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r)
    {α : Eˣ} {β : Fˣ} {k m' N : ℕ}
    (hα : IsPrimitiveRoot α k) (hβ : IsPrimitiveRoot β m')
    (hk : k = Fintype.card Eˣ) (hm' : m' = Fintype.card Fˣ)
    (hNk : N ∣ k) (hNm : N ∣ m') (hN : 1 < N) :
    codeMatrixEigenvalue r ζ hζ (mulHomOfPrimRoots hα hβ hk hm' hNk hNm) 0 0 = 0 :=
  codeMatrixEigenvalue_zero_of_ne_one_of_eq_zero r ζ hζ _
    (ne_one_mulHomOfPrimRoots hα hβ hk hm' hNk hNm hN)

/-- Construction A eigenvalue at `a ≠ 0`: `λ_a = φ_K(-1) * g(φ_K, χ_a) ^ 2`. -/
theorem constructionA_eigenvalue_ne_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) :
    ∀ a : E, a ≠ 0 →
      codeMatrixEigenvalue r ζ hζ φ 0 a =
        ((liftMulHom (K := K) φ (-1) : Kˣ) : K) *
          (gaussPairSum (liftMulHom φ) (traceAddChar r ζ hζ a)) ^ 2 :=
  fun a _ ↦ codeMatrixEigenvalue_of_eq_zero r ζ hζ φ a

private lemma liftMulHom_pow_eq_one {E F K : Type*} [Field E] [Field F] [Field K] [Algebra F K]
    {φ : Eˣ →* Fˣ} {N : ℕ} (hφN : φ ^ N = 1) :
    (liftMulHom (K := K) φ) ^ N = 1 := by
  ext x
  rw [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val,
    liftMulHom_apply, ← map_pow, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hφN,
    MonoidHom.one_apply, Units.val_one, map_one, Units.val_one]

private lemma lcd_constructionA_of_dvd_prime_pow_sub_aux
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F]
    {r m N p : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) (hφN : φ ^ N = 1)
    (hs : ∃ s : ℕ, 0 < s ∧ N ∣ p ^ s - 1 ∧
      (φ (Units.mk0 ((p ^ (2 * s) : ℕ) : E)
        (natCast_prime_pow_ne_zero hr hm hE hp hpr (2 * s))) : F) ≠ 1) :
    (systematicCode φ 0).IsLCD := by
  obtain ⟨s, _, hNps, hφ_ne⟩ := hs
  refine with_algebraicClosure_primRoot (F := F) hr hm hE hp hpr fun ζ hζ ↦ ?_
  let K := AlgebraicClosure F
  refine isLCD_systematicCode_of_eigenvalue_ne_neg_one hr ζ hζ φ 0 fun a hlam ↦ ?_
  by_cases ha : a = 0
  · subst ha
    rw [codeMatrixEigenvalue_zero_of_ne_one_of_eq_zero r ζ hζ φ hφ] at hlam
    exact absurd hlam.symm (neg_ne_zero.mpr one_ne_zero)
  · rw [codeMatrixEigenvalue_of_eq_zero] at hlam
    let φK : Eˣ →* Kˣ := liftMulHom (K := K) φ
    let g : K := gaussPairSum φK (traceAddChar r ζ hζ a)
    have hφKN : φK ^ N = 1 := liftMulHom_pow_eq_one hφN
    have hφK_pow : φK ^ (p ^ s) = φK := by
      have h1 : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
      obtain ⟨k, hk⟩ := hNps
      have hps : p ^ s = N * k + 1 := by omega
      rw [hps, pow_add, pow_mul, pow_one, hφKN, one_pow, one_mul]
    let ups : Eˣ := Units.mk0 ((p ^ s : ℕ) : E) (natCast_prime_pow_ne_zero hr hm hE hp hpr s)
    have hups_sq : ups ^ 2 =
        Units.mk0 ((p ^ (2 * s) : ℕ) : E)
          (natCast_prime_pow_ne_zero hr hm hE hp hpr (2 * s)) := by
      ext; simp [ups, ← Nat.cast_pow, ← pow_mul, mul_comm s 2]
    have hg_pow : g ^ (p ^ s) = ((φK⁻¹ ups : Kˣ) : K) * g := by
      dsimp only [g]
      rw [gaussPairSum_pow_prime_pow hp, hφK_pow, traceAddChar_pow, mul_comm ((p ^ s : ℕ) : E) a]
      exact gaussPairSum_traceAddChar_mul r ζ hζ φK a ups
    have hpow : (((φK (-1) : Kˣ) : K) * g ^ 2) ^ (p ^ s) = (-1 : K) ^ (p ^ s) :=
      congrArg (· ^ (p ^ s)) hlam
    rw [mul_pow, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hφK_pow,
      pow_right_comm g 2 (p ^ s), hg_pow, neg_one_pow_prime_pow hp s] at hpow
    have hpow' : ((φK⁻¹ ups : Kˣ) : K) ^ 2 * (((φK (-1) : Kˣ) : K) * g ^ 2) = -1 := by
      linear_combination hpow
    rw [hlam, mul_neg_one, neg_inj] at hpow'
    have hval1 : ((φK (ups ^ 2) : Kˣ) : K) = 1 := by
      have hinv : ((φK (ups ^ 2) : Kˣ) : K) * ((φK⁻¹ ups : Kˣ) : K) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← map_pow, MonoidHom.inv_apply,
          ← map_inv, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [hpow', mul_one] at hinv
      exact hinv
    rw [hups_sq, liftMulHom_apply, ← map_one (algebraMap F K)] at hval1
    exact hφ_ne ((algebraMap F K).injective hval1)

/-- Sufficient LCD criterion for Construction A when `N ∣ p ^ s - 1`: if there exists `s > 0`
such that `N ∣ p ^ s - 1` and `φ(p ^ (2 * s)) ≠ 1` in `F`, then `systematicCode φ 0` is an LCD
code over `F`. -/
theorem lcd_constructionA_of_dvd_prime_pow_sub
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F] [Fintype F] [Fintype Fˣ]
    {r m N p q : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1)
    (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (hF : Fintype.card F = q) (hNq : N ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1))
    (hs : ∃ s : ℕ, 0 < s ∧ N ∣ p ^ s - 1 ∧
      (mulHomOfPrimRoots hα hβ (card_units_sub_one hE) (card_units_sub_one hF) hNr hNq
        (Units.mk0 ((p ^ (2 * s) : ℕ) : E)
          (natCast_prime_pow_ne_zero hr hm hE hp hpr (2 * s))) : F) ≠ 1) :
    (systematicCode
      (mulHomOfPrimRoots hα hβ (card_units_sub_one hE) (card_units_sub_one hF) hNr hNq)
      0).IsLCD := by
  let hk := card_units_sub_one hE
  let hm' := card_units_sub_one hF
  exact lcd_constructionA_of_dvd_prime_pow_sub_aux hr hm hE hp hpr _
    (ne_one_mulHomOfPrimRoots hα hβ hk hm' hNr hNq hN)
    (pow_order_mulHomOfPrimRoots hα hβ hk hm' hNr hNq) hs

/-- Specialization of the `N ∣ p ^ s - 1` Construction A LCD criterion to `p ^ s = q`: if
`φ(q ^ 2) ≠ 1` in `F`, then `systematicCode φ 0` is an LCD code over `F`. -/
theorem lcd_constructionA_of_card_sq
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F] [Fintype F] [Fintype Fˣ]
    {r m N p q : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1)
    (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (hF : Fintype.card F = q) (hNq : N ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1))
    (hq2 : (mulHomOfPrimRoots hα hβ (card_units_sub_one hE) (card_units_sub_one hF) hNr hNq
      (Units.mk0 ((q ^ 2 : ℕ) : E)
        (natCast_pow_ne_zero_of_card_eq hr hm hE hp hF hpr 2)) : F) ≠ 1) :
    (systematicCode
      (mulHomOfPrimRoots hα hβ (card_units_sub_one hE) (card_units_sub_one hF) hNr hNq)
      0).IsLCD := by
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  have hq_eq : q = p ^ (n : ℕ) := hF.symm.trans hn
  refine lcd_constructionA_of_dvd_prime_pow_sub hr hm hE hN hNr hp hpr hF hNq hα hβ
    ⟨(n : ℕ), n.pos, hq_eq ▸ hNq, ?_⟩
  have hu :
      (Units.mk0 ((p ^ (2 * (n : ℕ)) : ℕ) : E)
        (natCast_prime_pow_ne_zero hr hm hE hp hpr (2 * (n : ℕ)))) =
      (Units.mk0 ((q ^ 2 : ℕ) : E)
        (natCast_pow_ne_zero_of_card_eq hr hm hE hp hF hpr 2)) := by
    ext; simp [hq_eq, ← pow_mul, mul_comm (n : ℕ) 2]
  rw [hu]
  exact hq2

private lemma lcd_constructionA_of_dvd_prime_pow_add_aux
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F]
    {r m N p : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (φ : Eˣ →* Fˣ) (hφ : φ ≠ 1) (hφN : φ ^ N = 1)
    (hs : ∃ s : ℕ, 0 < s ∧ N ∣ p ^ s + 1 ∧
      (((φ (Units.mk0 ((p ^ s : ℕ) : E)
        (natCast_prime_pow_ne_zero hr hm hE hp hpr s)))⁻¹ ^ 2 : Fˣ) : F) ≠
        (r : F) ^ (2 * m)) :
    (systematicCode φ 0).IsLCD := by
  obtain ⟨s, _, hNps, hφ_ne⟩ := hs
  refine with_algebraicClosure_primRoot (F := F) hr hm hE hp hpr fun ζ hζ ↦ ?_
  let K := AlgebraicClosure F
  refine isLCD_systematicCode_of_eigenvalue_ne_neg_one hr ζ hζ φ 0 fun a hlam ↦ ?_
  by_cases ha : a = 0
  · subst ha
    rw [codeMatrixEigenvalue_zero_of_ne_one_of_eq_zero r ζ hζ φ hφ] at hlam
    exact absurd hlam.symm (neg_ne_zero.mpr one_ne_zero)
  · rw [codeMatrixEigenvalue_of_eq_zero] at hlam
    let φK : Eˣ →* Kˣ := liftMulHom (K := K) φ
    have hφK : φK ≠ 1 := (liftMulHom_ne_one_iff φ).mpr hφ
    let χa : AddChar E Kˣ := traceAddChar r ζ hζ a
    have hχa : χa ≠ 1 := (traceAddChar_ne_one_iff hr ζ hζ a).mpr ha
    let g : K := gaussPairSum φK χa
    have hφKN : φK ^ N = 1 := liftMulHom_pow_eq_one hφN
    have hφK_pow : φK ^ (p ^ s) = φK⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      obtain ⟨k, hk⟩ := hNps
      rw [← pow_succ, hk, pow_mul, hφKN, one_pow]
    let ups : Eˣ := Units.mk0 ((p ^ s : ℕ) : E) (natCast_prime_pow_ne_zero hr hm hE hp hpr s)
    have hups_val : ((p ^ s : ℕ) : E) = (ups : E) := rfl
    have hg_pow : g ^ (p ^ s) = ((φK ups : Kˣ) : K) * ((φK (-1) : Kˣ) : K) *
        conjGaussPairSum φK χa := by
      dsimp only [g]
      rw [gaussPairSum_pow_prime_pow hp, hφK_pow, traceAddChar_pow, mul_comm ((p ^ s : ℕ) : E) a,
        hups_val, gaussPairSum_traceAddChar_mul r ζ hζ φK⁻¹ a ups, inv_inv,
        gaussPairSum_inv_left_eq_conj, mul_assoc]
    have hpow : (((φK (-1) : Kˣ) : K) * g ^ 2) ^ (p ^ s) = (-1 : K) ^ (p ^ s) :=
      congrArg (· ^ (p ^ s)) hlam
    rw [mul_pow, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hφK_pow,
      pow_right_comm g 2 (p ^ s), hg_pow, neg_one_pow_prime_pow hp s] at hpow
    have hm1_inv : φK⁻¹ (-1) = φK (-1) := by rw [MonoidHom.inv_apply, ← map_inv, inv_neg_one]
    have hm1_sq : ((φK (-1) : Kˣ) : K) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
    have hnorm_sq : (g * conjGaussPairSum φK χa) ^ 2 = (r : K) ^ (2 * m) := by
      rw [gaussPairSum_mul_conjGaussPairSum hφK hχa, hE, Nat.cast_pow, ← pow_mul, mul_comm m 2]
    have hprod : (((φK (-1) : Kˣ) : K) * g ^ 2) *
        (((φK⁻¹ (-1) : Kˣ) : K) * (((φK ups : Kˣ) : K) * ((φK (-1) : Kˣ) : K) *
          conjGaussPairSum φK χa) ^ 2) = (-1 : K) * (-1 : K) := by
      rw [hlam, hpow]
    have hcalc : ((φK ups : Kˣ) : K) ^ 2 * (r : K) ^ (2 * m) = 1 := by
      calc ((φK ups : Kˣ) : K) ^ 2 * (r : K) ^ (2 * m)
          = ((φK ups : Kˣ) : K) ^ 2 * (g * conjGaussPairSum φK χa) ^ 2 := by rw [hnorm_sq]
        _ = ((φK (-1) : Kˣ) : K) ^ 2 * ((φK (-1) : Kˣ) : K) ^ 2 *
              ((φK ups : Kˣ) : K) ^ 2 * (g * conjGaussPairSum φK χa) ^ 2 := by
            rw [hm1_sq, one_mul, one_mul]
        _ = (((φK (-1) : Kˣ) : K) * g ^ 2) *
              (((φK⁻¹ (-1) : Kˣ) : K) * (((φK ups : Kˣ) : K) * ((φK (-1) : Kˣ) : K) *
                conjGaussPairSum φK χa) ^ 2) := by rw [hm1_inv]; ring
        _ = (-1 : K) * (-1 : K) := hprod
        _ = 1 := by ring
    have hinv_eq : (((φ ups)⁻¹ ^ 2 : Fˣ) : F) = (r : F) ^ (2 * m) := by
      refine (algebraMap F K).injective ?_
      have hmap_lhs : algebraMap F K (((φ ups)⁻¹ ^ 2 : Fˣ) : F) =
          ((φK ups : Kˣ)⁻¹ : K) ^ 2 := by
        simp [φK, liftMulHom_apply]
      have hmap_rhs : algebraMap F K ((r : F) ^ (2 * m)) = (r : K) ^ (2 * m) := by simp
      rw [hmap_lhs, hmap_rhs]
      have hunit_ne : ((φK ups : Kˣ) : K) ≠ 0 := (φK ups).ne_zero
      calc ((φK ups : Kˣ)⁻¹ : K) ^ 2
          = ((φK ups : Kˣ)⁻¹ : K) ^ 2 * (((φK ups : Kˣ) : K) ^ 2 * (r : K) ^ (2 * m)) := by
            rw [hcalc, mul_one]
        _ = (((φK ups : Kˣ)⁻¹ : K) * ((φK ups : Kˣ) : K)) ^ 2 * (r : K) ^ (2 * m) := by ring
        _ = (r : K) ^ (2 * m) := by rw [inv_mul_cancel₀ hunit_ne, one_pow, one_mul]
    exact hφ_ne hinv_eq

/-- Sufficient LCD criterion for Construction A when `N ∣ p ^ s + 1`: if there exists `s > 0`
such that `N ∣ p ^ s + 1` and `φ(p ^ (-2 * s)) ≠ r ^ (2 * m)` in `F`, then `systematicCode φ 0`
is an LCD code over `F`. -/
theorem lcd_constructionA_of_dvd_prime_pow_add
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F] [Fintype F] [Fintype Fˣ]
    {r m N p q : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1)
    (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (hF : Fintype.card F = q) (hNq : N ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1))
    (hs : ∃ s : ℕ, 0 < s ∧ N ∣ p ^ s + 1 ∧
      (((mulHomOfPrimRoots hα hβ (card_units_sub_one hE) (card_units_sub_one hF) hNr hNq
        (Units.mk0 ((p ^ s : ℕ) : E)
          (natCast_prime_pow_ne_zero hr hm hE hp hpr s)))⁻¹ ^ 2 : Fˣ) : F) ≠
        (r : F) ^ (2 * m)) :
    (systematicCode
      (mulHomOfPrimRoots hα hβ (card_units_sub_one hE) (card_units_sub_one hF) hNr hNq)
      0).IsLCD := by
  let hk := card_units_sub_one hE
  let hm' := card_units_sub_one hF
  exact lcd_constructionA_of_dvd_prime_pow_add_aux hr hm hE hp hpr _
    (ne_one_mulHomOfPrimRoots hα hβ hk hm' hNr hNq hN)
    (pow_order_mulHomOfPrimRoots hα hβ hk hm' hNr hNq) hs

/-- Arithmetic sufficient LCD criterion for Construction A when `N ∣ p ^ s - 1`: if there exists
`s > 0` such that `N ∣ p ^ s - 1` and `¬ (r ∣ p ^ (2 * s * ((r ^ m - 1) / N)) - 1)`, then
`systematicCode φ 0` is an LCD code over `F`. -/
theorem lcd_constructionA_of_not_dvd_pow_sub
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F] [Fintype F] [Fintype Fˣ]
    {r m N p q : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1)
    (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (hF : Fintype.card F = q) (hNq : N ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1))
    (hs : ∃ s : ℕ, 0 < s ∧ N ∣ p ^ s - 1 ∧
      ¬ (r ∣ p ^ (2 * s * ((r ^ m - 1) / N)) - 1)) :
    (systematicCode
      (mulHomOfPrimRoots hα hβ (card_units_sub_one hE) (card_units_sub_one hF) hNr hNq)
      0).IsLCD := by
  obtain ⟨s, hs_pos, hNps, hndvd⟩ := hs
  refine lcd_constructionA_of_dvd_prime_pow_sub hr hm hE hN hNr hp hpr hF hNq hα hβ
    ⟨s, hs_pos, hNps, fun h1 ↦ hndvd ?_⟩
  let hk := card_units_sub_one hE
  let hm' := card_units_sub_one hF
  let φ := mulHomOfPrimRoots hα hβ hk hm' hNr hNq
  let up2s : Eˣ := Units.mk0 ((p ^ (2 * s) : ℕ) : E)
    (natCast_prime_pow_ne_zero hr hm hE hp hpr (2 * s))
  have hker : up2s ∈ φ.ker := (MonoidHom.mem_ker (f := φ)).mpr (Units.ext h1)
  obtain ⟨i, hi⟩ := (mem_ker_mulHomOfPrimRoots_iff hα hβ hk hm' hNr hNq up2s).mp hker
  have hpow_one : up2s ^ ((r ^ m - 1) / N) = 1 := by
    rw [hi, ← pow_mul, ← pow_mul, mul_left_comm N i, Nat.mul_div_cancel' hNr,
      pow_mul, pow_right_comm, hα.pow_eq_one, one_pow]
  have hE_one : ((p ^ (2 * s * ((r ^ m - 1) / N)) : ℕ) : E) = 1 := by
    have hval := congrArg (fun u : Eˣ ↦ (u : E)) hpow_one
    simpa [up2s, ← Nat.cast_pow, ← pow_mul] using hval
  let _ : CharP E r := charP_of_card_eq_prime_pow hr hm hE
  have hpos : 1 ≤ p ^ (2 * s * ((r ^ m - 1) / N)) := Nat.one_le_pow _ p hp.pos
  rw [← CharP.cast_eq_zero_iff E r, Nat.cast_sub hpos, Nat.cast_one, hE_one, sub_self]

/-- Arithmetic sufficient LCD criterion for Construction A when `N ∣ p ^ s + 1`: if there exists
`s > 0` such that `N ∣ p ^ s + 1` and `¬ (p ∣ r ^ (2 * m * N) - 1)`, then `systematicCode φ 0`
is an LCD code over `F`. -/
theorem lcd_constructionA_of_not_dvd_pow_sub_char
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F] [Fintype F] [Fintype Fˣ]
    {r m N p q : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1)
    (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (hF : Fintype.card F = q) (hNq : N ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1))
    (hs : ∃ s : ℕ, 0 < s ∧ N ∣ p ^ s + 1 ∧ ¬ (p ∣ r ^ (2 * m * N) - 1)) :
    (systematicCode
      (mulHomOfPrimRoots hα hβ (card_units_sub_one hE) (card_units_sub_one hF) hNr hNq)
      0).IsLCD := by
  obtain ⟨s, hs_pos, hNps, hndvd⟩ := hs
  refine lcd_constructionA_of_dvd_prime_pow_add hr hm hE hN hNr hp hpr hF hNq hα hβ
    ⟨s, hs_pos, hNps, fun hEq ↦ hndvd ?_⟩
  let hk := card_units_sub_one hE
  let hm' := card_units_sub_one hF
  let φ := mulHomOfPrimRoots hα hβ hk hm' hNr hNq
  let ups : Eˣ := Units.mk0 ((p ^ s : ℕ) : E) (natCast_prime_pow_ne_zero hr hm hE hp hpr s)
  have hpowN := congrArg (· ^ N) hEq
  have hlhs : ((((φ ups)⁻¹ ^ 2 : Fˣ) : F)) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_right_comm, ← MonoidHom.inv_apply, ← MonoidHom.pow_apply,
      inv_pow, pow_order_mulHomOfPrimRoots hα hβ hk hm' hNr hNq, inv_one,
      MonoidHom.one_apply, one_pow, Units.val_one]
  have hrhs : ((r : F) ^ (2 * m)) ^ N = ((r ^ (2 * m * N) : ℕ) : F) := by
    rw [← pow_mul, Nat.cast_pow]
  have hpos : 1 ≤ r ^ (2 * m * N) := Nat.one_le_pow _ r hr.pos
  rw [← CharP.cast_eq_zero_iff F p, Nat.cast_sub hpos, Nat.cast_one, ← hrhs, ← hpowN, hlhs,
    sub_self]

/-!
### Construction B (`v ∈ F`): Eigenvalue Polynomials and Existence of LCD Codes
-/

/-- Quadratic polynomial `f_a(X) ∈ K[X]` giving the eigenvalue `λ_a = f_a(v_K)` of `P * Pᵀ` for
Construction B: `X ^ 2` for `a = 0`, and
`X ^ 2 + C ((1 + φ_K(-1)) * φ_K⁻¹(a) * g(φ_K, χ_1)) * X +`
`C (φ_K(-1) * (φ_K⁻¹(a) * g(φ_K, χ_1)) ^ 2)` for `a ≠ 0`. -/
def constructionBPoly (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) (a : E) : K[X] :=
  let _ := Classical.decEq E
  if ha : a = 0 then
    X ^ 2
  else
    let φK := liftMulHom (K := K) φ
    let c : K := (φK⁻¹ (Units.mk0 a ha) : K) * gaussPairSum φK (traceAddChar r ζ hζ 1)
    X ^ 2 + C ((1 + (φK (-1) : K)) * c) * X + C ((φK (-1) : K) * c ^ 2)

/-- Specialization of `constructionBPoly` at `a = 0`: equals `X ^ 2`. -/
@[simp]
theorem constructionBPoly_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) :
    constructionBPoly r ζ hζ φ (0 : E) = X ^ 2 := by
  rw [constructionBPoly]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Specialization of `constructionBPoly` at `a ≠ 0`. -/
theorem constructionBPoly_of_ne_zero (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) (φ : Eˣ →* Fˣ) {a : E} (ha : a ≠ 0) :
    constructionBPoly r ζ hζ φ a =
      let φK := liftMulHom (K := K) φ
      let c : K := (φK⁻¹ (Units.mk0 a ha) : K) * gaussPairSum φK (traceAddChar r ζ hζ 1)
      X ^ 2 + C ((1 + (φK (-1) : K)) * c) * X + C ((φK (-1) : K) * c ^ 2) := by
  rw [constructionBPoly]
  split_ifs with h
  · exact absurd h ha
  · rfl

/-- Evaluation of `constructionBPoly` at `algebraMap F K v` equals `codeMatrixEigenvalue` when
`φ ≠ 1`. -/
theorem eval_constructionBPoly (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E] [Field F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) {φ : Eˣ →* Fˣ} (hφ : φ ≠ 1) (v : F) (a : E) :
    eval (algebraMap F K v) (constructionBPoly r ζ hζ φ a) =
      codeMatrixEigenvalue r ζ hζ φ v a := by
  by_cases ha : a = 0
  · subst ha
    rw [constructionBPoly_zero, eval_pow, eval_X,
      codeMatrixEigenvalue_zero_of_ne_one r ζ hζ φ v hφ]
  · rw [constructionBPoly_of_ne_zero r ζ hζ φ ha, codeMatrixEigenvalue_def]
    let u : Eˣ := Units.mk0 a ha
    have hg : gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ a) =
        ((liftMulHom (K := K) φ)⁻¹ u : K) *
          gaussPairSum (liftMulHom (K := K) φ) (traceAddChar r ζ hζ 1) :=
      gaussPairSum_traceAddChar_unit r ζ hζ (liftMulHom (K := K) φ) u
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [hg]
    ring

private lemma quadratic_add_one_ne_zero_and_natDegree {K : Type*} [Field K] (b c : K) :
    (X ^ 2 + C b * X + C c + 1 : K[X]) ≠ 0 ∧
      (X ^ 2 + C b * X + C c + 1 : K[X]).natDegree ≤ 2 := by
  have heq : (X ^ 2 + C b * X + C c + 1 : K[X]) = X ^ 2 + (C b * X + C (c + 1)) := by
    rw [← C_1, add_assoc (X ^ 2 + C b * X), ← C_add]; ring
  have hdeg_lin : (C b * X + C (c + 1) : K[X]).natDegree < (X ^ 2 : K[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_add_le _ _).trans_lt
      (max_lt ((natDegree_C_mul_le b X).trans_lt (by simp)) (by simp))
  rw [heq]
  have hdeg : (X ^ 2 + (C b * X + C (c + 1)) : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg_lin, natDegree_X_pow]
  refine ⟨fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) ?_, hdeg.le⟩
  have hcoeff : (X ^ 2 + (C b * X + C (c + 1)) : K[X]).coeff 2 = 0 := by rw [h0, coeff_zero]
  have hlin2 : (C b * X + C (c + 1) : K[X]).coeff 2 = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow] at hdeg_lin; exact hdeg_lin)
  rw [coeff_add, coeff_X_pow_self, hlin2, add_zero] at hcoeff
  exact hcoeff

/-- Root-counting bound for Construction B: for a multiplicative homomorphism `φ : Eˣ →* Fˣ`
satisfying `φ ^ N = 1` with `0 < N`, if `2 * (N + 1) < q` where `q = Fintype.card F`, then there
exists `v : F` such that `eval (algebraMap F K v) (constructionBPoly r ζ hζ φ a) ≠ -1` for all
`a : E`. -/
theorem exists_eval_constructionBPoly_ne_neg_one (r : ℕ) [NeZero r] {E F K : Type*}
    [Field E] [Fintype E] [Algebra (ZMod r) E]
    [Field F] [Fintype F] [Field K] [Algebra F K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ r) {φ : Eˣ →* Fˣ}
    {N q : ℕ} (hN : 0 < N) (hφN : φ ^ N = 1)
    (hF : Fintype.card F = q) (hq : 2 * (N + 1) < q) :
    ∃ v : F, ∀ a : E,
      eval (algebraMap F K v) (constructionBPoly r ζ hζ φ a) ≠ -1 := by
  classical
  let _ := Fintype.ofFinite Eˣ
  let Sφ : Finset F := Finset.univ.image (fun u : Eˣ ↦ (φ u : F))
  have hSφ_sub : Sφ ⊆ (X ^ N - C (1 : F) : F[X]).roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hN (1 : F))]
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, ← Units.val_pow_eq_pow_val,
      ← MonoidHom.pow_apply, hφN, MonoidHom.one_apply, Units.val_one, sub_self]
  have hSφ_card : Sφ.card ≤ N :=
    (Finset.card_le_card hSφ_sub).trans
      ((Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (le_of_eq (natDegree_X_pow_sub_C (n := N) (a := (1 : F))))))
  let φK := liftMulHom (K := K) φ
  let g1 : K := gaussPairSum φK (traceAddChar r ζ hζ 1)
  let polyOfVal : F → K[X] := fun y ↦
    let c : K := algebraMap F K y⁻¹ * g1
    X ^ 2 + C ((1 + (φK (-1) : K)) * c) * X + C ((φK (-1) : K) * c ^ 2) + 1
  let PolySet : Finset K[X] := Finset.univ.image (fun a : E ↦ constructionBPoly r ζ hζ φ a + 1)
  have hPoly_sub : PolySet ⊆ insert (X ^ 2 + 1 : K[X]) (Sφ.image polyOfVal) := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨a, _, rfl⟩
    by_cases ha : a = 0
    · subst ha; rw [constructionBPoly_zero]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(φ (Units.mk0 a ha) : F),
        Finset.mem_image.mpr ⟨Units.mk0 a ha, Finset.mem_univ _, rfl⟩, ?_⟩)
      rw [constructionBPoly_of_ne_zero r ζ hζ φ ha]
      have hinv : algebraMap F K ((φ (Units.mk0 a ha) : F))⁻¹ =
          (φK⁻¹ (Units.mk0 a ha) : K) := by simp [φK, liftMulHom_apply]
      dsimp only [polyOfVal]; rw [hinv]
  have hPoly_card : PolySet.card ≤ N + 1 :=
    (Finset.card_le_card hPoly_sub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans hSφ_card) 1))
  have hPoly_deg : ∀ f ∈ PolySet, f ≠ 0 ∧ f.natDegree ≤ 2 := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨a, _, rfl⟩
    by_cases ha : a = 0
    · subst ha; rw [constructionBPoly_zero]
      simpa using quadratic_add_one_ne_zero_and_natDegree (0 : K) 0
    · rw [constructionBPoly_of_ne_zero r ζ hζ φ ha]
      exact quadratic_add_one_ne_zero_and_natDegree _ _
  let Bad : Finset F := Finset.univ.filter
    (fun v : F ↦ ∃ a : E, eval (algebraMap F K v) (constructionBPoly r ζ hζ φ a) = -1)
  have hBad_sub :
      Bad.image (algebraMap F K) ⊆ PolySet.biUnion (fun f ↦ f.roots.toFinset) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
    rcases (Finset.mem_filter.mp hv).2 with ⟨a, ha⟩
    have hf_mem : constructionBPoly r ζ hζ φ a + 1 ∈ PolySet :=
      Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨constructionBPoly r ζ hζ φ a + 1, hf_mem, ?_⟩
    rw [Multiset.mem_toFinset, mem_roots (hPoly_deg _ hf_mem).1, IsRoot.def, eval_add,
      eval_one, ha, neg_add_cancel]
  have hBad_card : Bad.card ≤ 2 * (N + 1) := by
    calc Bad.card = (Bad.image (algebraMap F K)).card :=
          (Finset.card_image_of_injective Bad (algebraMap F K).injective).symm
      _ ≤ (PolySet.biUnion (fun f ↦ f.roots.toFinset)).card := Finset.card_le_card hBad_sub
      _ ≤ ∑ f ∈ PolySet, f.roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ PolySet, 2 := Finset.sum_le_sum fun f hf ↦
          (Multiset.toFinset_card_le _).trans ((card_roots' f).trans (hPoly_deg f hf).2)
      _ = 2 * PolySet.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (N + 1) := Nat.mul_le_mul_left 2 hPoly_card
  have hlt : Bad.card < (Finset.univ : Finset F).card := by rw [Finset.card_univ, hF]; omega
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨v, fun a ha ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨a, ha⟩⟩)⟩

/-- Existence of LCD codes via Construction B: under the finite-field homomorphism setup with
`1 < N`, `N ∣ r ^ m - 1`, `N ∣ q - 1`, and `2 * (N + 1) < q`, there exists `v : F` such that
`systematicCode φ v` is an LCD code over `F`. -/
theorem exists_lcd_constructionB
    {E F : Type*} [Field E] [Fintype E] [DecidableEq E] [Field F] [Fintype F] [Fintype Fˣ]
    {r m N p q : ℕ} (hr : r.Prime) (hm : 0 < m) (hE : Fintype.card E = r ^ m)
    (hN : 1 < N) (hNr : N ∣ r ^ m - 1)
    (hp : p.Prime) [CharP F p] (hpr : p ≠ r)
    (hF : Fintype.card F = q) (hNq : N ∣ q - 1)
    {α : Eˣ} {β : Fˣ} (hα : IsPrimitiveRoot α (r ^ m - 1))
    (hβ : IsPrimitiveRoot β (q - 1))
    (hq : 2 * (N + 1) < q) :
    ∃ v : F, (systematicCode
      (mulHomOfPrimRoots hα hβ (card_units_sub_one hE) (card_units_sub_one hF) hNr hNq)
      v).IsLCD := by
  refine with_algebraicClosure_primRoot (F := F) hr hm hE hp hpr fun ζ hζ ↦ ?_
  let K := AlgebraicClosure F
  let hk := card_units_sub_one hE
  let hm' := card_units_sub_one hF
  let φ := mulHomOfPrimRoots hα hβ hk hm' hNr hNq
  have hφ : φ ≠ 1 := ne_one_mulHomOfPrimRoots hα hβ hk hm' hNr hNq hN
  have hφN : φ ^ N = 1 := pow_order_mulHomOfPrimRoots hα hβ hk hm' hNr hNq
  obtain ⟨v, hv⟩ := exists_eval_constructionBPoly_ne_neg_one r (K := K) ζ hζ
    (Nat.zero_lt_of_lt hN) hφN hF hq
  refine ⟨v, isLCD_systematicCode_of_eigenvalue_ne_neg_one hr ζ hζ φ v fun a ↦ ?_⟩
  rw [← eval_constructionBPoly r ζ hζ hφ v a]
  exact hv a

/-!
### Systematic Code Weight, Duality, LCD Invariance, and Reindexing Helpers
-/

/-- The Hamming weight of a systematic codeword `a ᵥ* [1 | P]` splits as the sum of the weights
of the message part `a` and the parity part `a ᵥ* P`. -/
theorem hammingNorm_vecMul_one_fromCols {κ τ F : Type*}
    [Fintype κ] [Fintype τ] [DecidableEq κ] [Field F] [DecidableEq F]
    (P : Matrix κ τ F) (a : κ → F) :
    hammingNorm (a ᵥ* Matrix.fromCols (1 : Matrix κ κ F) P) =
      hammingNorm a + hammingNorm (a ᵥ* P) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Matrix.vecMul_fromCols,
    Matrix.vecMul_one, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The Euclidean dual of the systematic code generated by `[1 | P]` is generated by `[-Pᵀ | 1]`.
-/
theorem euclideanDual_generatedBy_one_fromCols {κ τ F : Type*}
    [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ] [Field F] (P : Matrix κ τ F) :
    (Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy.euclideanDual =
      (Matrix.fromCols (-Pᵀ) (1 : Matrix τ τ F)).generatedBy := by
  rw [Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one,
    Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]

/-- When a square parity matrix `P` is symmetric (`Pᵀ = P`), the systematic code generated by
`[1 | P]` is monomially equivalent to its Euclidean dual. -/
theorem isMonomialEquivalent_euclideanDual_of_transpose_eq {κ F : Type*}
    [Fintype κ] [DecidableEq κ] [Field F] (P : Matrix κ κ F) (hP : Pᵀ = P) :
    TauCeti.IsMonomialEquivalent
      (Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy
      (Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy.euclideanDual := by
  rw [euclideanDual_generatedBy_one_fromCols, hP]
  let u : κ ⊕ κ → Fˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have h1 : TauCeti.IsMonomialEquivalent
      (Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy
      (Matrix.fromCols (1 : Matrix κ κ F) (-P)).generatedBy := by
    refine TauCeti.isMonomialEquivalent_iff.mpr ⟨u, Equiv.refl (κ ⊕ κ), ?_⟩
    ext x
    rw [Submodule.mem_map_equiv]
    simp only [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      ext (i | j)
      · simpa [u, Matrix.vecMul_fromCols, Matrix.vecMul_one] using congrFun ha (Sum.inl i)
      · have hj := congrFun ha (Sum.inr j)
        simp only [u, TauCeti.monomialEquiv_symm_apply, Equiv.refl_apply, Sum.elim_inr,
          inv_neg, inv_one, Units.val_neg, Units.val_one, neg_mul, one_mul,
          Matrix.vecMul_fromCols, Matrix.vecMul_one] at hj
        simp only [Matrix.vecMul_fromCols, Matrix.vecMul_one, Sum.elim_inr, Matrix.vecMul_neg,
          Pi.neg_apply]
        linear_combination -hj
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      ext (i | j) <;> simp [u, Matrix.vecMul_fromCols, Matrix.vecMul_one, Matrix.vecMul_neg]
  have h2 : TauCeti.IsMonomialEquivalent
      (Matrix.fromCols (1 : Matrix κ κ F) (-P)).generatedBy
      (Matrix.fromCols (-P) (1 : Matrix κ κ F)).generatedBy := by
    refine (TauCeti.isPermutationEquivalent_iff.mpr ⟨Equiv.sumComm κ κ, ?_⟩).isMonomialEquivalent
    ext x
    rw [Submodule.mem_map_equiv]
    simp only [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      ext (i | j)
      · simpa [Matrix.vecMul_fromCols, Matrix.vecMul_one] using congrFun ha (Sum.inr i)
      · simpa [Matrix.vecMul_fromCols, Matrix.vecMul_one] using congrFun ha (Sum.inl j)
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      ext (i | j) <;> simp [Matrix.vecMul_fromCols, Matrix.vecMul_one]
  exact h1.trans h2

/-- When a square parity matrix `P` is skew-symmetric (`Pᵀ = -P`), the systematic code generated
by `[1 | P]` is permutation-equivalent to its Euclidean dual. -/
theorem isPermutationEquivalent_euclideanDual_of_transpose_eq_neg {κ F : Type*}
    [Fintype κ] [DecidableEq κ] [Field F] (P : Matrix κ κ F) (hP : Pᵀ = -P) :
    TauCeti.IsPermutationEquivalent
      (Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy
      (Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy.euclideanDual := by
  rw [euclideanDual_generatedBy_one_fromCols, hP, neg_neg]
  refine TauCeti.isPermutationEquivalent_iff.mpr ⟨Equiv.sumComm κ κ, ?_⟩
  ext x
  rw [Submodule.mem_map_equiv]
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext (i | j)
    · simpa [Matrix.vecMul_fromCols, Matrix.vecMul_one] using congrFun ha (Sum.inr i)
    · simpa [Matrix.vecMul_fromCols, Matrix.vecMul_one] using congrFun ha (Sum.inl j)
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    ext (i | j) <;> simp [Matrix.vecMul_fromCols, Matrix.vecMul_one]

/-- Permutation equivalence preserves the LCD property of linear codes over a field. -/
theorem isLCD_iff_of_isPermutationEquivalent {F ι κ : Type*} [Field F]
    [Fintype ι] [Fintype κ] {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (h : TauCeti.IsPermutationEquivalent C D) :
    C.IsLCD ↔ D.IsLCD := by
  rw [Submodule.isLCD_iff_hull_eq_bot, Submodule.isLCD_iff_hull_eq_bot,
    ← Submodule.finrank_eq_zero (R := F), ← Submodule.finrank_eq_zero (R := F),
    h.hull.finrank_eq]

/-- Reindexing the parity matrix of `systematicCode φ v` along a bijection `e : Fin k ≃ E`
yields a permutation-equivalent systematic code on `Fin k ⊕ Fin k`. -/
theorem systematicCode_perm_submatrix {E F : Type*} {k : ℕ}
    [Field E] [Fintype E] [DecidableEq E] [Field F]
    (φ : Eˣ →* Fˣ) (v : F) (e : Fin k ≃ E) :
    TauCeti.IsPermutationEquivalent (systematicCode φ v)
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F)
        ((codeMatrix φ v).submatrix e e)).generatedBy := by
  rw [← systematicCodeIndexed_def φ v e, systematicCodeIndexed_eq_reindex]
  exact (TauCeti.isPermutationEquivalent_reindex (systematicCode φ v) (Equiv.sumCongr e e)).symm

/-- Restricts a finite sum `∑ i, g i` to the support `{i | a i ≠ 0}` when `g` vanishes wherever
`a` vanishes. -/
theorem sum_eq_sum_filter_ne_zero {ι F M : Type*} [Fintype ι] [Zero F] [AddCommMonoid M]
    (a : ι → F) [DecidablePred fun i : ι ↦ a i ≠ 0] (g : ι → M) (hg : ∀ i, a i = 0 → g i = 0) :
    ∑ i : ι, g i = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a i ≠ 0), g i :=
  (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦
    hg i (by simpa using hi)).symm

/-- Exact minimum Hamming distance characterization for a square systematic code `[1 | P]`: if
every nonzero message `a` satisfies `d ≤ hammingNorm a + hammingNorm (a ᵥ* P)` and some nonzero
witness `a₀` achieves `≤ d`, then the code has minimum Hamming distance `d`. -/
theorem hammingMinDist_systematicCode_eq {κ F : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Field F] [DecidableEq F]
    (P : Matrix κ κ F) {d : ℕ}
    (hd_ge : ∀ a : κ → F, a ≠ 0 → d ≤ hammingNorm a + hammingNorm (a ᵥ* P))
    (a₀ : κ → F) (ha₀ : a₀ ≠ 0) (hd_le : hammingNorm a₀ + hammingNorm (a₀ ᵥ* P) ≤ d) :
    ((Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy : Set (κ ⊕ κ → F)).hammingMinDist = d := by
  classical
  let C := (Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy
  have hC : C ≠ ⊥ := by
    intro hbot
    have hdim : Module.finrank F C = Fintype.card κ := Matrix.finrank_generatedBy_one_fromCols P
    rw [hbot, finrank_bot] at hdim
    have hpos : 0 < Fintype.card κ := Fintype.card_pos
    omega
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  refine le_antisymm ?_ ?_
  · have hx_mem : a₀ ᵥ* Matrix.fromCols (1 : Matrix κ κ F) P ∈ C :=
      Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩
    have hx_ne : a₀ ᵥ* Matrix.fromCols (1 : Matrix κ κ F) P ≠ 0 := fun h0 ↦ ha₀ (funext fun i ↦ by
      simpa [Matrix.vecMul_fromCols, Matrix.vecMul_one] using congrFun h0 (Sum.inl i))
    calc (C : Set (κ ⊕ κ → F)).hammingMinDist
        ≤ hammingNorm (a₀ ᵥ* Matrix.fromCols (1 : Matrix κ κ F) P) :=
          Set.hammingMinDist_le_hammingNorm C.zero_mem hx_mem hx_ne
      _ = hammingNorm a₀ + hammingNorm (a₀ ᵥ* P) := hammingNorm_vecMul_one_fromCols P a₀
      _ ≤ d := hd_le
  · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC']
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup] at hx
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    rw [hammingNorm_vecMul_one_fromCols]
    exact hd_ge a (fun ha ↦ hx0 (by rw [ha, Matrix.zero_vecMul]))

end Papers.arxiv_2103_10874

end

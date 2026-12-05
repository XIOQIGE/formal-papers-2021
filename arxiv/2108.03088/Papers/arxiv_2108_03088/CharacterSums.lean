module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haode Yan, Yongbo Xia, Chunlei Li, Tor
   Helleseth, Maosheng Xiong, Jinquan Luo, "The Differential Spectrum of the Power Mapping
   x^{p^n-3}", arXiv:2108.03088 (v1), https://arxiv.org/abs/2108.03088, DOI:
   https://doi.org/10.1109/tit.2022.3162334. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.FieldTheory.Finite.DifferentialSpectrum
public import PaperLib.FieldTheory.Finite.QuadraticCharacter
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Power Mapping $x^{p^n - 3}$, Binary Uniformity, and Elliptic-Curve Character Sums

This module formalizes the foundational definitions, binary differential uniformity, and Section II
quadratic character sum and elliptic curve theory for the power mapping $F(x) = x^{p^n - 3}$ over
$\mathbb{F}_{p^n}$ (`GaloisField p n`):

1. **Canonical power mapping and inverse-square bridge**:
   `powerSubThree` ($x \mapsto x^{p^n - 3}$) and `invSqMap`
   ($x \mapsto x^{-2}$ under $0^{-1} = 0$), multiplicative homogeneity, parity symmetry
   $F(-x) = F(x)$ in odd characteristic (for all $n$, including $(p, n) = (3, 1)$), agreement on
   $\mathbb{F}_{p^n}^\times$ for $p^n \ge 3$, and global functional agreement for $p^n > 3$.
2. **Binary differential uniformity ($p = 2$)**:
   for every $n > 1$ (where $d = 2^n - 3 \ge 1$ is positive), $\delta(x \mapsto x^{2^n - 3}) = 2$
   when $n$ is odd and $4$ when $n$ is even (and for all $n > 0$ for $x \mapsto x^{-2}$), proved via
   the Frobenius automorphism $x \mapsto x^2$ and root counts of $c X^2 + c X + 1$.
3. **Quartic and elliptic-curve quadratic character sums**:
   `lambdaOneSum` ($\lambda_{1,p^n}$), `lambdaTwoSum` ($\lambda_{2,p^n}$),
   `gammaSum` ($\Gamma_{p,n}$), polynomial evaluation of quadratic character sums,
   characteristic-$3$ evaluations of $\lambda_1$ and $\lambda_2$, and odd-characteristic reductions
   $\lambda_1(F) = \Gamma(F) - \eta(-3)$ and $\lambda_2(F) = \Gamma(F) - 1$.
4. **Frobenius eigenvalues, Hasse bound, concrete primes $p \in \{5, 7\}$, and supersingularity**:
   the Weierstrass curve $E : y^2 = x^3 + 2x^2 - 3x$ (`specEllipticCurve`) of
   discriminant $\Delta = 2304$, affine point count $N_p$ (`specCurveAffineCount`),
   defect $a = N_p - p = \Gamma_{p,1}$ (`specCurveDefect`), complex Frobenius roots
   $\gamma_{p,1}, \gamma_{p,2}$ of $T^2 + a T + p$, trace power identity
   $\Gamma_{p,n} = -\gamma_{p,1}^n - \gamma_{p,2}^n$ for $p \ge 5$, Hasse–Weil bounds
   $|\Gamma_{p,n}| \le 2\sqrt{p^n}$ and $a^2 < 4p$, explicit formulas for $p = 5$ and $p = 7$, and
   characterization of $a = 0$ via supersingularity of $E / \mathbb{F}_p$.

## Main declarations

- `powerSubThree`, `invSqMap`, `powerSubThree_neg`,
  `powerSubThree_apply_of_ne_zero`, `powerSubThree_eq_invSqMap`:
  canonical power mapping $x^{p^n - 3}$ and its bridge to $x^{-2}$.
- `diffUniformity_invSqMap_two`, `diffUniformity_powerSubThree_two`,
  `diffUniformity_powerSubThree_two_of_odd`,
  `diffUniformity_powerSubThree_two_of_even`: differential uniformity for $p = 2$.
- `lambdaOneSum`, `lambdaTwoSum`, `gammaSum`,
  `finsum_quadChar_eval_quadratic`, `lambdaOneSum_of_char_three`,
  `lambdaTwoSum_of_char_three`, `lambdaOneSum_eq_gammaSum_sub`,
  `lambdaTwoSum_eq_gammaSum_sub`: character sums and algebraic reductions.
- `specEllipticCurve`, `specCurveAffineCount`,
  `specCurveDefect`, `specCurveRootPos`, `specCurveRootNeg`,
  `gammaSum_galoisField_of_frobenius_roots`,
  `gammaSum_and_lambdaSums_galoisField`, `abs_gammaSum_le`,
  `specCurveDefect_sq_lt`: elliptic curve $E$, Frobenius root formula, and bounds.
- `gammaSum_galoisField_five_complex`, `gammaSum_galoisField_seven_complex`,
  `gammaSum_galoisField_seven`,
  `gammaSum_galoisField_of_specCurveDefect_eq_zero`,
  `gammaSum_galoisField_complex_of_specCurveDefect_eq_zero`,
  `specCurveDefect_eq_zero_iff_isSupersingular`,
  `isSupersingular_specEllipticCurve_zmod_seven`: concrete evaluations and
  supersingular trace criterion.

## Source correspondence

- `main.tex` (`arXiv:2108.03088v1`):
  - Theorem 1(i) ($p = 2$): `diffUniformity_invSqMap_two`,
    `diffUniformity_powerSubThree_two`, `diffUniformity_powerSubThree_two_of_odd`,
    `diffUniformity_powerSubThree_two_of_even`.
  - Lemma 2: `finsum_quadChar_eval_quadratic`.
  - Eq. (1): `lambdaOneSum`, `lambdaOneSum_def`.
  - Eq. (2): `lambdaTwoSum`, `lambdaTwoSum_def`.
  - Eq. (3): `lambdaOneSum_of_char_three`,
    `lambdaOneSum_galoisField_three`, `lambdaTwoSum_of_char_three`,
    `lambdaTwoSum_galoisField_three`.
  - Eq. (4): `specEllipticCurve`, `specEllipticCurve_def`,
    `delta_specEllipticCurve`, `isElliptic_specEllipticCurve`,
    `specCurveAffineCount`, `specCurveDefect`.
  - Eq. (5): `gammaSum`, `gammaSum_def`.
  - Theorem 3, Eq. (6): `lambdaOneSum_eq_gammaSum_sub`,
    `lambdaTwoSum_eq_gammaSum_sub`, `lambdaOneSum_galoisField`,
    `lambdaTwoSum_galoisField`, `gammaSum_galoisField_of_vieta`,
    `gammaSum_galoisField_of_frobenius_roots`,
    `gammaSum_galoisField_eq_neg_roots_pow`,
    `gammaSum_and_lambdaSums_galoisField`, `abs_gammaSum_le`,
    `specCurveDefect_sq_lt`, `ne_of_frobenius_roots`,
    `specCurveRootPos_ne_specCurveRootNeg`.
  - Example 1: `specCurveAffineCount_five`, `specCurveDefect_five`,
    `gammaSum_galoisField_five_complex`, `specCurveAffineCount_seven`,
    `specCurveDefect_seven`, `gammaSum_galoisField_seven_complex`,
    `gammaSum_galoisField_seven`.
  - Remark 2: `gammaSum_galoisField_of_specCurveDefect_eq_zero`,
    `gammaSum_galoisField_complex_of_specCurveDefect_eq_zero`,
    `specCurveDefect_eq_zero_iff_isSupersingular`,
    `isSupersingular_specEllipticCurve_zmod_seven`.
-/

public section

namespace Papers.arxiv_2108_03088

open FiniteField

/-! ### 1. Canonical Power Mapping $x^{p^n - 3}$ and Inverse-Square Bridge -/

section PowerMapping

/-- The power mapping $x \mapsto x^{p^n - 3}$ on the finite field $\mathbb{F}_{p^n}$. -/
noncomputable def powerSubThree (p n : ℕ) [Fact p.Prime] (x : GaloisField p n) :
    GaloisField p n :=
  x ^ (p ^ n - 3)

/-- Definitional unfolding of `powerSubThree`. -/
theorem powerSubThree_def (p n : ℕ) [Fact p.Prime] (x : GaloisField p n) :
    powerSubThree p n x = x ^ (p ^ n - 3) := by rfl

/-- Pointwise evaluation of `powerSubThree`. -/
@[simp, grind =]
theorem powerSubThree_apply (p n : ℕ) [Fact p.Prime] (x : GaloisField p n) :
    powerSubThree p n x = x ^ (p ^ n - 3) := by rfl

/-- The power mapping $x \mapsto x^{p^n - 3}$ over $\mathbb{F}_{p^n}$ is multiplicatively
homogeneous. -/
theorem isMulHomogeneous_powerSubThree (p n : ℕ) [Fact p.Prime] :
    IsMulHomogeneous (powerSubThree p n) :=
  isMulHomogeneous_pow (p ^ n - 3)

private lemma even_pow_sub_three {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    Even (p ^ n - 3) := by
  have hodd : Odd (p ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  by_cases h3 : 3 ≤ p ^ n
  · rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  · exact ⟨0, by omega⟩

/-- For any odd prime $p$ and any $n \in \mathbb{N}$ (including $p = 3, n = 1$), the power mapping
$x \mapsto x^{p^n - 3}$ over $\mathbb{F}_{p^n}$ is even: $(-x)^{p^n - 3} = x^{p^n - 3}$. -/
theorem powerSubThree_neg {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2) (x : GaloisField p n) :
    powerSubThree p n (-x) = powerSubThree p n x := by
  rw [powerSubThree_def, powerSubThree_def, (even_pow_sub_three hp n).neg_pow]

/-- The inverse-square mapping $x \mapsto x^{-2}$ on a field $K$ (taking $0 \mapsto 0$ under
$0^{-1} = 0$). -/
def invSqMap {K : Type*} [Field K] (x : K) : K := x ^ (-2 : ℤ)

/-- Definitional unfolding of `invSqMap`. -/
theorem invSqMap_def {K : Type*} [Field K] (x : K) : invSqMap x = x ^ (-2 : ℤ) := by rfl

/-- Pointwise evaluation of `invSqMap`. -/
@[simp, grind =]
theorem invSqMap_apply {K : Type*} [Field K] (x : K) : invSqMap x = x ^ (-2 : ℤ) := by rfl

/-- Rewriting `invSqMap` as $(x^2)^{-1}$. -/
theorem invSqMap_eq_inv_sq {K : Type*} [Field K] (x : K) : invSqMap x = (x ^ 2)⁻¹ := by
  rw [invSqMap_def, zpow_neg, zpow_ofNat]

/-- The inverse-square mapping sends $0$ to $0$. -/
theorem invSqMap_zero {K : Type*} [Field K] : invSqMap (0 : K) = 0 := by
  rw [invSqMap_def]; norm_num

/-- The inverse-square mapping is even: $(-x)^{-2} = x^{-2}$ for every $x \in K$. -/
theorem invSqMap_neg {K : Type*} [Field K] (x : K) : invSqMap (-x) = invSqMap x := by
  rw [invSqMap_eq_inv_sq, invSqMap_eq_inv_sq, neg_sq]

/-- The inverse-square mapping $x \mapsto x^{-2}$ over any field $K$ is multiplicatively
homogeneous. -/
theorem isMulHomogeneous_invSqMap {K : Type*} [Field K] :
    IsMulHomogeneous (invSqMap (K := K)) :=
  isMulHomogeneous_zpow (-2)

/-- For $p^n \ge 3$, $n > 0$, and any nonzero $x \in \mathbb{F}_{p^n}^\times$,
$x^{p^n - 3} = x^{-2}$. -/
theorem powerSubThree_apply_of_ne_zero {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p ^ n) (hn : 0 < n)
    {x : GaloisField p n} (hx : x ≠ 0) :
    powerSubThree p n x = invSqMap x := by
  let _ := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  have hmul : x ^ (p ^ n - 3) * x ^ 2 = 1 := by
    rw [← pow_add, show p ^ n - 3 + 2 = p ^ n - 1 by omega, ← hcard]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  rw [powerSubThree_def, invSqMap_eq_inv_sq]
  exact eq_inv_of_mul_eq_one_left hmul

/-- For any odd prime $p \ge 3$, $n > 0$, and nonzero $x \in \mathbb{F}_{p^n}^\times$,
$x^{p^n - 3} = x^{-2}$. -/
theorem powerSubThree_apply_of_three_le_of_ne_zero {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) {x : GaloisField p n} (hx : x ≠ 0) :
    powerSubThree p n x = invSqMap x :=
  powerSubThree_apply_of_ne_zero (hp.trans (Nat.le_self_pow hn.ne' p)) hn hx

/-- Whenever $n > 0$ and $p^n > 3$, the power mapping $x \mapsto x^{p^n - 3}$ on
$\mathbb{F}_{p^n}$ coincides globally (including at $0$) with $x \mapsto x^{-2}$. -/
theorem powerSubThree_eq_invSqMap {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hp3 : 3 < p ^ n) :
    powerSubThree p n = invSqMap := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [powerSubThree_def, invSqMap_zero, zero_pow (by omega)]
  · exact powerSubThree_apply_of_ne_zero hp3.le hn hx

end PowerMapping

/-! ### 2. Binary Differential Uniformity ($p = 2$) -/

section BinaryUniformity

private lemma one_add_one_char_two {K : Type*} [CommRing K] [CharP K 2] : (1 : K) + 1 = 0 := by
  rw [show (1 : K) + 1 = ((2 : ℕ) : K) by norm_num]
  exact CharP.cast_eq_zero K 2

private lemma neg_one_eq_one_char_two {K : Type*} [CommRing K] [CharP K 2] : (-1 : K) = 1 := by
  linear_combination -one_add_one_char_two (K := K)

private lemma sub_sq_char_two {K : Type*} [CommRing K] [CharP K 2] (x y : K) :
    (x - y) ^ 2 = x ^ 2 - y ^ 2 := by
  linear_combination (y ^ 2 - x * y) * one_add_one_char_two (K := K)

private lemma sq_bijective_of_char_two {K : Type*} [Field K] [Finite K] [CharP K 2] :
    Function.Bijective (fun x : K ↦ x ^ 2) := by
  have hinj : Function.Injective (fun x : K ↦ x ^ 2) := by
    intro x y hxy
    dsimp only at hxy
    have h0 : (x - y) ^ 2 = 0 := by rw [sub_sq_char_two, hxy, sub_self]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

private lemma isMulHomogeneous_inv_field {K : Type*} [Field K] :
    IsMulHomogeneous (Inv.inv : K → K) := by
  have hfn : (Inv.inv : K → K) = fun x ↦ x ^ (-1 : ℤ) := funext fun x ↦ (zpow_neg_one x).symm
  rw [hfn]
  exact isMulHomogeneous_zpow (-1)

private lemma diffUniformity_invSqMap_eq_inv_of_char_two {K : Type*} [Field K] [Finite K]
    [CharP K 2] :
    diffUniformity (invSqMap : K → K) = diffUniformity (Inv.inv : K → K) := by
  rw [diffUniformity_eq_sSup_one isMulHomogeneous_invSqMap,
    diffUniformity_eq_sSup_one isMulHomogeneous_inv_field]
  have hsq : Function.Bijective (fun x : K ↦ x ^ 2) := sq_bijective_of_char_two
  have hderiv (x : K) : discreteDeriv invSqMap 1 x = (discreteDeriv Inv.inv 1 x) ^ 2 := by
    rw [discreteDeriv_def, discreteDeriv_def, invSqMap_eq_inv_sq, invSqMap_eq_inv_sq, ← inv_pow,
      ← inv_pow, sub_sq_char_two]
  have hcard (c : K) : diffEntry invSqMap 1 (c ^ 2) = diffEntry Inv.inv 1 c := by
    rw [diffEntry_def, diffEntry_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [hderiv]; exact hsq.1.eq_iff)
  congr 1; ext m; simp only [Set.mem_range]; constructor
  · rintro ⟨b, rfl⟩; obtain ⟨c, rfl⟩ := hsq.2 b; exact ⟨c, (hcard c).symm⟩
  · rintro ⟨c, rfl⟩; exact ⟨c ^ 2, hcard c⟩

private lemma deriv_inv_ne_zero {K : Type*} [Field K] (x : K) :
    discreteDeriv (Inv.inv : K → K) 1 x ≠ 0 := by
  rw [discreteDeriv_def, sub_ne_zero]
  intro h
  have hx : x + 1 = x := inv_injective h
  exact one_ne_zero (by linear_combination hx)

private lemma deriv_inv_mul_ident_char_two {K : Type*} [Field K] [CharP K 2] {x : K}
    (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    ((x + 1)⁻¹ - x⁻¹) * (x * (x + 1)) = 1 := by
  calc
    ((x + 1)⁻¹ - x⁻¹) * (x * (x + 1)) =
        x * ((x + 1)⁻¹ * (x + 1)) - (x⁻¹ * x) * (x + 1) := by ring
    _ = x - (x + 1) := by rw [inv_mul_cancel₀ hx1, inv_mul_cancel₀ hx0, mul_one, one_mul]
    _ = -1 := by ring
    _ = 1 := neg_one_eq_one_char_two

private lemma diffEntry_inv_le_two_of_ne_one {K : Type*} [Field K] [Finite K] [CharP K 2]
    {c : K} (hc1 : c ≠ 1) :
    diffEntry (Inv.inv : K → K) 1 c ≤ 2 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [diffEntry_def]
    have hE : IsEmpty {x : K // discreteDeriv (Inv.inv : K → K) 1 x = 0} :=
      ⟨fun ⟨x, hx⟩ ↦ deriv_inv_ne_zero x hx⟩
    rw [@Nat.card_of_isEmpty _ hE]; omega
  · classical
    let _ := Fintype.ofFinite K
    have h11 : (1 : K) + 1 = 0 := one_add_one_char_two
    have hneg1 : (-1 : K) = 1 := neg_one_eq_one_char_two
    set p : Polynomial K := Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + 1
    have hp_ne : p ≠ 0 := by
      intro hp0
      have h0 : p.eval 0 = 0 := by rw [hp0, Polynomial.eval_zero]
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
        Polynomial.eval_one] at h0
      exact one_ne_zero (by linear_combination h0)
    have hdeg : p.natDegree ≤ 2 := by dsimp only [p]; compute_degree!
    have hmem (x : K) (hx : discreteDeriv (Inv.inv : K → K) 1 x = c) : x ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
      have hx0 : x ≠ 0 := by
        rintro rfl; simp only [discreteDeriv_apply, zero_add, inv_one, inv_zero, sub_zero] at hx
        exact hc1 hx.symm
      have hx1 : x + 1 ≠ 0 := by
        intro h1
        have hx_eq : x = 1 := by linear_combination h1 + hneg1
        rw [hx_eq, discreteDeriv_def, h11, inv_zero, inv_one, zero_sub, hneg1] at hx
        exact hc1 hx.symm
      rw [discreteDeriv_def] at hx
      have hmul : c * (x * (x + 1)) = 1 := by
        rw [← hx]; exact deriv_inv_mul_ident_char_two hx0 hx1
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      linear_combination hmul + h11
    rw [diffEntry_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : (Finset.univ.filter fun x : K ↦ discreteDeriv (Inv.inv : K → K) 1 x = c) ⊆
        p.roots.toFinset := fun x hx ↦ hmem x (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg))

private lemma deriv_inv_one_iff_of_char_two {K : Type*} [Field K] [CharP K 2] (x : K) :
    discreteDeriv (Inv.inv : K → K) 1 x = 1 ↔ x = 0 ∨ x = 1 ∨ x ^ 2 + x + 1 = 0 := by
  have h11 : (1 : K) + 1 = 0 := one_add_one_char_two
  have hneg1 : (-1 : K) = 1 := neg_one_eq_one_char_two
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne x 1 with rfl | hx1
  · simp [h11, hneg1]
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (by linear_combination h + hneg1)
  simp only [hx0, hx1, false_or, discreteDeriv_apply]
  have hprod : x * (x + 1) ≠ 0 := mul_ne_zero hx0 hx1'
  have hident := deriv_inv_mul_ident_char_two hx0 hx1'
  constructor
  · intro h
    have hmul : x * (x + 1) = 1 := by simpa only [h, one_mul] using hident
    linear_combination hmul + h11
  · intro hroot
    have hmul : x * (x + 1) = 1 := by linear_combination hroot - h11
    exact mul_right_cancel₀ hprod (by rw [hident, one_mul, hmul])

private lemma two_pow_odd_mod_three (k : ℕ) : ∃ m : ℕ, 2 ^ (2 * k + 1) - 1 = 3 * m + 1 := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    rcases ih with ⟨m, hm⟩
    have hge : 1 ≤ 2 ^ (2 * j + 1) := Nat.one_le_pow _ _ (by decide)
    have hstep : 2 ^ (2 * (j + 1) + 1) = 4 * 2 ^ (2 * j + 1) := by ring
    exact ⟨4 * m + 2, by omega⟩

private lemma two_pow_even_div_three {k : ℕ} (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 ^ (2 * k) - 1 = 3 * m := by
  induction k with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨1, le_rfl, rfl⟩
    · obtain ⟨m, hm1, hm⟩ := ih (Nat.pos_of_ne_zero hj)
      have hge : 1 ≤ 2 ^ (2 * j) := Nat.one_le_pow _ _ (by decide)
      have hstep : 2 ^ (2 * (j + 1)) = 4 * 2 ^ (2 * j) := by ring
      exact ⟨4 * m + 1, by omega, by omega⟩

private lemma quad_ne_zero_at_zero_one {K : Type*} [Field K] [CharP K 2] {x : K}
    (hx : x ^ 2 + x + 1 = 0) : x ≠ 0 ∧ x ≠ 1 := by
  have h11 : (1 : K) + 1 = 0 := one_add_one_char_two
  refine ⟨?_, ?_⟩
  · rintro rfl; norm_num at hx
  · rintro rfl; exact one_ne_zero (by linear_combination hx - h11)

private lemma not_exists_root_quad_of_odd {n : ℕ} (hn : Odd n) (x : GaloisField 2 n) :
    x ^ 2 + x + 1 ≠ 0 := by
  intro hx
  obtain ⟨hx0, hx1⟩ := quad_ne_zero_at_zero_one hx
  have hcube : x ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (x - 1) * hx)
  let _ := Fintype.ofFinite (GaloisField 2 n)
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n (by rcases hn with ⟨k, rfl⟩; omega)]
  have hfermat : x ^ (2 ^ n - 1) = 1 := by
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one x hx0
  rcases hn with ⟨k, rfl⟩
  obtain ⟨m, hm⟩ := two_pow_odd_mod_three k
  rw [hm, pow_add, pow_mul, hcube, one_pow, one_mul, pow_one] at hfermat
  exact hx1 hfermat

private lemma exists_root_quad_of_even {n : ℕ} (hn0 : 0 < n) (hn : Even n) :
    ∃ ω : GaloisField 2 n, ω ^ 2 + ω + 1 = 0 := by
  by_contra! hno
  rcases hn with ⟨k, hk⟩
  obtain ⟨m, hm1, hm⟩ := two_pow_even_div_three (by omega : 1 ≤ k)
  have hm_exp : 2 ^ n - 1 = 3 * m := by rwa [hk, ← two_mul]
  have hinj : Function.Injective (fun x : GaloisField 2 n ↦ x ^ 3) := by
    intro x y hxy
    dsimp only at hxy
    by_contra hne
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (by decide : 3 ≠ 0)] at hxy
      exact hne (pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp hxy)
    set z : GaloisField 2 n := x / y
    have hz1 : z ≠ 1 := fun hz ↦ hne ((div_eq_one_iff_eq hy0).mp hz)
    have hz3 : z ^ 3 - 1 = 0 := by
      dsimp only [z]; rw [div_pow, hxy, div_self (pow_ne_zero 3 hy0), sub_self]
    have hfac : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz3
    rcases mul_eq_zero.mp hfac with hz_sub | hz_quad
    · exact hz1 (sub_eq_zero.mp hz_sub)
    · exact hno z hz_quad
  have hsurj : Function.Surjective (fun x : GaloisField 2 n ↦ x ^ 3) :=
    Finite.surjective_of_injective hinj
  classical
  let _ := Fintype.ofFinite (GaloisField 2 n)
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn0.ne']
  set p : Polynomial (GaloisField 2 n) := Polynomial.X ^ m - 1
  have hp_ne : p ≠ 0 := by
    simpa only [Polynomial.C_1] using
      Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < m) (1 : GaloisField 2 n)
  have hp_deg : p.natDegree = m := by
    simpa only [Polynomial.C_1] using
      (Polynomial.natDegree_X_pow_sub_C (n := m) (a := (1 : GaloisField 2 n)))
  have hsub : Finset.univ.filter (· ≠ (0 : GaloisField 2 n)) ⊆ p.roots.toFinset := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    obtain ⟨x, hx_cube⟩ := hsurj u
    dsimp only at hx_cube
    subst hx_cube
    have hx0 : x ≠ 0 := fun hx ↦ hu0 (by rw [hx, zero_pow (by decide : 3 ≠ 0)])
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, ← hm_exp, ← hcard, FiniteField.pow_card_sub_one_eq_one x hx0, sub_self]
  have hfilter : (Finset.univ.filter (· ≠ (0 : GaloisField 2 n))).card = 3 * m := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard,
      hm_exp]
  have hle : 3 * m ≤ m := by
    calc
      3 * m = (Finset.univ.filter (· ≠ (0 : GaloisField 2 n))).card := hfilter.symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ = m := hp_deg
  omega

/-- Over $\mathbb{F}_{2^n}$ ($n > 0$), the inverse-square mapping $x \mapsto x^{-2}$ (under
$0^{-1} = 0$, coinciding with $x \mapsto x^{-1}$ in characteristic $2$) has differential uniformity
$2$ when $n$ is odd and $4$ when $n$ is even. -/
theorem diffUniformity_invSqMap_two {n : ℕ} (hn : 0 < n) :
    diffUniformity (invSqMap : GaloisField 2 n → GaloisField 2 n) =
      if Odd n then 2 else 4 := by
  rw [diffUniformity_invSqMap_eq_inv_of_char_two]
  classical
  let _ := Fintype.ofFinite (GaloisField 2 n)
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]
    have h1 : diffEntry (Inv.inv : GaloisField 2 n → GaloisField 2 n) 1 1 = 2 := by
      rw [diffEntry_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hset : (Finset.univ.filter
          fun x : GaloisField 2 n ↦ discreteDeriv Inv.inv 1 x = 1) = {0, 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, deriv_inv_one_iff_of_char_two,
          not_exists_root_quad_of_odd hodd x, or_false]
      rw [hset, Finset.card_pair zero_ne_one]
    refine le_antisymm ?_ (h1.symm.le.trans (diffEntry_le_diffUniformity _ one_ne_zero 1))
    rw [diffUniformity_le_iff_one isMulHomogeneous_inv_field]
    intro c
    rcases eq_or_ne c 1 with rfl | hc1
    · exact h1.le
    · exact diffEntry_inv_le_two_of_ne_one hc1
  · simp only [hodd, ↓reduceIte]
    obtain ⟨ω, hω⟩ := exists_root_quad_of_even hn (Nat.not_odd_iff_even.mp hodd)
    have h11 : (1 : GaloisField 2 n) + 1 = 0 := one_add_one_char_two
    have hneg1 : (-1 : GaloisField 2 n) = 1 := neg_one_eq_one_char_two
    have hω1 : (ω + 1) ^ 2 + (ω + 1) + 1 = 0 := by linear_combination hω + (ω + 1) * h11
    have hquad_iff (x : GaloisField 2 n) : x ^ 2 + x + 1 = 0 ↔ x = ω ∨ x = ω + 1 := by
      refine ⟨fun hx ↦ ?_, ?_⟩
      · have hfac : (x - ω) * (x - (ω + 1)) = 0 := by
          linear_combination hx - hω - (x * ω + x - ω ^ 2 - ω) * h11
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (sub_eq_zero.mp h)
      · rintro (rfl | rfl)
        · exact hω
        · exact hω1
    have h1 : diffEntry (Inv.inv : GaloisField 2 n → GaloisField 2 n) 1 1 = 4 := by
      rw [diffEntry_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hset : (Finset.univ.filter
          fun x : GaloisField 2 n ↦ discreteDeriv Inv.inv 1 x = 1) = {0, 1, ω, ω + 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, deriv_inv_one_iff_of_char_two, hquad_iff]
      obtain ⟨hω_ne0, hω_ne1⟩ := quad_ne_zero_at_zero_one hω
      have hω1_ne0 : ω + 1 ≠ 0 := fun h ↦ hω_ne1 (by linear_combination h + hneg1)
      have hω1_ne1 : ω + 1 ≠ 1 := fun h ↦ hω_ne0 (by linear_combination h)
      have hω_ne_ω1 : ω ≠ ω + 1 := fun h ↦ one_ne_zero (by linear_combination -h)
      rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair hω_ne_ω1]
      · simp [hω_ne1.symm, hω1_ne1.symm]
      · simp [zero_ne_one, hω_ne0.symm, hω1_ne0.symm]
    refine le_antisymm ?_ (h1.symm.le.trans (diffEntry_le_diffUniformity _ one_ne_zero 1))
    rw [diffUniformity_le_iff_one isMulHomogeneous_inv_field]
    intro c
    rcases eq_or_ne c 1 with rfl | hc1
    · exact h1.le
    · exact (diffEntry_inv_le_two_of_ne_one hc1).trans (by decide)

/-- Over $\mathbb{F}_{2^n}$ with $n > 1$ (so the exponent $d = 2^n - 3 \ge 1$ is positive), the
power mapping $x \mapsto x^{2^n - 3}$ has differential uniformity $2$ when $n$ is odd and $4$ when
$n$ is even. -/
theorem diffUniformity_powerSubThree_two {n : ℕ} (hn : 1 < n) :
    diffUniformity (powerSubThree 2 n) = if Odd n then 2 else 4 := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hp3 : 3 < 2 ^ n :=
    lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
  rw [powerSubThree_eq_invSqMap hn0 hp3, diffUniformity_invSqMap_two hn0]

/-- For odd $n > 1$, the power mapping $x \mapsto x^{2^n - 3}$ over $\mathbb{F}_{2^n}$ is almost
perfect nonlinear ($\delta(F) = 2$). -/
theorem diffUniformity_powerSubThree_two_of_odd {n : ℕ} (hn1 : 1 < n) (hn : Odd n) :
    diffUniformity (powerSubThree 2 n) = 2 := by
  rw [diffUniformity_powerSubThree_two hn1]
  simp only [hn, ↓reduceIte]

/-- For positive even $n$, the power mapping $x \mapsto x^{2^n - 3}$ over $\mathbb{F}_{2^n}$ has
differential uniformity $4$. -/
theorem diffUniformity_powerSubThree_two_of_even {n : ℕ} (hn0 : 0 < n) (hn : Even n) :
    diffUniformity (powerSubThree 2 n) = 4 := by
  have hn1 : 1 < n := by rcases hn with ⟨k, rfl⟩; omega
  have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
  rw [diffUniformity_powerSubThree_two hn1]
  simp only [hnot, ↓reduceIte]

end BinaryUniformity

/-! ### 3. Character Sums $\lambda_1$, $\lambda_2$, $\Gamma$, and Characteristic $3$ -/

section CharacterSumsDefs

/-- The quartic quadratic character sum
$\lambda_1(F) = \sum_{x \in F} \eta((x^2 - 4)(-3 x^2 - 4))$ over a finite field $F$. -/
noncomputable def lambdaOneSum (F : Type*) [Field F] [Finite F] : ℤ :=
  ∑ᶠ x : F, quadChar F ((x ^ 2 - 4) * (-3 * x ^ 2 - 4))

/-- Definitional unfolding of `lambdaOneSum`. -/
theorem lambdaOneSum_def (F : Type*) [Field F] [Finite F] :
    lambdaOneSum F = ∑ᶠ x : F, quadChar F ((x ^ 2 - 4) * (-3 * x ^ 2 - 4)) := by rfl

/-- The quartic quadratic character sum
$\lambda_2(F) = \sum_{x \in F} \eta((x^2 + 1)(x^2 + 4 x + 1))$ over a finite field $F$. -/
noncomputable def lambdaTwoSum (F : Type*) [Field F] [Finite F] : ℤ :=
  ∑ᶠ x : F, quadChar F ((x ^ 2 + 1) * (x ^ 2 + 4 * x + 1))

/-- Definitional unfolding of `lambdaTwoSum`. -/
theorem lambdaTwoSum_def (F : Type*) [Field F] [Finite F] :
    lambdaTwoSum F = ∑ᶠ x : F, quadChar F ((x ^ 2 + 1) * (x ^ 2 + 4 * x + 1)) := by rfl

/-- The elliptic-curve quadratic character sum
$\Gamma(F) = \sum_{x \in F} \eta(x(x - 1)(x + 3))$ over a finite field $F$. -/
noncomputable def gammaSum (F : Type*) [Field F] [Finite F] : ℤ :=
  ∑ᶠ x : F, quadChar F (x * (x - 1) * (x + 3))

/-- Definitional unfolding of `gammaSum`. -/
theorem gammaSum_def (F : Type*) [Field F] [Finite F] :
    gammaSum F = ∑ᶠ x : F, quadChar F (x * (x - 1) * (x + 3)) := by rfl

private lemma finsum_quadChar_comp_ringEquiv {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    (e : F ≃+* E) (fF : F → F) (fE : E → E) (hmap : ∀ x, fE (e x) = e (fF x)) :
    (∑ᶠ y : E, quadChar E (fE y)) = ∑ᶠ x : F, quadChar F (fF x) := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change quadChar E (fE (e x)) = quadChar F (fF x)
  rw [hmap x, quadChar_ringEquiv]

/-- Any ring isomorphism between finite fields preserves `lambdaOneSum`. -/
theorem lambdaOneSum_ringEquiv {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    (e : F ≃+* E) :
    lambdaOneSum E = lambdaOneSum F := by
  rw [lambdaOneSum_def, lambdaOneSum_def]
  exact finsum_quadChar_comp_ringEquiv e _ _ fun x ↦ by
    simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]

/-- Any ring isomorphism between finite fields preserves `lambdaTwoSum`. -/
theorem lambdaTwoSum_ringEquiv {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    (e : F ≃+* E) :
    lambdaTwoSum E = lambdaTwoSum F := by
  rw [lambdaTwoSum_def, lambdaTwoSum_def]
  exact finsum_quadChar_comp_ringEquiv e _ _ fun x ↦ by
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat]

/-- Any ring isomorphism between finite fields preserves `gammaSum`. -/
theorem gammaSum_ringEquiv {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    (e : F ≃+* E) :
    gammaSum E = gammaSum F := by
  rw [gammaSum_def, gammaSum_def]
  exact finsum_quadChar_comp_ringEquiv e _ _ fun x ↦ by
    simp only [map_mul, map_sub, map_add, map_one, map_ofNat]

/-- Evaluation of the quadratic character sum along a quadratic polynomial
$f(X) = a_2 X^2 + a_1 X + a_0 \in F[X]$ ($a_2 \neq 0$) over a finite field $F$ of odd
characteristic: with discriminant $d = a_1^2 - 4 a_0 a_2$, the sum $\sum_{x \in F} \eta(f(x))$
equals $(|F| - 1)\,\eta(a_2)$ when $d = 0$ and $-\eta(a_2)$ when $d \neq 0$. -/
theorem finsum_quadChar_eval_quadratic {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2)
    {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F) [Decidable (a₁ ^ 2 - 4 * a₀ * a₂ = 0)] :
    (∑ᶠ x : F,
        quadChar F (Polynomial.eval x (Polynomial.C a₂ * Polynomial.X ^ 2 +
          Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀))) =
      if a₁ ^ 2 - 4 * a₀ * a₂ = 0 then ((Nat.card F : ℤ) - 1) * quadChar F a₂
      else -quadChar F a₂ := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  exact finsum_quadChar_quadratic hF ha₂ a₁ a₀

end CharacterSumsDefs

section CharThreeCharacterSums

/-- Over a finite field $F$ of characteristic $3$, $\lambda_1(F) = -\eta(-1)$. -/
theorem lambdaOneSum_of_char_three (F : Type*) [Field F] [Finite F] [CharP F 3] :
    lambdaOneSum F = -quadChar F (-1) := by
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hrew (x : F) :
      quadChar F ((x ^ 2 - 4) * (-3 * x ^ 2 - 4)) =
        quadChar F (1 * x ^ 2 + 0 * x + (-1)) * quadChar F (-1) := by
    rw [← map_mul]
    congr 1
    linear_combination (-x ^ 4 + 3 * x ^ 2 + 5) * h3
  classical
  let _ := Fintype.ofFinite F
  rw [lambdaOneSum_def, finsum_eq_sum_of_fintype]
  simp_rw [hrew, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype]
  have hdisc : (0 : F) ^ 2 - 4 * (-1) * 1 ≠ 0 := by
    rw [show (0 : F) ^ 2 - 4 * (-1) * 1 = 1 by linear_combination h3]
    exact one_ne_zero
  rw [finsum_quadChar_quadratic_of_discrim_ne_zero hchar one_ne_zero hdisc, quadChar_one,
    neg_one_mul]

/-- Over $\mathbb{F}_{3^n}$, $\lambda_{1,3^n} = -\eta(-1)$. -/
theorem lambdaOneSum_galoisField_three (n : ℕ) :
    lambdaOneSum (GaloisField 3 n) = -quadChar (GaloisField 3 n) (-1) :=
  lambdaOneSum_of_char_three (GaloisField 3 n)

/-- Over a finite field $F$ of characteristic $3$, $\lambda_2(F) = -1 - \eta(2)$. -/
theorem lambdaTwoSum_of_char_three (F : Type*) [Field F] [Finite F] [CharP F 3] :
    lambdaTwoSum F = -1 - quadChar F 2 := by
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  classical
  let _ := Fintype.ofFinite F
  have hterm (x : F) :
      quadChar F ((x ^ 2 + 1) * (x ^ 2 + 4 * x + 1)) =
        quadChar F (1 * x ^ 2 + 0 * x + 1) -
          if x = -2 then quadChar F 2 else 0 := by
    rw [show x ^ 2 + 4 * x + 1 = (x + 2) ^ 2 by linear_combination -h3,
      show 1 * x ^ 2 + 0 * x + 1 = x ^ 2 + 1 by ring]
    by_cases hx : x = -2
    · simp only [hx, ↓reduceIte, neg_add_cancel, zero_pow (by decide : 2 ≠ 0), mul_zero,
        quadChar_zero]
      rw [show (-2 : F) ^ 2 + 1 = 2 by linear_combination h3, sub_self]
    · have hx2 : x + 2 ≠ 0 := fun h ↦ hx (eq_neg_of_add_eq_zero_left h)
      simp only [hx, ↓reduceIte, map_mul, quadChar_sq_one' hx2, mul_one, sub_zero]
  rw [lambdaTwoSum_def, finsum_eq_sum_of_fintype]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq', ← finsum_eq_sum_of_fintype]
  have hdisc : (0 : F) ^ 2 - 4 * (1 : F) * 1 ≠ 0 := by
    rw [show (0 : F) ^ 2 - 4 * (1 : F) * 1 = -1 by linear_combination -h3]
    exact neg_ne_zero.mpr one_ne_zero
  rw [finsum_quadChar_quadratic_of_discrim_ne_zero hchar one_ne_zero hdisc, quadChar_one]

/-- Over $\mathbb{F}_{3^n}$, $\lambda_{2,3^n} = -1 - \eta(2)$. -/
theorem lambdaTwoSum_galoisField_three (n : ℕ) :
    lambdaTwoSum (GaloisField 3 n) = -1 - quadChar (GaloisField 3 n) 2 :=
  lambdaTwoSum_of_char_three (GaloisField 3 n)

end CharThreeCharacterSums

/-! ### 4. Algebraic Reductions of $\lambda_1$ and $\lambda_2$ to $\Gamma$ -/

section CharacterSumReductions

/-- Over any finite field $F$ of odd characteristic, $\lambda_1(F) = \Gamma(F) - \eta(-3)$. -/
theorem lambdaOneSum_eq_gammaSum_sub {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    lambdaOneSum F = gammaSum F - quadChar F (-3) := by
  classical
  let _ := Fintype.ofFinite F
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hinv_inv (y : F) : 2 * (2 * y⁻¹)⁻¹ = y := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  let e : F ≃ F := ⟨fun y ↦ 2 * y⁻¹, fun x ↦ 2 * x⁻¹, hinv_inv, hinv_inv⟩
  have hterm (y : F) :
      quadChar F (((e y) ^ 2 - 4) * (-3 * (e y) ^ 2 - 4)) =
        quadChar F ((1 * y ^ 2 - 1) * (1 * y ^ 2 + 3)) +
          if y = 0 then 1 - quadChar F (-3) else 0 := by
    rcases eq_or_ne y 0 with rfl | hy
    · have h0_lhs : (((e 0) ^ 2 - 4) * (-3 * (e 0) ^ 2 - 4) : F) = 4 ^ 2 := by
        simp only [e, Equiv.coe_fn_mk, inv_zero, mul_zero]; ring
      have h0_rhs : ((1 * (0 : F) ^ 2 - 1) * (1 * (0 : F) ^ 2 + 3)) = -3 := by ring
      simp only [↓reduceIte, h0_lhs, h0_rhs, quadChar_sq_one' h4]
      ring
    · simp only [e, Equiv.coe_fn_mk, hy, ↓reduceIte, add_zero, one_mul]
      have hsq_ne : 4 * (y ^ 2)⁻¹ ≠ 0 := mul_ne_zero h4 (inv_ne_zero (pow_ne_zero 2 hy))
      have hfac : ((2 * y⁻¹) ^ 2 - 4) * (-3 * (2 * y⁻¹) ^ 2 - 4) =
          (4 * (y ^ 2)⁻¹) ^ 2 * ((y ^ 2 - 1) * (y ^ 2 + 3)) := by field_simp; ring
      rw [hfac, map_mul, quadChar_sq_one' hsq_ne, one_mul]
  rw [lambdaOneSum_def, finsum_eq_sum_of_fintype, ← Equiv.sum_comp e]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq']
  simp_rw [quadChar_def]
  have hgroup := TauCeti.sum_comp_mul_sq hF (one_ne_zero' F)
    (fun u : F ↦ quadraticChar F ((u - 1) * (u + 3)))
  have hrhs (u : F) :
      (1 + quadraticChar F (1 * u)) • quadraticChar F ((u - 1) * (u + 3)) =
        quadraticChar F (1 * u ^ 2 + 2 * u + (-3)) +
          quadraticChar F (u * (u - 1) * (u + 3)) := by
    rw [one_mul, smul_eq_mul, add_mul, one_mul, ← map_mul]
    congr 1 <;> (congr 1; ring)
  simp_rw [hrhs] at hgroup
  rw [hgroup, Finset.sum_add_distrib]
  simp_rw [← quadChar_def]
  rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype, ← gammaSum_def]
  have hdisc : (2 : F) ^ 2 - 4 * (-3 : F) * 1 ≠ 0 := by
    rw [show (2 : F) ^ 2 - 4 * (-3 : F) * 1 = 4 * 4 by ring]
    exact mul_ne_zero h4 h4
  rw [finsum_quadChar_quadratic_of_discrim_ne_zero hF one_ne_zero hdisc, quadChar_one]
  ring

/-- Over any finite field $F$ of odd characteristic, $\lambda_2(F) = \Gamma(F) - 1$. -/
theorem lambdaTwoSum_eq_gammaSum_sub {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    lambdaTwoSum F = gammaSum F - 1 := by
  classical
  let _ := Fintype.ofFinite F
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set S : Finset F := Finset.univ.filter fun x : F ↦ x ^ 2 + 1 ≠ 0
  let φ : F → F := fun x ↦ (x ^ 2 + 4 * x + 1) / (x ^ 2 + 1)
  have hsumS : lambdaTwoSum F = ∑ x ∈ S, quadChar F (φ x) := by
    rw [lambdaTwoSum_def, finsum_eq_sum_of_fintype]
    have hdiv (x : F) :
        quadChar F ((x ^ 2 + 1) * (x ^ 2 + 4 * x + 1)) = quadChar F (φ x) := by
      dsimp only [φ]; rw [quadChar_div, ← map_mul, mul_comm]
    simp_rw [hdiv]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hxS ↦ ?_
    have hx0 : x ^ 2 + 1 = 0 :=
      not_not.mp fun h ↦ hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    dsimp only [φ]
    rw [hx0, div_zero, quadChar_zero]
  have hmem_iff (u x : F) :
      (x ∈ S ∧ φ x = u) ↔ (u - 1) * x ^ 2 - 4 * x + (u - 1) = 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    refine ⟨?_, fun heq ↦ ?_⟩
    · rintro ⟨hx, rfl⟩; field_simp; ring
    · have hx : x ^ 2 + 1 ≠ 0 := by
        intro hx0
        have h4x : 4 * x = 0 := by
          calc
            4 * x = (u - 1) * (x ^ 2 + 1) - ((u - 1) * x ^ 2 - 4 * x + (u - 1)) := by ring
            _ = 0 := by rw [hx0, heq, mul_zero, sub_zero]
        have hx_zero : x = 0 := (mul_eq_zero.mp h4x).resolve_left h4
        rw [hx_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hx0
        exact one_ne_zero hx0
      exact ⟨hx, (div_eq_iff hx).mpr (by linear_combination -heq)⟩
  have hfiber :
      (∑ x ∈ S, quadChar F (φ x)) =
        ∑ u : F, ((S.filter fun x ↦ φ x = u).card : ℤ) * quadChar F u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_u (u : F) :
      ((S.filter fun x ↦ φ x = u).card : ℤ) * quadChar F u =
        (quadChar F u + quadChar F ((3 - u) * (u + 1)) * quadChar F u) -
          if u = 1 then quadChar F u else 0 := by
    have hfilt : (S.filter fun x ↦ φ x = u).card =
        Nat.card {x : F // (u - 1) * x ^ 2 - 4 * x + (u - 1) = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmem_iff u x
    rw [hfilt]
    rcases eq_or_ne u 1 with rfl | hu1
    · simp only [↓reduceIte]
      have h0_iff (x : F) : ((1 : F) - 1) * x ^ 2 - 4 * x + (1 - 1) = 0 ↔ x = 0 := by
        rw [sub_self, zero_mul, add_zero, zero_sub, neg_eq_zero, mul_eq_zero]
        simp [h4]
      have hcard1 : Nat.card {x : F // ((1 : F) - 1) * x ^ 2 - 4 * x + (1 - 1) = 0} = 1 := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight h0_iff), Nat.card_unique]
      rw [hcard1, show (3 - (1 : F)) * (1 + 1) = 2 ^ 2 by ring, quadChar_sq_one' h2, quadChar_one]
      norm_num
    · simp only [hu1, ↓reduceIte, sub_zero]
      have hu_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
      let aff : F ≃ F := (Equiv.mulLeft₀ (u - 1) hu_ne).trans (Equiv.subRight 2)
      have hquad_iff (x : F) :
          (u - 1) * x ^ 2 - 4 * x + (u - 1) = 0 ↔ (aff x) ^ 2 = (3 - u) * (u + 1) := by
        have hid : (aff x) ^ 2 - (3 - u) * (u + 1) =
            (u - 1) * ((u - 1) * x ^ 2 - 4 * x + (u - 1)) := by
          simp only [aff, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.subRight_apply]
          ring
        rw [← sub_eq_zero (a := (aff x) ^ 2), hid, mul_eq_zero, or_iff_right hu_ne]
      have hcongr :
          {x : F // (u - 1) * x ^ 2 - 4 * x + (u - 1) = 0} ≃
            {y : F // y ^ 2 = (3 - u) * (u + 1)} :=
        (Equiv.subtypeEquivRight hquad_iff).trans (aff.subtypeEquiv fun _ ↦ Iff.rfl)
      rw [Nat.card_congr hcongr, natCard_sq_eq_eq_quadChar_add_one hF]
      ring
  rw [hsumS, hfiber]
  simp_rw [hcard_u]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq', quadChar_one]
  have hlin : (∑ x : F, quadChar F x) = 0 := by
    rw [← finsum_eq_sum_of_fintype]; exact finsum_quadChar_eq_zero hF
  have hcubic : (∑ x : F, quadChar F ((3 - x) * (x + 1)) * quadChar F x) = gammaSum F := by
    rw [← Equiv.sum_comp (Equiv.neg F)]
    have hneg (v : F) :
        quadChar F ((3 - -v) * (-v + 1)) * quadChar F (-v) =
          quadChar F (v * (v - 1) * (v + 3)) := by
      rw [← map_mul]; congr 1; ring
    simp_rw [Equiv.neg_apply, hneg]
    rw [← finsum_eq_sum_of_fintype, ← gammaSum_def]
  rw [hlin, zero_add, hcubic]

/-- Over $\mathbb{F}_{p^n}$ for any odd prime $p$, $\lambda_{1,p^n} = \Gamma_{p,n} - \eta(-3)$. -/
theorem lambdaOneSum_galoisField {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    lambdaOneSum (GaloisField p n) =
      gammaSum (GaloisField p n) - quadChar (GaloisField p n) (-3) :=
  lambdaOneSum_eq_gammaSum_sub (by rw [ringChar.eq (GaloisField p n) p]; exact hp)

/-- Over $\mathbb{F}_{p^n}$ for any odd prime $p$, $\lambda_{2,p^n} = \Gamma_{p,n} - 1$. -/
theorem lambdaTwoSum_galoisField {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    lambdaTwoSum (GaloisField p n) = gammaSum (GaloisField p n) - 1 :=
  lambdaTwoSum_eq_gammaSum_sub (by rw [ringChar.eq (GaloisField p n) p]; exact hp)

end CharacterSumReductions

/-! ### 5. Elliptic Curve $E : y^2 = x(x - 1)(x + 3)$ and Frobenius Eigenvalues -/

section SpecEllipticCurve

/-- The Weierstrass curve $E : y^2 = x^3 + 2 x^2 - 3 x = x(x - 1)(x + 3)$ over a commutative ring
$R$. -/
def specEllipticCurve (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0, 2, 0, -3, 0⟩

/-- Definitional unfolding of `specEllipticCurve`. -/
theorem specEllipticCurve_def (R : Type*) [CommRing R] :
    specEllipticCurve R = ⟨0, 2, 0, -3, 0⟩ := by rfl

/-- The discriminant of $E : y^2 = x^3 + 2 x^2 - 3 x$ equals $2304 = 2^8 \cdot 3^2$. -/
theorem delta_specEllipticCurve (R : Type*) [CommRing R] :
    (specEllipticCurve R).Δ = 2304 := by
  rw [specEllipticCurve_def]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- Characterization of affine points on `specEllipticCurve` as solutions to
$y^2 = x(x - 1)(x + 3)$. -/
theorem equation_specEllipticCurve_iff {R : Type*} [CommRing R] (x y : R) :
    (specEllipticCurve R).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x + 3) := by
  rw [WeierstrassCurve.Affine.equation_iff, specEllipticCurve_def]
  dsimp only
  constructor <;> intro h <;> linear_combination h

/-- Base change of `specEllipticCurve` along any $R$-algebra $A$ recovers
`specEllipticCurve A`. -/
@[simp]
theorem baseChange_specEllipticCurve (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (specEllipticCurve R).baseChange A = specEllipticCurve A := by
  ext <;> simp [specEllipticCurve_def, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat]

/-- Over any field $F$ of characteristic different from $2$ and $3$,
`specEllipticCurve` is nonsingular (`IsElliptic`). -/
theorem isElliptic_specEllipticCurve {F : Type*} [Field F] (h2 : ringChar F ≠ 2)
    (h3 : ringChar F ≠ 3) :
    (specEllipticCurve F).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [delta_specEllipticCurve, show (2304 : F) = 2 ^ 8 * 3 ^ 2 by norm_num]
  have h2' : (2 : F) ≠ 0 := Ring.two_ne_zero h2
  have h3' : (3 : F) ≠ 0 := by
    intro hc
    have hdvd : ringChar F ∣ 3 := (ringChar.spec F 3).mp (by norm_cast)
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with h1 | h3eq
    · exact CharP.char_ne_one F (ringChar F) h1
    · exact h3 h3eq
  exact mul_ne_zero (pow_ne_zero 8 h2') (pow_ne_zero 2 h3')

/-- For any prime $p \ge 5$, `specEllipticCurve (ZMod p)` is an elliptic curve. -/
theorem isElliptic_specEllipticCurve_zmod {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (specEllipticCurve (ZMod p)).IsElliptic :=
  isElliptic_specEllipticCurve (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.ringChar_zmod_n]; omega)

/-- For any prime $p \ge 5$ and any $n \in \mathbb{N}$, `specEllipticCurve (GaloisField p n)` is
an elliptic curve. -/
theorem isElliptic_specEllipticCurve_galoisField {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ) :
    (specEllipticCurve (GaloisField p n)).IsElliptic :=
  isElliptic_specEllipticCurve (by rw [ringChar.eq (GaloisField p n) p]; omega)
    (by rw [ringChar.eq (GaloisField p n) p]; omega)

/-- The number $N_p = |\{(x, y) \in \mathbb{F}_p^2 : y^2 = x(x - 1)(x + 3)\}|$ of affine
$\mathbb{F}_p$-rational points on $E$. -/
noncomputable def specCurveAffineCount (p : ℕ) : ℕ :=
  Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 * (q.1 - 1) * (q.1 + 3)}

/-- Definitional unfolding of `specCurveAffineCount`. -/
theorem specCurveAffineCount_def (p : ℕ) :
    specCurveAffineCount p =
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 * (q.1 - 1) * (q.1 + 3)} := by rfl

/-- The affine point-count defect $a = N_p - p \in \mathbb{Z}$ of $E$ over $\mathbb{F}_p$. -/
noncomputable def specCurveDefect (p : ℕ) : ℤ := (specCurveAffineCount p : ℤ) - p

/-- Definitional unfolding of `specCurveDefect`. -/
theorem specCurveDefect_def (p : ℕ) : specCurveDefect p = (specCurveAffineCount p : ℤ) - p := by
  rfl

/-- Over any finite field $F$ of odd characteristic, the projective point count of
`specEllipticCurve F` equals $|F| + 1 + \Gamma(F)$ in $\mathbb{Z}$. -/
theorem pointCount_specEllipticCurve {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    ((specEllipticCurve F).pointCount : ℤ) = (Nat.card F : ℤ) + 1 + gammaSum F := by
  rw [WeierstrassCurve.pointCount_def, Nat.cast_add, Nat.cast_one]
  have hcongr :
      {q : F × F // (specEllipticCurve F).toAffine.Equation q.1 q.2} ≃
        {q : F × F // q.2 ^ 2 = q.1 * (q.1 - 1) * (q.1 + 3)} :=
    Equiv.subtypeEquivRight fun q ↦ equation_specEllipticCurve_iff q.1 q.2
  rw [Nat.card_congr hcongr,
    natCard_sq_eq_apply_eq_add_finsum_quadChar hF (fun x : F ↦ x * (x - 1) * (x + 3)),
    ← gammaSum_def]
  ring

/-- Over any finite field $F$ of odd characteristic, the Frobenius trace of `specEllipticCurve F`
equals $-\Gamma(F)$. -/
theorem frobeniusTrace_specEllipticCurve {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    (specEllipticCurve F).frobeniusTrace = -gammaSum F := by
  rw [WeierstrassCurve.frobeniusTrace_def, pointCount_specEllipticCurve hF]; ring

/-- For any odd prime $p$, the defect $a = N_p - p$ equals $\Gamma(\mathbb{F}_p)$. -/
theorem specCurveDefect_eq_gammaSum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    specCurveDefect p = gammaSum (ZMod p) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [specCurveDefect_def, specCurveAffineCount_def,
    natCard_sq_eq_apply_eq_add_finsum_quadChar hchar (fun x : ZMod p ↦ x * (x - 1) * (x + 3)),
    Nat.card_zmod, ← gammaSum_def]
  ring

/-- For any odd prime $p$, $a = N_p - p$ also equals $\Gamma(\mathbb{F}_{p^1})$ on
`GaloisField p 1`. -/
theorem specCurveDefect_eq_gammaSum_galoisField_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    specCurveDefect p = gammaSum (GaloisField p 1) := by
  rw [specCurveDefect_eq_gammaSum hp,
    ← gammaSum_ringEquiv (GaloisField.equivZmodP p).symm.toRingEquiv]

/-- For any odd prime $p$, the Frobenius trace of `specEllipticCurve (ZMod p)` equals
$-a = -(N_p - p)$. -/
theorem frobeniusTrace_specEllipticCurve_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (specEllipticCurve (ZMod p)).frobeniusTrace = -specCurveDefect p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [frobeniusTrace_specEllipticCurve hchar, specCurveDefect_eq_gammaSum hp]

/-- Over any finite field $F$ of odd characteristic, $\Gamma(F)^2 \le 4 |F|$. -/
theorem gammaSum_sq_le_four_mul_card {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    gammaSum F ^ 2 ≤ 4 * (Nat.card F : ℤ) := by
  have htr := (specEllipticCurve F).frobeniusTrace_sq_le_four_mul_card
  rwa [frobeniusTrace_specEllipticCurve hF, neg_sq] at htr

/-- Over $\mathbb{F}_{p^n}$ ($p \ge 5$, $n > 0$), $\Gamma_{p,n}^2 \le 4 p^n$. -/
theorem gammaSum_sq_le_four_mul_pow {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : 0 < n) :
    gammaSum (GaloisField p n) ^ 2 ≤ 4 * (p : ℤ) ^ n := by
  have hchar : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  have h := gammaSum_sq_le_four_mul_card (F := GaloisField p n) hchar
  rwa [GaloisField.card p n hn.ne', Nat.cast_pow] at h

/-- Hasse–Weil bound for $\Gamma_{p,n}$: for any prime $p \ge 5$ and $n > 0$,
$|\Gamma_{p,n}| \le 2\sqrt{p^n}$. -/
theorem abs_gammaSum_le {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : 0 < n) :
    |(gammaSum (GaloisField p n) : ℝ)| ≤ 2 * Real.sqrt (p ^ n) := by
  have hsq_real : ((gammaSum (GaloisField p n) : ℝ)) ^ 2 ≤ 4 * (p : ℝ) ^ n := by
    exact_mod_cast gammaSum_sq_le_four_mul_pow hp hn
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hrhs_sq : (2 * Real.sqrt ((p : ℝ) ^ n)) ^ 2 = 4 * (p : ℝ) ^ n := by
    rw [mul_pow, Real.sq_sqrt hp_nonneg]; norm_num
  rw [← hrhs_sq] at hsq_real
  have hnonneg : 0 ≤ 2 * Real.sqrt ((p : ℝ) ^ n) := by positivity
  exact (sq_le_sq.mp hsq_real).trans_eq (abs_of_nonneg hnonneg)

/-- For any prime $p \ge 5$, the integer defect $a = N_p - p$ satisfies the strict inequality
$a^2 < 4 p$. -/
theorem specCurveDefect_sq_lt {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    specCurveDefect p ^ 2 < 4 * (p : ℤ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hle : specCurveDefect p ^ 2 ≤ 4 * (p : ℤ) := by
    rw [specCurveDefect_eq_gammaSum (by omega)]
    simpa only [Nat.card_zmod] using gammaSum_sq_le_four_mul_card (F := ZMod p) hchar
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnat : (specCurveDefect p).natAbs ^ 2 = 4 * p := by zify; rwa [sq_abs]
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).dvd_of_dvd_pow
    (m := (specCurveDefect p).natAbs) (n := 2) ⟨4, by rw [hnat, mul_comm]⟩
  rw [hk] at hnat
  have hpk : p * k ^ 2 = 4 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by linear_combination hnat)
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at hpk
  · have hge : 5 ≤ p * k ^ 2 :=
      le_trans hp (Nat.le_mul_of_pos_right p (Nat.one_le_pow 2 k (Nat.pos_of_ne_zero hk0)))
    omega

/-- The complex root $\gamma_{p,1} = \frac{-a + i\sqrt{4 p - a^2}}{2}$ of $T^2 + a T + p$
associated to `specEllipticCurve` over $\mathbb{F}_p$. -/
noncomputable def specCurveRootPos (p : ℕ) : ℂ :=
  (-(specCurveDefect p : ℂ) +
    Complex.I * (Real.sqrt (4 * (p : ℝ) - (specCurveDefect p : ℝ) ^ 2) : ℂ)) / 2

/-- Definitional unfolding of `specCurveRootPos`. -/
theorem specCurveRootPos_def (p : ℕ) :
    specCurveRootPos p =
      (-(specCurveDefect p : ℂ) +
        Complex.I * (Real.sqrt (4 * (p : ℝ) - (specCurveDefect p : ℝ) ^ 2) : ℂ)) / 2 := by rfl

/-- The complex root $\gamma_{p,2} = \frac{-a - i\sqrt{4 p - a^2}}{2}$ of $T^2 + a T + p$
associated to `specEllipticCurve` over $\mathbb{F}_p$. -/
noncomputable def specCurveRootNeg (p : ℕ) : ℂ :=
  (-(specCurveDefect p : ℂ) -
    Complex.I * (Real.sqrt (4 * (p : ℝ) - (specCurveDefect p : ℝ) ^ 2) : ℂ)) / 2

/-- Definitional unfolding of `specCurveRootNeg`. -/
theorem specCurveRootNeg_def (p : ℕ) :
    specCurveRootNeg p =
      (-(specCurveDefect p : ℂ) -
        Complex.I * (Real.sqrt (4 * (p : ℝ) - (specCurveDefect p : ℝ) ^ 2) : ℂ)) / 2 := by rfl

/-- Vieta sum relation $\gamma_{p,1} + \gamma_{p,2} = -a$ for `specCurveRootPos` and
`specCurveRootNeg`. -/
theorem specCurveRootPos_add_specCurveRootNeg (p : ℕ) :
    specCurveRootPos p + specCurveRootNeg p = -(specCurveDefect p : ℂ) := by
  rw [specCurveRootPos_def, specCurveRootNeg_def]; ring

/-- Vieta product relation $\gamma_{p,1} \gamma_{p,2} = p$ for any prime $p \ge 5$. -/
theorem specCurveRootPos_mul_specCurveRootNeg {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    specCurveRootPos p * specCurveRootNeg p = (p : ℂ) := by
  have hlt : (specCurveDefect p : ℝ) ^ 2 < 4 * (p : ℝ) := by
    exact_mod_cast specCurveDefect_sq_lt hp
  have hsq :
      ((Real.sqrt (4 * (p : ℝ) - (specCurveDefect p : ℝ) ^ 2) : ℂ)) ^ 2 =
        4 * (p : ℂ) - (specCurveDefect p : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring
  rw [specCurveRootPos_def, specCurveRootNeg_def]
  calc
    ((-(specCurveDefect p : ℂ) +
        Complex.I * (Real.sqrt (4 * (p : ℝ) - (specCurveDefect p : ℝ) ^ 2) : ℂ)) / 2) *
      ((-(specCurveDefect p : ℂ) -
        Complex.I * (Real.sqrt (4 * (p : ℝ) - (specCurveDefect p : ℝ) ^ 2) : ℂ)) / 2)
      = ((specCurveDefect p : ℂ) ^ 2 -
          Complex.I ^ 2 *
            ((Real.sqrt (4 * (p : ℝ) - (specCurveDefect p : ℝ) ^ 2) : ℂ)) ^ 2) / 4 := by ring
    _ = (p : ℂ) := by rw [Complex.I_sq, hsq]; ring

/-- Factorization $(X - \gamma_{p,1})(X - \gamma_{p,2}) = X^2 + a X + p$ in $\mathbb{C}[X]$ for
any prime $p \ge 5$. -/
theorem mul_X_sub_specCurveRoots {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (Polynomial.X - Polynomial.C (specCurveRootPos p)) *
        (Polynomial.X - Polynomial.C (specCurveRootNeg p)) =
      Polynomial.X ^ 2 + Polynomial.C (specCurveDefect p : ℂ) * Polynomial.X +
        Polynomial.C (p : ℂ) := by
  calc
    (Polynomial.X - Polynomial.C (specCurveRootPos p)) *
        (Polynomial.X - Polynomial.C (specCurveRootNeg p))
      = Polynomial.X ^ 2 -
          Polynomial.C (specCurveRootPos p + specCurveRootNeg p) * Polynomial.X +
          Polynomial.C (specCurveRootPos p * specCurveRootNeg p) := by
          simp only [map_add, map_mul]; ring
    _ = Polynomial.X ^ 2 + Polynomial.C (specCurveDefect p : ℂ) * Polynomial.X +
          Polynomial.C (p : ℂ) := by
          rw [specCurveRootPos_add_specCurveRootNeg, specCurveRootPos_mul_specCurveRootNeg hp,
            map_neg]
          ring

private lemma vieta_of_frobenius_roots {p : ℕ} {γ₁ γ₂ : ℂ}
    (hγ : (Polynomial.X - Polynomial.C γ₁) * (Polynomial.X - Polynomial.C γ₂) =
      Polynomial.X ^ 2 + Polynomial.C (specCurveDefect p : ℂ) * Polynomial.X +
        Polynomial.C (p : ℂ)) :
    γ₁ + γ₂ = -(specCurveDefect p : ℂ) ∧ γ₁ * γ₂ = (p : ℂ) := by
  have hc1 := congrArg (fun f ↦ f.coeff 1) hγ
  have hc0 := congrArg (fun f ↦ f.coeff 0) hγ
  have hexp : (Polynomial.X - Polynomial.C γ₁) * (Polynomial.X - Polynomial.C γ₂) =
      Polynomial.X ^ 2 + Polynomial.C (-(γ₁ + γ₂)) * Polynomial.X + Polynomial.C (γ₁ * γ₂) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [hexp] at hc1 hc0
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C] at hc1 hc0
  norm_num at hc1 hc0
  exact ⟨by linear_combination -hc1, hc0⟩

/-- Any pair of complex numbers $\gamma_1, \gamma_2$ satisfying $\gamma_1 + \gamma_2 = -a$ and
$\gamma_1 \gamma_2 = p$ ($p \ge 5$ prime) are distinct. -/
theorem ne_of_frobenius_roots_vieta {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {γ₁ γ₂ : ℂ}
    (hsum : γ₁ + γ₂ = -(specCurveDefect p : ℂ)) (hmul : γ₁ * γ₂ = (p : ℂ)) :
    γ₁ ≠ γ₂ := by
  rintro rfl
  have hsq : ((specCurveDefect p : ℤ) : ℂ) ^ 2 = 4 * (p : ℂ) := by
    rw [← neg_sq, ← hsum, ← hmul]; ring
  have hint : specCurveDefect p ^ 2 = 4 * (p : ℤ) := by exact_mod_cast hsq
  exact (specCurveDefect_sq_lt hp).ne hint

/-- Any complex roots $\gamma_1, \gamma_2$ factoring $X^2 + a X + p = (X - \gamma_1)(X - \gamma_2)$
for a prime $p \ge 5$ are distinct. -/
theorem ne_of_frobenius_roots {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {γ₁ γ₂ : ℂ}
    (hγ : (Polynomial.X - Polynomial.C γ₁) * (Polynomial.X - Polynomial.C γ₂) =
      Polynomial.X ^ 2 + Polynomial.C (specCurveDefect p : ℂ) * Polynomial.X +
        Polynomial.C (p : ℂ)) :
    γ₁ ≠ γ₂ := by
  obtain ⟨hsum, hmul⟩ := vieta_of_frobenius_roots hγ
  exact ne_of_frobenius_roots_vieta hp hsum hmul

/-- For any prime $p \ge 5$, the two canonical Frobenius roots $\gamma_{p,1}$ and $\gamma_{p,2}$
are distinct. -/
theorem specCurveRootPos_ne_specCurveRootNeg {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    specCurveRootPos p ≠ specCurveRootNeg p :=
  ne_of_frobenius_roots hp (mul_X_sub_specCurveRoots hp)

private lemma gammaSum_galoisField_eq_neg_powTrace {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hn : 0 < n) :
    gammaSum (GaloisField p n) =
      -@WeierstrassCurve.frobeniusPowTrace (ZMod p) _ _ (specEllipticCurve (ZMod p))
        (isElliptic_specEllipticCurve_zmod hp) n := by
  have : (specEllipticCurve (ZMod p)).IsElliptic := isElliptic_specEllipticCurve_zmod hp
  have hfin := WeierstrassCurve.frobeniusPowTrace_finrank
    (specEllipticCurve (ZMod p)) (GaloisField p n)
  dsimp only [WeierstrassCurve.Affine.baseChange] at hfin
  rw [GaloisField.finrank p hn.ne', baseChange_specEllipticCurve] at hfin
  have hchar : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  rw [frobeniusTrace_specEllipticCurve hchar] at hfin
  omega

private lemma frobeniusPowTrace_specEllipticCurve_eq_pow_add_pow {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) {γ₁ γ₂ : ℂ} (hsum : γ₁ + γ₂ = -(specCurveDefect p : ℂ))
    (hmul : γ₁ * γ₂ = (p : ℂ)) :
    ∀ k : ℕ,
      (@WeierstrassCurve.frobeniusPowTrace (ZMod p) _ _ (specEllipticCurve (ZMod p))
          (isElliptic_specEllipticCurve_zmod hp) k : ℂ) =
        γ₁ ^ k + γ₂ ^ k
  | 0 => by
      have : (specEllipticCurve (ZMod p)).IsElliptic := isElliptic_specEllipticCurve_zmod hp
      rw [WeierstrassCurve.frobeniusPowTrace_zero]; norm_num
  | 1 => by
      have : (specEllipticCurve (ZMod p)).IsElliptic := isElliptic_specEllipticCurve_zmod hp
      rw [WeierstrassCurve.frobeniusPowTrace_one,
        frobeniusTrace_specEllipticCurve_zmod (by omega), Int.cast_neg, ← hsum, pow_one, pow_one]
  | k + 2 => by
      have ih0 := frobeniusPowTrace_specEllipticCurve_eq_pow_add_pow hp hsum hmul k
      have ih1 := frobeniusPowTrace_specEllipticCurve_eq_pow_add_pow hp hsum hmul (k + 1)
      have : (specEllipticCurve (ZMod p)).IsElliptic := isElliptic_specEllipticCurve_zmod hp
      rw [WeierstrassCurve.frobeniusPowTrace_add_two,
        frobeniusTrace_specEllipticCurve_zmod (by omega), Nat.card_zmod]
      push_cast
      rw [ih1, ih0, ← hsum, ← hmul]; ring

/-- Frobenius eigenvalue formula (Vieta form): for any prime $p \ge 5$, $n > 0$, and complex
numbers $\gamma_1, \gamma_2$ with $\gamma_1 + \gamma_2 = -a$ and $\gamma_1 \gamma_2 = p$,
$\Gamma_{p,n} = -\gamma_1^n - \gamma_2^n$. -/
theorem gammaSum_galoisField_of_vieta {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : 0 < n)
    {γ₁ γ₂ : ℂ} (hsum : γ₁ + γ₂ = -(specCurveDefect p : ℂ)) (hmul : γ₁ * γ₂ = (p : ℂ)) :
    (gammaSum (GaloisField p n) : ℂ) = -γ₁ ^ n - γ₂ ^ n := by
  rw [gammaSum_galoisField_eq_neg_powTrace hp hn, Int.cast_neg,
    frobeniusPowTrace_specEllipticCurve_eq_pow_add_pow hp hsum hmul n]
  ring

/-- Frobenius eigenvalue formula (polynomial factorization form): for any prime $p \ge 5$, $n > 0$,
and complex roots $\gamma_1, \gamma_2$ satisfying
$(X - \gamma_1)(X - \gamma_2) = X^2 + a X + p$, $\Gamma_{p,n} = -\gamma_1^n - \gamma_2^n$. -/
theorem gammaSum_galoisField_of_frobenius_roots {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : 0 < n)
    {γ₁ γ₂ : ℂ}
    (hγ : (Polynomial.X - Polynomial.C γ₁) * (Polynomial.X - Polynomial.C γ₂) =
      Polynomial.X ^ 2 + Polynomial.C (specCurveDefect p : ℂ) * Polynomial.X +
        Polynomial.C (p : ℂ)) :
    (gammaSum (GaloisField p n) : ℂ) = -γ₁ ^ n - γ₂ ^ n := by
  obtain ⟨hsum, hmul⟩ := vieta_of_frobenius_roots hγ
  exact gammaSum_galoisField_of_vieta hp hn hsum hmul

/-- Evaluation of $\Gamma_{p,n}$ ($p \ge 5$, $n > 0$) in terms of the canonical complex Frobenius
roots $\gamma_{p,1}$ and $\gamma_{p,2}$. -/
theorem gammaSum_galoisField_eq_neg_roots_pow {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : 0 < n) :
    (gammaSum (GaloisField p n) : ℂ) = -specCurveRootPos p ^ n - specCurveRootNeg p ^ n :=
  gammaSum_galoisField_of_frobenius_roots hp hn (mul_X_sub_specCurveRoots hp)

/-- Complete evaluation of $\Gamma_{p,n}$, $\lambda_{1,p^n}$, and $\lambda_{2,p^n}$ over
$\mathbb{F}_{p^n}$ for any prime $p \ge 5$, $n > 0$, and complex roots $\gamma_1, \gamma_2$ of
$X^2 + a X + p$. -/
theorem gammaSum_and_lambdaSums_galoisField {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : 0 < n)
    {γ₁ γ₂ : ℂ}
    (hγ : (Polynomial.X - Polynomial.C γ₁) * (Polynomial.X - Polynomial.C γ₂) =
      Polynomial.X ^ 2 + Polynomial.C (specCurveDefect p : ℂ) * Polynomial.X +
        Polynomial.C (p : ℂ)) :
    (gammaSum (GaloisField p n) : ℂ) = -γ₁ ^ n - γ₂ ^ n ∧
      lambdaOneSum (GaloisField p n) =
        gammaSum (GaloisField p n) - quadChar (GaloisField p n) (-3) ∧
      lambdaTwoSum (GaloisField p n) = gammaSum (GaloisField p n) - 1 :=
  ⟨gammaSum_galoisField_of_frobenius_roots hp hn hγ,
    lambdaOneSum_galoisField (by omega) n,
    lambdaTwoSum_galoisField (by omega) n⟩

end SpecEllipticCurve

/-! ### 6. Zero-Defect / Supersingular Regime and Concrete Primes $p = 5, 7$ -/

section SupersingularAndExamples

private lemma frobeniusPowTrace_of_defect_eq_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (ha : specCurveDefect p = 0) :
    ∀ k : ℕ,
      @WeierstrassCurve.frobeniusPowTrace (ZMod p) _ _ (specEllipticCurve (ZMod p))
          (isElliptic_specEllipticCurve_zmod hp) k =
        if Odd k then 0 else 2 * (-(p : ℤ)) ^ (k / 2)
  | 0 => by
      have : (specEllipticCurve (ZMod p)).IsElliptic := isElliptic_specEllipticCurve_zmod hp
      rw [WeierstrassCurve.frobeniusPowTrace_zero]; simp
  | 1 => by
      have : (specEllipticCurve (ZMod p)).IsElliptic := isElliptic_specEllipticCurve_zmod hp
      rw [WeierstrassCurve.frobeniusPowTrace_one,
        frobeniusTrace_specEllipticCurve_zmod (by omega), ha, neg_zero]
      simp [odd_one]
  | m + 2 => by
      have ih := frobeniusPowTrace_of_defect_eq_zero hp ha m
      have : (specEllipticCurve (ZMod p)).IsElliptic := isElliptic_specEllipticCurve_zmod hp
      rw [WeierstrassCurve.frobeniusPowTrace_add_two,
        frobeniusTrace_specEllipticCurve_zmod (by omega), ha, neg_zero, zero_mul, zero_sub,
        Nat.card_zmod, ih]
      have hodd_iff : Odd (m + 2) ↔ Odd m :=
        ⟨fun ⟨t, ht⟩ ↦ ⟨t - 1, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨t + 1, by omega⟩⟩
      simp only [hodd_iff, show (m + 2) / 2 = m / 2 + 1 by omega]
      split_ifs
      · simp
      · rw [pow_succ]; ring

/-- When $p \ge 5$, $n > 0$, and $a = N_p - p = 0$, the integer character sum $\Gamma_{p,n}$
vanishes for odd $n$ and equals $-2 (-p)^{n/2}$ for even $n$. -/
theorem gammaSum_galoisField_of_specCurveDefect_eq_zero {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hn : 0 < n) (ha : specCurveDefect p = 0) :
    gammaSum (GaloisField p n) = if Odd n then 0 else -2 * (-p : ℤ) ^ (n / 2) := by
  rw [gammaSum_galoisField_eq_neg_powTrace hp hn, frobeniusPowTrace_of_defect_eq_zero hp ha n]
  split_ifs <;> ring

/-- Complex formulation of $\Gamma_{p,n}$ when $p \ge 5$, $n > 0$, and $a = 0$:
$\Gamma_{p,n} = 0$ for odd $n$ and $-2 i^n (\sqrt{p})^n$ for even $n$. -/
theorem gammaSum_galoisField_complex_of_specCurveDefect_eq_zero {p n : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hn : 0 < n) (ha : specCurveDefect p = 0) :
    (gammaSum (GaloisField p n) : ℂ) =
      if Odd n then 0 else -2 * Complex.I ^ n * (Real.sqrt p : ℂ) ^ n := by
  rw [gammaSum_galoisField_of_specCurveDefect_eq_zero hp hn ha]
  by_cases hodd : Odd n
  · simp [hodd]
  · simp only [hodd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hsq : ((Real.sqrt p : ℂ)) ^ 2 = (p : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by ring, pow_mul, pow_mul,
      Complex.I_sq, hsq]
    push_cast
    rw [mul_assoc, ← mul_pow]; ring

/-- For any prime $p \ge 5$, the affine defect $a = N_p - p$ vanishes if and only if the elliptic
curve $E : y^2 = x(x - 1)(x + 3)$ over $\mathbb{F}_p$ is supersingular. -/
theorem specCurveDefect_eq_zero_iff_isSupersingular {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    specCurveDefect p = 0 ↔ (specEllipticCurve (ZMod p)).IsSupersingular p := by
  have : (specEllipticCurve (ZMod p)).IsElliptic := isElliptic_specEllipticCurve_zmod hp
  rw [WeierstrassCurve.isSupersingular_iff_frobeniusTrace_eq_zero p (specEllipticCurve (ZMod p))
    (Nat.card_zmod p) hp, frobeniusTrace_specEllipticCurve_zmod (by omega), neg_eq_zero]

/-- Scoped primality witness `Fact (Nat.Prime 5)` for $\mathbb{F}_{5^n}$. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Scoped primality witness `Fact (Nat.Prime 7)` for $\mathbb{F}_{7^n}$. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over $\mathbb{F}_5$, the curve $y^2 = x(x - 1)(x + 3)$ has $N_5 = 7$ affine points. -/
theorem specCurveAffineCount_five : specCurveAffineCount 5 = 7 := by
  rw [specCurveAffineCount_def, Nat.card_eq_fintype_card]; decide

/-- Over $\mathbb{F}_5$, the affine point-count defect is $a = N_5 - 5 = 2$. -/
theorem specCurveDefect_five : specCurveDefect 5 = 2 := by
  rw [specCurveDefect_def, specCurveAffineCount_five]; norm_num

/-- Over $\mathbb{F}_{5^n}$ ($n > 0$),
$\Gamma_{5,n} = -(-1 + 2 i)^n - (-1 - 2 i)^n$. -/
theorem gammaSum_galoisField_five_complex {n : ℕ} (hn : 0 < n) :
    (gammaSum (GaloisField 5 n) : ℂ) =
      -(-1 + 2 * Complex.I) ^ n - (-1 - 2 * Complex.I) ^ n := by
  refine gammaSum_galoisField_of_vieta (by decide : 5 ≤ 5) hn ?_ ?_
  · rw [specCurveDefect_five]; push_cast; ring
  · calc
      (-1 + 2 * Complex.I) * (-1 - 2 * Complex.I) = 1 - 4 * Complex.I ^ 2 := by ring
      _ = (5 : ℂ) := by rw [Complex.I_sq]; norm_num

/-- Over $\mathbb{F}_7$, the curve $y^2 = x(x - 1)(x + 3)$ has $N_7 = 7$ affine points. -/
theorem specCurveAffineCount_seven : specCurveAffineCount 7 = 7 := by
  rw [specCurveAffineCount_def, Nat.card_eq_fintype_card]; decide

/-- Over $\mathbb{F}_7$, the affine point-count defect is $a = N_7 - 7 = 0$. -/
theorem specCurveDefect_seven : specCurveDefect 7 = 0 := by
  rw [specCurveDefect_def, specCurveAffineCount_seven]; norm_num

/-- Over $\mathbb{F}_{7^n}$ ($n > 0$),
$\Gamma_{7,n} = -(1 + (-1)^n)(i \sqrt{7})^n$ in $\mathbb{C}$. -/
theorem gammaSum_galoisField_seven_complex {n : ℕ} (hn : 0 < n) :
    (gammaSum (GaloisField 7 n) : ℂ) =
      -(1 + (-1 : ℂ) ^ n) * (Complex.I * Real.sqrt 7) ^ n := by
  have hsq : ((Real.sqrt 7 : ℂ)) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 7)]; norm_num
  have h := gammaSum_galoisField_of_vieta (p := 7) (by decide : 5 ≤ 7) hn
    (γ₁ := Complex.I * Real.sqrt 7) (γ₂ := -(Complex.I * Real.sqrt 7))
    (by rw [specCurveDefect_seven]; simp)
    (by
      calc
        (Complex.I * (Real.sqrt 7 : ℂ)) * -(Complex.I * (Real.sqrt 7 : ℂ))
          = -Complex.I ^ 2 * ((Real.sqrt 7 : ℂ)) ^ 2 := by ring
        _ = (7 : ℂ) := by rw [Complex.I_sq, hsq]; norm_num)
  rw [h, neg_pow' (Complex.I * (Real.sqrt 7 : ℂ)) n]
  ring

/-- Over $\mathbb{F}_{7^n}$ ($n > 0$), $\Gamma_{7,n} = 0$ when $n$ is odd and
$-2 (-7)^{n/2}$ when $n$ is even. -/
theorem gammaSum_galoisField_seven {n : ℕ} (hn : 0 < n) :
    gammaSum (GaloisField 7 n) = if Odd n then 0 else -2 * (-7 : ℤ) ^ (n / 2) :=
  gammaSum_galoisField_of_specCurveDefect_eq_zero (by decide : 5 ≤ 7) hn specCurveDefect_seven

/-- The elliptic curve $E : y^2 = x(x - 1)(x + 3)$ over $\mathbb{F}_7$ is supersingular. -/
theorem isSupersingular_specEllipticCurve_zmod_seven :
    (specEllipticCurve (ZMod 7)).IsSupersingular 7 :=
  (specCurveDefect_eq_zero_iff_isSupersingular (by decide : 5 ≤ 7)).mp specCurveDefect_seven

end SupersingularAndExamples

end Papers.arxiv_2108_03088

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munesh Kumari, Jagmohan Tanti, "On the role
   of the Fibonacci matrix as key in modified ECC", arXiv:2112.11013 (v1),
   https://arxiv.org/abs/2112.11013. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2112_11013.ProposedScheme

import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Worked Example: Modified ECC Encryption of `COVID-19` over $E_{\mathbb{F}_{47}}(3, 41)$

This module formalizes the complete worked encryption and decryption example from Section 3.2
(Example 1) of Munesh Kumari and Jagmohan Tanti, *"On the role of the Fibonacci matrix as key in
modified ECC"* (`arXiv:2112.11013v1`).

## Main declarations

* `Papers.arxiv_2112_11013.exampleCurve`,
  `Papers.arxiv_2112_11013.exampleCurve_discr_ne_zero`,
  `Papers.arxiv_2112_11013.instIsEllipticExampleCurve`: the elliptic curve
  $E_{\mathbb{F}_{47}}(3, 41) : y^2 = x^3 + 3x + 41 \pmod{47}$ and its nonsingularity.
* `Papers.arxiv_2112_11013.exampleAffineCoords`,
  `Papers.arxiv_2112_11013.exampleAffineCoords_eq_filter`,
  `Papers.arxiv_2112_11013.card_exampleAffineCoords`,
  `Papers.arxiv_2112_11013.card_exampleCurve_points`,
  `Papers.arxiv_2112_11013.exampleCurve_nsmul_fortySeven`: enumeration of the $46$ affine points
  of $E_{\mathbb{F}_{47}}(3, 41)$, proof that $|E_{\mathbb{F}_{47}}(3, 41)| = 47$, and
  annihilation of the point group by $47$.
* `Papers.arxiv_2112_11013.mkExamplePoint`, `Papers.arxiv_2112_11013.exampleGenerator`,
  `Papers.arxiv_2112_11013.exampleGenerator_ne_zero`,
  `Papers.arxiv_2112_11013.addOrderOf_exampleGenerator`,
  `Papers.arxiv_2112_11013.zmultiples_exampleGenerator`,
  `Papers.arxiv_2112_11013.exampleCharTableCoords`,
  `Papers.arxiv_2112_11013.exampleCharTable`,
  `Papers.arxiv_2112_11013.exampleCharTable_eq_nsmul`,
  `Papers.arxiv_2112_11013.exampleCharTable_bijective`,
  `Papers.arxiv_2112_11013.not_equation_exampleCurve_21_14`: generator $E = (2, 14)$ of order
  $47$, full $47$-entry character-to-point lookup table verified against multiples of $E$, and
  verification that the inline misprint $(21, 14)$ for `'C'` (`MuneshECC20.tex:377`) does not lie
  on $E_{\mathbb{F}_{47}}(3, 41)$.
* `Papers.arxiv_2112_11013.ptC`, `Papers.arxiv_2112_11013.ptO`,
  `Papers.arxiv_2112_11013.ptV`, `Papers.arxiv_2112_11013.ptI`,
  `Papers.arxiv_2112_11013.ptD`, `Papers.arxiv_2112_11013.ptDash`,
  `Papers.arxiv_2112_11013.ptOne`, `Papers.arxiv_2112_11013.ptNine`,
  `Papers.arxiv_2112_11013.ptK`, `Papers.arxiv_2112_11013.ptM`,
  `Papers.arxiv_2112_11013.ptN`, `Papers.arxiv_2112_11013.ptE`,
  `Papers.arxiv_2112_11013.ptBang`, `Papers.arxiv_2112_11013.ptSix`,
  `Papers.arxiv_2112_11013.ptL`, `Papers.arxiv_2112_11013.ptShift`,
  `Papers.arxiv_2112_11013.ptNegShift`: character points for `'COVID-19'` and `'KMNE!N6L'`, the
  shift point $8E = (45, 11)$, and its negation $-8E = (45, 36)$.
* `Papers.arxiv_2112_11013.exampleBeta`, `Papers.arxiv_2112_11013.isPrimitiveRoot_exampleBeta`,
  `Papers.arxiv_2112_11013.exampleAliceSecret`,
  `Papers.arxiv_2112_11013.exampleAliceSecret_bounds`,
  `Papers.arxiv_2112_11013.exampleBobSecret`,
  `Papers.arxiv_2112_11013.exampleBobSecret_bounds`,
  `Papers.arxiv_2112_11013.examplePublicKeyComponent_eq`,
  `Papers.arxiv_2112_11013.examplePublicKey_eq`,
  `Papers.arxiv_2112_11013.exampleEphemeralKey_eq`,
  `Papers.arxiv_2112_11013.exampleSenderSharedScalar_eq`,
  `Papers.arxiv_2112_11013.exampleReceiverSharedScalar_eq`: ElGamal key generation parameters
  $(\beta, r, e) = (31, 14, 21)$ (with primitivity and range checks) and shared scalar
  $k = 8 \in \mathbb{F}_{47}$.
* `Papers.arxiv_2112_11013.exampleKeyMatrix`,
  `Papers.arxiv_2112_11013.exampleDecryptionMatrix`,
  `Papers.arxiv_2112_11013.modEncryptionKeyMatrix_example`,
  `Papers.arxiv_2112_11013.modDecryptionKeyMatrix_example`: the $2 \times 2$ Fibonacci
  encryption key matrix $K = F_2^8 \bmod 47$ and decryption key matrix $D = F_2^{-8} \bmod 47$.
* `Papers.arxiv_2112_11013.exampleP1`, `Papers.arxiv_2112_11013.exampleP2`,
  `Papers.arxiv_2112_11013.exampleC1`, `Papers.arxiv_2112_11013.exampleC2`,
  `Papers.arxiv_2112_11013.packPointMatrix_exampleP1`,
  `Papers.arxiv_2112_11013.packPointMatrix_exampleP2`,
  `Papers.arxiv_2112_11013.unpackPointMatrix_exampleC1`,
  `Papers.arxiv_2112_11013.unpackPointMatrix_exampleC2`,
  `Papers.arxiv_2112_11013.modEncryptPointMatrix_exampleP1`,
  `Papers.arxiv_2112_11013.modEncryptPointMatrix_exampleP2`,
  `Papers.arxiv_2112_11013.modDecryptPointMatrix_exampleC1`,
  `Papers.arxiv_2112_11013.modDecryptPointMatrix_exampleC2`,
  `Papers.arxiv_2112_11013.modDecryptPointMatrix_exampleC1_add_negShift`,
  `Papers.arxiv_2112_11013.modDecryptPointMatrix_exampleC2_add_negShift`: column-major packing
  and unpacking of `'COVID-19'` and `'KMNE!N6L'`, and exact verification of encryption and
  decryption (including the explicit $+ (-8E)J$ form).

## Source correspondence

* Section 3.2, Example 1, elliptic curve $E_{\mathbb{F}_{47}}(3, 41)$ and point table:
  `fact_prime_fortySeven`, `exampleCurve`, `exampleCurve_discr_ne_zero`,
  `instIsEllipticExampleCurve`, `exampleAffineCoords`, `exampleAffineCoords_eq_filter`,
  `card_exampleAffineCoords`, `card_exampleCurve_points`, `exampleCurve_nsmul_fortySeven`.
* Section 3.2, Example 1, generator $E = (2, 14)$ and complete $47$-entry character table
  (`MuneshECC20.tex:312-330`): `mkExamplePoint`, `exampleGenerator`, `exampleGenerator_ne_zero`,
  `addOrderOf_exampleGenerator`, `zmultiples_exampleGenerator`, `exampleCharTableCoords`,
  `exampleCharTable`, `exampleCharTable_eq_nsmul`, `exampleCharTable_bijective`,
  `not_equation_exampleCurve_21_14`, `ptC`, `ptO`, `ptV`, `ptI`, `ptD`, `ptDash`, `ptOne`,
  `ptNine`, `ptK`, `ptM`, `ptN`, `ptE`, `ptBang`, `ptSix`, `ptL`, `ptShift`, `ptNegShift`,
  `exampleGenerator_nsmul_eight`, `neg_ptShift`.
* Section 3.2, Example 1, ElGamal public key construction, key generation, and Fibonacci matrices
  $K = F_2^8 \bmod 47$ and $D = F_2^{-8} \bmod 47$: `exampleBeta`, `isPrimitiveRoot_exampleBeta`,
  `exampleAliceSecret`, `exampleAliceSecret_bounds`, `exampleBobSecret`, `exampleBobSecret_bounds`,
  `examplePublicKeyComponent_eq`, `examplePublicKey_eq`, `exampleEphemeralKey_eq`,
  `exampleSenderSharedScalar_eq`, `exampleReceiverSharedScalar_eq`,
  `multinacci_two_seven_eight_nine`, `multinacci_two_neg_seven_eight_nine`, `exampleKeyMatrix`,
  `exampleDecryptionMatrix`, `modEncryptionKeyMatrix_example`, `modDecryptionKeyMatrix_example`,
  `exampleKeyMatrix_mul_exampleDecryptionMatrix`, `exampleDecryptionMatrix_mul_exampleKeyMatrix`.
* Section 3.2, Example 1, column-major packing and encryption/decryption of `'COVID-19'`
  $\leftrightarrow$ `'KMNE!N6L'`: `exampleP1`, `exampleP2`, `exampleC1`, `exampleC2`,
  `packPointMatrix_exampleP1`, `packPointMatrix_exampleP2`, `unpackPointMatrix_exampleC1`,
  `unpackPointMatrix_exampleC2`, `modEncryptPointMatrix_exampleP1`,
  `modEncryptPointMatrix_exampleP2`, `encryptPointMatrix_exampleP1`,
  `encryptPointMatrix_exampleP2`, `modDecryptPointMatrix_exampleC1`,
  `modDecryptPointMatrix_exampleC2`, `modDecryptPointMatrix_exampleC1_add_negShift`,
  `modDecryptPointMatrix_exampleC2_add_negShift`, `decryptPointMatrix_exampleC1`,
  `decryptPointMatrix_exampleC2`.

## Formalization Notes

* Section 3.2, Example 1 (`MuneshECC20.tex:377`): the inline plaintext mapping table misprints the
  point for `'C'` as $(21, 14)$, which does not lie on $E_{\mathbb{F}_{47}}(3, 41)$
  (`not_equation_exampleCurve_21_14`); the main character table (`MuneshECC20.tex:319`) and the
  plaintext matrix $P_1$ (`MuneshECC20.tex:387`) use the valid curve point $(21, 24)$. See
  `README.md#formalization-notes`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2112_11013

/-! ## The Elliptic Curve $E_{\mathbb{F}_{47}}(3, 41)$ and its 47 Points -/

/-- Primality instance for $p = 47$. -/
scoped instance fact_prime_fortySeven : Fact (Nat.Prime 47) := ⟨by decide⟩

/-- The elliptic curve $E_{\mathbb{F}_{47}}(3, 41) : y^2 = x^3 + 3x + 41$ over
$\mathbb{F}_{47} = \mathrm{ZMod}\ 47$. -/
@[expose, reducible]
def exampleCurve : WeierstrassCurve.Affine (ZMod 47) :=
  ellipticCurve 3 41

/-- Defining equation for `exampleCurve`. -/
theorem exampleCurve_def : exampleCurve = ellipticCurve 3 41 := by
  rfl

/-- Nonvanishing of $4a^3 + 27b^2$ in $\mathbb{F}_{47}$ for $(a, b) = (3, 41)$. -/
theorem exampleCurve_discr_ne_zero :
    4 * (3 : ZMod 47) ^ 3 + 27 * (41 : ZMod 47) ^ 2 ≠ 0 := by
  decide

/-- Nonsingularity instance for $E_{\mathbb{F}_{47}}(3, 41)$. -/
scoped instance instIsEllipticExampleCurve : exampleCurve.IsElliptic :=
  isElliptic_ellipticCurve (by decide) exampleCurve_discr_ne_zero

/-- The finite set of $46$ affine coordinate pairs $(x, y) \in \mathbb{F}_{47}^2$ on the elliptic
curve $E_{\mathbb{F}_{47}}(3, 41) : y^2 = x^3 + 3x + 41$. -/
@[expose]
def exampleAffineCoords : Finset (ZMod 47 × ZMod 47) :=
  {(2, 14), (2, 33), (10, 15), (10, 32), (11, 18),
   (11, 29), (13, 16), (13, 31), (14, 17), (14, 30),
   (16, 7), (16, 40), (19, 1), (19, 46), (20, 8),
   (20, 39), (21, 23), (21, 24), (24, 5), (24, 42),
   (27, 21), (27, 26), (28, 9), (28, 38), (30, 23),
   (30, 24), (33, 13), (33, 34), (34, 22), (34, 25),
   (35, 4), (35, 43), (38, 15), (38, 32), (40, 10),
   (40, 37), (41, 18), (41, 29), (42, 18), (42, 29),
   (43, 23), (43, 24), (45, 11), (45, 36), (46, 15),
   (46, 32)}

/-- List representation of the $46$ affine coordinate pairs on $E_{\mathbb{F}_{47}}(3, 41)$. -/
private def exampleAffineList : List (ZMod 47 × ZMod 47) :=
  [(2, 14), (2, 33), (10, 15), (10, 32), (11, 18),
   (11, 29), (13, 16), (13, 31), (14, 17), (14, 30),
   (16, 7), (16, 40), (19, 1), (19, 46), (20, 8),
   (20, 39), (21, 23), (21, 24), (24, 5), (24, 42),
   (27, 21), (27, 26), (28, 9), (28, 38), (30, 23),
   (30, 24), (33, 13), (33, 34), (34, 22), (34, 25),
   (35, 4), (35, 43), (38, 15), (38, 32), (40, 10),
   (40, 37), (41, 18), (41, 29), (42, 18), (42, 29),
   (43, 23), (43, 24), (45, 11), (45, 36), (46, 15),
   (46, 32)]

/-- `exampleAffineCoords` equals `exampleAffineList.toFinset`. -/
private lemma exampleAffineCoords_eq_toFinset :
    exampleAffineCoords = exampleAffineList.toFinset := by
  ext xy
  simp only [exampleAffineCoords, exampleAffineList, Finset.mem_insert, Finset.mem_singleton,
    List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]

/-- Lookup of one square root $y_0 \in \mathbb{F}_{47}$ of $x^3 + 3x + 41$ whenever it exists. -/
private def exampleSqrt (x : ZMod 47) : Option (ZMod 47) :=
  match x.val with
  | 2 => some 14  | 10 => some 15 | 11 => some 18 | 13 => some 16 | 14 => some 17
  | 16 => some 7  | 19 => some 1  | 20 => some 8  | 21 => some 23 | 24 => some 5
  | 27 => some 21 | 28 => some 9  | 30 => some 23 | 33 => some 13 | 34 => some 22
  | 35 => some 4  | 38 => some 15 | 40 => some 10 | 41 => some 18 | 42 => some 18
  | 43 => some 23 | 45 => some 11 | 46 => some 15 | _ => none

/-- Boolean check of the square-root lookup and Euler non-residue criterion at
$x \in \mathbb{F}_{47}$. -/
private def exampleSqrtCheck (x : ZMod 47) : Bool :=
  match exampleSqrt x with
  | none => decide ((x ^ 3 + 3 * x + 41) ^ 23 = (-1 : ZMod 47))
  | some y₀ =>
      decide (y₀ ^ 2 = x ^ 3 + 3 * x + 41) &&
        decide ((x, y₀) ∈ exampleAffineList) &&
        decide ((x, -y₀) ∈ exampleAffineList)

/-- The tabulated $46$ coordinate pairs in `exampleAffineCoords` are precisely all solutions
$(x, y) \in \mathbb{F}_{47}^2$ to the Weierstrass equation $y^2 = x^3 + 3x + 41$. -/
theorem exampleAffineCoords_eq_filter :
    exampleAffineCoords =
      Finset.univ.filter (fun xy : ZMod 47 × ZMod 47 ↦ xy.2 ^ 2 = xy.1 ^ 3 + 3 * xy.1 + 41) := by
  have hmem : exampleAffineList.all
      (fun xy ↦ decide (xy.2 ^ 2 = xy.1 ^ 3 + 3 * xy.1 + 41)) = true := by
    decide
  have hsqrt : ∀ x : ZMod 47, exampleSqrtCheck x = true := by decide
  ext ⟨x, y⟩
  rw [exampleAffineCoords_eq_toFinset, List.mem_toFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hxy
    exact of_decide_eq_true (List.all_eq_true.mp hmem (x, y) hxy)
  · intro heq
    have hx := hsqrt x
    unfold exampleSqrtCheck at hx
    cases hopt : exampleSqrt x with
    | none =>
      rw [hopt] at hx
      have hnr : (x ^ 3 + 3 * x + 41) ^ 23 = (-1 : ZMod 47) := of_decide_eq_true hx
      have hpow : (y ^ 2) ^ 23 = (-1 : ZMod 47) := by simpa [heq] using hnr
      rw [← pow_mul] at hpow
      by_cases hy : y = 0
      · subst hy
        exact absurd hpow (by decide)
      · have hflt : ∀ z : ZMod 47, z ≠ 0 → z ^ 46 = 1 := by decide
        exact absurd ((hflt y hy).symm.trans hpow) (by decide)
    | some y₀ =>
      rw [hopt] at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      rcases hx with ⟨⟨hy₀, hpos⟩, hneg⟩
      have hsq : y ^ 2 = y₀ ^ 2 := heq.trans hy₀.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact hpos
      · exact hneg

/-- The curve $E_{\mathbb{F}_{47}}(3, 41)$ has exactly $46$ affine rational points over
$\mathbb{F}_{47}$. -/
theorem card_exampleAffineCoords : exampleAffineCoords.card = 46 := by
  have hnd : exampleAffineList.Nodup := by decide
  rw [exampleAffineCoords_eq_toFinset, List.toFinset_card_of_nodup hnd]
  rfl

/-- Equivalence between `exampleCurve.Point` and `Option exampleAffineCoords`. -/
private def exampleCurvePointEquivOption :
    exampleCurve.Point ≃ Option exampleAffineCoords :=
  (ellipticCurvePointEquiv (p := 47) (by decide) exampleCurve_discr_ne_zero).trans
    (Equiv.subtypeEquivProp (by
      ext xy
      simp [exampleAffineCoords_eq_filter])).optionCongr

/-- Together with the point at infinity $\mathcal{O}$, the elliptic curve group
$E_{\mathbb{F}_{47}}(3, 41)$ has cardinality $|E_{\mathbb{F}_{47}}(3, 41)| = 47$. -/
theorem card_exampleCurve_points : Nat.card exampleCurve.Point = 47 := by
  rw [Nat.card_congr exampleCurvePointEquivOption, Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_coe, card_exampleAffineCoords]

/-- Constructor for an affine point $(x, y)$ on `exampleCurve` from a proof of
$y^2 = x^3 + 3x + 41$ in $\mathbb{F}_{47}$ (discharged automatically by `decide` on concrete
coordinates). -/
@[expose]
def mkExamplePoint (x y : ZMod 47) (h : y ^ 2 = x ^ 3 + 3 * x + 41 := by decide) :
    exampleCurve.Point :=
  WeierstrassCurve.Affine.Point.some x y
    ((nonsingular_ellipticCurve_iff (p := 47) (by decide) exampleCurve_discr_ne_zero x y).mpr h)

/-- Defining equation for `mkExamplePoint`. -/
theorem mkExamplePoint_def (x y : ZMod 47) (h : y ^ 2 = x ^ 3 + 3 * x + 41) :
    mkExamplePoint x y h =
      WeierstrassCurve.Affine.Point.some x y
        ((nonsingular_ellipticCurve_iff (p := 47) (by decide)
          exampleCurve_discr_ne_zero x y).mpr h) := by
  rfl

/-- The chosen generator point $E = (2, 14)$ of $E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def exampleGenerator : exampleCurve.Point :=
  mkExamplePoint 2 14

/-- Defining equation for `exampleGenerator`. -/
theorem exampleGenerator_def : exampleGenerator = mkExamplePoint 2 14 := by
  rfl

/-- Since $|E_{\mathbb{F}_{47}}(3, 41)| = 47$, scalar multiplication by $47$ annihilates every point
$Q \in E_{\mathbb{F}_{47}}(3, 41)$. -/
theorem exampleCurve_nsmul_fortySeven (Q : exampleCurve.Point) :
    (47 : ℕ) • Q = 0 := by
  have _ : Finite exampleCurve.Point :=
    Finite.of_equiv (Option exampleAffineCoords) exampleCurvePointEquivOption.symm
  have hcard : (Nat.card exampleCurve.Point) • Q = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard Q)
  rwa [card_exampleCurve_points] at hcard

/-- The generator point $E = (2, 14)$ is nonzero (not the point at infinity $\mathcal{O}$). -/
theorem exampleGenerator_ne_zero : exampleGenerator ≠ 0 := by
  intro h
  rw [exampleGenerator_def, mkExamplePoint_def] at h
  cases h

/-- Since $|E_{\mathbb{F}_{47}}(3, 41)| = 47$ is prime and $E = (2, 14) \ne \mathcal{O}$, the
generator point $E$ has exact additive order $47$. -/
theorem addOrderOf_exampleGenerator : addOrderOf exampleGenerator = 47 := by
  have _ : Finite exampleCurve.Point :=
    Finite.of_equiv (Option exampleAffineCoords) exampleCurvePointEquivOption.symm
  have hdvd : addOrderOf exampleGenerator ∣ 47 := by
    have h := addOrderOf_dvd_natCard exampleGenerator
    rwa [card_exampleCurve_points] at h
  rcases (Fact.out : Nat.Prime 47).eq_one_or_self_of_dvd _ hdvd with h1 | h47
  · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero exampleGenerator)
      exampleGenerator_ne_zero
  · exact h47

/-- The point $E = (2, 14)$ generates the entire cyclic group $E_{\mathbb{F}_{47}}(3, 41)$. -/
theorem zmultiples_exampleGenerator : AddSubgroup.zmultiples exampleGenerator = ⊤ := by
  have _ : Finite exampleCurve.Point :=
    Finite.of_equiv (Option exampleAffineCoords) exampleCurvePointEquivOption.symm
  have hcard_sub : Nat.card (AddSubgroup.zmultiples exampleGenerator) = 47 := by
    rw [Nat.card_zmultiples, addOrderOf_exampleGenerator]
  exact AddSubgroup.eq_top_of_card_eq _ (hcard_sub.trans card_exampleCurve_points.symm)

/-- Erratum 3 (`MuneshECC20.tex:377`): the inline plaintext table misprints the point for `'C'` as
$(21, 14)$, which does not satisfy the curve equation $y^2 = x^3 + 3x + 41$ over $\mathbb{F}_{47}$
(whereas the main character table at `MuneshECC20.tex:319` and $P_1$ at `MuneshECC20.tex:387` use
the valid curve point $(21, 24)$). -/
theorem not_equation_exampleCurve_21_14 : ¬ exampleCurve.Equation 21 14 := by
  rw [exampleCurve_def, equation_ellipticCurve_iff]
  decide

/-! ## Character Points on $E_{\mathbb{F}_{47}}(3, 41)$ and Multiples of the Generator -/

/-- Point encoding the character `'C'`: $(21, 24) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptC : exampleCurve.Point := mkExamplePoint 21 24

/-- Point encoding the character `'O'`: $(43, 24) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptO : exampleCurve.Point := mkExamplePoint 43 24

/-- Point encoding the character `'V'`: $(34, 25) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptV : exampleCurve.Point := mkExamplePoint 34 25

/-- Point encoding the character `'I'`: $(27, 26) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptI : exampleCurve.Point := mkExamplePoint 27 26

/-- Point encoding the character `'D'`: $(33, 34) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptD : exampleCurve.Point := mkExamplePoint 33 34

/-- Point encoding the character `'-'`: $(2, 33) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptDash : exampleCurve.Point := mkExamplePoint 2 33

/-- Point encoding the character `'1'`: $(19, 1) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptOne : exampleCurve.Point := mkExamplePoint 19 1

/-- Point encoding the character `'9'`: $(46, 32) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptNine : exampleCurve.Point := mkExamplePoint 46 32

/-- Point encoding the character `'K'`: $(46, 15) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptK : exampleCurve.Point := mkExamplePoint 46 15

/-- Point encoding the character `'M'`: $(41, 18) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptM : exampleCurve.Point := mkExamplePoint 41 18

/-- Point encoding the character `'N'`: $(16, 40) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptN : exampleCurve.Point := mkExamplePoint 16 40

/-- Point encoding the character `'E'`: $(40, 10) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptE : exampleCurve.Point := mkExamplePoint 40 10

/-- Point encoding the character `'!'`: $(27, 21) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptBang : exampleCurve.Point := mkExamplePoint 27 21

/-- Point encoding the character `'6'`: $(16, 7) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptSix : exampleCurve.Point := mkExamplePoint 16 7

/-- Point encoding the character `'L'`: $(20, 39) \in E_{\mathbb{F}_{47}}(3, 41)$. -/
@[expose]
def ptL : exampleCurve.Point := mkExamplePoint 20 39

/-- The encryption shift point $8E = (45, 11) \in E_{\mathbb{F}_{47}}(3, 41)$ (encoding `'H'`). -/
@[expose]
def ptShift : exampleCurve.Point := mkExamplePoint 45 11

/-- The negated shift point $-8E = (45, 36) \in E_{\mathbb{F}_{47}}(3, 41)$ (encoding `'@'`). -/
@[expose]
def ptNegShift : exampleCurve.Point := mkExamplePoint 45 36

/-- In $\mathbb{F}_{47}$, field division `a / b` equals `a * b ^ 45` for all $a, b \in
\mathbb{F}_{47}$ (including $b = 0$). -/
private lemma zmod47_div_eq_mul_pow (a b : ZMod 47) : a / b = a * b ^ 45 := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hpow : b * b ^ 45 = 1 := by
      revert hb b
      decide
    rw [div_eq_iff hb, mul_assoc, mul_comm (b ^ 45) b, hpow, mul_one]

/-- Decidable addition formula for non-inverse affine points on `exampleCurve`, rewriting field
division in $\mathbb{F}_{47}$ to multiplication by the $45$-th power via Fermat's little theorem. -/
private lemma mkExamplePoint_add_eq {x₁ y₁ x₂ y₂ x₃ y₃ : ZMod 47}
    {h₁ : y₁ ^ 2 = x₁ ^ 3 + 3 * x₁ + 41}
    {h₂ : y₂ ^ 2 = x₂ ^ 3 + 3 * x₂ + 41}
    {h₃ : y₃ ^ 2 = x₃ ^ 3 + 3 * x₃ + 41}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = -y₂ - 0 * x₂ - 0) := by decide)
    (hcoords :
      let ℓ :=
        if x₁ = x₂ then
          if y₁ = -y₂ - 0 * x₂ - 0 then 0
          else (3 * x₁ ^ 2 + 2 * 0 * x₁ + 3 - 0 * y₁) * (y₁ - (-y₁ - 0 * x₁ - 0)) ^ 45
        else (y₁ - y₂) * (x₁ - x₂) ^ 45
      let x := ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂
      let y := -(ℓ * (x - x₁) + y₁) - 0 * x - 0
      x = x₃ ∧ y = y₃ := by decide) :
    mkExamplePoint x₁ y₁ h₁ + mkExamplePoint x₂ y₂ h₂ = mkExamplePoint x₃ y₃ h₃ := by
  rw [mkExamplePoint_def, mkExamplePoint_def, mkExamplePoint_def,
    WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.some.injEq]
  simpa only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.slope, zmod47_div_eq_mul_pow, ellipticCurve_a₁, ellipticCurve_a₂,
    ellipticCurve_a₃, ellipticCurve_a₄] using hcoords

/-- Helper step for addition chains of multiples of `exampleGenerator`. -/
private lemma nsmul_add_step {a b : ℕ} {x₁ y₁ x₂ y₂ x₃ y₃ : ZMod 47}
    {h₁ : y₁ ^ 2 = x₁ ^ 3 + 3 * x₁ + 41}
    {h₂ : y₂ ^ 2 = x₂ ^ 3 + 3 * x₂ + 41}
    {h₃ : y₃ ^ 2 = x₃ ^ 3 + 3 * x₃ + 41}
    (ha : a • exampleGenerator = mkExamplePoint x₁ y₁ h₁)
    (hb : b • exampleGenerator = mkExamplePoint x₂ y₂ h₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = -y₂ - 0 * x₂ - 0) := by decide)
    (hcoords :
      let ℓ :=
        if x₁ = x₂ then
          if y₁ = -y₂ - 0 * x₂ - 0 then 0
          else (3 * x₁ ^ 2 + 2 * 0 * x₁ + 3 - 0 * y₁) * (y₁ - (-y₁ - 0 * x₁ - 0)) ^ 45
        else (y₁ - y₂) * (x₁ - x₂) ^ 45
      let x := ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂
      let y := -(ℓ * (x - x₁) + y₁) - 0 * x - 0
      x = x₃ ∧ y = y₃ := by decide) :
    (a + b) • exampleGenerator = mkExamplePoint x₃ y₃ h₃ := by
  rw [add_nsmul, ha, hb, mkExamplePoint_add_eq hxy hcoords]

/-- Auxiliary multiple $1 \cdot E = (2, 14)$. -/
private lemma exampleGenerator_nsmul_one :
    (1 : ℕ) • exampleGenerator = mkExamplePoint 2 14 :=
  one_nsmul exampleGenerator

/-- Auxiliary multiple $2 \cdot E = (28, 9)$. -/
private lemma exampleGenerator_nsmul_two :
    (2 : ℕ) • exampleGenerator = mkExamplePoint 28 9 :=
  nsmul_add_step exampleGenerator_nsmul_one exampleGenerator_nsmul_one

/-- Discrete logarithm of `ptC`: $3E = (21, 24)$. -/
theorem exampleGenerator_nsmul_three : (3 : ℕ) • exampleGenerator = ptC :=
  nsmul_add_step exampleGenerator_nsmul_two exampleGenerator_nsmul_one

/-- Discrete logarithm of `ptD`: $4E = (33, 34)$. -/
theorem exampleGenerator_nsmul_four : (4 : ℕ) • exampleGenerator = ptD :=
  nsmul_add_step exampleGenerator_nsmul_two exampleGenerator_nsmul_two

/-- Discrete logarithm of `ptE`: $5E = (40, 10)$. -/
theorem exampleGenerator_nsmul_five : (5 : ℕ) • exampleGenerator = ptE :=
  nsmul_add_step exampleGenerator_nsmul_four exampleGenerator_nsmul_one

/-- In $E_{\mathbb{F}_{47}}(3, 41)$, the scalar multiple $8E$ of $E = (2, 14)$ equals
$(45, 11)$. -/
theorem exampleGenerator_nsmul_eight : (8 : ℕ) • exampleGenerator = ptShift :=
  nsmul_add_step exampleGenerator_nsmul_four exampleGenerator_nsmul_four

/-- The inverse of the shift point $8E = (45, 11)$ in $E_{\mathbb{F}_{47}}(3, 41)$ is
$-8E = (45, 36)$. -/
theorem neg_ptShift : -ptShift = ptNegShift := by
  decide

/-- Discrete logarithm of `ptI`: $9E = (27, 26)$. -/
theorem exampleGenerator_nsmul_nine : (9 : ℕ) • exampleGenerator = ptI :=
  nsmul_add_step exampleGenerator_nsmul_eight exampleGenerator_nsmul_one

/-- Discrete logarithm of `ptK`: $11E = (46, 15)$. -/
theorem exampleGenerator_nsmul_eleven : (11 : ℕ) • exampleGenerator = ptK :=
  nsmul_add_step exampleGenerator_nsmul_eight exampleGenerator_nsmul_three

/-- Discrete logarithm of `ptL`: $12E = (20, 39)$. -/
theorem exampleGenerator_nsmul_twelve : (12 : ℕ) • exampleGenerator = ptL :=
  nsmul_add_step exampleGenerator_nsmul_eight exampleGenerator_nsmul_four

/-- Discrete logarithm of `ptM`: $13E = (41, 18)$. -/
theorem exampleGenerator_nsmul_thirteen : (13 : ℕ) • exampleGenerator = ptM :=
  nsmul_add_step exampleGenerator_nsmul_eight exampleGenerator_nsmul_five

/-- Discrete logarithm of `ptN`: $14E = (16, 40)$. -/
theorem exampleGenerator_nsmul_fourteen : (14 : ℕ) • exampleGenerator = ptN :=
  nsmul_add_step exampleGenerator_nsmul_eleven exampleGenerator_nsmul_three

/-- Discrete logarithm of `ptO`: $15E = (43, 24)$. -/
theorem exampleGenerator_nsmul_fifteen : (15 : ℕ) • exampleGenerator = ptO :=
  nsmul_add_step exampleGenerator_nsmul_twelve exampleGenerator_nsmul_three

/-- Discrete logarithm of `ptV`: $22E = (34, 25)$. -/
theorem exampleGenerator_nsmul_twentyTwo : (22 : ℕ) • exampleGenerator = ptV :=
  nsmul_add_step exampleGenerator_nsmul_eleven exampleGenerator_nsmul_eleven

/-- Discrete logarithm of `ptOne`: $28E = (19, 1)$. -/
theorem exampleGenerator_nsmul_twentyEight : (28 : ℕ) • exampleGenerator = ptOne :=
  nsmul_add_step exampleGenerator_nsmul_fourteen exampleGenerator_nsmul_fourteen

/-- Discrete logarithm of `ptSix`: $33E = (16, 7)$. -/
theorem exampleGenerator_nsmul_thirtyThree : (33 : ℕ) • exampleGenerator = ptSix :=
  nsmul_add_step exampleGenerator_nsmul_twentyTwo exampleGenerator_nsmul_eleven

/-- Discrete logarithm of `ptNine`: $36E = (46, 32)$. -/
theorem exampleGenerator_nsmul_thirtySix : (36 : ℕ) • exampleGenerator = ptNine :=
  nsmul_add_step exampleGenerator_nsmul_twentyTwo exampleGenerator_nsmul_fourteen

/-- Discrete logarithm of `ptBang`: $38E = (27, 21)$. -/
theorem exampleGenerator_nsmul_thirtyEight : (38 : ℕ) • exampleGenerator = ptBang :=
  nsmul_add_step exampleGenerator_nsmul_thirtyThree exampleGenerator_nsmul_five

/-- Discrete logarithm of `ptDash`: $46E = (2, 33)$. -/
theorem exampleGenerator_nsmul_fortySix : (46 : ℕ) • exampleGenerator = ptDash :=
  nsmul_add_step exampleGenerator_nsmul_thirtyEight exampleGenerator_nsmul_eight

/-- Linear combination of two shifted multiples of `exampleGenerator` reduced modulo $47$. -/
private lemma linear_comb_exampleGenerator {k₁ k₂ a b c r : ℕ}
    {Pa Pb Pc R : exampleCurve.Point}
    (ha : a • exampleGenerator = Pa)
    (hb : b • exampleGenerator = Pb)
    (hc : c • exampleGenerator = Pc)
    (hr : r • exampleGenerator = R)
    (hmod : (k₁ * (a + c) + k₂ * (b + c)) % 47 = r := by decide) :
    k₁ • (Pa + Pc) + k₂ • (Pb + Pc) = R := by
  rw [← ha, ← hb, ← hc, ← add_nsmul, ← add_nsmul, ← mul_nsmul', ← mul_nsmul', ← add_nsmul]
  conv_lhs => rw [← Nat.div_add_mod (k₁ * (a + c) + k₂ * (b + c)) 47]
  rw [add_nsmul, mul_comm 47, mul_nsmul', exampleCurve_nsmul_fortySeven, smul_zero, zero_add,
    hmod, hr]

/-- Fast exponentiation $x^{45}$ in $\mathbb{F}_{47}$ via repeated squaring
($45 = 32 + 8 + 4 + 1$). -/
private def zmod47Pow45 (x : ZMod 47) : ZMod 47 :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  let x32 := x16 * x16
  x32 * x8 * x4 * x

/-- `zmod47Pow45 x` equals `x ^ 45` in $\mathbb{F}_{47}$. -/
private lemma zmod47Pow45_eq (x : ZMod 47) : zmod47Pow45 x = x ^ 45 := by
  simp only [zmod47Pow45]
  ring

/-- Computable affine/infinity step adding $E = (2, 14)$ on $E_{\mathbb{F}_{47}}(3, 41)$. -/
private def exampleAddGen : Option (ZMod 47 × ZMod 47) → Option (ZMod 47 × ZMod 47)
  | none => some (2, 14)
  | some (x₁, y₁) =>
    if x₁ = 2 ∧ y₁ = -14 then none
    else
      let ℓ : ZMod 47 :=
        if x₁ = 2 then (3 * x₁ ^ 2 + 3) * zmod47Pow45 (2 * y₁)
        else (y₁ - 14) * zmod47Pow45 (x₁ - 2)
      let x := ℓ ^ 2 - x₁ - 2
      let y := -(ℓ * (x - x₁) + y₁)
      some (x, y)

/-- Projection of `exampleCurve.Point` to `Option (ZMod 47 × ZMod 47)`. -/
private def examplePointToOption : exampleCurve.Point → Option (ZMod 47 × ZMod 47)
  | .zero => none
  | .some x y _ => some (x, y)

/-- Injectivity of `examplePointToOption`. -/
private lemma examplePointToOption_injective : Function.Injective examplePointToOption := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => cases h
  | some x₁ y₁ _ =>
    cases Q with
    | zero => cases h
    | some x₂ y₂ _ =>
      simp only [examplePointToOption, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

/-- `exampleAddGen` agrees with group addition by `exampleGenerator` on `exampleCurve.Point`. -/
private lemma examplePointToOption_add_gen (Q : exampleCurve.Point) :
    examplePointToOption (Q + exampleGenerator) = exampleAddGen (examplePointToOption Q) := by
  cases Q with
  | zero =>
    change examplePointToOption (0 + exampleGenerator) = some (2, 14)
    rw [zero_add, exampleGenerator_def, mkExamplePoint_def]
    rfl
  | some x₁ y₁ h₁ =>
    by_cases hxy : x₁ = 2 ∧ y₁ = -14
    · rcases hxy with ⟨rfl, rfl⟩
      have hneg : WeierstrassCurve.Affine.Point.some (2 : ZMod 47) (-14 : ZMod 47) h₁ =
          -exampleGenerator := by
        rw [exampleGenerator_def, mkExamplePoint_def, neg_some_ellipticCurve]
      conv_lhs => rw [hneg, neg_add_cancel]
      rfl
    · have hxy' : ¬(x₁ = 2 ∧ y₁ = -(14 : ZMod 47) - 0 * 2 - 0) := by simpa using hxy
      rw [exampleGenerator_def, mkExamplePoint_def, WeierstrassCurve.Affine.Point.add_some hxy']
      simp only [examplePointToOption, exampleAddGen, hxy, ↓reduceIte,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
        ellipticCurve_a₁, ellipticCurve_a₂, ellipticCurve_a₃,
        Option.some.injEq, Prod.mk.injEq]
      have hslope :
          exampleCurve.slope x₁ 2 y₁ 14 =
            if x₁ = 2 then (3 * x₁ ^ 2 + 3) * zmod47Pow45 (2 * y₁)
            else (y₁ - 14) * zmod47Pow45 (x₁ - 2) := by
        simp only [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
          zmod47_div_eq_mul_pow, zmod47Pow45_eq, ellipticCurve_a₁, ellipticCurve_a₂,
          ellipticCurve_a₃, ellipticCurve_a₄]
        by_cases hx : x₁ = 2
        · have hy : ¬(y₁ = -(14 : ZMod 47)) := fun hy ↦ hxy ⟨hx, hy⟩
          have hy' : ¬(y₁ = -(14 : ZMod 47) - 0 * 2 - 0) := by simpa using hy
          simp only [hx, hy', ↓reduceIte]
          have h1 : (3 * (2 : ZMod 47) ^ 2 + 2 * 0 * 2 + 3 - 0 * y₁) = 3 * 2 ^ 2 + 3 := by ring
          have h2 : y₁ - (-y₁ - 0 * (2 : ZMod 47) - 0) = 2 * y₁ := by ring
          rw [h1, h2]
        · simp only [hx, ↓reduceIte]
      rw [hslope]
      generalize
        (if x₁ = 2 then (3 * x₁ ^ 2 + 3) * zmod47Pow45 (2 * y₁)
          else (y₁ - 14) * zmod47Pow45 (x₁ - 2)) = ℓ
      constructor <;> ring

/-- Iterated `exampleAddGen` computes `n • exampleGenerator` for every $n \in \mathbb{N}$. -/
private lemma examplePointToOption_nsmul_gen (n : ℕ) :
    examplePointToOption (n • exampleGenerator) = (exampleAddGen^[n]) none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [succ_nsmul, examplePointToOption_add_gen, ih, Function.iterate_succ_apply']

/-- The complete $47$-entry character-to-point coordinate lookup table from Section 3.2, Example 1
(`MuneshECC20.tex:316-330`), ordered $A, B, \dots, Z, 0, \dots, 9, \sim, !, @, \#, \$, \%, \wedge,
\&, *, -, ,$, with `,` mapped to $\mathcal{O}$ (`none`). -/
@[expose]
def exampleCharTableCoords (i : Fin 47) : Option (ZMod 47 × ZMod 47) :=
  match i.val with
  | 0 => some (2, 14)   | 1 => some (28, 9)   | 2 => some (21, 24)  | 3 => some (33, 34)
  | 4 => some (40, 10)  | 5 => some (11, 29)  | 6 => some (42, 29)  | 7 => some (45, 11)
  | 8 => some (27, 26)  | 9 => some (35, 4)   | 10 => some (46, 15) | 11 => some (20, 39)
  | 12 => some (41, 18) | 13 => some (16, 40) | 14 => some (43, 24) | 15 => some (10, 15)
  | 16 => some (24, 42) | 17 => some (30, 23) | 18 => some (19, 46) | 19 => some (38, 15)
  | 20 => some (14, 17) | 21 => some (34, 25) | 22 => some (13, 16) | 23 => some (13, 31)
  | 24 => some (34, 22) | 25 => some (14, 30) | 26 => some (38, 32) | 27 => some (19, 1)
  | 28 => some (30, 24) | 29 => some (24, 5)  | 30 => some (10, 32) | 31 => some (43, 23)
  | 32 => some (16, 7)  | 33 => some (41, 29) | 34 => some (20, 8)  | 35 => some (46, 32)
  | 36 => some (35, 43) | 37 => some (27, 21) | 38 => some (45, 36) | 39 => some (42, 18)
  | 40 => some (11, 18) | 41 => some (40, 37) | 42 => some (33, 13) | 43 => some (21, 23)
  | 44 => some (28, 38) | 45 => some (2, 33)  | _ => none

/-- Boolean check that entry `i` of `exampleCharTableCoords` lies on
$E_{\mathbb{F}_{47}}(3, 41)$. -/
private def exampleCharTableCoordsCheck (i : Fin 47) : Bool :=
  match exampleCharTableCoords i with
  | none => true
  | some xy => decide (xy.2 ^ 2 = xy.1 ^ 3 + 3 * xy.1 + 41)

/-- Every affine entry of `exampleCharTableCoords` lies on $E_{\mathbb{F}_{47}}(3, 41)$. -/
private lemma exampleCharTableCoords_mem (i : Fin 47) :
    ∀ xy, exampleCharTableCoords i = some xy → xy.2 ^ 2 = xy.1 ^ 3 + 3 * xy.1 + 41 := by
  have h : ∀ j : Fin 47, exampleCharTableCoordsCheck j = true := by decide
  intro xy hxy
  have hi := h i
  unfold exampleCharTableCoordsCheck at hi
  rw [hxy] at hi
  exact of_decide_eq_true hi

/-- Single-step recurrence check for the $47$-entry character lookup table. -/
private lemma exampleCharTableCoords_succ (j : Fin 46) :
    exampleCharTableCoords j.succ = exampleAddGen (exampleCharTableCoords j.castSucc) := by
  revert j
  decide

/-- Induction identifying `exampleCharTableCoords ⟨k, hk⟩` with `(exampleAddGen^[k + 1]) none`. -/
private lemma exampleCharTableCoords_eq_iterate :
    ∀ (k : ℕ) (hk : k < 47), exampleCharTableCoords ⟨k, hk⟩ = (exampleAddGen^[k + 1]) none
  | 0, _ => rfl
  | k + 1, hk => by
    have hstep := exampleCharTableCoords_succ ⟨k, by omega⟩
    rw [Function.iterate_succ_apply', ← exampleCharTableCoords_eq_iterate k (by omega)]
    exact hstep

/-- The complete $47$-entry character-to-point lookup map `Fin 47 → exampleCurve.Point` from
Section 3.2, Example 1 (`MuneshECC20.tex:316-330`). -/
def exampleCharTable (i : Fin 47) : exampleCurve.Point :=
  match h : exampleCharTableCoords i with
  | none => 0
  | some xy => mkExamplePoint xy.1 xy.2 (exampleCharTableCoords_mem i xy h)

/-- Every entry of the $47$-character lookup table in `MuneshECC20.tex:316-330` equals the exact
scalar multiple `(i + 1) • E` of the generator $E = (2, 14)$ on $E_{\mathbb{F}_{47}}(3, 41)$. -/
theorem exampleCharTable_eq_nsmul (i : Fin 47) :
    exampleCharTable i = ((i : ℕ) + 1) • exampleGenerator := by
  apply examplePointToOption_injective
  rw [examplePointToOption_nsmul_gen]
  have htab : examplePointToOption (exampleCharTable i) = exampleCharTableCoords i := by
    unfold exampleCharTable
    split <;> simp_all [examplePointToOption, mkExamplePoint_def]
  rw [htab]
  exact exampleCharTableCoords_eq_iterate i.val i.isLt

/-- The $47$-character lookup table `exampleCharTable` is a bijection between the $47$ alphabet
indices and all $47$ rational points of $E_{\mathbb{F}_{47}}(3, 41)$. -/
theorem exampleCharTable_bijective : Function.Bijective exampleCharTable := by
  let _ : Fintype exampleCurve.Point :=
    Fintype.ofEquiv (Option exampleAffineCoords) exampleCurvePointEquivOption.symm
  have hinj : Function.Injective exampleCharTable := by
    intro i j hij
    rw [exampleCharTable_eq_nsmul, exampleCharTable_eq_nsmul] at hij
    have hmod : ((i : ℕ) + 1) % addOrderOf exampleGenerator =
        ((j : ℕ) + 1) % addOrderOf exampleGenerator :=
      nsmul_eq_nsmul_iff_modEq.mp hij
    rw [addOrderOf_exampleGenerator] at hmod
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    have h47 : ∀ a b : ℕ, a < 47 → b < 47 → (a + 1) % 47 = (b + 1) % 47 → a = b := by omega
    exact h47 i.val j.val hi hj hmod
  exact (Fintype.bijective_iff_injective_and_card exampleCharTable).mpr
    ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_exampleCurve_points]⟩

/-! ## ElGamal Key Exchange and Fibonacci Key Matrices -/

/-- Alice's chosen primitive element $\beta = 31 \in \mathbb{F}_{47}$. -/
@[expose]
def exampleBeta : ZMod 47 := 31

/-- Defining equation for `exampleBeta`. -/
theorem exampleBeta_def : exampleBeta = 31 := by
  rfl

/-- Verification that Alice's chosen element $\beta = 31$ is a genuine primitive root modulo $47$
(exact multiplicative order $47 - 1 = 46$ in $\mathbb{F}_{47}^\times$). -/
theorem isPrimitiveRoot_exampleBeta : IsPrimitiveRoot exampleBeta (47 - 1) := by
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : exampleBeta ^ (l % 46) = 1 := by
    have h46 : exampleBeta ^ 46 = 1 := by decide
    have hdiv := Nat.div_add_mod l 46
    rw [← hdiv, pow_add, pow_mul, h46, one_pow, one_mul] at hl
    exact hl
  have hall : ∀ r : Fin 46, exampleBeta ^ (r : ℕ) = 1 → (r : ℕ) = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hall ⟨l % 46, Nat.mod_lt l (by decide)⟩ hmod)

/-- Alice's secret key exponent $r = 14$. -/
@[expose]
def exampleAliceSecret : ℕ := 14

/-- Defining equation for `exampleAliceSecret`. -/
theorem exampleAliceSecret_def : exampleAliceSecret = 14 := by
  rfl

/-- Alice's secret key exponent $r = 14$ satisfies the protocol range $1 < r < p - 1$. -/
theorem exampleAliceSecret_bounds : 1 < exampleAliceSecret ∧ exampleAliceSecret < 47 - 1 := by
  decide

/-- Bob's secret ephemeral key exponent $e = 21$. -/
@[expose]
def exampleBobSecret : ℕ := 21

/-- Defining equation for `exampleBobSecret`. -/
theorem exampleBobSecret_def : exampleBobSecret = 21 := by
  rfl

/-- Bob's secret key exponent $e = 21$ satisfies the protocol range $1 < e < p - 1$. -/
theorem exampleBobSecret_bounds : 1 < exampleBobSecret ∧ exampleBobSecret < 47 - 1 := by
  decide

/-- Alice's public key component satisfies $E_1 \equiv 31^{14} \equiv 37 \pmod{47}$. -/
theorem examplePublicKeyComponent_eq :
    publicKeyComponent exampleBeta exampleAliceSecret = (37 : ZMod 47) := by
  decide

/-- Alice's published public key pair is $(\beta, E_1) = (31, 37) \in \mathbb{F}_{47}^2$. -/
theorem examplePublicKey_eq :
    publicKey exampleBeta exampleAliceSecret = (31, 37) := by
  decide

/-- Bob's ephemeral key satisfies $a \equiv 31^{21} \equiv 38 \pmod{47}$. -/
theorem exampleEphemeralKey_eq :
    ephemeralKey exampleBeta exampleBobSecret = (38 : ZMod 47) := by
  decide

/-- Bob's shared encryption scalar satisfies $k \equiv 37^{21} \equiv 8 \pmod{47}$. -/
theorem exampleSenderSharedScalar_eq :
    senderSharedScalar (37 : ZMod 47) exampleBobSecret = (8 : ZMod 47) := by
  decide

/-- Alice's recovered decryption scalar satisfies $k \equiv 38^{14} \equiv 8 \pmod{47}$. -/
theorem exampleReceiverSharedScalar_eq :
    receiverSharedScalar (38 : ZMod 47) exampleAliceSecret = (8 : ZMod 47) := by
  decide

/-- Values of the order-$2$ Fibonacci sequence at indices $7, 8, 9$:
$f_7 = 13$, $f_8 = 21$, and $f_9 = 34$. -/
theorem multinacci_two_seven_eight_nine :
    multinacci 2 7 = 13 ∧ multinacci 2 8 = 21 ∧ multinacci 2 9 = 34 := by
  decide

/-- Values of the bidirectional order-$2$ Fibonacci sequence at negative indices $-7, -8, -9$:
$f_{-7} = 13$, $f_{-8} = -21$, and $f_{-9} = 34$. -/
theorem multinacci_two_neg_seven_eight_nine :
    multinacci 2 (-7) = 13 ∧ multinacci 2 (-8) = -21 ∧ multinacci 2 (-9) = 34 := by
  decide

/-- The concrete $2 \times 2$ encryption key matrix
$K = \begin{bmatrix} 34 & 21 \\ 21 & 13 \end{bmatrix}$ over $\mathbb{F}_{47}$. -/
@[expose]
def exampleKeyMatrix : Matrix (Fin 2) (Fin 2) (ZMod 47) :=
  Matrix.of ![![34, 21], ![21, 13]]

/-- Defining equation for `exampleKeyMatrix`. -/
theorem exampleKeyMatrix_def :
    exampleKeyMatrix = Matrix.of ![![34, 21], ![21, 13]] := by
  rfl

/-- The concrete $2 \times 2$ decryption key matrix
$D = \begin{bmatrix} 13 & 26 \\ 26 & 34 \end{bmatrix}$ over $\mathbb{F}_{47}$. -/
@[expose]
def exampleDecryptionMatrix : Matrix (Fin 2) (Fin 2) (ZMod 47) :=
  Matrix.of ![![13, 26], ![26, 34]]

/-- Defining equation for `exampleDecryptionMatrix`. -/
theorem exampleDecryptionMatrix_def :
    exampleDecryptionMatrix = Matrix.of ![![13, 26], ![26, 34]] := by
  rfl

/-- For $p = 47$, $n = 2$, and $k = 8$, the modulo-$47$ Fibonacci encryption key matrix
$F_2^8 \bmod 47$ equals $\begin{bmatrix} 34 & 21 \\ 21 & 13 \end{bmatrix}$. -/
theorem modEncryptionKeyMatrix_example :
    modEncryptionKeyMatrix 47 2 8 = exampleKeyMatrix := by
  decide

/-- For $p = 47$, $n = 2$, and $k = 8$, the modulo-$47$ Fibonacci decryption key matrix
$F_2^{-8} \bmod 47$ equals $\begin{bmatrix} 13 & 26 \\ 26 & 34 \end{bmatrix}$. -/
theorem modDecryptionKeyMatrix_example :
    modDecryptionKeyMatrix 47 2 8 = exampleDecryptionMatrix := by
  decide

/-- Right-inverse verification $K D \equiv I_2 \pmod{47}$ for the concrete example key matrices. -/
theorem exampleKeyMatrix_mul_exampleDecryptionMatrix :
    exampleKeyMatrix * exampleDecryptionMatrix = 1 := by
  decide

/-- Left-inverse verification $D K \equiv I_2 \pmod{47}$ for the concrete example key matrices. -/
theorem exampleDecryptionMatrix_mul_exampleKeyMatrix :
    exampleDecryptionMatrix * exampleKeyMatrix = 1 := by
  decide

/-! ## Encryption and Decryption of `'COVID-19'` $\leftrightarrow$ `'KMNE!N6L'` -/

/-- First $2 \times 2$ plaintext point matrix
$P_1 = \begin{bmatrix} C & V \\ O & I \end{bmatrix} =
\begin{bmatrix} (21, 24) & (34, 25) \\ (43, 24) & (27, 26) \end{bmatrix}$
encoding `'COVI'`. -/
@[expose]
def exampleP1 : Matrix (Fin 2) (Fin 2) exampleCurve.Point :=
  Matrix.of ![![ptC, ptV], ![ptO, ptI]]

/-- Defining equation for `exampleP1`. -/
theorem exampleP1_def :
    exampleP1 = Matrix.of ![![ptC, ptV], ![ptO, ptI]] := by
  rfl

/-- Second $2 \times 2$ plaintext point matrix
$P_2 = \begin{bmatrix} D & 1 \\ - & 9 \end{bmatrix} =
\begin{bmatrix} (33, 34) & (19, 1) \\ (2, 33) & (46, 32) \end{bmatrix}$
encoding `'D-19'`. -/
@[expose]
def exampleP2 : Matrix (Fin 2) (Fin 2) exampleCurve.Point :=
  Matrix.of ![![ptD, ptOne], ![ptDash, ptNine]]

/-- Defining equation for `exampleP2`. -/
theorem exampleP2_def :
    exampleP2 = Matrix.of ![![ptD, ptOne], ![ptDash, ptNine]] := by
  rfl

/-- First $2 \times 2$ ciphertext point matrix
$C_1 = \begin{bmatrix} K & N \\ M & E \end{bmatrix} =
\begin{bmatrix} (46, 15) & (16, 40) \\ (41, 18) & (40, 10) \end{bmatrix}$
encoding `'KMNE'`. -/
@[expose]
def exampleC1 : Matrix (Fin 2) (Fin 2) exampleCurve.Point :=
  Matrix.of ![![ptK, ptN], ![ptM, ptE]]

/-- Defining equation for `exampleC1`. -/
theorem exampleC1_def :
    exampleC1 = Matrix.of ![![ptK, ptN], ![ptM, ptE]] := by
  rfl

/-- Second $2 \times 2$ ciphertext point matrix
$C_2 = \begin{bmatrix} ! & 6 \\ N & L \end{bmatrix} =
\begin{bmatrix} (27, 21) & (16, 7) \\ (16, 40) & (20, 39) \end{bmatrix}$
encoding `'!N6L'`. -/
@[expose]
def exampleC2 : Matrix (Fin 2) (Fin 2) exampleCurve.Point :=
  Matrix.of ![![ptBang, ptSix], ![ptN, ptL]]

/-- Defining equation for `exampleC2`. -/
theorem exampleC2_def :
    exampleC2 = Matrix.of ![![ptBang, ptSix], ![ptN, ptL]] := by
  rfl

/-- Column-major packing of `'COVI'` produces the first plaintext block $P_1$. -/
theorem packPointMatrix_exampleP1 :
    packPointMatrix (n := 2) ![ptC, ptO, ptV, ptI] = exampleP1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Column-major packing of `'D-19'` produces the second plaintext block $P_2$. -/
theorem packPointMatrix_exampleP2 :
    packPointMatrix (n := 2) ![ptD, ptDash, ptOne, ptNine] = exampleP2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Column-major unpacking of the first ciphertext block $C_1$ produces `'KMNE'`. -/
theorem unpackPointMatrix_exampleC1 :
    unpackPointMatrix 2 exampleC1 = ![ptK, ptM, ptN, ptE] := by
  ext idx
  fin_cases idx <;> rfl

/-- Column-major unpacking of the second ciphertext block $C_2$ produces `'!N6L'`. -/
theorem unpackPointMatrix_exampleC2 :
    unpackPointMatrix 2 exampleC2 = ![ptBang, ptN, ptSix, ptL] := by
  ext idx
  fin_cases idx <;> rfl

/-- Modulo-$47$ encryption of the first plaintext block $P_1$ (`'COVI'`) with generator
$E = (2, 14)$ and shared key $k = 8$ produces the first ciphertext block $C_1$ (`'KMNE'`). -/
theorem modEncryptPointMatrix_exampleP1 :
    modEncryptPointMatrix exampleGenerator (8 : ZMod 47) exampleP1 = exampleC1 := by
  have hk : ((8 : ZMod 47).val : ℤ) = 8 := rfl
  have hkval : (8 : ZMod 47).val = 8 := rfl
  rw [modEncryptPointMatrix_def, hk, modEncryptionKeyMatrix_example, hkval]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [modMatrixPointMul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      exampleKeyMatrix_def, exampleP1_def, exampleC1_def, pointOnesMatrix_apply, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact linear_comb_exampleGenerator exampleGenerator_nsmul_three exampleGenerator_nsmul_fifteen
      rfl exampleGenerator_nsmul_eleven
  · exact linear_comb_exampleGenerator exampleGenerator_nsmul_twentyTwo exampleGenerator_nsmul_nine
      rfl exampleGenerator_nsmul_fourteen
  · exact linear_comb_exampleGenerator exampleGenerator_nsmul_three exampleGenerator_nsmul_fifteen
      rfl exampleGenerator_nsmul_thirteen
  · exact linear_comb_exampleGenerator exampleGenerator_nsmul_twentyTwo exampleGenerator_nsmul_nine
      rfl exampleGenerator_nsmul_five

/-- Modulo-$47$ encryption of the second plaintext block $P_2$ (`'D-19'`) with generator
$E = (2, 14)$ and shared key $k = 8$ produces the second ciphertext block $C_2$ (`'!N6L'`). -/
theorem modEncryptPointMatrix_exampleP2 :
    modEncryptPointMatrix exampleGenerator (8 : ZMod 47) exampleP2 = exampleC2 := by
  have hk : ((8 : ZMod 47).val : ℤ) = 8 := rfl
  have hkval : (8 : ZMod 47).val = 8 := rfl
  rw [modEncryptPointMatrix_def, hk, modEncryptionKeyMatrix_example, hkval]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [modMatrixPointMul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      exampleKeyMatrix_def, exampleP2_def, exampleC2_def, pointOnesMatrix_apply, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact linear_comb_exampleGenerator exampleGenerator_nsmul_four exampleGenerator_nsmul_fortySix
      rfl exampleGenerator_nsmul_thirtyEight
  · exact linear_comb_exampleGenerator exampleGenerator_nsmul_twentyEight
      exampleGenerator_nsmul_thirtySix rfl
      exampleGenerator_nsmul_thirtyThree
  · exact linear_comb_exampleGenerator exampleGenerator_nsmul_four exampleGenerator_nsmul_fortySix
      rfl exampleGenerator_nsmul_fourteen
  · exact linear_comb_exampleGenerator exampleGenerator_nsmul_twentyEight
      exampleGenerator_nsmul_thirtySix rfl
      exampleGenerator_nsmul_twelve

/-- Integer-matrix encryption of the first plaintext block $P_1$ (`'COVI'`) with generator
$E = (2, 14)$ and shared key $k = 8$ produces the first ciphertext block $C_1$ (`'KMNE'`). -/
theorem encryptPointMatrix_exampleP1 :
    encryptPointMatrix exampleGenerator 8 exampleP1 = exampleC1 := by
  rw [← modEncryptPointMatrix_exampleP1]
  exact (modEncryptPointMatrix_eq_encryptPointMatrix exampleCurve_nsmul_fortySeven
    exampleGenerator (8 : ZMod 47) exampleP1).symm

/-- Integer-matrix encryption of the second plaintext block $P_2$ (`'D-19'`) with generator
$E = (2, 14)$ and shared key $k = 8$ produces the second ciphertext block $C_2$ (`'!N6L'`). -/
theorem encryptPointMatrix_exampleP2 :
    encryptPointMatrix exampleGenerator 8 exampleP2 = exampleC2 := by
  rw [← modEncryptPointMatrix_exampleP2]
  exact (modEncryptPointMatrix_eq_encryptPointMatrix exampleCurve_nsmul_fortySeven
    exampleGenerator (8 : ZMod 47) exampleP2).symm

/-- Modulo-$47$ decryption of the first ciphertext block $C_1$ (`'KMNE'`) with generator
$E = (2, 14)$ and shared key $k = 8$ recovers the first plaintext block $P_1$ (`'COVI'`). -/
theorem modDecryptPointMatrix_exampleC1 :
    modDecryptPointMatrix exampleGenerator (8 : ZMod 47) exampleC1 = exampleP1 := by
  rw [← modEncryptPointMatrix_exampleP1,
    modDecryptPointMatrix_modEncryptPointMatrix (by decide) exampleCurve_nsmul_fortySeven]

/-- Modulo-$47$ decryption of the second ciphertext block $C_2$ (`'!N6L'`) with generator
$E = (2, 14)$ and shared key $k = 8$ recovers the second plaintext block $P_2$ (`'D-19'`). -/
theorem modDecryptPointMatrix_exampleC2 :
    modDecryptPointMatrix exampleGenerator (8 : ZMod 47) exampleC2 = exampleP2 := by
  rw [← modEncryptPointMatrix_exampleP2,
    modDecryptPointMatrix_modEncryptPointMatrix (by decide) exampleCurve_nsmul_fortySeven]

/-- Explicit decryption equation $D C_1 + (-8E) J = P_1$ matching Section 3.2
(`MuneshECC20.tex:482-506`) with $D = \begin{bmatrix} 13 & 26 \\ 26 & 34 \end{bmatrix}$ and
$-8E = (45, 36)$. -/
theorem modDecryptPointMatrix_exampleC1_add_negShift :
    modMatrixPointMul exampleDecryptionMatrix exampleC1 + pointOnesMatrix 2 ptNegShift =
      exampleP1 := by
  have h := modDecryptPointMatrix_exampleC1
  rw [modDecryptPointMatrix_eq_add_neg] at h
  have hk : ((8 : ZMod 47).val : ℤ) = 8 := rfl
  have hkval : (8 : ZMod 47).val = 8 := rfl
  rw [hk, modDecryptionKeyMatrix_example, hkval, smul_neg, exampleGenerator_nsmul_eight,
    neg_ptShift] at h
  exact h

/-- Explicit decryption equation $D C_2 + (-8E) J = P_2$ matching Section 3.2
(`MuneshECC20.tex:507-531`) with $D = \begin{bmatrix} 13 & 26 \\ 26 & 34 \end{bmatrix}$ and
$-8E = (45, 36)$. -/
theorem modDecryptPointMatrix_exampleC2_add_negShift :
    modMatrixPointMul exampleDecryptionMatrix exampleC2 + pointOnesMatrix 2 ptNegShift =
      exampleP2 := by
  have h := modDecryptPointMatrix_exampleC2
  rw [modDecryptPointMatrix_eq_add_neg] at h
  have hk : ((8 : ZMod 47).val : ℤ) = 8 := rfl
  have hkval : (8 : ZMod 47).val = 8 := rfl
  rw [hk, modDecryptionKeyMatrix_example, hkval, smul_neg, exampleGenerator_nsmul_eight,
    neg_ptShift] at h
  exact h

/-- Integer-matrix decryption of the first ciphertext block $C_1$ (`'KMNE'`) with generator
$E = (2, 14)$ and shared key $k = 8$ recovers the first plaintext block $P_1$ (`'COVI'`). -/
theorem decryptPointMatrix_exampleC1 :
    decryptPointMatrix exampleGenerator 8 exampleC1 = exampleP1 := by
  rw [← encryptPointMatrix_exampleP1, decryptPointMatrix_encryptPointMatrix (by decide)]

/-- Integer-matrix decryption of the second ciphertext block $C_2$ (`'!N6L'`) with generator
$E = (2, 14)$ and shared key $k = 8$ recovers the second plaintext block $P_2$ (`'D-19'`). -/
theorem decryptPointMatrix_exampleC2 :
    decryptPointMatrix exampleGenerator 8 exampleC2 = exampleP2 := by
  rw [← encryptPointMatrix_exampleP2, decryptPointMatrix_encryptPointMatrix (by decide)]

end Papers.arxiv_2112_11013

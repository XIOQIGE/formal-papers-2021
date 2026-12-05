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
# Counterexamples and Sharp Repairs for Compiled Source Discrepancies

This module formalizes concrete counterexamples on genuine canonical carriers for the compiled
source discrepancies in Munesh Kumari and Jagmohan Tanti, *"On the role of the Fibonacci matrix
as key in modified ECC"* (`arXiv:2112.11013v1`), together with verification that the sharp repairs
in `Preliminaries.lean` and `ProposedScheme.lean` hold on the same instances.

## Main declarations

* `Papers.arxiv_2112_11013.counterexampleCurve`,
  `Papers.arxiv_2112_11013.counterexampleCurve_discr_ne_zero`,
  `Papers.arxiv_2112_11013.card_counterexampleCurve_points`,
  `Papers.arxiv_2112_11013.counterexampleGenerator`,
  `Papers.arxiv_2112_11013.addOrderOf_counterexampleGenerator`,
  `Papers.arxiv_2112_11013.zmultiples_counterexampleGenerator`: the nonsingular elliptic curve
  $E_{\mathbb{F}_5}(1, 1) : y^2 = x^3 + x + 1$ of order $9$ with cyclic generator $E = (0, 1)$.
* `Papers.arxiv_2112_11013.modProtocol_decrypt_encrypt_counterexample`: concrete disproof showing
  that reducing the Fibonacci key matrices $K = F_n^k$ and $D = F_n^{-k}$ modulo the base-field
  prime $p$ (Section 3 and Section 3.1, `MuneshECC20.tex:225,236,253,259-260,279-280,287-289`)
  fails to recover the plaintext on the non-anomalous curve $E_{\mathbb{F}_5}(1, 1)$ under all
  standing and local hypotheses of Sections 2.1 and 3.
* `Papers.arxiv_2112_11013.counterexample_modCardProtocol_decrypt_encrypt`,
  `Papers.arxiv_2112_11013.counterexample_protocol_decrypt_encrypt`: verification that reducing
  $K$ and $D$ modulo the curve/subgroup order $m = 9$ (or working over $\mathbb{Z}$) recovers the
  plaintext on the exact same counterexample instance.

## Source correspondence

* Section 3 & Section 3.1 (`MuneshECC20.tex:225,236,253,259-260,279-280,287-289`):
  `counterexampleCurve`, `card_counterexampleCurve_points`, `counterexampleGenerator`,
  `addOrderOf_counterexampleGenerator`, `zmultiples_counterexampleGenerator`,
  `isPrimitiveRoot_two_zmod_five`, `counterexamplePlaintext`,
  `modProtocol_decrypt_encrypt_counterexample`, `counterexample_modCardProtocol_decrypt_encrypt`,
  `counterexample_protocol_decrypt_encrypt`.

## Formalization Notes

See `README.md#formalization-notes` for full details on all three compiled source discrepancies
(Erratum 1 proved here; Erratum 2 in `Preliminaries.not_isElliptic_zmod_two`; Erratum 3 in
`Example.not_equation_exampleCurve_21_14`).
-/

public section

open Finset Matrix

namespace Papers.arxiv_2112_11013

/-! ## Counterexample Curve $E_{\mathbb{F}_5}(1, 1)$ of Order $9$ -/

/-- Primality instance for $p = 5$. -/
scoped instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The short Weierstrass elliptic curve $E_{\mathbb{F}_5}(1, 1) : y^2 = x^3 + x + 1$ over
$\mathbb{F}_5 = \mathrm{ZMod}\ 5$. -/
@[expose, reducible]
def counterexampleCurve : WeierstrassCurve.Affine (ZMod 5) :=
  ellipticCurve 1 1

/-- Defining equation for `counterexampleCurve`. -/
theorem counterexampleCurve_def : counterexampleCurve = ellipticCurve 1 1 := by
  rfl

/-- Nonvanishing of $4a^3 + 27b^2$ in $\mathbb{F}_5$ for $(a, b) = (1, 1)$. -/
theorem counterexampleCurve_discr_ne_zero :
    4 * (1 : ZMod 5) ^ 3 + 27 * (1 : ZMod 5) ^ 2 ≠ 0 := by
  decide

/-- Nonsingularity instance for $E_{\mathbb{F}_5}(1, 1)$. -/
scoped instance instIsEllipticCounterexampleCurve : counterexampleCurve.IsElliptic :=
  isElliptic_ellipticCurve (by decide) counterexampleCurve_discr_ne_zero

/-- The finite set of all $8$ affine coordinate pairs $(x, y) \in \mathbb{F}_5^2$ on
$E_{\mathbb{F}_5}(1, 1) : y^2 = x^3 + x + 1$. -/
@[expose]
def counterexampleAffineCoords : Finset (ZMod 5 × ZMod 5) :=
  {(0, 1), (0, 4), (2, 1), (2, 4), (3, 1), (3, 4), (4, 2), (4, 3)}

/-- The tabulated $8$ pairs in `counterexampleAffineCoords` are precisely all solutions
$(x, y) \in \mathbb{F}_5^2$ to $y^2 = x^3 + x + 1$. -/
theorem counterexampleAffineCoords_eq_filter :
    counterexampleAffineCoords =
      Finset.univ.filter (fun xy : ZMod 5 × ZMod 5 ↦ xy.2 ^ 2 = xy.1 ^ 3 + 1 * xy.1 + 1) := by
  decide

/-- Equivalence between `counterexampleCurve.Point` and `Option counterexampleAffineCoords`. -/
private def counterexampleCurvePointEquivOption :
    counterexampleCurve.Point ≃ Option counterexampleAffineCoords :=
  (ellipticCurvePointEquiv (p := 5) (by decide) counterexampleCurve_discr_ne_zero).trans
    (Equiv.subtypeEquivProp (by
      ext xy
      simp [counterexampleAffineCoords_eq_filter])).optionCongr

/-- Together with the point at infinity $\mathcal{O}$, the elliptic curve group
$E_{\mathbb{F}_5}(1, 1)$ has cardinality $|E_{\mathbb{F}_5}(1, 1)| = 9$. -/
theorem card_counterexampleCurve_points : Nat.card counterexampleCurve.Point = 9 := by
  rw [Nat.card_congr counterexampleCurvePointEquivOption, Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_coe]
  decide

/-- Constructor for an affine point $(x, y)$ on `counterexampleCurve`. -/
@[expose]
def mkCounterexamplePoint (x y : ZMod 5) (h : y ^ 2 = x ^ 3 + 1 * x + 1 := by decide) :
    counterexampleCurve.Point :=
  WeierstrassCurve.Affine.Point.some x y
    ((nonsingular_ellipticCurve_iff (p := 5) (by decide)
      counterexampleCurve_discr_ne_zero x y).mpr h)

/-- Defining equation for `mkCounterexamplePoint`. -/
theorem mkCounterexamplePoint_def (x y : ZMod 5) (h : y ^ 2 = x ^ 3 + 1 * x + 1) :
    mkCounterexamplePoint x y h =
      WeierstrassCurve.Affine.Point.some x y
        ((nonsingular_ellipticCurve_iff (p := 5) (by decide)
          counterexampleCurve_discr_ne_zero x y).mpr h) := by
  rfl

/-- The generator point $E = (0, 1) \in E_{\mathbb{F}_5}(1, 1)$. -/
@[expose]
def counterexampleGenerator : counterexampleCurve.Point :=
  mkCounterexamplePoint 0 1

/-- Defining equation for `counterexampleGenerator`. -/
theorem counterexampleGenerator_def : counterexampleGenerator = mkCounterexamplePoint 0 1 := by
  rfl

/-- In $\mathbb{F}_5$, field division `a / b` equals `a * b ^ 3` for all $a, b \in \mathbb{F}_5$. -/
private lemma zmod5_div_eq_mul_pow (a b : ZMod 5) : a / b = a * b ^ 3 := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hpow : b * b ^ 3 = 1 := by
      revert hb b
      decide
    rw [div_eq_iff hb, mul_assoc, mul_comm (b ^ 3) b, hpow, mul_one]

/-- Decidable addition formula for non-inverse affine points on `counterexampleCurve`. -/
private lemma mkCounterexamplePoint_add_eq {x₁ y₁ x₂ y₂ x₃ y₃ : ZMod 5}
    {h₁ : y₁ ^ 2 = x₁ ^ 3 + 1 * x₁ + 1}
    {h₂ : y₂ ^ 2 = x₂ ^ 3 + 1 * x₂ + 1}
    {h₃ : y₃ ^ 2 = x₃ ^ 3 + 1 * x₃ + 1}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = -y₂ - 0 * x₂ - 0) := by decide)
    (hcoords :
      let ℓ :=
        if x₁ = x₂ then
          if y₁ = -y₂ - 0 * x₂ - 0 then 0
          else (3 * x₁ ^ 2 + 2 * 0 * x₁ + 1 - 0 * y₁) * (y₁ - (-y₁ - 0 * x₁ - 0)) ^ 3
        else (y₁ - y₂) * (x₁ - x₂) ^ 3
      let x := ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂
      let y := -(ℓ * (x - x₁) + y₁) - 0 * x - 0
      x = x₃ ∧ y = y₃ := by decide) :
    mkCounterexamplePoint x₁ y₁ h₁ + mkCounterexamplePoint x₂ y₂ h₂ =
      mkCounterexamplePoint x₃ y₃ h₃ := by
  rw [mkCounterexamplePoint_def, mkCounterexamplePoint_def, mkCounterexamplePoint_def,
    WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.some.injEq]
  simpa only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.slope, zmod5_div_eq_mul_pow, ellipticCurve_a₁, ellipticCurve_a₂,
    ellipticCurve_a₃, ellipticCurve_a₄] using hcoords

/-- Twice the generator $E = (0, 1)$ on $E_{\mathbb{F}_5}(1, 1)$ is $2E = (4, 2)$. -/
private lemma counterexampleGenerator_nsmul_two :
    (2 : ℕ) • counterexampleGenerator = mkCounterexamplePoint 4 2 := by
  rw [two_nsmul, counterexampleGenerator_def]
  exact mkCounterexamplePoint_add_eq

/-- Three times the generator $E = (0, 1)$ on $E_{\mathbb{F}_5}(1, 1)$ is $3E = (2, 1)$. -/
private lemma counterexampleGenerator_nsmul_three :
    (3 : ℕ) • counterexampleGenerator = mkCounterexamplePoint 2 1 := by
  change (2 + 1 : ℕ) • counterexampleGenerator = mkCounterexamplePoint 2 1
  rw [add_nsmul, counterexampleGenerator_nsmul_two, one_nsmul, counterexampleGenerator_def]
  exact mkCounterexamplePoint_add_eq

/-- Scalar multiplication by $9$ annihilates every point of $E_{\mathbb{F}_5}(1, 1)$. -/
theorem counterexampleCurve_nsmul_nine (Q : counterexampleCurve.Point) :
    (9 : ℕ) • Q = 0 := by
  have _ : Finite counterexampleCurve.Point :=
    Finite.of_equiv (Option counterexampleAffineCoords) counterexampleCurvePointEquivOption.symm
  have hcard : (Nat.card counterexampleCurve.Point) • Q = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard Q)
  rwa [card_counterexampleCurve_points] at hcard

/-- The generator $E = (0, 1) \in E_{\mathbb{F}_5}(1, 1)$ has exact additive order $9$. -/
theorem addOrderOf_counterexampleGenerator : addOrderOf counterexampleGenerator = 9 := by
  have _ : Finite counterexampleCurve.Point :=
    Finite.of_equiv (Option counterexampleAffineCoords) counterexampleCurvePointEquivOption.symm
  have hdvd : addOrderOf counterexampleGenerator ∣ 9 := by
    rw [← card_counterexampleCurve_points]
    exact addOrderOf_dvd_natCard counterexampleGenerator
  have hpos : 0 < addOrderOf counterexampleGenerator :=
    (isOfFinAddOrder_of_finite counterexampleGenerator).addOrderOf_pos
  have hne1 : addOrderOf counterexampleGenerator ≠ 1 := by
    intro h1
    have h0 : counterexampleGenerator = 0 := by
      simpa [h1] using addOrderOf_nsmul_eq_zero counterexampleGenerator
    rw [counterexampleGenerator_def, mkCounterexamplePoint_def] at h0
    cases h0
  have hne3 : addOrderOf counterexampleGenerator ≠ 3 := by
    intro h3
    have h0 : (3 : ℕ) • counterexampleGenerator = 0 := by
      simpa [h3] using addOrderOf_nsmul_eq_zero counterexampleGenerator
    rw [counterexampleGenerator_nsmul_three, mkCounterexamplePoint_def] at h0
    cases h0
  have hle : addOrderOf counterexampleGenerator ≤ 9 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : addOrderOf counterexampleGenerator <;> simp_all [Nat.dvd_iff_mod_eq_zero]

/-- The point $E = (0, 1)$ generates the entire cyclic group $E_{\mathbb{F}_5}(1, 1)$. -/
theorem zmultiples_counterexampleGenerator :
    AddSubgroup.zmultiples counterexampleGenerator = ⊤ := by
  have _ : Finite counterexampleCurve.Point :=
    Finite.of_equiv (Option counterexampleAffineCoords) counterexampleCurvePointEquivOption.symm
  have hcard_sub : Nat.card (AddSubgroup.zmultiples counterexampleGenerator) = 9 := by
    rw [Nat.card_zmultiples, addOrderOf_counterexampleGenerator]
  exact AddSubgroup.eq_top_of_card_eq _ (hcard_sub.trans card_counterexampleCurve_points.symm)

/-! ## Counterexample to Modulo-$p$ Key Reduction (Erratum 1) -/

/-- The element $\beta = 2$ is a primitive root modulo $5$ (order $5 - 1 = 4$ in
$\mathbb{F}_5^\times$). -/
theorem isPrimitiveRoot_two_zmod_five : IsPrimitiveRoot (2 : ZMod 5) (5 - 1) := by
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 5) ^ (l % 4) = 1 := by
    have h4 : (2 : ZMod 5) ^ 4 = 1 := by decide
    have hdiv := Nat.div_add_mod l 4
    rw [← hdiv, pow_add, pow_mul, h4, one_pow, one_mul] at hl
    exact hl
  have hlt : l % 4 < 4 := Nat.mod_lt l (by decide)
  have hzero : l % 4 = 0 := by
    generalize hr : l % 4 = r at hmod hlt
    interval_cases r <;> first | rfl | exact absurd hmod (by decide)
  exact Nat.dvd_of_mod_eq_zero hzero

/-- Concrete $2 \times 2$ plaintext point matrix
$P = \begin{bmatrix} E & \mathcal{O} \\ \mathcal{O} & \mathcal{O} \end{bmatrix}$ over
$E_{\mathbb{F}_5}(1, 1)$. -/
@[expose]
def counterexamplePlaintext : Matrix (Fin 2) (Fin 2) counterexampleCurve.Point :=
  Matrix.of ![![counterexampleGenerator, 0], ![0, 0]]

/-- Defining equation for `counterexamplePlaintext`. -/
theorem counterexamplePlaintext_def :
    counterexamplePlaintext = Matrix.of ![![counterexampleGenerator, 0], ![0, 0]] := by
  rfl

/-- Concrete evaluation of $F_2^1 \bmod 5 = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$. -/
private lemma modEncryptionKeyMatrix_five_one :
    modEncryptionKeyMatrix 5 2 1 = Matrix.of ![![(1 : ZMod 5), 1], ![1, 0]] := by
  decide

/-- Concrete evaluation of $F_2^{-1} \bmod 5 = \begin{bmatrix} 0 & 1 \\ 1 & 4 \end{bmatrix}$. -/
private lemma modDecryptionKeyMatrix_five_one :
    modDecryptionKeyMatrix 5 2 1 = Matrix.of ![![(0 : ZMod 5), 1], ![1, 4]] := by
  decide

/-- Explicit disproof of the modulo-$p$ key-matrix decryption formula in Section 3 and Section 3.1
(`MuneshECC20.tex:225,236,253,259-260,279-280,287-289`) on the non-anomalous nonsingular curve
$E_{\mathbb{F}_5}(1, 1)$ ($p = 5$, $|E_{\mathbb{F}_5}(1, 1)| = 9 \ne 5$).

All standing and local hypotheses of Sections 2.1 and 3 are verified simultaneously: $p = 5$ is an
odd prime, $4a^3 + 27b^2 \not\equiv 0 \pmod 5$, $E = (0, 1)$ generates the entire cyclic group
$E_{\mathbb{F}_5}(1, 1)$ of order $9$, $\beta = 2$ is a primitive root modulo $5$, Alice's and Bob's
secrets $r = e = 2$ satisfy $1 < r, e < p - 1$, and every plaintext entry belongs to $\langle E
\rangle$; yet reducing $K = F_2^k$ and $D = F_2^{-k}$ modulo $p = 5$ fails to recover $P$
(entry $(1, 0)$ decrypts to $E \ne \mathcal{O}$ because $DK = I_2 + 5 \begin{bmatrix} 0 & 0 \\ 1 & 0
\end{bmatrix}$ over $\mathbb{Z}$ and $5E \ne \mathcal{O}$). -/
theorem modProtocol_decrypt_encrypt_counterexample :
    Nat.Prime 5 ∧
    5 ≠ 2 ∧
    4 * (1 : ZMod 5) ^ 3 + 27 * (1 : ZMod 5) ^ 2 ≠ 0 ∧
    Nat.card counterexampleCurve.Point = 9 ∧
    addOrderOf counterexampleGenerator = 9 ∧
    AddSubgroup.zmultiples counterexampleGenerator = ⊤ ∧
    IsPrimitiveRoot (2 : ZMod 5) (5 - 1) ∧
    (1 < 2 ∧ 2 < 5 - 1) ∧
    (∀ i j : Fin 2, counterexamplePlaintext i j ∈ AddSubgroup.zmultiples counterexampleGenerator) ∧
    modDecryptPointMatrix counterexampleGenerator
      (receiverSharedScalar (ephemeralKey (2 : ZMod 5) 2) 2)
      (modEncryptPointMatrix counterexampleGenerator
        (senderSharedScalar (publicKeyComponent (2 : ZMod 5) 2) 2)
        counterexamplePlaintext) ≠ counterexamplePlaintext := by
  refine ⟨Fact.out, by decide, counterexampleCurve_discr_ne_zero, card_counterexampleCurve_points,
    addOrderOf_counterexampleGenerator, zmultiples_counterexampleGenerator,
    isPrimitiveRoot_two_zmod_five, by decide, ?_, ?_⟩
  · intro i j
    rw [zmultiples_counterexampleGenerator]
    trivial
  · intro hEq
    have h10 := congrFun (congrFun hEq 1) 0
    have hkeyS : senderSharedScalar (publicKeyComponent (2 : ZMod 5) 2) 2 = (1 : ZMod 5) := by
      decide
    have hkeyR : receiverSharedScalar (ephemeralKey (2 : ZMod 5) 2) 2 = (1 : ZMod 5) := by
      decide
    rw [hkeyS, hkeyR] at h10
    have hval1 : ((1 : ZMod 5).val : ℤ) = 1 := rfl
    have hval1' : (1 : ZMod 5).val = 1 := rfl
    rw [modDecryptPointMatrix_def, modEncryptPointMatrix_def, hval1, hval1',
      modDecryptionKeyMatrix_five_one, modEncryptionKeyMatrix_five_one] at h10
    simp only [Matrix.sub_apply, modMatrixPointMul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      pointOnesMatrix_apply, counterexamplePlaintext_def, one_nsmul, zero_add, add_zero,
      ZMod.val_zero, zero_smul, ZMod.val_one] at h10
    have h4 : (4 : ZMod 5).val = 4 := rfl
    rw [h4] at h10
    have hstep :
        (counterexampleGenerator + counterexampleGenerator + counterexampleGenerator) +
          (4 : ℕ) • (counterexampleGenerator + counterexampleGenerator) -
          counterexampleGenerator = (10 : ℕ) • counterexampleGenerator := by
      have h1 : counterexampleGenerator + counterexampleGenerator + counterexampleGenerator =
          (3 : ℕ) • counterexampleGenerator := by
        rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul]
      have h2 : (4 : ℕ) • (counterexampleGenerator + counterexampleGenerator) =
          (8 : ℕ) • counterexampleGenerator := by
        rw [← two_nsmul, ← mul_nsmul']
      rw [h1, h2, ← add_nsmul, show (3 + 8 : ℕ) = 10 + 1 from rfl, add_nsmul, one_nsmul,
        add_sub_cancel_right]
    rw [hstep, show (10 : ℕ) = 9 + 1 from rfl, add_nsmul,
      counterexampleCurve_nsmul_nine, zero_add, one_nsmul, counterexampleGenerator_def,
      mkCounterexamplePoint_def] at h10
    cases h10

/-- On the exact same counterexample instance $E_{\mathbb{F}_5}(1, 1)$, reducing the Fibonacci key
matrices modulo the curve order $N = |E_{\mathbb{F}_5}(1, 1)| = 9$ recovers the plaintext
unconditionally (sharp Case-1 repair). -/
theorem counterexample_modCardProtocol_decrypt_encrypt :
    modOrderDecryptPointMatrix (m := Nat.card counterexampleCurve.Point) counterexampleGenerator
      (receiverSharedScalar (ephemeralKey (2 : ZMod 5) 2) 2)
      (modOrderEncryptPointMatrix (m := Nat.card counterexampleCurve.Point) counterexampleGenerator
        (senderSharedScalar (publicKeyComponent (2 : ZMod 5) 2) 2)
        counterexamplePlaintext) = counterexamplePlaintext :=
  modCardProtocol_decrypt_encrypt (by decide) (by decide) counterexampleCurve_discr_ne_zero
    counterexampleGenerator 2 2 2 counterexamplePlaintext

/-- On the exact same counterexample instance $E_{\mathbb{F}_5}(1, 1)$, the unreduced integer-matrix
protocol recovers the plaintext unconditionally. -/
theorem counterexample_protocol_decrypt_encrypt :
    decryptPointMatrix counterexampleGenerator
      ((receiverSharedScalar (ephemeralKey (2 : ZMod 5) 2) 2).val : ℤ)
      (encryptPointMatrix counterexampleGenerator
        ((senderSharedScalar (publicKeyComponent (2 : ZMod 5) 2) 2).val : ℤ)
        counterexamplePlaintext) = counterexamplePlaintext :=
  protocol_decrypt_encrypt (by decide) counterexampleGenerator 2 2 2 counterexamplePlaintext

end Papers.arxiv_2112_11013

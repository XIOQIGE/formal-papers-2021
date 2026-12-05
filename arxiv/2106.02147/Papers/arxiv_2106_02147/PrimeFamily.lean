module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan G. Murray, "More Counterexamples to
   the Unit Conjecture for Group Rings", arXiv:2106.02147v1, https://arxiv.org/abs/2106.02147.
   Original paper copyright (c) 2021 Alan G. Murray, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2106_02147.AnsatzReduction

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Prime-Characteristic Counterexample Family to Kaplansky's Unit Conjecture

This module formalizes Murray's infinite prime-characteristic family of non-trivial units in
the group ring $K[P]$ (`arXiv:2106.02147v1`, Section 2, Theorem 3), disproving Kaplansky's unit
conjecture in every prime characteristic under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_02147.primeH`, `Papers.arxiv_2106_02147.primeF₁`, ...,
  `Papers.arxiv_2106_02147.primeF₇` (with unfolding lemmas `primeH_def`, ..., `primeF₇_def`):
  backsolved one-variable Laurent polynomials in $R[z^{\pm 1}]$ parameterized by a prime $d$ and
  integers $t, w$.
- `Papers.arxiv_2106_02147.laurent_one_add_pow_char`,
  `Papers.arxiv_2106_02147.laurent_one_sub_pow_char`,
  `Papers.arxiv_2106_02147.primeF_monomial_identity`: Frobenius identities in prime
  characteristic $d$ showing that both $f_7$ and $f_7 - z^{2t-1}(1 - g)^2 f_6$ are monomials.
- `Papers.arxiv_2106_02147.erratum_line204_counterexample`: explicit counterexample over
  $\mathbb{F}_3[z^{\pm 1}]$ at $d = 3, t = 1$ to the literal line 204 expression using
  $(1 - z)^2$ instead of $(1 - g)^2$.
- `Papers.arxiv_2106_02147.primeF_reducedThreeEqs`,
  `Papers.arxiv_2106_02147.primeF_ansatzSixEqs`: verification of `ReducedThreeEqs` and
  `AnsatzSixEqs` over any commutative ring of prime characteristic $d$.
- `Papers.arxiv_2106_02147.primeH3`, `Papers.arxiv_2106_02147.primeP`,
  `Papers.arxiv_2106_02147.primeQ`, `Papers.arxiv_2106_02147.primeR`,
  `Papers.arxiv_2106_02147.primeS`, `Papers.arxiv_2106_02147.primeUnit`: explicit
  three-variable Laurent polynomial components and group ring element $p + qa + rb + sab \in R[P]$
  from Theorem 3, together with the bridge identity `primeUnit_eq_ansatzUnit` and non-vanishing
  lemmas `primeP_ne_zero`, `primeS_ne_zero`.
- `Papers.arxiv_2106_02147.murray_charP_counterexample`,
  `Papers.arxiv_2106_02147.murray_prime_counterexample`,
  `Papers.arxiv_2106_02147.not_unitConjecture_zmod_prime`,
  `Papers.arxiv_2106_02147.not_unitConjecture_charP_field`: Theorem 3 and the refutation of
  Kaplansky's unit conjecture over $\mathbb{F}_d$ and over every field of prime characteristic $d$.

## Source correspondence

- `main.tex`, Section 2 (lines 197–204): Frobenius identity in
  prime characteristic $d$, choice of $g = z^{1-2t}$, $f_6 = (1 - g)^{d-2}$, and $f_7 = z^{2t-1}$,
  monomial verification, and counterexample to the literal $(1 - z)^2$ typo.
- `main.tex`, Section 2 (lines 205–217): backsolved seven-tuple
  of one-variable Laurent polynomials satisfying the ansatz equations.
- `main.tex`, Section 2 (lines 220–235): Theorem 3 defining the
  explicit non-trivial units in $\mathbb{F}_d[P]$ (and more generally $K[P]$ for any integral
  domain $K$ of prime characteristic $d$).

## Formalization Notes

- In `arXiv:2106.02147v1` (`main.tex`, line 204), the monomial
  expression is written with $(1 - z)^2$ as $f_7 - z^{2t-1}(1 - z)^2 f_6$ instead of
  $f_7 - z^{2t-1}(1 - g)^2 f_6$ (with $g = z^{1-2t}$). This module verifies the intended
  expression in `primeF_monomial_identity` and proves in `erratum_line204_counterexample` that the
  literal $(1 - z)^2$ expression fails to be a monomial and fails to be a unit in
  $\mathbb{F}_3[z^{\pm 1}]$ at $d = 3, t = 1$.
-/

public section

namespace Papers.arxiv_2106_02147

open LaurentPolynomial (C T invert)

/-! ### Backsolved one-variable Laurent polynomials in characteristic `d` -/

/-- The base one-variable Laurent polynomial `h = (1 - z^{1 - 2t})^{d - 2}` in `R[z^{±1}]`. -/
noncomputable def primeH (R : Type*) [CommRing R] (d : ℕ) (t : ℤ) : LaurentPolynomial R :=
  (1 - T (1 - 2 * t)) ^ (d - 2)

/-- Unfolding equation for `primeH`. -/
theorem primeH_def {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    primeH R d t = (1 - T (1 - 2 * t)) ^ (d - 2) := by
  rfl

/-- First backsolved Laurent polynomial `f₁ = (z^t + z^{1 - t}) h`. -/
noncomputable def primeF₁ (R : Type*) [CommRing R] (d : ℕ) (t : ℤ) : LaurentPolynomial R :=
  (T t + T (1 - t)) * primeH R d t

/-- Unfolding equation for `primeF₁`. -/
theorem primeF₁_def {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    primeF₁ R d t = (T t + T (1 - t)) * primeH R d t := by
  rfl

/-- Second backsolved Laurent polynomial `f₂ = z^w h`. -/
noncomputable def primeF₂ (R : Type*) [CommRing R] (d : ℕ) (t w : ℤ) : LaurentPolynomial R :=
  T w * primeH R d t

/-- Unfolding equation for `primeF₂`. -/
theorem primeF₂_def {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeF₂ R d t w = T w * primeH R d t := by
  rfl

/-- Third backsolved Laurent polynomial `f₃ = z^w (1 + z^{2t - 1}) h`. -/
noncomputable def primeF₃ (R : Type*) [CommRing R] (d : ℕ) (t w : ℤ) : LaurentPolynomial R :=
  T w * (1 + T (2 * t - 1)) * primeH R d t

/-- Unfolding equation for `primeF₃`. -/
theorem primeF₃_def {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeF₃ R d t w = T w * (1 + T (2 * t - 1)) * primeH R d t := by
  rfl

/-- Fourth backsolved Laurent polynomial `f₄ = z^{w + t} h`. -/
noncomputable def primeF₄ (R : Type*) [CommRing R] (d : ℕ) (t w : ℤ) : LaurentPolynomial R :=
  T (w + t) * primeH R d t

/-- Unfolding equation for `primeF₄`. -/
theorem primeF₄_def {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeF₄ R d t w = T (w + t) * primeH R d t := by
  rfl

/-- Fifth backsolved Laurent polynomial `f₅ = z^w (z^t + z^{1 - t}) h`. -/
noncomputable def primeF₅ (R : Type*) [CommRing R] (d : ℕ) (t w : ℤ) : LaurentPolynomial R :=
  T w * (T t + T (1 - t)) * primeH R d t

/-- Unfolding equation for `primeF₅`. -/
theorem primeF₅_def {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeF₅ R d t w = T w * (T t + T (1 - t)) * primeH R d t := by
  rfl

/-- Sixth backsolved Laurent polynomial `f₆ = h`. -/
noncomputable def primeF₆ (R : Type*) [CommRing R] (d : ℕ) (t : ℤ) : LaurentPolynomial R :=
  primeH R d t

/-- Unfolding equation for `primeF₆`. -/
theorem primeF₆_def {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    primeF₆ R d t = primeH R d t := by
  rfl

/-- Seventh backsolved Laurent polynomial `f₇ = z^{2t - 1}`. -/
noncomputable def primeF₇ (R : Type*) [CommRing R] (t : ℤ) : LaurentPolynomial R :=
  T (2 * t - 1)

/-- Unfolding equation for `primeF₇`. -/
theorem primeF₇_def {R : Type*} [CommRing R] (t : ℤ) :
    primeF₇ R t = T (2 * t - 1) := by
  rfl

/-! ### Frobenius identities, monomial verification, and erratum counterexample -/

private lemma charP_laurentPolynomial (R : Type*) [CommRing R] (d : ℕ) [CharP R d] :
    CharP (LaurentPolynomial R) d := by
  refine ⟨fun n ↦ ?_⟩
  rw [← CharP.cast_eq_zero_iff R d n, ← map_natCast (C (R := R))]
  exact ⟨fun h ↦ by simpa using congrArg (fun p : LaurentPolynomial R ↦ p.coeff 0) h,
    fun h ↦ by simp [h]⟩

private lemma neg_one_pow_prime_sub_two_neg {R : Type*} [CommRing R] (d : ℕ) (hd : d.Prime)
    [CharP R d] :
    -((-1 : LaurentPolynomial R) ^ (d - 2)) = 1 := by
  have : CharP (LaurentPolynomial R) d := charP_laurentPolynomial R d
  rcases hd.eq_two_or_odd with rfl | hodd
  · simp only [Nat.sub_self, pow_zero]
    have h2 : (2 : LaurentPolynomial R) = 0 := CharP.cast_eq_zero (LaurentPolynomial R) 2
    have h11 : (1 : LaurentPolynomial R) + 1 = 0 := by
      rw [one_add_one_eq_two]
      exact h2
    exact neg_eq_iff_add_eq_zero.mpr h11
  · have hodd_sub : Odd (d - 2) := by
      have h2le : 2 ≤ d := hd.two_le
      obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hodd
      exact ⟨k - 1, by omega⟩
    rw [hodd_sub.neg_one_pow, neg_neg]

/-- Frobenius additivity `(1 + f)^d = 1 + f^d` in `LaurentPolynomial R` of prime characteristic
`d`. -/
theorem laurent_one_add_pow_char {R : Type*} [CommRing R] (d : ℕ) (hd : d.Prime) [CharP R d]
    (f : LaurentPolynomial R) :
    (1 + f) ^ d = 1 + f ^ d := by
  have : Fact d.Prime := ⟨hd⟩
  have : CharP (LaurentPolynomial R) d := charP_laurentPolynomial R d
  rw [add_pow_char, one_pow]

/-- Frobenius subtraction identities `(1 - g)^d = 1 - g^d = 1 + (-g)^d` in `LaurentPolynomial R`
of prime characteristic `d`. -/
theorem laurent_one_sub_pow_char {R : Type*} [CommRing R] (d : ℕ) (hd : d.Prime) [CharP R d]
    (g : LaurentPolynomial R) :
    (1 - g) ^ d = 1 - g ^ d ∧ (1 - g) ^ d = 1 + (-g) ^ d := by
  have : Fact d.Prime := ⟨hd⟩
  have : CharP (LaurentPolynomial R) d := charP_laurentPolynomial R d
  refine ⟨?_, ?_⟩
  · rw [sub_pow_char, one_pow]
  · rw [sub_eq_add_neg, add_pow_char, one_pow]

/-- Over any commutative ring of prime characteristic `d`, the combination
`f₇ - z^{2t - 1} (1 - z^{1 - 2t})^2 f₆` collapses to the single monomial
`z^{2t - 1 + d(1 - 2t)}`. -/
theorem primeF_monomial_identity {R : Type*} [CommRing R] (d : ℕ) (hd : d.Prime) [CharP R d]
    (t : ℤ) :
    primeF₇ R t - T (2 * t - 1) * (1 - T (1 - 2 * t)) ^ 2 * primeF₆ R d t =
      T (2 * t - 1 + d * (1 - 2 * t)) := by
  have h2le : 2 ≤ d := hd.two_le
  have hpow : (1 - T (1 - 2 * t) : LaurentPolynomial R) ^ 2 *
      (1 - T (1 - 2 * t)) ^ (d - 2) = (1 - T (1 - 2 * t)) ^ d := by
    rw [← pow_add, show 2 + (d - 2) = d by omega]
  rw [primeF₇_def, primeF₆_def, primeH_def, mul_assoc, hpow,
    (laurent_one_sub_pow_char d hd (T (1 - 2 * t))).1, LaurentPolynomial.T_pow]
  calc (T (2 * t - 1) : LaurentPolynomial R) - T (2 * t - 1) * (1 - T (d * (1 - 2 * t)))
      = T (2 * t - 1) * T (d * (1 - 2 * t)) := by ring
    _ = T (2 * t - 1 + d * (1 - 2 * t)) := by rw [← LaurentPolynomial.T_add]

/-- Counterexample in `LaurentPolynomial (ZMod 3)` at `d = 3, t = 1` showing that replacing
`(1 - z^{1 - 2t})^2` by `(1 - z)^2` in `f₇ - z^{2t - 1} (1 - z^{1 - 2t})^2 f₆` yields an element
that is neither a monomial nor a unit. -/
theorem erratum_line204_counterexample :
    let u : LaurentPolynomial (ZMod 3) :=
      primeF₇ (ZMod 3) 1 - T (2 * 1 - 1) * (1 - T 1) ^ 2 * primeF₆ (ZMod 3) 3 1
    ¬ (∃ (r : ZMod 3) (n : ℤ), C r * T n = u) ∧ ¬ IsUnit u := by
  dsimp only
  have hu : primeF₇ (ZMod 3) 1 - T (2 * 1 - 1) * (1 - T 1) ^ 2 * primeF₆ (ZMod 3) 3 1 =
      1 + T 1 - T 3 := by
    rw [primeF₇_def, primeF₆_def, primeH_def, show (2 * 1 - 1 : ℤ) = 1 by decide,
      show (1 - 2 * 1 : ℤ) = -1 by decide, show (3 - 2 : ℕ) = 1 by decide, pow_one]
    have hmul : (T (1 : ℤ) : LaurentPolynomial (ZMod 3)) * (1 - T (-1)) = -(1 - T 1) := by
      rw [mul_sub, mul_one, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      ring
    have hcube : (1 - T (1 : ℤ) : LaurentPolynomial (ZMod 3)) ^ 3 = 1 - T 3 := by
      have h := (laurent_one_sub_pow_char (R := ZMod 3) 3 (by decide) (T 1)).1
      simpa [LaurentPolynomial.T_pow] using h
    calc (T (1 : ℤ) : LaurentPolynomial (ZMod 3)) - T 1 * (1 - T 1) ^ 2 * (1 - T (-1))
        = T 1 - (T 1 * (1 - T (-1))) * (1 - T 1) ^ 2 := by ring
      _ = T 1 - -(1 - T 1) * (1 - T 1) ^ 2 := by rw [hmul]
      _ = T 1 + (1 - T 1) ^ 3 := by ring
      _ = T 1 + (1 - T 3) := by rw [hcube]
      _ = 1 + T 1 - T 3 := by ring
  have hnot_monom : ¬ ∃ (r : ZMod 3) (n : ℤ),
      C r * T n = primeF₇ (ZMod 3) 1 - T (2 * 1 - 1) * (1 - T 1) ^ 2 * primeF₆ (ZMod 3) 3 1 := by
    rw [hu]
    rintro ⟨r, n, hrn⟩
    have hcoeff_single : ∀ k : ℤ, (C r * T n).coeff k = if n = k then r else 0 := by
      intro k
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    have h1 : ∀ k : ℤ, (1 : LaurentPolynomial (ZMod 3)).coeff k = if k = 0 then 1 else 0 := by
      intro k
      rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
      simp [eq_comm]
    have h0 := congrArg (fun p : LaurentPolynomial (ZMod 3) ↦ p.coeff 0) hrn
    have h1' := congrArg (fun p : LaurentPolynomial (ZMod 3) ↦ p.coeff 1) hrn
    rw [hcoeff_single] at h0 h1'
    simp [h1, LaurentPolynomial.T_apply] at h0 h1'
    by_cases hn0 : n = 0
    · subst hn0
      simp at h1'
    · simp [hn0] at h0
  refine ⟨hnot_monom, ?_⟩
  intro hunit
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨r, _, n, hrn⟩ := LaurentPolynomial.isUnit_iff.mp hunit
  exact hnot_monom ⟨r, n, hrn⟩

/-! ### Verification of the reduced three-equation and full six-equation systems -/

/-- Over any commutative ring of prime characteristic `d`, the backsolved polynomials
`(primeF₂, primeF₆, primeF₇)` satisfy `ReducedThreeEqs`. -/
theorem primeF_reducedThreeEqs {R : Type*} [CommRing R] (d : ℕ) (hd : d.Prime) [CharP R d]
    (t w : ℤ) :
    ReducedThreeEqs t (primeF₂ R d t w) (primeF₆ R d t) (primeF₇ R t) := by
  rw [reducedThreeEqs_iff, primeF₂_def, primeF₆_def, primeF₇_def]
  have h2le : 2 ≤ d := hd.two_le
  set g : LaurentPolynomial R := T (1 - 2 * t)
  set gInv : LaurentPolynomial R := T (2 * t - 1)
  have hg_mul : gInv * g = 1 := by
    simp only [gInv, g, ← LaurentPolynomial.T_add, show (2 * t - 1) + (1 - 2 * t) = 0 by ring,
      LaurentPolynomial.T_zero]
  have hinv_gInv : invert gInv = g := by
    simp only [gInv, g, LaurentPolynomial.invert_T, show -(2 * t - 1) = 1 - 2 * t by ring]
  have hinv_g : invert g = gInv := by
    simp only [gInv, g, LaurentPolynomial.invert_T, show -(1 - 2 * t) = 2 * t - 1 by ring]
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv_gInv, mul_comm, hg_mul]
  · rw [primeH_def]
    have h1sub : (1 - gInv : LaurentPolynomial R) = -gInv * (1 - g) := by
      calc (1 - gInv : LaurentPolynomial R) = gInv * g - gInv := by rw [hg_mul]
        _ = -gInv * (1 - g) := by ring
    have hinv_h : invert ((1 - g) ^ (d - 2)) =
        (-1) ^ (d - 2) * gInv ^ (d - 2) * (1 - g) ^ (d - 2) := by
      rw [map_pow, map_sub, map_one, hinv_g, h1sub]
      calc (-gInv * (1 - g)) ^ (d - 2)
          = ((-1 : LaurentPolynomial R) * gInv * (1 - g)) ^ (d - 2) := by ring
        _ = (-1) ^ (d - 2) * gInv ^ (d - 2) * (1 - g) ^ (d - 2) := by rw [mul_pow, mul_pow]
    have hpow_d : (1 - g) ^ 2 * (1 - g) ^ (d - 2) = (1 - g) ^ d := by
      rw [← pow_add, show 2 + (d - 2) = d by omega]
    have hcancel : gInv * g ^ d * gInv ^ (d - 2) = g := by
      have hg_d : g ^ d = g ^ (d - 1) * g := by rw [← pow_succ, show d - 1 + 1 = d by omega]
      have hgInv_d : gInv ^ (d - 2) * gInv = gInv ^ (d - 1) := by
        rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
      calc gInv * g ^ d * gInv ^ (d - 2)
          = (gInv ^ (d - 2) * gInv) * g ^ d := by ring
        _ = gInv ^ (d - 1) * (g ^ (d - 1) * g) := by rw [hgInv_d, hg_d]
        _ = (gInv * g) ^ (d - 1) * g := by rw [mul_pow]; ring
        _ = g := by rw [hg_mul, one_pow, one_mul]
    have hsign : -((-1 : LaurentPolynomial R) ^ (d - 2)) = 1 :=
      neg_one_pow_prime_sub_two_neg d hd
    have hfrob : (1 - g) ^ d = 1 - g ^ d := (laurent_one_sub_pow_char d hd g).1
    rw [hinv_gInv]
    calc gInv * (1 - g) ^ 2 * (invert ((1 - g) ^ (d - 2)) * (1 - g) ^ (d - 2))
        = gInv * ((1 - g) ^ 2 * (1 - g) ^ (d - 2)) * invert ((1 - g) ^ (d - 2)) := by ring
      _ = gInv * (1 - g ^ d) * invert ((1 - g) ^ (d - 2)) := by rw [hpow_d, hfrob]
      _ = gInv * invert ((1 - g) ^ (d - 2)) -
            gInv * g ^ d * invert ((1 - g) ^ (d - 2)) := by ring
      _ = gInv * invert ((1 - g) ^ (d - 2)) -
            gInv * g ^ d * ((-1) ^ (d - 2) * gInv ^ (d - 2) * (1 - g) ^ (d - 2)) := by
          rw [← hinv_h]
      _ = gInv * invert ((1 - g) ^ (d - 2)) +
            (-((-1 : LaurentPolynomial R) ^ (d - 2))) *
              (gInv * g ^ d * gInv ^ (d - 2)) * (1 - g) ^ (d - 2) := by ring
      _ = g * (1 - g) ^ (d - 2) + invert ((1 - g) ^ (d - 2)) * gInv := by
          rw [hsign, hcancel]; ring
  · rw [map_mul, LaurentPolynomial.invert_T]
    calc T (-w) * invert (primeH R d t) * (T w * primeH R d t)
        = (T (-w) * T w) * (invert (primeH R d t) * primeH R d t) := by ring
      _ = invert (primeH R d t) * primeH R d t := by
          rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]

/-- Over any commutative ring of prime characteristic `d`, the backsolved seven-tuple of Laurent
polynomials satisfies `AnsatzSixEqs`. -/
theorem primeF_ansatzSixEqs {R : Type*} [CommRing R] (d : ℕ) (hd : d.Prime) [CharP R d]
    (t w : ℤ) :
    AnsatzSixEqs (primeF₁ R d t) (primeF₂ R d t w) (primeF₃ R d t w)
      (primeF₄ R d t w) (primeF₅ R d t w) (primeF₆ R d t) (primeF₇ R t) := by
  have hf₁ : primeF₁ R d t = (T t + T (1 - t)) * primeF₆ R d t := by
    rw [primeF₁_def, primeF₆_def]
  have hf₃ : primeF₃ R d t w = (1 + T (2 * t - 1)) * primeF₂ R d t w := by
    rw [primeF₃_def, primeF₂_def]
    ring
  have hf₄ : primeF₄ R d t w = T t * primeF₂ R d t w := by
    rw [primeF₄_def, primeF₂_def, ← mul_assoc, ← LaurentPolynomial.T_add, add_comm]
  have hf₅ : primeF₅ R d t w = T (1 - t) * primeF₃ R d t w := by
    rw [primeF₅_def, primeF₃_def]
    calc T w * (T t + T (1 - t)) * primeH R d t
        = T w * (T (1 - t) * T (2 * t - 1) + T (1 - t)) * primeH R d t := by
            rw [← LaurentPolynomial.T_add, show (1 - t) + (2 * t - 1) = t by ring]
      _ = T (1 - t) * (T w * (1 + T (2 * t - 1)) * primeH R d t) := by ring
  exact (ansatzSixEqs_iff_reducedSixEqs hf₄ hf₅).mpr
    ((reducedSixEqs_iff_reducedThreeEqs hf₁ hf₃).mpr (primeF_reducedThreeEqs d hd t w))

/-! ### Explicit three-variable Laurent polynomials and group ring units -/

/-- The base three-variable Laurent polynomial `h = (1 - z^{1 - 2t})^{d - 2}` in
`R[x^{±1}, y^{±1}, z^{±1}]`. -/
noncomputable def primeH3 (R : Type*) [CommRing R] (d : ℕ) (t : ℤ) : LaurentPoly3 R :=
  (1 - lzPow (1 - 2 * t)) ^ (d - 2)

/-- Unfolding equation for `primeH3`. -/
theorem primeH3_def {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    primeH3 R d t = (1 - lzPow (1 - 2 * t)) ^ (d - 2) := by
  rfl

/-- Explicit first coset component `p = (1 + x)(1 + y)(z^t + z^{1 - t}) h` of the prime-family
unit. -/
noncomputable def primeP (R : Type*) [CommRing R] (d : ℕ) (t : ℤ) : LaurentPoly3 R :=
  (1 + lx) * (1 + ly) * (lzPow t + lzPow (1 - t)) * primeH3 R d t

/-- Unfolding equation for `primeP`. -/
theorem primeP_def {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    primeP R d t = (1 + lx) * (1 + ly) * (lzPow t + lzPow (1 - t)) * primeH3 R d t := by
  rfl

/-- Explicit second coset component
`q = z^w [(1 + x)(x⁻¹ + y⁻¹) + (1 + y⁻¹)(1 + z^{2t - 1})] h` of the prime-family unit. -/
noncomputable def primeQ (R : Type*) [CommRing R] (d : ℕ) (t w : ℤ) : LaurentPoly3 R :=
  lzPow w * ((1 + lx) * (lxInv + lyInv) + (1 + lyInv) * (1 + lzPow (2 * t - 1))) * primeH3 R d t

/-- Unfolding equation for `primeQ`. -/
theorem primeQ_def {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeQ R d t w =
      lzPow w * ((1 + lx) * (lxInv + lyInv) + (1 + lyInv) * (1 + lzPow (2 * t - 1))) *
        primeH3 R d t := by
  rfl

/-- Explicit third coset component
`r = z^w [(1 + y⁻¹)(x + y) z^t + (1 + x)(z^t + z^{1 - t})] h` of the prime-family unit. -/
noncomputable def primeR (R : Type*) [CommRing R] (d : ℕ) (t w : ℤ) : LaurentPoly3 R :=
  lzPow w * ((1 + lyInv) * (lx + ly) * lzPow t + (1 + lx) * (lzPow t + lzPow (1 - t))) *
    primeH3 R d t

/-- Unfolding equation for `primeR`. -/
theorem primeR_def {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeR R d t w =
      lzPow w * ((1 + lyInv) * (lx + ly) * lzPow t + (1 + lx) * (lzPow t + lzPow (1 - t))) *
        primeH3 R d t := by
  rfl

/-- Explicit fourth coset component `s = z^{2t - 1} + (4 + x + x⁻¹ + y + y⁻¹) h` of the
prime-family unit. -/
noncomputable def primeS (R : Type*) [CommRing R] (d : ℕ) (t : ℤ) : LaurentPoly3 R :=
  lzPow (2 * t - 1) + (4 + lx + lxInv + ly + lyInv) * primeH3 R d t

/-- Unfolding equation for `primeS`. -/
theorem primeS_def {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    primeS R d t = lzPow (2 * t - 1) + (4 + lx + lxInv + ly + lyInv) * primeH3 R d t := by
  rfl

/-- The explicit group ring element `p + qa + rb + sab ∈ R[P]` of the prime-characteristic
counterexample family. -/
noncomputable def primeUnit (R : Type*) [CommRing R] (d : ℕ) (t w : ℤ) : MonoidAlgebra R P :=
  quadElem (primeP R d t) (primeQ R d t w) (primeR R d t w) (primeS R d t)

/-- Unfolding equation for `primeUnit`. -/
theorem primeUnit_def {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeUnit R d t w =
      quadElem (primeP R d t) (primeQ R d t w) (primeR R d t w) (primeS R d t) := by
  rfl

/-- Embedding `primeH` into `LaurentPoly3 R` yields `primeH3`. -/
theorem embedZ_primeH {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    embedZ R (primeH R d t) = primeH3 R d t := by
  simp only [primeH_def, primeH3_def, map_pow, map_sub, map_one, embedZ_T]

/-- The explicit component `primeP` agrees with `ansatzP` applied to `primeF₁`. -/
theorem primeP_eq_ansatzP {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    primeP R d t = ansatzP (primeF₁ R d t) := by
  rw [primeP_def, ansatzP_def, primeF₁_def]
  simp only [map_mul, map_add, embedZ_T, embedZ_primeH]
  ring

/-- The explicit component `primeQ` agrees with `ansatzQ` applied to `primeF₂, primeF₃`. -/
theorem primeQ_eq_ansatzQ {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeQ R d t w = ansatzQ (primeF₂ R d t w) (primeF₃ R d t w) := by
  rw [primeQ_def, ansatzQ_def, primeF₂_def, primeF₃_def]
  simp only [map_mul, map_add, map_one, embedZ_T, embedZ_primeH]
  ring

/-- The explicit component `primeR` agrees with `ansatzR` applied to `primeF₄, primeF₅`. -/
theorem primeR_eq_ansatzR {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeR R d t w = ansatzR (primeF₄ R d t w) (primeF₅ R d t w) := by
  rw [primeR_def, ansatzR_def, primeF₄_def, primeF₅_def]
  simp only [map_mul, map_add, embedZ_T, embedZ_primeH, ← lzPow_add]
  ring

/-- The explicit component `primeS` agrees with `ansatzS` applied to `primeF₆, primeF₇`. -/
theorem primeS_eq_ansatzS {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    primeS R d t = ansatzS (primeF₆ R d t) (primeF₇ R t) := by
  rw [primeS_def, ansatzS_eq_four, primeF₆_def, primeF₇_def, embedZ_primeH, embedZ_T, add_comm]

/-- The explicit group ring element `primeUnit` coincides with `ansatzUnit` evaluated at the
backsolved one-variable Laurent polynomials `primeF₁, …, primeF₇`. -/
theorem primeUnit_eq_ansatzUnit {R : Type*} [CommRing R] (d : ℕ) (t w : ℤ) :
    primeUnit R d t w =
      ansatzUnit (primeF₁ R d t) (primeF₂ R d t w) (primeF₃ R d t w)
        (primeF₄ R d t w) (primeF₅ R d t w) (primeF₆ R d t) (primeF₇ R t) := by
  rw [primeUnit_def, ansatzUnit_def, primeP_eq_ansatzP, primeQ_eq_ansatzQ, primeR_eq_ansatzR,
    primeS_eq_ansatzS]

/-! ### Non-vanishing of `primeP` and `primeS` over integral domains -/

private lemma isDomain_laurentPolynomial_prime (K : Type*) [CommRing K] [IsDomain K] :
    IsDomain (LaurentPolynomial K) :=
  IsLocalization.Away.isDomain (LaurentPolynomial K) (Polynomial.X_ne_zero (R := K))

/-- Over an integral domain `K`, `primeH K d t` is nonzero for every `d : ℕ` and `t : ℤ`. -/
theorem primeH_ne_zero {K : Type*} [CommRing K] [IsDomain K] (d : ℕ) (t : ℤ) :
    primeH K d t ≠ 0 := by
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial_prime K
  rw [primeH_def]
  apply pow_ne_zero
  intro h
  have hc := congrArg (fun p : LaurentPolynomial K ↦ p.coeff 0) h
  have hne : 1 - 2 * t ≠ 0 := by omega
  have h1 : (1 : LaurentPolynomial K).coeff 0 = 1 := by
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    simp
  simp [h1, LaurentPolynomial.T_apply, hne] at hc

/-- Over an integral domain `K`, `primeF₁ K d t` is nonzero for every `d : ℕ` and `t : ℤ`. -/
theorem primeF₁_ne_zero {K : Type*} [CommRing K] [IsDomain K] (d : ℕ) (t : ℤ) :
    primeF₁ K d t ≠ 0 := by
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial_prime K
  rw [primeF₁_def]
  refine mul_ne_zero ?_ (primeH_ne_zero d t)
  intro h
  have hc := congrArg (fun p : LaurentPolynomial K ↦ p.coeff t) h
  have hne : 1 - t ≠ t := by omega
  simp [LaurentPolynomial.T_apply, hne] at hc

/-- The `(0, 0)`-slice of `primeP R d t` is `primeF₁ R d t`. -/
theorem coeffXY_primeP_zero_zero {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    coeffXY 0 0 (primeP R d t) = primeF₁ R d t := by
  rw [primeP_eq_ansatzP, ansatzP_def]
  have hexp : (1 + lx : LaurentPoly3 R) * (1 + ly) =
      monom3 0 0 0 1 + monom3 1 0 0 1 + monom3 0 1 0 1 + monom3 1 1 0 1 := by
    simp only [lx_def, ly_def, one_eq_monom3, add_mul, mul_add, monom3_mul, mul_one, add_zero,
      zero_add]
    ring
  rw [hexp]
  simp only [add_mul, map_add, coeffXY_monom3_mul_embedZ]
  simp

/-- The `(1, 0)`-slice of `primeS R d t` is `primeH R d t`. -/
theorem coeffXY_primeS_one_zero {R : Type*} [CommRing R] (d : ℕ) (t : ℤ) :
    coeffXY 1 0 (primeS R d t) = primeH R d t := by
  rw [primeS_eq_ansatzS, ansatzS_eq_four, primeF₆_def]
  have h4 : (4 : LaurentPoly3 R) = monom3 0 0 0 4 := by
    have h1 : (1 : LaurentPoly3 R) = monom3 0 0 0 1 := one_eq_monom3
    calc (4 : LaurentPoly3 R) = 1 + 1 + 1 + 1 := by ring
      _ = monom3 0 0 0 1 + monom3 0 0 0 1 + monom3 0 0 0 1 + monom3 0 0 0 1 := by rw [h1]
      _ = monom3 0 0 0 4 := by simp only [monom3_add]; norm_num
  rw [h4, lx_def, lxInv_def, ly_def, lyInv_def]
  simp only [add_mul, map_add, coeffXY_monom3_mul_embedZ, coeffXY_embedZ]
  simp

/-- Over an integral domain `K`, `primeP K d t` is nonzero for every `d : ℕ` and `t : ℤ`. -/
theorem primeP_ne_zero {K : Type*} [CommRing K] [IsDomain K] (d : ℕ) (t : ℤ) :
    primeP K d t ≠ 0 := by
  intro h
  have hc : coeffXY 0 0 (primeP K d t) = 0 := by rw [h, map_zero]
  rw [coeffXY_primeP_zero_zero] at hc
  exact primeF₁_ne_zero d t hc

/-- Over an integral domain `K`, `primeS K d t` is nonzero for every `d : ℕ` and `t : ℤ`. -/
theorem primeS_ne_zero {K : Type*} [CommRing K] [IsDomain K] (d : ℕ) (t : ℤ) :
    primeS K d t ≠ 0 := by
  intro h
  have hc : coeffXY 1 0 (primeS K d t) = 0 := by rw [h, map_zero]
  rw [coeffXY_primeS_one_zero] at hc
  exact primeH_ne_zero d t hc

/-! ### Prime-characteristic counterexamples to Kaplansky's unit conjecture -/

/-- Over any integral domain `K` of prime characteristic `d`, `primeUnit K d t w` is a non-trivial
unit in the group ring `K[P]` for every pair of integers `t, w`. -/
theorem murray_charP_counterexample {K : Type*} [CommRing K] [IsDomain K]
    (d : ℕ) (hd : d.Prime) [CharP K d] (t w : ℤ) :
    IsUnit (primeUnit K d t w) ∧ ¬ IsTrivialUnit (primeUnit K d t w) := by
  refine ⟨?_, ?_⟩
  · rw [primeUnit_eq_ansatzUnit]
    exact isUnit_ansatzUnit_of_six_eqs (primeF_ansatzSixEqs d hd t w)
  · rw [primeUnit_def]
    exact not_isTrivialUnit_quadElem (primeP_ne_zero d t) (primeS_ne_zero d t)

/-- For every prime `d` and integers `t, w`, `primeUnit (ZMod d) d t w` is a non-trivial unit in
the group ring `𝔽_d[P]`. -/
theorem murray_prime_counterexample (d : ℕ) (hd : d.Prime) (t w : ℤ) :
    IsUnit (primeUnit (ZMod d) d t w) ∧ ¬ IsTrivialUnit (primeUnit (ZMod d) d t w) := by
  have : Fact d.Prime := ⟨hd⟩
  exact murray_charP_counterexample d hd t w

/-- Kaplansky's unit conjecture fails for `K = ZMod d` and `G = P` for every prime `d`. -/
theorem not_unitConjecture_zmod_prime (d : ℕ) (hd : d.Prime) :
    ¬ UnitConjecture (ZMod d) P := by
  intro h
  have hunit := murray_prime_counterexample d hd 0 0
  exact hunit.2 (h _ hunit.1)

/-- Kaplansky's unit conjecture fails for every field `K` of prime characteristic `d` and
`G = P`. -/
theorem not_unitConjecture_charP_field {K : Type*} [Field K] (d : ℕ) (hd : d.Prime) [CharP K d] :
    ¬ UnitConjecture K P := by
  intro h
  have hunit := murray_charP_counterexample (K := K) d hd 0 0
  exact hunit.2 (h _ hunit.1)

end Papers.arxiv_2106_02147

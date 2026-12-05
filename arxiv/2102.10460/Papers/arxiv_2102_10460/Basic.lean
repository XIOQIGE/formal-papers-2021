module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of Matrices into Potent and Square-Zero Matrices", arXiv:2102.10460v1,
   https://arxiv.org/abs/2102.10460v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Potent Elements, Square-Zero Elements, and Lifting Lemmas

Foundational definitions and lifting lemmas for the decomposition of square matrices over finite
commutative rings whose Jacobson radical has square zero into a potent matrix and a square-zero
matrix, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.10460».IsMPotent`, `Papers.«arxiv-2102.10460».IsPotent`,
  `Papers.«arxiv-2102.10460».IsSquareZero`, `Papers.«arxiv-2102.10460».IsPotentAddSquareZero`:
  $m$-potent, potent, square-zero, and potent-plus-square-zero predicates with `_def`, `_iff`,
  homomorphism, equivalence, unit-conjugacy, binary-product, and finite indexed-product APIs.
* `Papers.«arxiv-2102.10460».exists_pow_eq_one_of_isUnit_of_finite`,
  `Papers.«arxiv-2102.10460».exists_pow_eq_one_of_isUnit_matrix`,
  `Papers.«arxiv-2102.10460».exists_pow_eq_one_of_isUnit_matrix_fin`:
  periodicity of units in finite monoids and invertible matrices over finite commutative rings.
* `Papers.«arxiv-2102.10460».exists_isIdempotentElem_mk_eq_of_isNilpotent`:
  lifting idempotents modulo a nilpotent two-sided ideal.
* `Papers.«arxiv-2102.10460».exists_isSquareZero_mk_eq_of_isVonNeumannRegularElem`:
  lifting von Neumann regular square-zero elements modulo a nilpotent two-sided ideal.
* `Papers.«arxiv-2102.10460».exists_prime_pow_mul_eq_idem_of_finite`,
  `Papers.«arxiv-2102.10460».exists_prime_pow_mul_eq_idem_fin_of_finite`:
  lifting corner-periodic matrices modulo the Jacobson radical over finite commutative local rings
  whose maximal ideal has square zero, together with counterexamples
  `Papers.«arxiv-2102.10460».not_exists_prime_pow_eq_of_tsze_rat` and
  `Papers.«arxiv-2102.10460».not_isUnit_compress_zero_zmod_two`.
* `Papers.«arxiv-2102.10460».exists_isPotent_mk_eq_of_pow_eq_bot`,
  `Papers.«arxiv-2102.10460».exists_isPotent_mk_eq_of_isNilpotent`:
  lifting potent elements modulo a nilpotent two-sided ideal in a finite ring.

## Source correspondence

In `main.tex` (arXiv:2102.10460v1):

* Section 1 (line 70): `IsMPotent`, `IsPotent`, `IsSquareZero`, `IsPotentAddSquareZero`.
* Lemma 2.1 (lines 88–93): `exists_pow_eq_one_of_isUnit_matrix`,
  `exists_pow_eq_one_of_isUnit_matrix_fin`.
* Lemma 2.3 (lines 197–199):
  `exists_isIdempotentElem_mk_eq_of_isNilpotent`.
* Lemma 2.4 (lines 203–209):
  `exists_isSquareZero_mk_eq_of_isVonNeumannRegularElem`.
* Lemma 2.5 (lines 213–219):
  `exists_prime_pow_mul_eq_idem_of_finite`, `exists_prime_pow_mul_eq_idem_fin_of_finite`.
* Proposition 2.10 (lines 445–472):
  `exists_isPotent_mk_eq_of_pow_eq_bot`, `exists_isPotent_mk_eq_of_isNilpotent`.

## Formalization notes

* In Lemma 2.5 (line 213), the statement omits finiteness (or positive
  residue characteristic) of the local ring $R$, although line 217 of the proof asserts that $R/M$
  is a finite field of prime characteristic $p$; over $R = \mathbb{Q} \oplus \mathbb{Q}$
  (`TrivSqZeroExt ℚ ℚ`) with $M^2 = 0$, $P = 1 + \varepsilon$ satisfies all stated hypotheses for
  $k = 2$ and $E = 1$, yet $P^{(k-1)p} \neq E$ for every prime $p$
  (`not_exists_prime_pow_eq_of_tsze_rat`). Additionally, the conclusion that $P$ is invertible in
  $ESE$ requires $k \ge 2$ (as for $k = 1$, $E = 1$, $P = 0$ over $\mathbb{F}_2$,
  $\overline{P}^{k-1} = \overline{E}$ holds trivially while $P = 0$ is not a unit; see
  `not_isUnit_compress_zero_zmod_two`).
-/

@[expose] public section

namespace Papers.arxiv_2102_10460

/-! ### Core definitions and API -/

section PotentDefinitions

variable {M : Type*} [Monoid M]

/-- An element `y` of a monoid `M` is *`m`-potent* if `2 ≤ m` and `y ^ m = y`. -/
def IsMPotent (m : ℕ) (y : M) : Prop :=
  2 ≤ m ∧ y ^ m = y

/-- Definitional expansion of `IsMPotent`. -/
theorem isMPotent_def (m : ℕ) (y : M) : IsMPotent m y = (2 ≤ m ∧ y ^ m = y) :=
  rfl

/-- Characterization of `IsMPotent`. -/
@[grind =]
theorem isMPotent_iff {m : ℕ} {y : M} : IsMPotent m y ↔ 2 ≤ m ∧ y ^ m = y :=
  Iff.rfl

/-- An `m`-potent element has exponent `2 ≤ m`. -/
theorem IsMPotent.two_le {m : ℕ} {y : M} (h : IsMPotent m y) : 2 ≤ m :=
  h.1

/-- An `m`-potent element satisfies `y ^ m = y`. -/
theorem IsMPotent.pow_eq {m : ℕ} {y : M} (h : IsMPotent m y) : y ^ m = y :=
  h.2

/-- If `y` is `m`-potent, then `y ^ (m - 1)` is idempotent. -/
theorem IsMPotent.isIdempotentElem_pow_sub_one {m : ℕ} {y : M} (h : IsMPotent m y) :
    IsIdempotentElem (y ^ (m - 1)) := by
  have hm : 2 ≤ m := h.two_le
  rw [IsIdempotentElem, ← pow_add]
  have hadd : (m - 1) + (m - 1) = m + (m - 2) := by omega
  rw [hadd, pow_add, h.pow_eq, ← pow_succ']
  have hsucc : (m - 2) + 1 = m - 1 := by omega
  rw [hsucc]

/-- If `y` is `m`-potent, then `y * y ^ (m - 1) = y`. -/
theorem IsMPotent.mul_pow_sub_one {m : ℕ} {y : M} (h : IsMPotent m y) :
    y * y ^ (m - 1) = y := by
  have hm : 2 ≤ m := h.two_le
  rw [← pow_succ']
  have hsucc : (m - 1) + 1 = m := by omega
  rw [hsucc, h.pow_eq]

/-- If `y` is `m`-potent, then `y ^ (m - 1) * y = y`. -/
theorem IsMPotent.pow_sub_one_mul {m : ℕ} {y : M} (h : IsMPotent m y) :
    y ^ (m - 1) * y = y := by
  have hm : 2 ≤ m := h.two_le
  rw [← pow_succ]
  have hsucc : (m - 1) + 1 = m := by omega
  rw [hsucc, h.pow_eq]

/-- Iterating an `m`-potent element preserves `y ^ (1 + d * (m - 1)) = y` for every `d : ℕ`. -/
theorem IsMPotent.pow_one_add_mul_sub_one {m : ℕ} {y : M} (h : IsMPotent m y) (d : ℕ) :
    y ^ (1 + d * (m - 1)) = y := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, ← add_assoc, pow_add, ih, h.mul_pow_sub_one]

/-- If `y` is `m`-potent and `d ≥ 1`, then `y` is `(1 + d * (m - 1))`-potent. -/
theorem IsMPotent.one_add_mul_sub_one {m : ℕ} {y : M} (h : IsMPotent m y) {d : ℕ} (hd : 1 ≤ d) :
    IsMPotent (1 + d * (m - 1)) y := by
  have h2m : 2 ≤ m := h.two_le
  have hm : 1 ≤ m - 1 := by omega
  have hmul : 1 ≤ d * (m - 1) := Nat.mul_pos hd hm
  exact ⟨Nat.add_le_add_left hmul 1, h.pow_one_add_mul_sub_one d⟩

/-- Every idempotent element is `2`-potent. -/
theorem isMPotent_two_of_isIdempotentElem {e : M} (he : IsIdempotentElem e) :
    IsMPotent 2 e :=
  ⟨le_rfl, by rw [pow_two, he.eq]⟩

/-- The identity `1` is `m`-potent for every `m ≥ 2`. -/
theorem isMPotent_one {m : ℕ} (hm : 2 ≤ m) : IsMPotent m (1 : M) :=
  ⟨hm, one_pow m⟩

/-- An element `y` of a monoid `M` is *potent* if it is `m`-potent for some `m ≥ 2`. -/
def IsPotent (y : M) : Prop :=
  ∃ m : ℕ, IsMPotent m y

/-- Definitional expansion of `IsPotent`. -/
theorem isPotent_def (y : M) : IsPotent y = (∃ m : ℕ, IsMPotent m y) :=
  rfl

/-- Characterization of `IsPotent`. -/
theorem isPotent_iff {y : M} : IsPotent y ↔ ∃ m : ℕ, IsMPotent m y :=
  Iff.rfl

/-- Explicit exponent characterization of `IsPotent`. -/
theorem isPotent_iff_exists_pow_eq {y : M} : IsPotent y ↔ ∃ m : ℕ, 2 ≤ m ∧ y ^ m = y :=
  Iff.rfl

/-- An `m`-potent element is potent. -/
theorem IsMPotent.isPotent {m : ℕ} {y : M} (h : IsMPotent m y) : IsPotent y :=
  ⟨m, h⟩

/-- Every idempotent element is potent. -/
theorem isPotent_of_isIdempotentElem {e : M} (he : IsIdempotentElem e) : IsPotent e :=
  (isMPotent_two_of_isIdempotentElem he).isPotent

/-- The identity `1` is potent. -/
theorem isPotent_one : IsPotent (1 : M) :=
  (isMPotent_one le_rfl).isPotent

end PotentDefinitions

section MonoidWithZeroPotent

variable {M : Type*} [MonoidWithZero M]

/-- The zero element `0` is `m`-potent for every `m ≥ 2`. -/
theorem isMPotent_zero {m : ℕ} (hm : 2 ≤ m) : IsMPotent m (0 : M) :=
  ⟨hm, zero_pow (by omega)⟩

/-- The zero element `0` is potent. -/
theorem isPotent_zero : IsPotent (0 : M) :=
  (isMPotent_zero le_rfl).isPotent

/-- An element `x` in a monoid with zero is *square-zero* if `x ^ 2 = 0`. -/
def IsSquareZero (x : M) : Prop :=
  x ^ 2 = 0

/-- Definitional expansion of `IsSquareZero`. -/
theorem isSquareZero_def (x : M) : IsSquareZero x = (x ^ 2 = 0) :=
  rfl

/-- Characterization of `IsSquareZero`. -/
@[grind =]
theorem isSquareZero_iff {x : M} : IsSquareZero x ↔ x ^ 2 = 0 :=
  Iff.rfl

/-- Characterization of `IsSquareZero` via self-multiplication `x * x = 0`. -/
theorem isSquareZero_iff_mul_self_eq_zero {x : M} : IsSquareZero x ↔ x * x = 0 := by
  rw [isSquareZero_iff, pow_two]

/-- A square-zero element satisfies `x ^ 2 = 0`. -/
theorem IsSquareZero.eq {x : M} (hx : IsSquareZero x) : x ^ 2 = 0 :=
  hx

/-- A square-zero element satisfies `x * x = 0`. -/
theorem IsSquareZero.mul_self {x : M} (hx : IsSquareZero x) : x * x = 0 :=
  isSquareZero_iff_mul_self_eq_zero.mp hx

/-- Every square-zero element is nilpotent. -/
theorem IsSquareZero.isNilpotent {x : M} (hx : IsSquareZero x) : IsNilpotent x :=
  ⟨2, hx⟩

/-- `0` is square-zero. -/
theorem isSquareZero_zero : IsSquareZero (0 : M) :=
  zero_pow (by decide)

end MonoidWithZeroPotent

section RingSquareZero

variable {R : Type*} [Ring R]

/-- Negation preserves square-zero elements. -/
theorem IsSquareZero.neg {x : R} (hx : IsSquareZero x) : IsSquareZero (-x) := by
  rw [isSquareZero_iff, neg_sq]
  exact hx

/-- Negation preserves and reflects square-zero elements. -/
@[simp]
theorem isSquareZero_neg_iff {x : R} : IsSquareZero (-x) ↔ IsSquareZero x :=
  ⟨fun h ↦ by simpa using h.neg, IsSquareZero.neg⟩

end RingSquareZero

section PotentAddSquareZeroDef

variable {R : Type*} [Semiring R]

/-- An element `a` of a semiring `R` is *potent plus square-zero* if `a = p + n` for a potent
element `p` and a square-zero element `n`. -/
def IsPotentAddSquareZero (a : R) : Prop :=
  ∃ p n : R, IsPotent p ∧ IsSquareZero n ∧ a = p + n

/-- Definitional expansion of `IsPotentAddSquareZero`. -/
theorem isPotentAddSquareZero_def (a : R) :
    IsPotentAddSquareZero a = (∃ p n : R, IsPotent p ∧ IsSquareZero n ∧ a = p + n) :=
  rfl

/-- Characterization of `IsPotentAddSquareZero`. -/
@[grind =]
theorem isPotentAddSquareZero_iff {a : R} :
    IsPotentAddSquareZero a ↔ ∃ p n : R, IsPotent p ∧ IsSquareZero n ∧ a = p + n :=
  Iff.rfl

/-- Every potent element is potent plus square-zero (`p = p + 0`). -/
theorem IsPotent.isPotentAddSquareZero {p : R} (hp : IsPotent p) : IsPotentAddSquareZero p :=
  ⟨p, 0, hp, isSquareZero_zero, (add_zero p).symm⟩

/-- Every square-zero element is potent plus square-zero (`n = 0 + n`). -/
theorem IsSquareZero.isPotentAddSquareZero {n : R} (hn : IsSquareZero n) :
    IsPotentAddSquareZero n :=
  ⟨0, n, isPotent_zero, hn, (zero_add n).symm⟩

/-- Every idempotent element is potent plus square-zero. -/
theorem isPotentAddSquareZero_of_isIdempotentElem {e : R} (he : IsIdempotentElem e) :
    IsPotentAddSquareZero e :=
  (isPotent_of_isIdempotentElem he).isPotentAddSquareZero

/-- `0` is potent plus square-zero. -/
theorem isPotentAddSquareZero_zero : IsPotentAddSquareZero (0 : R) :=
  isPotent_zero.isPotentAddSquareZero

/-- `1` is potent plus square-zero. -/
theorem isPotentAddSquareZero_one : IsPotentAddSquareZero (1 : R) :=
  isPotent_one.isPotentAddSquareZero

end PotentAddSquareZeroDef

section HomEquivConj

/-- Monoid homomorphisms preserve `m`-potent elements. -/
theorem IsMPotent.map {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {m : ℕ} {y : M} (hy : IsMPotent m y) :
    IsMPotent m (f y) :=
  ⟨hy.two_le, by rw [← map_pow, hy.pow_eq]⟩

/-- Monoid homomorphisms preserve potent elements. -/
theorem IsPotent.map {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {y : M} (hy : IsPotent y) : IsPotent (f y) :=
  let ⟨m, hm⟩ := hy
  ⟨m, hm.map f⟩

/-- Multiplicative equivalences preserve and reflect `m`-potent elements. -/
@[simp]
theorem mulEquiv_isMPotent_iff {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N)
    {m : ℕ} {y : M} : IsMPotent m (e y) ↔ IsMPotent m y :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

/-- Multiplicative equivalences preserve and reflect potent elements. -/
@[simp]
theorem mulEquiv_isPotent_iff {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N)
    {y : M} : IsPotent (e y) ↔ IsPotent y :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

/-- Ring equivalences preserve and reflect `m`-potent elements. -/
@[simp]
theorem ringEquiv_isMPotent_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    {m : ℕ} {y : R} : IsMPotent m (e y) ↔ IsMPotent m y :=
  mulEquiv_isMPotent_iff e.toMulEquiv

/-- Ring equivalences preserve and reflect potent elements. -/
@[simp]
theorem ringEquiv_isPotent_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    {y : R} : IsPotent (e y) ↔ IsPotent y :=
  mulEquiv_isPotent_iff e.toMulEquiv

private def unitConjMulEquiv {M : Type*} [Monoid M] (u : Mˣ) : M ≃* M where
  toFun x := (u : M) * x * (u⁻¹ : Mˣ)
  invFun x := (u⁻¹ : Mˣ) * x * (u : M)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]

/-- Unit conjugation preserves `m`-potent elements. -/
theorem IsMPotent.conj_unit {M : Type*} [Monoid M] {m : ℕ} {y : M} (hy : IsMPotent m y)
    (u : Mˣ) : IsMPotent m ((u : M) * y * (u⁻¹ : Mˣ)) :=
  hy.map (unitConjMulEquiv u)

/-- Unit conjugation preserves and reflects `m`-potent elements. -/
@[simp]
theorem isMPotent_conj_unit_iff {M : Type*} [Monoid M] {m : ℕ} {y : M} (u : Mˣ) :
    IsMPotent m ((u : M) * y * (u⁻¹ : Mˣ)) ↔ IsMPotent m y :=
  mulEquiv_isMPotent_iff (unitConjMulEquiv u)

/-- Unit conjugation preserves potent elements. -/
theorem IsPotent.conj_unit {M : Type*} [Monoid M] {y : M} (hy : IsPotent y) (u : Mˣ) :
    IsPotent ((u : M) * y * (u⁻¹ : Mˣ)) :=
  hy.map (unitConjMulEquiv u)

/-- Unit conjugation preserves and reflects potent elements. -/
@[simp]
theorem isPotent_conj_unit_iff {M : Type*} [Monoid M] {y : M} (u : Mˣ) :
    IsPotent ((u : M) * y * (u⁻¹ : Mˣ)) ↔ IsPotent y :=
  mulEquiv_isPotent_iff (unitConjMulEquiv u)

/-- Monoid-with-zero homomorphisms preserve square-zero elements. -/
theorem IsSquareZero.map {M N F : Type*} [MonoidWithZero M] [MonoidWithZero N] [FunLike F M N]
    [MonoidWithZeroHomClass F M N] (f : F) {x : M} (hx : IsSquareZero x) :
    IsSquareZero (f x) := by
  rw [isSquareZero_iff, ← map_pow, hx.eq, map_zero]

/-- Ring equivalences preserve and reflect square-zero elements. -/
@[simp]
theorem ringEquiv_isSquareZero_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    {x : R} : IsSquareZero (e x) ↔ IsSquareZero x :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

/-- Unit conjugation preserves square-zero elements. -/
theorem IsSquareZero.conj_unit {M : Type*} [MonoidWithZero M] {x : M} (hx : IsSquareZero x)
    (u : Mˣ) : IsSquareZero ((u : M) * x * (u⁻¹ : Mˣ)) := by
  rw [isSquareZero_iff_mul_self_eq_zero]
  calc
    ((u : M) * x * (u⁻¹ : Mˣ)) * ((u : M) * x * (u⁻¹ : Mˣ))
        = (u : M) * x * ((u⁻¹ : Mˣ) * (u : M)) * x * (u⁻¹ : Mˣ) := by simp only [mul_assoc]
    _ = (u : M) * (x * x) * (u⁻¹ : Mˣ) := by simp [mul_assoc]
    _ = 0 := by rw [hx.mul_self, mul_zero, zero_mul]

/-- Unit conjugation preserves and reflects square-zero elements. -/
@[simp]
theorem isSquareZero_conj_unit_iff {M : Type*} [MonoidWithZero M] {x : M} (u : Mˣ) :
    IsSquareZero ((u : M) * x * (u⁻¹ : Mˣ)) ↔ IsSquareZero x :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj_unit u⁻¹, fun h ↦ h.conj_unit u⟩

/-- Ring homomorphisms preserve `IsPotentAddSquareZero`. -/
theorem IsPotentAddSquareZero.map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {a : R} (ha : IsPotentAddSquareZero a) : IsPotentAddSquareZero (f a) := by
  rcases ha with ⟨p, n, hp, hn, rfl⟩
  exact ⟨f p, f n, hp.map f, hn.map f, map_add f p n⟩

/-- Ring equivalences preserve and reflect `IsPotentAddSquareZero`. -/
@[simp]
theorem ringEquiv_isPotentAddSquareZero_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) {a : R} : IsPotentAddSquareZero (e a) ↔ IsPotentAddSquareZero a :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

/-- Unit conjugation preserves `IsPotentAddSquareZero`. -/
theorem IsPotentAddSquareZero.conj_unit {R : Type*} [Semiring R] {a : R}
    (ha : IsPotentAddSquareZero a) (u : Rˣ) :
    IsPotentAddSquareZero ((u : R) * a * (u⁻¹ : Rˣ)) := by
  rcases ha with ⟨p, n, hp, hn, rfl⟩
  refine ⟨(u : R) * p * (u⁻¹ : Rˣ), (u : R) * n * (u⁻¹ : Rˣ), hp.conj_unit u, hn.conj_unit u, ?_⟩
  rw [mul_add, add_mul]

/-- Unit conjugation preserves and reflects `IsPotentAddSquareZero`. -/
@[simp]
theorem isPotentAddSquareZero_conj_unit_iff {R : Type*} [Semiring R] {a : R} (u : Rˣ) :
    IsPotentAddSquareZero ((u : R) * a * (u⁻¹ : Rˣ)) ↔ IsPotentAddSquareZero a :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj_unit u⁻¹, fun h ↦ h.conj_unit u⟩

end HomEquivConj

section ProductAndPi

/-- A pair `(y₁, y₂)` in `M₁ × M₂` is `m`-potent iff both components are `m`-potent. -/
@[simp]
theorem isMPotent_prod_iff {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] {m : ℕ} {y : M₁ × M₂} :
    IsMPotent m y ↔ IsMPotent m y.1 ∧ IsMPotent m y.2 := by
  simp only [isMPotent_iff, Prod.ext_iff, Prod.pow_fst, Prod.pow_snd]
  tauto

/-- A pair `(y₁, y₂)` in `M₁ × M₂` is potent iff both components are potent. -/
@[simp]
theorem isPotent_prod_iff {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] {y : M₁ × M₂} :
    IsPotent y ↔ IsPotent y.1 ∧ IsPotent y.2 := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨⟨m, (isMPotent_prod_iff.mp hm).1⟩, ⟨m, (isMPotent_prod_iff.mp hm).2⟩⟩
  · rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
    have hm1 : 2 ≤ m₁ := hm₁.two_le
    have hm2 : 2 ≤ m₂ := hm₂.two_le
    let k := 1 + (m₁ - 1) * (m₂ - 1)
    have hk : 2 ≤ k := by
      have hprod : 1 ≤ (m₁ - 1) * (m₂ - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    refine ⟨k, hk, Prod.ext ?_ ?_⟩
    · simpa [k, mul_comm (m₁ - 1) (m₂ - 1)] using hm₁.pow_one_add_mul_sub_one (m₂ - 1)
    · simpa [k] using hm₂.pow_one_add_mul_sub_one (m₁ - 1)

/-- A dependent tuple `y : ∀ i, M i` is `m`-potent if `2 ≤ m` and every component satisfies
`y i ^ m = y i`. -/
theorem isMPotent_pi {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] {m : ℕ} (hm : 2 ≤ m)
    {y : ∀ i, M i} (hy : ∀ i, y i ^ m = y i) : IsMPotent m y :=
  ⟨hm, funext hy⟩

/-- Over a nonempty index type, `y : ∀ i, M i` is `m`-potent iff every component is `m`-potent. -/
@[simp]
theorem isMPotent_pi_iff {ι : Type*} [Nonempty ι] {M : ι → Type*} [∀ i, Monoid (M i)] {m : ℕ}
    {y : ∀ i, M i} : IsMPotent m y ↔ ∀ i, IsMPotent m (y i) :=
  ⟨fun hy i ↦ ⟨hy.two_le, congrFun hy.pow_eq i⟩,
    fun hy ↦ ⟨(hy (Classical.arbitrary ι)).two_le, funext fun i ↦ (hy i).pow_eq⟩⟩

/-- A finite indexed product of potent elements is potent, taking exponent
`1 + ∏ i, (m i - 1)`. -/
theorem IsPotent.pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, Monoid (M i)]
    {y : ∀ i, M i} (hy : ∀ i, IsPotent (y i)) : IsPotent y := by
  classical
  have _ := Fintype.ofFinite ι
  choose m hm using hy
  let P := ∏ i : ι, (m i - 1)
  have hP : 1 ≤ P := Finset.one_le_prod fun i _ ↦ by have := (hm i).two_le; omega
  refine ⟨1 + P, Nat.add_le_add_left hP 1, funext fun i ↦ ?_⟩
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun j ↦ m j - 1) (Finset.mem_univ i)
  change P = (m i - 1) * d at hd
  rw [Pi.pow_apply, hd, mul_comm]
  exact (hm i).pow_one_add_mul_sub_one d

/-- Over a finite index type, `y : ∀ i, M i` is potent iff every component is potent. -/
@[simp]
theorem isPotent_pi_iff {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, Monoid (M i)]
    {y : ∀ i, M i} : IsPotent y ↔ ∀ i, IsPotent (y i) :=
  ⟨fun ⟨m, hm⟩ i ↦ ⟨m, hm.two_le, congrFun hm.pow_eq i⟩, IsPotent.pi⟩

/-- A pair `(x₁, x₂)` in `M₁ × M₂` is square-zero iff both components are square-zero. -/
@[simp]
theorem isSquareZero_prod_iff {M₁ M₂ : Type*} [MonoidWithZero M₁] [MonoidWithZero M₂]
    {x : M₁ × M₂} : IsSquareZero x ↔ IsSquareZero x.1 ∧ IsSquareZero x.2 := by
  simp only [isSquareZero_iff, Prod.ext_iff, Prod.pow_fst, Prod.pow_snd, Prod.fst_zero,
    Prod.snd_zero]

/-- A tuple `x : ∀ i, M i` is square-zero iff every component is square-zero. -/
@[simp]
theorem isSquareZero_pi_iff {ι : Type*} {M : ι → Type*} [∀ i, MonoidWithZero (M i)]
    {x : ∀ i, M i} : IsSquareZero x ↔ ∀ i, IsSquareZero (x i) := by
  simp only [isSquareZero_iff, funext_iff, Pi.pow_apply, Pi.zero_apply]

/-- A pair `(a₁, a₂)` in `R₁ × R₂` is potent plus square-zero iff both components are. -/
@[simp]
theorem isPotentAddSquareZero_prod_iff {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {a : R₁ × R₂} :
    IsPotentAddSquareZero a ↔ IsPotentAddSquareZero a.1 ∧ IsPotentAddSquareZero a.2 := by
  constructor
  · rintro ⟨p, n, hp, hn, ha⟩
    have hp' := isPotent_prod_iff.mp hp
    have hn' := isSquareZero_prod_iff.mp hn
    exact ⟨⟨p.1, n.1, hp'.1, hn'.1, congrArg Prod.fst ha⟩,
      ⟨p.2, n.2, hp'.2, hn'.2, congrArg Prod.snd ha⟩⟩
  · rintro ⟨⟨p₁, n₁, hp₁, hn₁, ha₁⟩, ⟨p₂, n₂, hp₂, hn₂, ha₂⟩⟩
    exact ⟨(p₁, p₂), (n₁, n₂), isPotent_prod_iff.mpr ⟨hp₁, hp₂⟩,
      isSquareZero_prod_iff.mpr ⟨hn₁, hn₂⟩, Prod.ext ha₁ ha₂⟩

/-- Over a finite index type, `a : ∀ i, R i` is potent plus square-zero iff every component
`a i` is potent plus square-zero. -/
@[simp]
theorem isPotentAddSquareZero_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] {a : ∀ i, R i} :
    IsPotentAddSquareZero a ↔ ∀ i, IsPotentAddSquareZero (a i) := by
  classical
  constructor
  · rintro ⟨p, n, hp, hn, ha⟩ i
    exact ⟨p i, n i, (isPotent_pi_iff.mp hp) i, (isSquareZero_pi_iff.mp hn) i, congrFun ha i⟩
  · intro ha
    choose p n hp hn hsum using ha
    exact ⟨p, n, IsPotent.pi hp, isSquareZero_pi_iff.mpr hn, funext hsum⟩

end ProductAndPi

/-! ### Periodicity of units in finite monoids and invertible matrices -/

section InvertibleFinite

/-- Every unit `u` in a finite monoid `M` has `u ^ (m - 1) = 1` and `u ^ m = u` for some
`m ≥ 2`. -/
theorem exists_pow_eq_one_of_isUnit_of_finite {M : Type*} [Monoid M] [Finite M] {u : M}
    (hu : IsUnit u) : ∃ m : ℕ, 2 ≤ m ∧ u ^ (m - 1) = 1 ∧ u ^ m = u := by
  obtain ⟨k, l, hne, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (fun r : ℕ ↦ u ^ r)
  wlog hkl : k < l generalizing k l
  · exact this l k hne.symm hpow.symm (lt_of_le_of_ne (Nat.le_of_not_lt hkl) hne.symm)
  have hdiff : 1 ≤ l - k := Nat.sub_pos_of_lt hkl
  have hk_eq : u ^ k * 1 = u ^ k * u ^ (l - k) := by
    rw [mul_one, ← pow_add, Nat.add_sub_cancel' hkl.le, hpow]
  have h1 : u ^ (l - k) = 1 := ((hu.pow k).mul_left_cancel hk_eq).symm
  refine ⟨l - k + 1, by omega, by simpa using h1, ?_⟩
  rw [pow_succ, h1, one_mul]

/-- Every unit in a finite monoid is potent. -/
theorem isPotent_of_isUnit_of_finite {M : Type*} [Monoid M] [Finite M] {u : M}
    (hu : IsUnit u) : IsPotent u :=
  let ⟨m, hm, _, hpow⟩ := exists_pow_eq_one_of_isUnit_of_finite hu
  ⟨m, hm, hpow⟩

/-- Over a finite commutative ring, every invertible matrix `A : Matrix ι ι R` satisfies
`A ^ (m - 1) = 1` and `A ^ m = A` for some `m ≥ 2`. -/
theorem exists_pow_eq_one_of_isUnit_matrix {R ι : Type*} [CommRing R] [Finite R] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι R} (hA : IsUnit A) :
    ∃ m : ℕ, 2 ≤ m ∧ A ^ (m - 1) = 1 ∧ A ^ m = A :=
  exists_pow_eq_one_of_isUnit_of_finite hA

/-- Over a finite commutative ring, every invertible matrix `A : Matrix ι ι R` is potent. -/
theorem isPotent_of_isUnit_matrix {R ι : Type*} [CommRing R] [Finite R] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι R} (hA : IsUnit A) : IsPotent A :=
  isPotent_of_isUnit_of_finite hA

/-- Over a finite commutative ring, every invertible matrix `A : Matrix (Fin n) (Fin n) R`
satisfies `A ^ (m - 1) = 1` and `A ^ m = A` for some `m ≥ 2`. -/
theorem exists_pow_eq_one_of_isUnit_matrix_fin {R : Type*} [CommRing R] [Finite R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A) :
    ∃ m : ℕ, 2 ≤ m ∧ A ^ (m - 1) = 1 ∧ A ^ m = A :=
  exists_pow_eq_one_of_isUnit_matrix hA

/-- Over a finite commutative ring, every invertible matrix `A : Matrix (Fin n) (Fin n) R` is
potent. -/
theorem isPotent_of_isUnit_matrix_fin {R : Type*} [CommRing R] [Finite R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A) : IsPotent A :=
  isPotent_of_isUnit_matrix hA

end InvertibleFinite

/-! ### Lifting idempotents and square-zero regular elements modulo nilpotent ideals -/

section NilpotentIdealLifting

/-- Idempotents lift modulo a nil two-sided ideal `I`. -/
theorem exists_isIdempotentElem_mk_eq_of_isNil {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) {ebar : R ⧸ I} (hebar : IsIdempotentElem ebar) :
    ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk I e = ebar := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ebar
  have hz_mem : a - a ^ 2 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, hebar.eq, sub_self]
  obtain ⟨k, hk⟩ := hI (a - a ^ 2) hz_mem
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero] at hk
    have _ : Subsingleton R := ⟨fun x y ↦ by rw [← mul_one x, ← mul_one y, hk, mul_zero, mul_zero]⟩
    exact ⟨a, by rw [IsIdempotentElem]; exact Subsingleton.elim _ _, rfl⟩
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hgeom : ∀ (u : R) (m : ℕ), (1 - u) * ∑ i ∈ Finset.range m, u ^ i = 1 - u ^ m := by
      intro u m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ', sub_mul, one_mul]
        abel
    let c : R := ∑ i ∈ Finset.range k, (1 - a ^ k) ^ i
    let d : R := ∑ i ∈ Finset.range k, a ^ i
    let e : R := 1 - (1 - a ^ k) ^ k
    have hc : e = a ^ k * c := by
      have h := hgeom (1 - a ^ k) k
      simpa [e, c, sub_sub_cancel] using h.symm
    have hd : 1 - a ^ k = (1 - a) * d := (hgeom a k).symm
    have hcomm_ad : Commute a d := by
      refine Commute.sum_right _ _ _ fun i _ ↦ Commute.pow_right (Commute.refl a) i
    have hcomm_1ma_d : Commute (1 - a) d := (Commute.one_left d).sub_left hcomm_ad
    have hcomm_ac : Commute a c := by
      refine Commute.sum_right _ _ _ fun i _ ↦ ?_
      exact ((Commute.one_right a).sub_right (Commute.pow_right (Commute.refl a) k)).pow_right i
    have hcomm_c_1mak : Commute c ((1 - a) ^ k) :=
      ((Commute.one_right c).sub_right hcomm_ac.symm).pow_right k
    have h_1me : 1 - e = (1 - a) ^ k * d ^ k := by
      rw [show 1 - e = (1 - a ^ k) ^ k from sub_sub_cancel 1 _, hd, hcomm_1ma_d.mul_pow]
    have hcomm_a_1ma : Commute a (1 - a) := (Commute.one_right a).sub_right (Commute.refl a)
    have he1e : e * (1 - e) = 0 := by
      rw [h_1me, hc]
      calc
        (a ^ k * c) * ((1 - a) ^ k * d ^ k)
            = a ^ k * (c * (1 - a) ^ k) * d ^ k := by noncomm_ring
        _ = a ^ k * ((1 - a) ^ k * c) * d ^ k := by rw [hcomm_c_1mak.eq]
        _ = (a ^ k * (1 - a) ^ k) * (c * d ^ k) := by noncomm_ring
        _ = (a * (1 - a)) ^ k * (c * d ^ k) := by rw [hcomm_a_1ma.mul_pow]
        _ = (a - a ^ 2) ^ k * (c * d ^ k) := by rw [mul_sub, mul_one, sq]
        _ = 0 := by rw [hk, zero_mul]
    have he_idem : IsIdempotentElem e := by
      rw [IsIdempotentElem]
      calc
        e * e = e * 1 - e * (1 - e) := by noncomm_ring
        _ = e := by rw [he1e, mul_one, sub_zero]
    have hpow_idem : ∀ {x : R ⧸ I}, IsIdempotentElem x → ∀ {m : ℕ}, 1 ≤ m → x ^ m = x := by
      intro x hx m hm
      induction m, hm using Nat.le_induction with
      | base => exact pow_one x
      | succ m _ ih => rw [pow_succ, ih, hx.eq]
    have hmk_e : Ideal.Quotient.mk I e = Ideal.Quotient.mk I a := by
      simp only [e, map_sub, map_one, map_pow]
      rw [hpow_idem hebar hk_pos, hpow_idem hebar.one_sub hk_pos, sub_sub_cancel]
    exact ⟨e, he_idem, hmk_e⟩

/-- Idempotents lift modulo a nilpotent two-sided ideal `I`. -/
theorem exists_isIdempotentElem_mk_eq_of_isNilpotent {R : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] (hI : IsNilpotent I) {ebar : R ⧸ I} (hebar : IsIdempotentElem ebar) :
    ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk I e = ebar := by
  obtain ⟨k, hk⟩ := hI
  exact exists_isIdempotentElem_mk_eq_of_isNil I
    (fun x hx ↦ ⟨k, Ideal.pow_eq_zero_of_mem hk le_rfl hx⟩) hebar

/-- A von Neumann regular square-zero element in `R ⧸ I` lifts to a square-zero element of `R`
when `I` is a nil two-sided ideal. -/
theorem exists_isSquareZero_mk_eq_of_isVonNeumannRegularElem_of_isNil {R : Type*} [Ring R]
    (I : Ideal R) [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x) {abar : R ⧸ I}
    (hsq : IsSquareZero abar) (hreg : IsVonNeumannRegularElem abar) :
    ∃ n : R, IsSquareZero n ∧ Ideal.Quotient.mk I n = abar := by
  obtain ⟨cbar, hcbar⟩ := hreg
  have hc_eq : abar * cbar * abar = abar := hcbar.eq
  let ebar : R ⧸ I := abar * cbar
  have hebar : IsIdempotentElem ebar := by
    rw [IsIdempotentElem]
    change (abar * cbar) * (abar * cbar) = abar * cbar
    rw [← mul_assoc (abar * cbar) abar cbar, hc_eq]
  have habar_ebar : abar * ebar = 0 := by
    change abar * (abar * cbar) = 0
    rw [← mul_assoc, ← sq, hsq.eq, zero_mul]
  have hebar_abar : ebar * abar = abar := hc_eq
  obtain ⟨e, he, hmk_e⟩ := exists_isIdempotentElem_mk_eq_of_isNil I hI hebar
  obtain ⟨a, hmk_a⟩ := Ideal.Quotient.mk_surjective abar
  refine ⟨e * a * (1 - e), ?_, ?_⟩
  · rw [isSquareZero_iff_mul_self_eq_zero]
    have h1e : (1 - e) * e = 0 := by
      rw [sub_mul, one_mul, he.eq, sub_self]
    calc
      (e * a * (1 - e)) * (e * a * (1 - e))
          = e * a * ((1 - e) * e) * a * (1 - e) := by noncomm_ring
      _ = 0 := by rw [h1e, mul_zero, zero_mul, zero_mul]
  · rw [map_mul, map_mul, map_sub, map_one, hmk_e, hmk_a, hebar_abar, mul_sub, mul_one,
      habar_ebar, sub_zero]

/-- A von Neumann regular square-zero element in `R ⧸ I` lifts to a square-zero element of `R`
when `I` is a nilpotent two-sided ideal. -/
theorem exists_isSquareZero_mk_eq_of_isVonNeumannRegularElem {R : Type*} [Ring R]
    (I : Ideal R) [I.IsTwoSided] (hI : IsNilpotent I) {abar : R ⧸ I}
    (hsq : IsSquareZero abar) (hreg : IsVonNeumannRegularElem abar) :
    ∃ n : R, IsSquareZero n ∧ Ideal.Quotient.mk I n = abar := by
  obtain ⟨k, hk⟩ := hI
  exact exists_isSquareZero_mk_eq_of_isVonNeumannRegularElem_of_isNil I
    (fun x hx ↦ ⟨k, Ideal.pow_eq_zero_of_mem hk le_rfl hx⟩) hsq hreg

end NilpotentIdealLifting

/-! ### Lifting corner-periodic matrices over square-zero local rings -/

section LocalSquareZeroLifting

private lemma ringJacobson_matrix_eq {R ι : Type*} [CommRing R] [IsLocalRing R] [Fintype ι]
    [DecidableEq ι] :
    Ring.jacobson (Matrix ι ι R) = (IsLocalRing.maximalIdeal R).matrix ι := by
  have h1 : TwoSidedIdeal.asIdeal (⊥ : TwoSidedIdeal (Matrix ι ι R)).jacobson =
      Ring.jacobson (Matrix ι ι R) := by
    rw [TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot]
  have h2 : TwoSidedIdeal.asIdeal ((⊥ : TwoSidedIdeal R).jacobson.matrix ι) =
      (IsLocalRing.maximalIdeal R).matrix ι := by
    rw [TwoSidedIdeal.asIdeal_matrix, TwoSidedIdeal.asIdeal_jacobson,
      TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal]
  rw [← h1, ← TwoSidedIdeal.matrix_jacobson_bot, h2]

private lemma mul_eq_zero_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥) {a b : R} (ha : a ∈ IsLocalRing.maximalIdeal R)
    (hb : b ∈ IsLocalRing.maximalIdeal R) : a * b = 0 := by
  have hab : a * b ∈ IsLocalRing.maximalIdeal R ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul ha hb
  rwa [hM, Ideal.mem_bot] at hab

private lemma matrix_mul_eq_zero_of_mem_jacobson {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥)
    {U V : Matrix ι ι R} (hU : U ∈ Ring.jacobson (Matrix ι ι R))
    (hV : V ∈ Ring.jacobson (Matrix ι ι R)) : U * V = 0 := by
  rw [ringJacobson_matrix_eq, Ideal.mem_matrix] at hU hV
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_mem_maximalIdeal hM (hU i l) (hV l j)

private lemma natCast_mul_eq_zero_of_mem_jacobson {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥) {p : ℕ}
    (hpM : (p : R) ∈ IsLocalRing.maximalIdeal R) {U : Matrix ι ι R}
    (hU : U ∈ Ring.jacobson (Matrix ι ι R)) : (p : Matrix ι ι R) * U = 0 := by
  rw [ringJacobson_matrix_eq, Ideal.mem_matrix] at hU
  ext i j
  rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, Matrix.zero_apply]
  exact mul_eq_zero_of_mem_maximalIdeal hM hpM (hU i j)

private lemma isIdempotentElem_pow_eq {M : Type*} [Monoid M] {e : M} (he : IsIdempotentElem e) :
    ∀ {m : ℕ}, 1 ≤ m → e ^ m = e
  | 0, hm => by omega
  | 1, _ => pow_one e
  | m + 2, _ => by
    rw [pow_succ, isIdempotentElem_pow_eq he (by omega : 1 ≤ m + 1), he.eq]

private lemma corner_val_pow {A : Type*} [Semiring A] {e : A} (he : IsIdempotentElem e)
    (b : he.Corner) : ∀ {m : ℕ}, 1 ≤ m → (b ^ m).1 = b.1 ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    conv_lhs => rw [pow_succ, IsIdempotentElem.Corner.val_mul, corner_val_pow he b (by omega)]
    rw [← pow_succ]

/-- Over a commutative local ring `R` whose maximal ideal `M` has `M ^ 2 = ⊥` and contains a
prime `p`, if an idempotent `E` and corner element `P = E * P * E` in `Matrix ι ι R` satisfy
`P ^ (k - 1) ≡ E` modulo `Ring.jacobson (Matrix ι ι R)` with `2 ≤ k`, then `P ^ ((k - 1) * p) = E`,
`P ^ ((k - 1) * p + 1) = P`, and `he.compress P` is a unit in `he.Corner`. -/
theorem exists_prime_pow_mul_eq_idem_of_mem_maximalIdeal {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥) {p : ℕ}
    (hp : p.Prime) (hpM : (p : R) ∈ IsLocalRing.maximalIdeal R) {P E : Matrix ι ι R}
    (he : IsIdempotentElem E) (hP_corner : E * P * E = P) {k : ℕ} (hk : 2 ≤ k)
    (hmod :
      (Ideal.Quotient.mk (Ring.jacobson (Matrix ι ι R)) P) ^ (k - 1) =
        Ideal.Quotient.mk (Ring.jacobson (Matrix ι ι R)) E) :
    P ^ ((k - 1) * p) = E ∧ P ^ ((k - 1) * p + 1) = P ∧ IsUnit (he.compress P) := by
  let J := Ring.jacobson (Matrix ι ι R)
  have hEP : E * P = P := by
    calc
      E * P = E * (E * P * E) := by rw [hP_corner]
      _ = (E * E) * P * E := by simp only [mul_assoc]
      _ = P := by rw [he.eq, hP_corner]
  have hPE : P * E = P := by
    calc
      P * E = (E * P * E) * E := by rw [hP_corner]
      _ = E * P * (E * E) := by simp only [mul_assoc]
      _ = P := by rw [he.eq, hP_corner]
  let U : Matrix ι ι R := E - P ^ (k - 1)
  have hU_mem : U ∈ J := by
    change E - P ^ (k - 1) ∈ Ring.jacobson (Matrix ι ι R)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hmod, sub_self]
  have hEU : E * U = U := by
    calc
      E * (E - P ^ (k - 1)) = E * E - E * P ^ (k - 1) := mul_sub E E (P ^ (k - 1))
      _ = E - P ^ (k - 1) := by
        rw [he.eq]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k - 1)
        rw [hd, pow_succ', ← mul_assoc, hEP]
  have hUE : U * E = U := by
    calc
      (E - P ^ (k - 1)) * E = E * E - P ^ (k - 1) * E := sub_mul E (P ^ (k - 1)) E
      _ = E - P ^ (k - 1) := by
        rw [he.eq]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k - 1)
        rw [hd, pow_succ, mul_assoc, hPE]
  have hU_sq : U ^ 2 = 0 := by
    rw [sq]
    exact matrix_mul_eq_zero_of_mem_jacobson hM hU_mem hU_mem
  have hnegU_pow : ∀ j : ℕ, 2 ≤ j → (-U) ^ j = 0 := fun j hj ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [pow_add, neg_sq, hU_sq, mul_zero]
  have hcomm : Commute E (-U) := by
    change E * (-U) = (-U) * E
    rw [mul_neg, neg_mul, hEU, hUE]
  have hp_ge_two : 2 ≤ p := hp.two_le
  have hpow_E_sub_U : (E + (-U)) ^ p = E := by
    rw [hcomm.add_pow, Finset.sum_range_succ]
    have hsum :
        ∑ x ∈ Finset.range p, E ^ x * (-U) ^ (p - x) * (p.choose x : Matrix ι ι R) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_lt : x < p := Finset.mem_range.mp hx
      by_cases hpen : x + 1 = p
      · have hx_eq : x = p - 1 := by omega
        have hsub : p - x = 1 := by omega
        have hch : p.choose x = p := by
          rw [hx_eq, Nat.choose_symm (by omega : 1 ≤ p), Nat.choose_one_right]
        rw [hsub, pow_one, hch]
        have hx1 : 1 ≤ x := by omega
        rw [isIdempotentElem_pow_eq he hx1, mul_neg, hEU, neg_mul]
        have hpU : (p : Matrix ι ι R) * U = 0 :=
          natCast_mul_eq_zero_of_mem_jacobson hM hpM hU_mem
        rw [(Nat.cast_commute p U).symm.eq, hpU, neg_zero]
      · have hge2 : 2 ≤ p - x := by omega
        rw [hnegU_pow _ hge2, mul_zero, zero_mul]
    rw [hsum, zero_add, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    exact isIdempotentElem_pow_eq he (by omega : 1 ≤ p)
  have hPk : P ^ ((k - 1) * p) = E := by
    calc
      P ^ ((k - 1) * p) = (P ^ (k - 1)) ^ p := pow_mul P (k - 1) p
      _ = (E + (-U)) ^ p := by congr 1; simp [U]
      _ = E := hpow_E_sub_U
  have hPk1 : P ^ ((k - 1) * p + 1) = P := by
    rw [pow_succ, hPk, hEP]
  have hmul_pos : 1 ≤ (k - 1) * p := Nat.mul_pos (by omega) (by omega)
  have hcorner_pow : (he.compress P) ^ ((k - 1) * p) = 1 := by
    apply Subtype.ext
    rw [corner_val_pow he (he.compress P) hmul_pos, IsIdempotentElem.val_compress, hP_corner, hPk,
      IsIdempotentElem.Corner.val_one]
  have hunit : IsUnit (he.compress P) := by
    refine isUnit_iff_exists.mpr ⟨(he.compress P) ^ ((k - 1) * p - 1), ?_, ?_⟩
    · rw [← pow_succ', Nat.sub_add_cancel hmul_pos, hcorner_pow]
    · rw [← pow_succ, Nat.sub_add_cancel hmul_pos, hcorner_pow]
  exact ⟨hPk, hPk1, hunit⟩

/-- Over a finite commutative local ring `R` whose maximal ideal `M` satisfies `M ^ 2 = ⊥`, if
an idempotent `E` and corner element `P = E * P * E` in `Matrix ι ι R` satisfy
`P ^ (k - 1) ≡ E` modulo `Ring.jacobson (Matrix ι ι R)` with `2 ≤ k`, then there exists a prime
`p` such that `P ^ ((k - 1) * p) = E`, `P ^ ((k - 1) * p + 1) = P`, and `he.compress P` is a
unit in `he.Corner`. -/
theorem exists_prime_pow_mul_eq_idem_of_finite {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [Fintype ι] [DecidableEq ι] (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥)
    {P E : Matrix ι ι R} (he : IsIdempotentElem E) (hP_corner : E * P * E = P) {k : ℕ}
    (hk : 2 ≤ k)
    (hmod :
      (Ideal.Quotient.mk (Ring.jacobson (Matrix ι ι R)) P) ^ (k - 1) =
        Ideal.Quotient.mk (Ring.jacobson (Matrix ι ι R)) E) :
    ∃ p : ℕ, p.Prime ∧ P ^ ((k - 1) * p) = E ∧ P ^ ((k - 1) * p + 1) = P ∧
      IsUnit (he.compress P) := by
  let K := IsLocalRing.ResidueField R
  have : Finite K := Quotient.finite _
  let p := ringChar K
  have hp : p.Prime := CharP.prime_ringChar K
  have hpK : (p : K) = 0 := by
    change ((ringChar K : ℕ) : K) = 0
    exact (ringChar.spec K _).mpr dvd_rfl
  have hpM : (p : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact hpK
  exact ⟨p, hp, exists_prime_pow_mul_eq_idem_of_mem_maximalIdeal hM hp hpM he hP_corner hk hmod⟩

/-- `Fin n` specialization of `exists_prime_pow_mul_eq_idem_of_finite`. -/
theorem exists_prime_pow_mul_eq_idem_fin_of_finite {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] {n : ℕ} (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥)
    {P E : Matrix (Fin n) (Fin n) R} (he : IsIdempotentElem E) (hP_corner : E * P * E = P)
    {k : ℕ} (hk : 2 ≤ k)
    (hmod :
      (Ideal.Quotient.mk (Ring.jacobson (Matrix (Fin n) (Fin n) R)) P) ^ (k - 1) =
        Ideal.Quotient.mk (Ring.jacobson (Matrix (Fin n) (Fin n) R)) E) :
    ∃ p : ℕ, p.Prime ∧ P ^ ((k - 1) * p) = E ∧ P ^ ((k - 1) * p + 1) = P ∧
      IsUnit (he.compress P) :=
  exists_prime_pow_mul_eq_idem_of_finite hM he hP_corner hk hmod

/-- The trivial square-zero extension `TrivSqZeroExt ℚ ℚ` is a commutative local ring. -/
theorem isLocalRing_trivSqZeroExt_rat : IsLocalRing (TrivSqZeroExt ℚ ℚ) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  by_cases hx : x.fst = 0
  · right
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, hx,
      sub_zero]
    exact isUnit_one
  · left
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (Ne.isUnit hx)

/-- The maximal ideal of `TrivSqZeroExt ℚ ℚ` has square zero. -/
theorem maximalIdeal_sq_trivSqZeroExt_rat :
    @IsLocalRing.maximalIdeal (TrivSqZeroExt ℚ ℚ) _ isLocalRing_trivSqZeroExt_rat ^ 2 = ⊥ := by
  let _ := isLocalRing_trivSqZeroExt_rat
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
    isUnit_iff_ne_zero, not_not] at hx hy
  rw [Ideal.mem_bot]
  ext <;> simp [hx, hy]

/-- Counterexample showing that finiteness (or positive residue characteristic) cannot be omitted
from the square-zero local ring matrix lifting lemma: over `TrivSqZeroExt ℚ ℚ`, all remaining
hypotheses hold with `n = 1`, `E = 1`, `P = 1 + ε`, and `k = 2`, yet `P ^ ((2 - 1) * p) ≠ E` for
every prime `p`. -/
theorem not_exists_prime_pow_eq_of_tsze_rat :
    let _ : IsLocalRing (TrivSqZeroExt ℚ ℚ) := isLocalRing_trivSqZeroExt_rat
    let E : Matrix (Fin 1) (Fin 1) (TrivSqZeroExt ℚ ℚ) := 1
    let P : Matrix (Fin 1) (Fin 1) (TrivSqZeroExt ℚ ℚ) :=
      ((1 : TrivSqZeroExt ℚ ℚ) + TrivSqZeroExt.inr (1 : ℚ)) •
        (1 : Matrix (Fin 1) (Fin 1) (TrivSqZeroExt ℚ ℚ))
    IsLocalRing.maximalIdeal (TrivSqZeroExt ℚ ℚ) ^ 2 = ⊥ ∧
      IsIdempotentElem E ∧
      E * P * E = P ∧
      (Ideal.Quotient.mk (Ring.jacobson (Matrix (Fin 1) (Fin 1) (TrivSqZeroExt ℚ ℚ))) P) ^
          (2 - 1) =
        Ideal.Quotient.mk (Ring.jacobson (Matrix (Fin 1) (Fin 1) (TrivSqZeroExt ℚ ℚ))) E ∧
      ¬ ∃ p : ℕ, p.Prime ∧ P ^ ((2 - 1) * p) = E := by
  let _ : IsLocalRing (TrivSqZeroExt ℚ ℚ) := isLocalRing_trivSqZeroExt_rat
  let eps : TrivSqZeroExt ℚ ℚ := TrivSqZeroExt.inr 1
  let E : Matrix (Fin 1) (Fin 1) (TrivSqZeroExt ℚ ℚ) := 1
  let P : Matrix (Fin 1) (Fin 1) (TrivSqZeroExt ℚ ℚ) := (1 + eps) • E
  refine ⟨maximalIdeal_sq_trivSqZeroExt_rat, IsIdempotentElem.one, ?_, ?_, ?_⟩
  · simp
  · rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Ideal.Quotient.eq, ringJacobson_matrix_eq,
      Ideal.mem_matrix]
    intro i j
    have heps : eps ∈ IsLocalRing.maximalIdeal (TrivSqZeroExt ℚ ℚ) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_inr_iff]
      exact not_subsingleton ℚ
    have hsub : P - E = eps • E := by
      simp only [P, add_smul, one_smul, add_sub_cancel_left]
    rw [hsub, Matrix.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ heps
  · rintro ⟨p, hp, hpow⟩
    have h1eps : ∀ m : ℕ, (1 + eps) ^ m = 1 + (m : ℚ) • eps := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, add_mul, mul_add, mul_add, one_mul, mul_one]
        have heps_sq : eps * eps = 0 := by simp [eps]
        have hmul : (m : ℚ) • eps * eps = 0 := by rw [smul_mul_assoc, heps_sq, smul_zero]
        rw [hmul, add_zero, one_mul, Nat.cast_succ, add_smul, one_smul, add_comm ((m : ℚ) • eps),
          add_assoc]
    have hPpow : P ^ ((2 - 1) * p) = ((1 + eps) ^ p) • E := by
      rw [show (2 - 1 : ℕ) * p = p from one_mul p]
      simp only [P, E, smul_pow, one_pow]
    change P ^ ((2 - 1) * p) = E at hpow
    rw [hPpow, h1eps p] at hpow
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (TrivSqZeroExt ℚ ℚ) ↦ (M 0 0).snd) hpow
    have hp0 : (p : ℚ) = 0 := by
      simpa [E, eps] using h00
    exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)

/-- Counterexample showing that `2 ≤ k` cannot be weakened to `k = 1` in the corner-periodic
lifting lemma: over `ZMod 2`, `E = 1`, `P = 0`, and `k = 1` satisfy `E` idempotent,
`E * P * E = P`, and `Pbar ^ (1 - 1) = Ebar`, yet `he.compress P = 0` is not a unit in
`he.Corner`. -/
theorem not_isUnit_compress_zero_zmod_two :
    let E : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
    let P : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
    let he : IsIdempotentElem E := IsIdempotentElem.one
    IsLocalRing.maximalIdeal (ZMod 2) ^ 2 = ⊥ ∧
      E * P * E = P ∧
      (Ideal.Quotient.mk (Ring.jacobson (Matrix (Fin 1) (Fin 1) (ZMod 2))) P) ^ (1 - 1) =
        Ideal.Quotient.mk (Ring.jacobson (Matrix (Fin 1) (Fin 1) (ZMod 2))) E ∧
      ¬ IsUnit (he.compress P) := by
  let E : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
  let P : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
  let he : IsIdempotentElem E := IsIdempotentElem.one
  refine ⟨?_, by simp, by simp, ?_⟩
  · rw [IsLocalRing.maximalIdeal_eq_bot, sq]
    exact le_bot_iff.mp Ideal.mul_le_left
  · rw [IsIdempotentElem.compress_zero]
    intro hunit
    have h01 : (0 : he.Corner) = 1 := isUnit_zero_iff.mp hunit
    have hval := congrArg (fun x : he.Corner ↦ x.1 0 0) h01
    simp [E] at hval

end LocalSquareZeroLifting

/-! ### Lifting potent elements modulo a nilpotent two-sided ideal -/

section PotentLifting

private lemma add_pow_of_mul_eq_zero {R : Type*} [Semiring R] {x y : R} (hxy : x * y = 0)
    (hyx : y * x = 0) : ∀ m : ℕ, 1 ≤ m → (x + y) ^ m = x ^ m + y ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := add_pow_of_mul_eq_zero hxy hyx (m + 1) (by omega)
    rw [pow_succ, ih, add_mul, mul_add, mul_add]
    have hxpow_y : x ^ (m + 1) * y = 0 := by
      rw [pow_succ, mul_assoc, hxy, mul_zero]
    have hypow_x : y ^ (m + 1) * x = 0 := by
      rw [pow_succ, mul_assoc, hyx, mul_zero]
    rw [hxpow_y, hypow_x, add_zero, zero_add, ← pow_succ, ← pow_succ]

private lemma commute_zsmul_right {R : Type*} [Ring R] {a b : R} (h : Commute a b) (z : ℤ) :
    Commute a (z • b) := by
  change a * (z • b) = (z • b) * a
  rw [mul_smul_comm, smul_mul_assoc, h.eq]

private lemma neg_pow_eq_zsmul {R : Type*} [Ring R] (a : R) (n : ℕ) :
    (-a) ^ n = ((-1 : ℤ) ^ n) • a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, neg_mul, mul_smul_comm, ← neg_smul, ← pow_succ' a n, pow_succ' (-1 : ℤ) n,
      neg_one_mul]

private lemma pow_idem_pow_iterate {R : Type*} [Ring R] {a : R} (ha : IsPotent a) (r : ℕ) :
    ∃ t : ℕ, 2 ≤ t ∧ a ^ t = a ∧ a ^ (t ^ r) = a := by
  obtain ⟨t, ht, hpow⟩ := ha
  refine ⟨t, ht, hpow, ?_⟩
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, hpow]

/-- In a finite ring `R`, potent elements lift modulo a two-sided ideal `I` satisfying
`I ^ n = ⊥`. -/
theorem exists_isPotent_mk_eq_of_pow_eq_bot {R : Type*} [Ring R] [Finite R] (I : Ideal R)
    [I.IsTwoSided] (n : ℕ) (hI : I ^ n = ⊥) {A : R}
    (hA : IsPotent (Ideal.Quotient.mk I A)) :
    ∃ B : R, Ideal.Quotient.mk I A = Ideal.Quotient.mk I B ∧ IsPotent B := by
  classical
  cases n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top] at hI
    have h10 : (1 : R) = 0 := Ideal.mem_bot.mp (hI ▸ Submodule.mem_top)
    have _ : Subsingleton R := ⟨fun x y ↦ by rw [← mul_one x, ← mul_one y, h10, mul_zero, mul_zero]⟩
    exact ⟨A, rfl, by rw [Subsingleton.elim A 0]; exact isPotent_zero⟩
  | succ n₀ =>
    set n := n₀ + 1
    have hn_pos : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le n₀)
    obtain ⟨t, ht, ht_pow, hpow_iter⟩ := pow_idem_pow_iterate hA n
    set d := t - 1
    have hd_pos : 1 ≤ d := by omega
    have ht_eq : t = d + 1 := by omega
    have hmemI : A ^ t - A ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ht_pow, sub_self]
    have hnil_n : (A ^ t - A) ^ n = 0 := Ideal.pow_eq_zero_of_mem hI le_rfl hmemI
    have hcomm_sub : Commute (A ^ t) (-A) :=
      (Commute.pow_left (Commute.refl A) t).neg_right
    have hterm : ∀ k ∈ Finset.range n,
        (A ^ t) ^ (k + 1) * (-A) ^ (n - (k + 1)) * (n.choose (k + 1) : R) =
          (((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ)) • A ^ (n + d + k * d)) := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : k + 1 + (n - (k + 1)) = n := by omega
      have hexp : t * (k + 1) + (n - (k + 1)) = n + d + k * d := by
        calc
          t * (k + 1) + (n - (k + 1)) = (d + 1) * (k + 1) + (n - (k + 1)) := by rw [ht_eq]
          _ = d * k + d + (k + 1 + (n - (k + 1))) := by ring
          _ = n + d + k * d := by rw [hsub]; ring
      calc
        (A ^ t) ^ (k + 1) * (-A) ^ (n - (k + 1)) * (n.choose (k + 1) : R)
            = A ^ (t * (k + 1)) * (((-1 : ℤ) ^ (n - (k + 1))) • A ^ (n - (k + 1))) *
                (n.choose (k + 1) : R) := by rw [← pow_mul, neg_pow_eq_zsmul]
        _ = ((-1 : ℤ) ^ (n - (k + 1))) • (A ^ (n + d + k * d) * (n.choose (k + 1) : R)) := by
              rw [mul_smul_comm, ← pow_add, hexp, smul_mul_assoc]
        _ = ((-1 : ℤ) ^ (n - (k + 1))) • ((n.choose (k + 1) : ℤ) • A ^ (n + d + k * d)) := by
              rw [(Nat.cast_commute (n.choose (k + 1)) (A ^ (n + d + k * d))).symm.eq,
                ← nsmul_eq_mul, ← natCast_zsmul]
        _ = (((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ)) • A ^ (n + d + k * d)) := by
              rw [smul_smul]
    have h0 : (A ^ t) ^ 0 * (-A) ^ n * (n.choose 0 : R) = ((-1 : ℤ) ^ n) • A ^ n := by
      rw [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, neg_pow_eq_zsmul]
    have hexpand :
        ((-1 : ℤ) ^ n) • A ^ n +
          ∑ k ∈ Finset.range n,
            (((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ)) • A ^ (n + d + k * d)) = 0 := by
      calc
        ((-1 : ℤ) ^ n) • A ^ n +
            ∑ k ∈ Finset.range n,
              (((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ)) • A ^ (n + d + k * d))
            = (A ^ t) ^ 0 * (-A) ^ n * (n.choose 0 : R) +
                ∑ k ∈ Finset.range n,
                  (A ^ t) ^ (k + 1) * (-A) ^ (n - (k + 1)) * (n.choose (k + 1) : R) := by
              rw [h0, Finset.sum_congr rfl hterm]
        _ = (∑ k ∈ Finset.range n,
                (A ^ t) ^ (k + 1) * (-A) ^ (n - (k + 1)) * (n.choose (k + 1) : R)) +
              (A ^ t) ^ 0 * (-A) ^ n * (n.choose 0 : R) := add_comm _ _
        _ = ∑ k ∈ Finset.range (n + 1), (A ^ t) ^ k * (-A) ^ (n - k) * (n.choose k : R) :=
              (Finset.sum_range_succ'
                (fun k ↦ (A ^ t) ^ k * (-A) ^ (n - k) * (n.choose k : R)) n).symm
        _ = (A ^ t + (-A)) ^ n := (hcomm_sub.add_pow n).symm
        _ = (A ^ t - A) ^ n := by rw [sub_eq_add_neg]
        _ = 0 := hnil_n
    let c : ℕ → ℤ := fun k ↦ -((-1 : ℤ) ^ n * ((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ)))
    let T : R := ∑ k ∈ Finset.range n, c k • A ^ (k * d)
    have hAn_eq : A ^ n = A ^ (n + d) * T := by
      have hmul := congrArg (((-1 : ℤ) ^ n) • ·) hexpand
      simp only [smul_add, smul_zero, Finset.smul_sum] at hmul
      have hsign : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [smul_smul, hsign, one_smul] at hmul
      have hneg := eq_neg_of_add_eq_zero_left hmul
      calc
        A ^ n = -∑ k ∈ Finset.range n,
            ((-1 : ℤ) ^ n * ((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ))) •
              A ^ (n + d + k * d) := by
          simpa only [smul_smul] using hneg
        _ = ∑ k ∈ Finset.range n, c k • (A ^ (n + d) * A ^ (k * d)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← neg_smul, pow_add A (n + d) (k * d)]
        _ = A ^ (n + d) * T := by
          simp only [T, Finset.mul_sum, mul_smul_comm]
    have hcomm_AT : Commute A T := by
      refine Commute.sum_right _ _ _ fun k _ ↦ ?_
      exact commute_zsmul_right (Commute.pow_right (Commute.refl A) (k * d)) (c k)
    have hpow_step : ∀ m : ℕ, n ≤ m → ∀ j : ℕ, A ^ m = A ^ (m + j * d) * T ^ j := by
      intro m hm j
      induction j with
      | zero => simp
      | succ j ih =>
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
        have hstep : A ^ (n + r + j * d) = A ^ (n + r + (j + 1) * d) * T := by
          calc
            A ^ (n + r + j * d) = A ^ n * A ^ (r + j * d) := by rw [add_assoc, pow_add]
            _ = (A ^ (n + d) * T) * A ^ (r + j * d) := by rw [hAn_eq]
            _ = A ^ (n + d) * (T * A ^ (r + j * d)) := by rw [mul_assoc]
            _ = A ^ (n + d) * (A ^ (r + j * d) * T) := by
              rw [(hcomm_AT.pow_left (r + j * d)).symm.eq]
            _ = A ^ (n + r + (j + 1) * d) * T := by
              rw [← mul_assoc, ← pow_add]
              congr 2
              ring
        calc
          A ^ (n + r) = A ^ (n + r + j * d) * T ^ j := ih
          _ = (A ^ (n + r + (j + 1) * d) * T) * T ^ j := by rw [hstep]
          _ = A ^ (n + r + (j + 1) * d) * T ^ (j + 1) := by rw [mul_assoc, ← pow_succ']
    let E : R := A ^ (n * d) * T ^ n
    have hcomm_EA : Commute E A := (Commute.pow_left (Commute.refl A) (n * d)).mul_left
      (hcomm_AT.symm.pow_left n)
    have hnd_ge : n ≤ n * d := Nat.le_mul_of_pos_right n hd_pos
    have hE_idem : IsIdempotentElem E := by
      rw [IsIdempotentElem]
      have h1 := hpow_step (n * d) hnd_ge n
      calc
        E * E = (A ^ (n * d) * T ^ n) * (A ^ (n * d) * T ^ n) := rfl
        _ = (A ^ (n * d) * A ^ (n * d)) * (T ^ n * T ^ n) := by
          rw [mul_assoc, ← mul_assoc (T ^ n) (A ^ (n * d)) (T ^ n),
            ((hcomm_AT.pow_left (n * d)).pow_right n).symm.eq, mul_assoc, ← mul_assoc]
        _ = (A ^ (n * d + n * d) * T ^ n) * T ^ n := by rw [← pow_add, ← mul_assoc]
        _ = A ^ (n * d) * T ^ n := by rw [← h1]
        _ = E := rfl
    have hE_An : E * A ^ n = A ^ n := by
      have h1 := hpow_step n le_rfl n
      calc
        E * A ^ n = A ^ (n * d) * (T ^ n * A ^ n) := by simp only [E, mul_assoc]
        _ = A ^ (n * d) * (A ^ n * T ^ n) := by
          rw [((hcomm_AT.pow_left n).pow_right n).symm.eq]
        _ = A ^ (n + n * d) * T ^ n := by rw [← mul_assoc, ← pow_add, add_comm]
        _ = A ^ n := h1.symm
    have h1EA_nil : ((1 - E) * A) ^ n = 0 := by
      have hcomm1E : Commute (1 - E) A := (Commute.one_left A).sub_left hcomm_EA
      rw [hcomm1E.mul_pow, isIdempotentElem_pow_eq hE_idem.one_sub hn_pos, sub_mul, one_mul,
        hE_An, sub_self]
    have h_tn_ge : n ≤ t ^ n :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ht n)
    have h_tn_pos : 1 ≤ t ^ n := hn_pos.trans h_tn_ge
    have hEA_ortho₁ : (E * A) * ((1 - E) * A) = 0 := by
      have hE1E : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE_idem.eq, sub_self]
      calc
        (E * A) * ((1 - E) * A) = E * (A * (1 - E)) * A := by simp only [mul_assoc]
        _ = E * ((1 - E) * A) * A := by rw [((Commute.one_left A).sub_left hcomm_EA).symm.eq]
        _ = (E * (1 - E)) * (A * A) := by simp only [mul_assoc]
        _ = 0 := by rw [hE1E, zero_mul]
    have hEA_ortho₂ : ((1 - E) * A) * (E * A) = 0 := by
      have h1EE : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE_idem.eq, sub_self]
      calc
        ((1 - E) * A) * (E * A) = (1 - E) * (A * E) * A := by simp only [mul_assoc]
        _ = (1 - E) * (E * A) * A := by rw [hcomm_EA.symm.eq]
        _ = ((1 - E) * E) * (A * A) := by simp only [mul_assoc]
        _ = 0 := by rw [h1EE, zero_mul]
    have hApow_eq : A ^ (t ^ n) = (E * A) ^ (t ^ n) := by
      have hdecomp : A = E * A + (1 - E) * A := by
        rw [← add_mul, add_sub_cancel, one_mul]
      conv_lhs => rw [hdecomp]
      rw [add_pow_of_mul_eq_zero hEA_ortho₁ hEA_ortho₂ _ h_tn_pos,
        pow_eq_zero_of_le h_tn_ge h1EA_nil, add_zero]
    have hE_mul_EA_pow : ∀ m : ℕ, 1 ≤ m → E * (E * A) ^ m = (E * A) ^ m := fun m hm ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [pow_succ', ← mul_assoc, ← mul_assoc, hE_idem.eq]
    have hmk_eq : Ideal.Quotient.mk I A = Ideal.Quotient.mk I (E * A) := by
      have h1 : Ideal.Quotient.mk I A = Ideal.Quotient.mk I ((E * A) ^ (t ^ n)) := by
        rw [← hApow_eq, map_pow, hpow_iter]
      calc
        Ideal.Quotient.mk I A = Ideal.Quotient.mk I (E * (E * A) ^ (t ^ n)) := by
          rw [hE_mul_EA_pow _ h_tn_pos, h1]
        _ = Ideal.Quotient.mk I E * Ideal.Quotient.mk I ((E * A) ^ (t ^ n)) := map_mul _ _ _
        _ = Ideal.Quotient.mk I E * Ideal.Quotient.mk I A := by rw [← h1]
        _ = Ideal.Quotient.mk I (E * A) := (map_mul _ _ _).symm
    have hE_EA : E * (E * A) * E = E * A := by
      calc
        E * (E * A) * E = (E * E) * A * E := by simp only [mul_assoc]
        _ = E * A * E := by rw [hE_idem.eq]
        _ = E * (A * E) := by simp only [mul_assoc]
        _ = E * (E * A) := by rw [hcomm_EA.symm.eq]
        _ = (E * E) * A := by simp only [mul_assoc]
        _ = E * A := by rw [hE_idem.eq]
    have hnd_pos : 1 ≤ n * d := Nat.mul_pos hn_pos hd_pos
    let C₀ : R := A ^ (n * d - 1) * T ^ n
    have hAC₀ : A * C₀ = E := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hnd_pos]
    have hC₀A : C₀ * A = E := by
      calc
        A ^ (n * d - 1) * T ^ n * A = A ^ (n * d - 1) * (T ^ n * A) := mul_assoc _ _ _
        _ = A ^ (n * d - 1) * (A * T ^ n) := by rw [(hcomm_AT.symm.pow_left n).eq]
        _ = (A ^ (n * d - 1) * A) * T ^ n := (mul_assoc _ _ _).symm
        _ = A ^ (n * d) * T ^ n := by rw [← pow_succ, Nat.sub_add_cancel hnd_pos]
    have hEA_unit : IsUnit (hE_idem.compress (E * A)) := by
      refine isUnit_iff_exists.mpr ⟨hE_idem.compress C₀, ?_, ?_⟩
      · apply Subtype.ext
        simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
          IsIdempotentElem.Corner.val_one, hE_EA]
        calc
          (E * A) * (E * C₀ * E) = E * (A * E) * C₀ * E := by simp only [mul_assoc]
          _ = E * (E * A) * C₀ * E := by rw [hcomm_EA.symm.eq]
          _ = (E * E) * (A * C₀) * E := by simp only [mul_assoc]
          _ = E := by rw [hE_idem.eq, hAC₀, hE_idem.eq, hE_idem.eq]
      · apply Subtype.ext
        simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
          IsIdempotentElem.Corner.val_one, hE_EA]
        calc
          (E * C₀ * E) * (E * A) = E * C₀ * ((E * E) * A) := by simp only [mul_assoc]
          _ = E * C₀ * (A * E) := by rw [hE_idem.eq, hcomm_EA.eq]
          _ = E * (C₀ * A) * E := by simp only [mul_assoc]
          _ = E := by rw [hC₀A, hE_idem.eq, hE_idem.eq]
    have : Finite hE_idem.Corner := Subtype.finite
    obtain ⟨m, hm2, _, hm_pow⟩ := exists_pow_eq_one_of_isUnit_of_finite hEA_unit
    refine ⟨E * A, hmk_eq, m, hm2, ?_⟩
    have hm_val := congrArg Subtype.val hm_pow
    rw [corner_val_pow hE_idem (hE_idem.compress (E * A)) (by omega : 1 ≤ m),
      IsIdempotentElem.val_compress] at hm_val
    rwa [hE_EA] at hm_val

/-- In a finite ring `R`, potent elements lift modulo any nilpotent two-sided ideal `I`. -/
theorem exists_isPotent_mk_eq_of_isNilpotent {R : Type*} [Ring R] [Finite R] (I : Ideal R)
    [I.IsTwoSided] (hI : IsNilpotent I) {A : R}
    (hA : IsPotent (Ideal.Quotient.mk I A)) :
    ∃ B : R, Ideal.Quotient.mk I A = Ideal.Quotient.mk I B ∧ IsPotent B :=
  let ⟨n, hn⟩ := hI
  exists_isPotent_mk_eq_of_pow_eq_bot I n hn hA

end PotentLifting

end Papers.arxiv_2102_10460

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Ping Wang, WeiGuo Zhang, Zhengbang Zha,
   "Low differentially uniform permutations from Dobbertin APN function over
   $\mathbb{F}_{2^n}$", arXiv:2103.10687, https://arxiv.org/abs/2103.10687. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Core Definitions and Preliminaries for arXiv:2103.10687

This module formalizes the cryptographic and finite-field definitions from Sections 1 and 2 of
Yan-Ping Wang, WeiGuo Zhang, and Zhengbang Zha, *"Low differentially uniform permutations from
Dobbertin APN function over $\mathbb{F}_{2^n}$"* (`arXiv:2103.10687`), together with their
fundamental API lemmas over finite fields of characteristic `2`.

## Main definitions

- `derivative`, `diffCount`, `diffUniformity`, `diffSpectrumCount`, `diffSpectrum`, `IsAPN`:
  discrete derivatives, differential distribution counts, differential uniformity, differential
  spectrum, and almost perfect nonlinear (APN) functions (Section 1).
- `relTrace`, `absTrace`: relative and absolute finite-field trace via `Algebra.trace`
  (Definition 2.1).
- `walshTransform`, `walshTransformInt`, `walshSpectrum`, `nonlinearity`: Walsh transform,
  Walsh spectrum, and nonlinearity (Definition 2.2).
- `twoWeight`, `polyRepr`, `algDeg`, `hasTermOfAlgDeg`: binary `2`-weight, unique reduced
  univariate polynomial representation, and algebraic degree (Definition 2.3).
- `AffineEquivFn`, `EAEquiv`, `CCZEquiv`: affine, extended-affine (EA), and
  Carlet–Charpin–Zinoviev (CCZ) equivalence (Definition 2.4).
- `polyResultant`: polynomial resultant via `Polynomial.resultant` (Definition 2.5).
- `dobbertinExp`, `dobbertinModified`: the Dobbertin exponent
  `d = 2^(4k) + 2^(3k) + 2^(2k) + 2^k - 1` and the subfield-modified Dobbertin construction
  `f(x) = g(x) + (g(x) + x^d)(x + x^(2^k))^(2^n - 1)`.
-/

public section

namespace Papers.arxiv_2103_10687

open Polynomial

/-! ### Section 1: Derivatives, Differential Uniformity, and APN Functions -/

/-- The discrete derivative `D_a f(x) = f(x + a) + f(x)` of a function `f : F → F` in direction
`a` (Section 1). -/
def derivative {F : Type*} [Add F] (f : F → F) (a x : F) : F :=
  f (x + a) + f x

/-- The number `δ_f(a, b) = |{x ∈ F | f(x + a) + f(x) = b}|` of solutions to the differential
equation `D_a f(x) = b` (Section 1). -/
noncomputable def diffCount {F : Type*} [Add F] (f : F → F) (a b : F) : ℕ :=
  Set.ncard {x : F | derivative f a x = b}

/-- The differential uniformity `δ_f = max_{a ≠ 0, b} δ_f(a, b)` of `f : F → F` (Section 1). -/
noncomputable def diffUniformity {F : Type*} [Add F] [Zero F] (f : F → F) : ℕ :=
  sSup {m : ℕ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, diffCount f a b = m}

/-- The multiplicity `ω_i(f) = |{(a, b) ∈ F* × F | δ_f(a, b) = i}|` in the differential spectrum
of `f` (Section 1). -/
noncomputable def diffSpectrumCount {F : Type*} [Add F] [Zero F] (f : F → F) (i : ℕ) : ℕ :=
  Set.ncard {p : F × F | p.1 ≠ 0 ∧ diffCount f p.1 p.2 = i}

/-- The differential spectrum `{ω_0(f), ω_2(f), ..., ω_{δ_f}(f)}` of `f` (Section 1). -/
noncomputable def diffSpectrum {F : Type*} [Add F] [Zero F] (f : F → F) : Set ℕ :=
  {m : ℕ | ∃ j : ℕ, 2 * j ≤ diffUniformity f ∧ diffSpectrumCount f (2 * j) = m}

/-- A function `f : F → F` over a finite field of characteristic `2` is almost perfect nonlinear
(APN) if its differential uniformity equals `2` (Section 1). -/
def IsAPN {F : Type*} [Add F] [Zero F] (f : F → F) : Prop :=
  diffUniformity f = 2

/-! ### Section 2: Trace, Walsh Transform, Nonlinearity, Algebraic Degree, Equivalence, Resultant -/

/-- The relative trace `Tr_{L/K}` of a finite field extension `L / K`
(Definition 2.1), directly referencing Mathlib's `Algebra.trace`. -/
noncomputable abbrev relTrace (K L : Type*) [CommRing K] [CommRing L] [Algebra K L] : L →ₗ[K] K :=
  Algebra.trace K L

/-- The absolute trace `Tr_{F/𝔽_2}` over the prime field `𝔽_2`
(Definition 2.1). -/
noncomputable abbrev absTrace (F : Type*) [CommRing F] [Algebra (ZMod 2) F] : F →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) F

/-- The relative trace coincides with the Frobenius power sum
`∑_{i=0}^{m-1} α^{q^i}` (Definition 2.1). -/
theorem algebraMap_relTrace_eq_sum_pow {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (α : L) :
    algebraMap K L (relTrace K L α) =
      ∑ i ∈ Finset.range (Module.finrank K L), α ^ (Nat.card K ^ i) :=
  FiniteField.algebraMap_trace_eq_sum_pow K L α

/-- The integer-valued Walsh transform `∑_{x ∈ F} (-1)^{Tr(ux + vf(x))}` of `f : F → F`
(Definition 2.2). -/
noncomputable def walshTransformInt {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → F) (u v : F) : ℤ :=
  ∑ x : F, (-1 : ℤ) ^ (absTrace F (u * x + v * f x)).val

/-- The complex-valued Walsh transform `f^𝒲(u, v) = ∑_{x ∈ F} (-1)^{Tr(ux + vf(x))}`
(Definition 2.2). -/
noncomputable def walshTransform {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → F) (u v : F) : ℂ :=
  ∑ x : F, (-1 : ℂ) ^ (absTrace F (u * x + v * f x)).val

/-- The Walsh spectrum `𝒲_f = {f^𝒲(u, v) | u ∈ F, v ∈ F*}` (Definition 2.2). -/
def walshSpectrum {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → F) : Set ℂ :=
  {w : ℂ | ∃ u : F, ∃ v : F, v ≠ 0 ∧ walshTransform f u v = w}

/-- The nonlinearity `𝒩ℒ(f) = |F|/2 - (1/2) max_{w ∈ 𝒲_f} |w|` of `f : F → F`
(Definition 2.2). -/
noncomputable def nonlinearity {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → F) : ℝ :=
  (Fintype.card F : ℝ) / 2 - (1 / 2 : ℝ) * sSup ((fun w : ℂ ↦ ‖w‖) '' walshSpectrum f)

/-- The `2`-weight (binary Hamming weight) `ω_2(i)` of a natural number `i`
(Definition 2.3). -/
def twoWeight (i : ℕ) : ℕ :=
  (Nat.digits 2 i).sum

/-- The unique univariate polynomial representation `∑_{i=0}^{|F|-1} a_i X^i ∈ F[X]` of a
function `f : F → F` over a finite field `F` (Definition 2.3). -/
noncomputable def polyRepr {F : Type*} [Field F] [Fintype F] (f : F → F) : F[X] :=
  ∑ a : F, C (f a) * (1 - (X - C a) ^ (Fintype.card F - 1))

/-- The algebraic degree `deg(f) = max_{0 ≤ i < |F|, a_i ≠ 0} ω_2(i)` of `f : F → F`
(Definition 2.3). -/
noncomputable def algDeg {F : Type*} [Field F] [Fintype F] (f : F → F) : ℕ :=
  sSup {w : ℕ | ∃ i < Fintype.card F, (polyRepr f).coeff i ≠ 0 ∧ twoWeight i = w}

/-- Predicate asserting that `f` has a nonzero monomial of `2`-weight `r` in its reduced
polynomial representation (used in Lemma 3.6). -/
def hasTermOfAlgDeg {F : Type*} [Field F] [Fintype F] (f : F → F) (r : ℕ) : Prop :=
  ∃ i < Fintype.card F, (polyRepr f).coeff i ≠ 0 ∧ twoWeight i = r

/-- Affine equivalence of functions `f, g : F → F` over `𝔽_2`:
`g = L₁ ∘ f ∘ L₂` for `𝔽_2`-affine permutations `L₁, L₂` (Definition 2.4(i)). -/
def AffineEquivFn {F : Type*} [Field F] [Algebra (ZMod 2) F] (f g : F → F) : Prop :=
  ∃ (L₁ L₂ : F ≃ᵃ[ZMod 2] F), ∀ x : F, g x = L₁ (f (L₂ x))

/-- Extended affine (EA) equivalence of functions `f, g : F → F` over `𝔽_2`:
`g = L₁ ∘ f ∘ L₂ + L₃` for `𝔽_2`-affine permutations `L₁, L₂` and an `𝔽_2`-affine map `L₃`
(Definition 2.4(i)). -/
def EAEquiv {F : Type*} [Field F] [Algebra (ZMod 2) F] (f g : F → F) : Prop :=
  ∃ (L₁ L₂ : F ≃ᵃ[ZMod 2] F) (L₃ : F →ᵃ[ZMod 2] F), ∀ x : F, g x = L₁ (f (L₂ x)) + L₃ x

/-- The graph `G_f = {(x, f(x)) | x ∈ F} ⊆ F × F` of `f : F → F` (Definition 2.4(ii)). -/
def fnGraph {F : Type*} (f : F → F) : Set (F × F) :=
  {p : F × F | p.2 = f p.1}

/-- Carlet–Charpin–Zinoviev (CCZ) equivalence of functions `f, g : F → F` over `𝔽_2`:
there exists an `𝔽_2`-affine permutation `A` of `F × F` with `A(G_f) = G_g`
(Definition 2.4(ii)). -/
def CCZEquiv {F : Type*} [Field F] [Algebra (ZMod 2) F] (f g : F → F) : Prop :=
  ∃ (A : (F × F) ≃ᵃ[ZMod 2] (F × F)), A '' fnGraph f = fnGraph g

/-- The resultant `Res(f, g)` of two polynomials over a commutative ring (Definition 2.5),
directly referencing Mathlib's `Polynomial.resultant`. -/
abbrev polyResultant {R : Type*} [CommRing R] (f g : R[X])
    (m : ℕ := f.natDegree) (n : ℕ := g.natDegree) : R :=
  Polynomial.resultant f g m n

/-! ### Dobbertin Construction -/

/-- The Dobbertin exponent `d = 2^(4k) + 2^(3k) + 2^(2k) + 2^k - 1` (Section 3). -/
def dobbertinExp (k : ℕ) : ℕ :=
  2 ^ (4 * k) + 2 ^ (3 * k) + 2 ^ (2 * k) + 2 ^ k - 1

/-- Canonical extension of a subfield function `g : K → K` to `L → L` by zero outside `K`. -/
noncomputable def extendSubfield (K L : Type*) [Field K] [Field L] [Algebra K L]
    (g : K → K) (x : L) : L := by
  classical
  exact if h : ∃ y : K, algebraMap K L y = x then algebraMap K L (g h.choose) else 0

/-- The subfield-modified Dobbertin function
`f(x) = g(x) + (g(x) + x^d)(x + x^(2^k))^(2^n - 1)` over `L ≃ 𝔽_{2^{5k}}` for `g : K → K`
over the subfield `K ≃ 𝔽_{2^k}` (Theorem 3.2). -/
noncomputable def dobbertinModified (K L : Type*) [Field K] [Field L] [Algebra K L]
    (k : ℕ) (g : K → K) (x : L) : L :=
  extendSubfield K L g x +
    (extendSubfield K L g x + x ^ dobbertinExp k) * (x + x ^ (2 ^ k)) ^ (2 ^ (5 * k) - 1)

/-! ### Characteristic-2 Helpers and Differential Uniformity API -/

/-- Any field with a `ZMod 2`-algebra structure has characteristic `2`. -/
theorem charP_two_of_algebra_zmod {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 2) F)) 2

/-- In characteristic `2`, `x + x = 0`. -/
theorem add_self_eq_zero_charTwo {F : Type*} [Field F] [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc
    x + x = 2 * x := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma neg_eq_self_charTwo {F : Type*} [Field F] [CharP F 2] (x : F) : -x = x := by
  exact neg_eq_of_add_eq_zero_right (add_self_eq_zero_charTwo x)

private lemma sub_eq_add_charTwo {F : Type*} [Field F] [CharP F 2] (x y : F) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_charTwo]

/-- In characteristic `2`, `x + y = 0` implies `x = y`. -/
theorem eq_of_add_eq_zero_charTwo {F : Type*} [Field F] [CharP F 2] {x y : F}
    (h : x + y = 0) : x = y := by
  have hsub : x - y = 0 := by rw [sub_eq_add_charTwo]; exact h
  exact sub_eq_zero.mp hsub

/-- In characteristic `2`, `x + y = z` iff `x = y + z`. -/
theorem add_eq_iff_eq_add_charTwo {F : Type*} [Field F] [CharP F 2] {x y z : F} :
    x + y = z ↔ x = y + z := by
  constructor
  · intro h
    calc
      x = x + (y + y) := by rw [add_self_eq_zero_charTwo, add_zero]
      _ = (x + y) + y := by ring
      _ = y + z := by rw [h, add_comm]
  · intro h
    rw [h]
    calc
      y + z + y = (y + y) + z := by ring
      _ = z := by rw [add_self_eq_zero_charTwo, zero_add]

/-- In characteristic `2`, `(x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)`. -/
theorem add_pow_two_pow {F : Type*} [CommRing F] [CharP F 2] (x y : F) (m : ℕ) :
    (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc
      (x ^ 2 ^ m + y ^ 2 ^ m) ^ 2
          = (x ^ 2 ^ m) ^ 2 + 2 * (x ^ 2 ^ m * y ^ 2 ^ m) + (y ^ 2 ^ m) ^ 2 := by ring
      _ = (x ^ 2 ^ m) ^ 2 + (y ^ 2 ^ m) ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma diffCountSet_bddAbove {F : Type*} [Field F] [Finite F] (f : F → F) :
    BddAbove {m : ℕ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, diffCount f a b = m} := by
  refine ⟨Nat.card F, ?_⟩
  rintro m ⟨a, _, b, rfl⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by rw [Set.ncard_univ])

private lemma diffCountSet_nonempty {F : Type*} [Field F] (f : F → F) :
    {m : ℕ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, diffCount f a b = m}.Nonempty :=
  ⟨diffCount f 1 0, 1, one_ne_zero, 0, rfl⟩

/-- Semantic formula for `diffCount f a b` as the cardinality of `{x | f (x + a) + f x = b}`. -/
theorem diffCount_eq_ncard {F : Type*} [Add F] (f : F → F) (a b : F) :
    diffCount f a b = Set.ncard {x : F | f (x + a) + f x = b} := by
  rfl

/-- Every differential count `δ_f(a, b)` (`a ≠ 0`) is bounded above by `diffUniformity f`. -/
theorem diffCount_le_diffUniformity {F : Type*} [Field F] [Finite F]
    (f : F → F) {a : F} (ha : a ≠ 0) (b : F) :
    diffCount f a b ≤ diffUniformity f :=
  le_csSup (diffCountSet_bddAbove f) ⟨a, ha, b, rfl⟩

/-- The differential uniformity is attained by some pair `(a, b)` with `a ≠ 0`. -/
theorem exists_diffCount_eq_diffUniformity {F : Type*} [Field F] [Finite F] (f : F → F) :
    ∃ a : F, a ≠ 0 ∧ ∃ b : F, diffCount f a b = diffUniformity f :=
  Nat.sSup_mem (diffCountSet_nonempty f) (diffCountSet_bddAbove f)

/-- Characterization of `diffUniformity f ≤ d` over a finite field. -/
theorem diffUniformity_le_iff {F : Type*} [Field F] [Finite F] (f : F → F) (d : ℕ) :
    diffUniformity f ≤ d ↔ ∀ a : F, a ≠ 0 → ∀ b : F, diffCount f a b ≤ d := by
  constructor
  · intro h a ha b
    exact (diffCount_le_diffUniformity f ha b).trans h
  · intro h
    exact csSup_le (diffCountSet_nonempty f) (by rintro m ⟨a, ha, b, rfl⟩; exact h a ha b)

/-- Over a finite field of characteristic `2`, every function has differential uniformity at least
`2`. -/
theorem two_le_diffUniformity {F : Type*} [Field F] [Finite F] [CharP F 2] (f : F → F) :
    2 ≤ diffUniformity f := by
  have hmem0 : (0 : F) ∈ {x : F | derivative f 1 x = f 1 + f 0} := by
    simp [derivative]
  have hmem1 : (1 : F) ∈ {x : F | derivative f 1 x = f 1 + f 0} := by
    simp [derivative, add_self_eq_zero_charTwo, add_comm]
  have hsub : ({0, 1} : Set F) ⊆ {x : F | derivative f 1 x = f 1 + f 0} := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hmem0
    · exact hmem1
  have hcard : 2 ≤ diffCount f 1 (f 1 + f 0) := by
    have hpair : Set.ncard ({0, 1} : Set F) = 2 := by
      rw [Set.ncard_pair zero_ne_one]
    exact hpair ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  exact hcard.trans (diffCount_le_diffUniformity f one_ne_zero (f 1 + f 0))

/-- Characterization of `IsAPN f` as `diffUniformity f = 2`. -/
theorem isAPN_iff {F : Type*} [Add F] [Zero F] (f : F → F) :
    IsAPN f ↔ diffUniformity f = 2 := by
  rfl

/-- Over a finite field of characteristic `2`, `IsAPN f` is equivalent to `diffUniformity f ≤ 2`. -/
theorem isAPN_iff_le_two {F : Type*} [Field F] [Finite F] [CharP F 2] (f : F → F) :
    IsAPN f ↔ diffUniformity f ≤ 2 := by
  constructor
  · intro h; exact le_of_eq h
  · intro h; exact le_antisymm h (two_le_diffUniformity f)

/-- Over a finite field of characteristic `2`, `IsAPN f` is equivalent to every derivative equation
`f(x + a) + f(x) = b` (`a ≠ 0`) having at most `2` solutions. -/
theorem isAPN_iff_forall_diffCount_le_two {F : Type*} [Field F] [Finite F] [CharP F 2]
    (f : F → F) :
    IsAPN f ↔ ∀ a : F, a ≠ 0 → ∀ b : F, diffCount f a b ≤ 2 := by
  rw [isAPN_iff_le_two, diffUniformity_le_iff]

/-- For a power function `x ↦ x ^ e` over a finite field, scaling invariance reduces differential
counts with arbitrary `a ≠ 0` to `a = 1`. -/
theorem diffCount_pow_eq_one {F : Type*} [Field F] (e : ℕ)
    {a : F} (ha : a ≠ 0) (b : F) :
    diffCount (fun x : F ↦ x ^ e) a b = diffCount (fun x : F ↦ x ^ e) 1 (b / a ^ e) := by
  unfold diffCount derivative
  have hae : a ^ e ≠ 0 := pow_ne_zero e ha
  let φ : F ≃ F := Equiv.mulLeft₀ a ha
  have himg : φ '' {y : F | (y + 1) ^ e + y ^ e = b / a ^ e} =
      {x : F | (x + a) ^ e + x ^ e = b} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (a * y + a) ^ e + (a * y) ^ e = b
      have hmul : (a * y + a) ^ e + (a * y) ^ e = a ^ e * ((y + 1) ^ e + y ^ e) := by
        rw [show a * y + a = a * (y + 1) by ring, mul_pow, mul_pow, mul_add]
      rw [hmul, hy, mul_div_cancel₀ _ hae]
    · intro hx
      refine ⟨a⁻¹ * x, ?_, ?_⟩
      · change (a⁻¹ * x + 1) ^ e + (a⁻¹ * x) ^ e = b / a ^ e
        rw [eq_div_iff hae]
        have hmul : ((a⁻¹ * x + 1) ^ e + (a⁻¹ * x) ^ e) * a ^ e = (x + a) ^ e + x ^ e := by
          rw [add_mul, ← mul_pow, ← mul_pow, add_mul, one_mul,
            mul_comm (a⁻¹ * x) a, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        rw [hmul]
        exact hx
      · exact mul_inv_cancel_left₀ ha x
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

/-- A power function `x ↦ x ^ e` over a finite field of characteristic `2` is APN if and only if
`(x + 1) ^ e + x ^ e = b` has at most `2` solutions for every `b ∈ F`. -/
theorem isAPN_pow_iff {F : Type*} [Field F] [Finite F] [CharP F 2] (e : ℕ) :
    IsAPN (fun x : F ↦ x ^ e) ↔ ∀ b : F, diffCount (fun x : F ↦ x ^ e) 1 b ≤ 2 := by
  rw [isAPN_iff_forall_diffCount_le_two]
  constructor
  · intro h b; exact h 1 one_ne_zero b
  · intro h a ha b; rw [diffCount_pow_eq_one e ha b]; exact h (b / a ^ e)

/-- The inverse of a permutation has the same differential count with `(a, b)` swapped. -/
theorem diffCount_symm_equiv {F : Type*} [Field F] [CharP F 2]
    (e : F ≃ F) (a b : F) :
    diffCount e.symm a b = diffCount e b a := by
  unfold diffCount derivative
  have himg : e.symm '' {y : F | e.symm (y + a) + e.symm y = b} =
      {x : F | e (x + b) + e x = a} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y + b) + e (e.symm y) = a
      have h1 : e.symm (y + a) = e.symm y + b := add_eq_iff_eq_add_charTwo.mp hy
      rw [← h1, e.apply_symm_apply, e.apply_symm_apply]
      calc
        y + a + y = (y + y) + a := by ring
        _ = a := by rw [add_self_eq_zero_charTwo, zero_add]
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      change e.symm (e x + a) + e.symm (e x) = b
      have h1 : e (x + b) = e x + a := add_eq_iff_eq_add_charTwo.mp hx
      rw [← h1, e.symm_apply_apply, e.symm_apply_apply]
      calc
        x + b + x = (x + x) + b := by ring
        _ = b := by rw [add_self_eq_zero_charTwo, zero_add]
  rw [← himg, Set.ncard_image_of_injective _ e.symm.injective]

/-- The inverse of a permutation over a finite field of characteristic `2` has the same
differential uniformity. -/
theorem diffUniformity_symm_equiv {F : Type*} [Field F] [Finite F] [CharP F 2] (e : F ≃ F) :
    diffUniformity e.symm = diffUniformity e := by
  have hle : ∀ (φ : F ≃ F), diffUniformity φ.symm ≤ diffUniformity φ := by
    intro φ
    rw [diffUniformity_le_iff]
    intro a ha b
    rw [diffCount_symm_equiv]
    by_cases hb : b = 0
    · subst hb
      have hempty : {x : F | derivative φ 0 x = a} = ∅ := by
        ext x
        simp [derivative, add_self_eq_zero_charTwo, ha.symm]
      simp [diffCount, hempty]
    · exact diffCount_le_diffUniformity φ hb a
  exact le_antisymm (hle e) (hle e.symm)

/-- Characterization of `AffineEquivFn f g` by affine permutations `L₁, L₂` with
`g x = L₁ (f (L₂ x))`. -/
theorem affineEquivFn_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] (f g : F → F) :
    AffineEquivFn f g ↔ ∃ (L₁ L₂ : F ≃ᵃ[ZMod 2] F), ∀ x : F, g x = L₁ (f (L₂ x)) := by
  rfl

/-- Differential uniformity is invariant under `𝔽_2`-affine equivalence. -/
theorem diffUniformity_eq_of_affineEquiv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {f g : F → F} (h : AffineEquivFn f g) :
    diffUniformity g = diffUniformity f := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  rcases h with ⟨L₁, L₂, hfg⟩
  have hL1_add : ∀ u v : F, L₁ u + L₁ v = L₁.linear (u + v) := by
    intro u v
    have hsub : L₁ u - L₁ v = L₁.linear (u - v) := by
      simpa [vsub_eq_sub] using (L₁.toAffineMap.linear_apply_vsub u v).symm
    rwa [sub_eq_add_charTwo, sub_eq_add_charTwo] at hsub
  have hcount : ∀ a b : F,
      diffCount g a b = diffCount f (L₂.linear a) (L₁.linear.symm b) := by
    intro a b
    unfold diffCount derivative
    have himg : (L₂ : F → F) '' {x : F | g (x + a) + g x = b} =
        {y : F | f (y + L₂.linear a) + f y = L₁.linear.symm b} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change f (L₂ x + L₂.linear a) + f (L₂ x) = L₁.linear.symm b
        have hL2 : L₂ (x + a) = L₂ x + L₂.linear a := by
          have := L₂.map_vadd x a
          simpa [vadd_eq_add, add_comm] using this
        rw [← hL2]
        apply L₁.linear.injective
        rw [LinearEquiv.apply_symm_apply, ← hL1_add, ← hfg (x + a), ← hfg x]
        exact hx
      · intro hy
        refine ⟨L₂.symm y, ?_, L₂.apply_symm_apply y⟩
        change g (L₂.symm y + a) + g (L₂.symm y) = b
        rw [hfg, hfg, hL1_add]
        have hL2 : L₂ (L₂.symm y + a) = y + L₂.linear a := by
          have := L₂.map_vadd (L₂.symm y) a
          simpa [vadd_eq_add, add_comm, L₂.apply_symm_apply] using this
        rw [hL2, L₂.apply_symm_apply, hy, LinearEquiv.apply_symm_apply]
    rw [← himg, Set.ncard_image_of_injective _ L₂.injective]
  apply le_antisymm
  · rw [diffUniformity_le_iff]
    intro a ha b
    rw [hcount]
    have ha' : L₂.linear a ≠ 0 := by
      intro h0
      exact ha (L₂.linear.injective (by simpa using h0))
    exact diffCount_le_diffUniformity f ha' (L₁.linear.symm b)
  · rw [diffUniformity_le_iff]
    intro a ha b
    have ha' : L₂.linear.symm a ≠ 0 := by
      intro h0
      exact ha (L₂.linear.symm.injective (by simpa using h0))
    have hc := hcount (L₂.linear.symm a) (L₁.linear b)
    simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at hc
    rw [← hc]
    exact diffCount_le_diffUniformity g ha' (L₁.linear b)

/-! ### Equivalence Hierarchy (Section 2) -/

/-- Affine equivalence implies EA-equivalence (Section 2). -/
theorem eaEquiv_of_affineEquivFn {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f g : F → F} (h : AffineEquivFn f g) : EAEquiv f g := by
  rcases h with ⟨L₁, L₂, hfg⟩
  exact ⟨L₁, L₂, AffineMap.const (ZMod 2) F (0 : F), fun x ↦ by simp [hfg]⟩

/-- EA-equivalence implies CCZ-equivalence (Section 2). -/
theorem cczEquiv_of_eaEquiv {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f g : F → F} (h : EAEquiv f g) : CCZEquiv f g := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  rcases h with ⟨L₁, L₂, L₃, hfg⟩
  let Llin : (F × F) ≃ₗ[ZMod 2] (F × F) :=
    { toFun := fun p ↦ (L₂.linear.symm p.1, L₁.linear p.2 + L₃.linear (L₂.linear.symm p.1))
      invFun := fun q ↦ (L₂.linear q.1, L₁.linear.symm (q.2 + L₃.linear q.1))
      map_add' := fun p q ↦ by
        ext
        · simp [map_add]
        · simp [map_add]; ring
      map_smul' := fun c p ↦ by
        ext <;> simp [map_smul]
      left_inv := fun p ↦ by
        ext
        · simp
        · simp [add_assoc, add_self_eq_zero_charTwo]
      right_inv := fun q ↦ by
        ext
        · simp
        · simp [map_add, add_assoc, add_self_eq_zero_charTwo] }
  let c₀ : F × F := (L₂.symm 0, L₁ 0 + L₃ (L₂.symm 0))
  let A : (F × F) ≃ᵃ[ZMod 2] (F × F) := AffineEquiv.ofLinearEquiv Llin 0 c₀
  refine ⟨A, ?_⟩
  have hA : ∀ x y : F, A (x, y) = (L₂.symm x, L₁ y + L₃ (L₂.symm x)) := by
    intro x y
    have hL2s : L₂.symm x = L₂.linear.symm x + L₂.symm 0 := by
      have := L₂.symm.map_vadd 0 x
      simpa [vadd_eq_add] using this
    have hL1y : L₁ y = L₁.linear y + L₁ 0 := by
      have := L₁.map_vadd 0 y
      simpa [vadd_eq_add] using this
    have hL3 : L₃ (L₂.symm x) = L₃.linear (L₂.linear.symm x) + L₃ (L₂.symm 0) := by
      rw [hL2s]
      have := L₃.map_vadd (L₂.symm 0) (L₂.linear.symm x)
      simpa [vadd_eq_add, add_comm] using this
    ext
    · simp only [A, AffineEquiv.ofLinearEquiv_apply, vsub_eq_sub, sub_zero, vadd_eq_add,
        Prod.fst_add, Llin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, c₀]
      exact hL2s.symm
    · simp only [A, AffineEquiv.ofLinearEquiv_apply, vsub_eq_sub, sub_zero, vadd_eq_add,
        Prod.snd_add, Llin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, c₀]
      rw [hL1y, hL3]
      ring
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨x, y⟩, hy, hxy⟩
    change y = f x at hy
    rw [hA] at hxy
    have hu : L₂.symm x = u := congrArg Prod.fst hxy
    have hv : L₁ y + L₃ (L₂.symm x) = v := congrArg Prod.snd hxy
    change v = g u
    rw [← hv, hu, hy, hfg]
    have hx : x = L₂ u := by rw [← hu, L₂.apply_symm_apply]
    rw [hx]
  · intro hv
    change v = g u at hv
    refine ⟨(L₂ u, f (L₂ u)), rfl, ?_⟩
    rw [hA, L₂.symm_apply_apply, ← hfg u, hv]

/-- Every permutation is CCZ-equivalent to its inverse (Section 2). -/
theorem cczEquiv_symm_perm {F : Type*} [Field F] [Algebra (ZMod 2) F] (e : F ≃ F) :
    CCZEquiv e e.symm := by
  let S : (F × F) ≃ₗ[ZMod 2] (F × F) := LinearEquiv.prodComm (ZMod 2) F F
  refine ⟨S.toAffineEquiv, ?_⟩
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨x, y⟩, hy, hxy⟩
    change y = e x at hy
    change (y, x) = (u, v) at hxy
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    change x = e.symm y
    rw [hy, e.symm_apply_apply]
  · intro hv
    change v = e.symm u at hv
    refine ⟨(v, u), ?_, rfl⟩
    change u = e v
    rw [hv, e.apply_symm_apply]

/-! ### Walsh Transform API -/

/-- Sum formula for the integer-valued Walsh transform `walshTransformInt f u v`. -/
theorem walshTransformInt_eq_sum {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → F) (u v : F) :
    walshTransformInt f u v = ∑ x : F, (-1 : ℤ) ^ (absTrace F (u * x + v * f x)).val := by
  rfl

/-- The complex Walsh transform is the cast of the integer Walsh transform. -/
theorem walshTransform_eq_intCast {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → F) (u v : F) :
    walshTransform f u v = (walshTransformInt f u v : ℂ) := by
  unfold walshTransform walshTransformInt
  push_cast
  rfl

/-- The norm of the complex Walsh transform equals the real absolute value of the integer Walsh
transform. -/
theorem norm_walshTransform_eq_abs_int {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → F) (u v : F) :
    ‖walshTransform f u v‖ = |(walshTransformInt f u v : ℝ)| := by
  rw [walshTransform_eq_intCast, Complex.norm_intCast]

/-- Nonlinearity lower bound from an upper bound on `|walshTransformInt f u v|` for all `u` and
`v ≠ 0`. -/
theorem nonlinearity_ge_of_forall_abs_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → F) (M : ℝ) (hM : ∀ u : F, ∀ v : F, v ≠ 0 → |(walshTransformInt f u v : ℝ)| ≤ M) :
    (Fintype.card F : ℝ) / 2 - (1 / 2 : ℝ) * M ≤ nonlinearity f := by
  unfold nonlinearity
  have hne : ((fun w : ℂ ↦ ‖w‖) '' walshSpectrum f).Nonempty :=
    ⟨‖walshTransform f 0 1‖, walshTransform f 0 1, ⟨0, 1, one_ne_zero, rfl⟩, rfl⟩
  have hle : sSup ((fun w : ℂ ↦ ‖w‖) '' walshSpectrum f) ≤ M := by
    apply csSup_le hne
    rintro _ ⟨w, ⟨u, v, hv, rfl⟩, rfl⟩
    dsimp only
    rw [norm_walshTransform_eq_abs_int]
    exact hM u v hv
  linarith

/-- For any `u, v` with `v ≠ 0`, `nonlinearity f ≤ |F|/2 - (1/2) |f^𝒲(u, v)|`. -/
theorem nonlinearity_le_of_walsh {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → F) (u : F) {v : F} (hv : v ≠ 0) :
    nonlinearity f ≤ (Fintype.card F : ℝ) / 2 - (1 / 2 : ℝ) * |(walshTransformInt f u v : ℝ)| := by
  unfold nonlinearity
  have hbdd : BddAbove ((fun w : ℂ ↦ ‖w‖) '' walshSpectrum f) := by
    refine ⟨Fintype.card F, ?_⟩
    rintro _ ⟨w, ⟨u', v', _, rfl⟩, rfl⟩
    dsimp only
    rw [norm_walshTransform_eq_abs_int]
    unfold walshTransformInt
    have hsum : |(∑ x : F, (-1 : ℝ) ^ (absTrace F (u' * x + v' * f x)).val)| ≤
        ∑ _x : F, (1 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro x _
      simp
    simpa using hsum
  have hmem : |(walshTransformInt f u v : ℝ)| ∈ (fun w : ℂ ↦ ‖w‖) '' walshSpectrum f :=
    ⟨walshTransform f u v, ⟨u, v, hv, rfl⟩, norm_walshTransform_eq_abs_int f u v⟩
  have hle : |(walshTransformInt f u v : ℝ)| ≤ sSup ((fun w : ℂ ↦ ‖w‖) '' walshSpectrum f) :=
    le_csSup hbdd hmem
  linarith

/-! ### Polynomial Representation and `2`-Weight API -/

/-- Evaluating `polyRepr f` at any `x ∈ F` recovers `f x`. -/
theorem eval_polyRepr {F : Type*} [Field F] [Fintype F] (f : F → F) (x : F) :
    (polyRepr f).eval x = f x := by
  classical
  unfold polyRepr
  rw [← coe_evalRingHom, map_sum]
  rw [Finset.sum_eq_single x]
  · simp only [coe_evalRingHom, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X, sub_self]
    have hpos : Fintype.card F - 1 ≠ 0 := by
      have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    rw [zero_pow hpos, sub_zero, mul_one]
  · intro a _ hax
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X]
    have hne : x - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hax)
    rw [FiniteField.pow_card_sub_one_eq_one (x - a) hne, sub_self, mul_zero]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Every coefficient of `polyRepr f` at index `≥ Fintype.card F` vanishes. -/
theorem coeff_polyRepr_eq_zero_of_ge {F : Type*} [Field F] [Fintype F]
    (f : F → F) {i : ℕ} (hi : Fintype.card F ≤ i) :
    (polyRepr f).coeff i = 0 := by
  unfold polyRepr
  rw [← lcoeff_apply, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [lcoeff_apply, coeff_C_mul]
  have hdeg : (1 - (X - C a) ^ (Fintype.card F - 1) : F[X]).natDegree < i := by
    have hle : (1 - (X - C a) ^ (Fintype.card F - 1) : F[X]).natDegree ≤
        Fintype.card F - 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_pow_le.trans ?_
      have h1 : (X - C a : F[X]).natDegree = 1 := natDegree_X_sub_C a
      rw [h1, mul_one]
    have h2 : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

/-- `polyRepr f` has `natDegree < Fintype.card F`. -/
theorem natDegree_polyRepr_lt {F : Type*} [Field F] [Fintype F] (f : F → F) :
    (polyRepr f).natDegree < Fintype.card F := by
  by_cases h0 : polyRepr f = 0
  · rw [h0, natDegree_zero]; exact Fintype.card_pos
  · by_contra hle
    push Not at hle
    have hlc := coeff_polyRepr_eq_zero_of_ge f hle
    exact leadingCoeff_ne_zero.mpr h0 hlc

/-- Uniqueness of the reduced polynomial representation of `f : F → F`. -/
theorem polyRepr_eq_of_eval {F : Type*} [Field F] [Fintype F] (f : F → F) (P : F[X])
    (hdeg : ∀ i, Fintype.card F ≤ i → P.coeff i = 0) (heval : ∀ x : F, P.eval x = f x) :
    polyRepr f = P := by
  classical
  set Q := polyRepr f - P
  have hQ0 : Q = 0 := by
    by_contra hne
    have hQdeg : Q.natDegree < Fintype.card F := by
      by_contra hge
      push Not at hge
      have hc : Q.coeff Q.natDegree = 0 := by
        simp [Q, coeff_polyRepr_eq_zero_of_ge f hge, hdeg _ hge]
      exact leadingCoeff_ne_zero.mpr hne hc
    have hroots : ∀ x : F, x ∈ Q.roots := fun x ↦ by
      rw [mem_roots hne, IsRoot.def, eval_sub, eval_polyRepr, heval, sub_self]
    have hcard : Fintype.card F ≤ Q.roots.card := by
      have hsub : Finset.univ.val ≤ Q.roots :=
        (Multiset.le_iff_subset Finset.univ.nodup).mpr (fun x _ ↦ hroots x)
      calc
        Fintype.card F = Finset.univ.val.card := rfl
        _ ≤ Q.roots.card := Multiset.card_le_card hsub
    have hle := card_roots' Q
    omega
  exact sub_eq_zero.mp hQ0

/-- Sum of powers over a finite field: `∑ x : F, x ^ e = -1` if `0 < e` and `(|F| - 1) ∣ e`,
and `0` otherwise. -/
theorem sum_pow_eq_ite {F : Type*} [Field F] [Fintype F] (e : ℕ) :
    (∑ x : F, x ^ e) = if 0 < e ∧ (Fintype.card F - 1) ∣ e then (-1 : F) else 0 := by
  classical
  by_cases he : e = 0
  · subst he
    simp
  · have hpos : 0 < e := Nat.pos_of_ne_zero he
    have hsum : (∑ x : F, x ^ e) = ∑ x : Fˣ, ((x : F) ^ e) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_pow he, zero_add]
      refine Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.ne_of_mem_erase hx))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ by simpa using congrArg Units.val h)
        (fun u _ ↦ ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum, FiniteField.sum_pow_units]
    simp [hpos]

/-- Linearity of `polyRepr` under pointwise addition. -/
theorem polyRepr_add {F : Type*} [Field F] [Fintype F] (f g : F → F) :
    polyRepr (fun x ↦ f x + g x) = polyRepr f + polyRepr g := by
  apply polyRepr_eq_of_eval
  · intro i hi
    rw [coeff_add, coeff_polyRepr_eq_zero_of_ge f hi, coeff_polyRepr_eq_zero_of_ge g hi, add_zero]
  · intro x
    rw [eval_add, eval_polyRepr, eval_polyRepr]

/-- `polyRepr` of a monomial `x ↦ c * x ^ e` with `e < Fintype.card F`. -/
theorem polyRepr_monomial {F : Type*} [Field F] [Fintype F] (c : F) {e : ℕ}
    (he : e < Fintype.card F) :
    polyRepr (fun x : F ↦ c * x ^ e) = C c * X ^ e := by
  apply polyRepr_eq_of_eval
  · intro i hi
    have hne : i ≠ e := by omega
    simp [coeff_C_mul, coeff_X_pow, hne]
  · intro x
    simp

/-- `polyRepr` of a power function `x ↦ x ^ e` with `e < Fintype.card F`. -/
theorem polyRepr_pow {F : Type*} [Field F] [Fintype F] {e : ℕ} (he : e < Fintype.card F) :
    polyRepr (fun x : F ↦ x ^ e) = X ^ e := by
  simpa using polyRepr_monomial (F := F) 1 he

/-- Over a finite field of characteristic `2`, for any `s < Fintype.card F - 1`,
`∑ x : F, f x * x ^ s = (polyRepr f).coeff (Fintype.card F - 1 - s)`. -/
theorem sum_mul_pow_eq_coeff_polyRepr {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (f : F → F) {s : ℕ} (hs : s < Fintype.card F - 1) :
    (∑ x : F, f x * x ^ s) = (polyRepr f).coeff (Fintype.card F - 1 - s) := by
  have heval : ∀ x : F, f x = ∑ i ∈ Finset.range (Fintype.card F), (polyRepr f).coeff i * x ^ i :=
    fun x ↦ by
      rw [← eval_polyRepr f x, eval_eq_sum_range' (natDegree_polyRepr_lt f)]
  calc
    (∑ x : F, f x * x ^ s)
        = ∑ x : F, (∑ i ∈ Finset.range (Fintype.card F),
            (polyRepr f).coeff i * x ^ i) * x ^ s := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [heval x]
    _ = ∑ x : F, ∑ i ∈ Finset.range (Fintype.card F),
          (polyRepr f).coeff i * x ^ (i + s) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← pow_add]
    _ = ∑ i ∈ Finset.range (Fintype.card F),
          (polyRepr f).coeff i * (∑ x : F, x ^ (i + s)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
    _ = (polyRepr f).coeff (Fintype.card F - 1 - s) := by
          rw [Finset.sum_eq_single (Fintype.card F - 1 - s)]
          · rw [sum_pow_eq_ite]
            have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
            have hsum : Fintype.card F - 1 - s + s = Fintype.card F - 1 := by omega
            have hcond : 0 < Fintype.card F - 1 - s + s ∧
                (Fintype.card F - 1) ∣ (Fintype.card F - 1 - s + s) := by
              rw [hsum]; exact ⟨by omega, dvd_refl _⟩
            simp [hcond, neg_eq_self_charTwo]
          · intro i hi hne
            rw [Finset.mem_range] at hi
            rw [sum_pow_eq_ite]
            have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
            have hnot : ¬ (0 < i + s ∧ (Fintype.card F - 1) ∣ (i + s)) := by
              rintro ⟨hpos, ⟨k, hk⟩⟩
              have hk0 : k ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hk; omega
              have hk1 : k = 1 := by
                have : (Fintype.card F - 1) * k < 2 * (Fintype.card F - 1) := by omega
                have hlt : k < 2 := by nlinarith
                omega
              rw [hk1, mul_one] at hk
              exact hne (by omega)
            rw [ite_eq_right (fun h ↦ (hnot h).elim), mul_zero]
          · intro hmem
            exfalso
            have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
            exact hmem (Finset.mem_range.mpr (by omega))

/-! ### `2`-Weight Lemmas -/

/-- `twoWeight 0 = 0`. -/
@[simp]
theorem twoWeight_zero : twoWeight 0 = 0 := by
  simp [twoWeight]

/-- `twoWeight (2 ^ m - 1) = m`. -/
theorem twoWeight_two_pow_sub_one (m : ℕ) : twoWeight (2 ^ m - 1) = m := by
  induction m with
  | zero => simp [twoWeight]
  | succ m ih =>
    unfold twoWeight at ih ⊢
    have h1 : 2 ^ (m + 1) - 1 = 1 + 2 * (2 ^ m - 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    by_cases hm : m = 0
    · subst hm; decide
    · have hne : 2 ^ m - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ m := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hm)
        omega
      rw [h1, Nat.digits_add 2 (by norm_num) 1 (2 ^ m - 1) (by norm_num) (Or.inr hne)]
      simp [ih, add_comm]

/-- Recursive formula for `twoWeight (n / 2)`. -/
theorem twoWeight_eq_mod_add_div (n : ℕ) : twoWeight n = n % 2 + twoWeight (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp [twoWeight]
  · unfold twoWeight
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]
    simp

/-- `twoWeight n = 0` iff `n = 0`. -/
theorem twoWeight_eq_zero_iff (n : ℕ) : twoWeight n = 0 ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · intro h
      by_cases hn : n = 0
      · exact hn
      · rw [twoWeight_eq_mod_add_div] at h
        have hmod : n % 2 = 0 := by omega
        have hdiv : twoWeight (n / 2) = 0 := by omega
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by norm_num)
        have h0 := (ih (n / 2) hlt).mp hdiv
        omega
    · rintro rfl; exact twoWeight_zero

/-- `twoWeight (2 * n) = twoWeight n`. -/
theorem twoWeight_two_mul (n : ℕ) : twoWeight (2 * n) = twoWeight n := by
  rw [twoWeight_eq_mod_add_div]
  simp

/-- `twoWeight (2 ^ k * n) = twoWeight n`. -/
theorem twoWeight_pow_two_mul (k n : ℕ) : twoWeight (2 ^ k * n) = twoWeight n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, twoWeight_two_mul, ih]

/-- For `s < 2 ^ n`, `twoWeight s ≤ n`. -/
theorem twoWeight_le_of_lt_pow {s n : ℕ} (hs : s < 2 ^ n) : twoWeight s ≤ n := by
  induction n generalizing s with
  | zero =>
    have : s = 0 := by omega
    subst this; simp
  | succ n ih =>
    rw [twoWeight_eq_mod_add_div]
    have hdiv : s / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    have hle := ih hdiv
    have hmod : s % 2 ≤ 1 := by omega
    omega

/-- Bitwise complement identity: for `s < 2 ^ n`, `twoWeight (2 ^ n - 1 - s) + twoWeight s = n`. -/
theorem twoWeight_complement_add {s n : ℕ} (hs : s < 2 ^ n) :
    twoWeight (2 ^ n - 1 - s) + twoWeight s = n := by
  induction n generalizing s with
  | zero =>
    have : s = 0 := by omega
    subst this; simp
  | succ n ih =>
    rw [twoWeight_eq_mod_add_div (2 ^ (n + 1) - 1 - s), twoWeight_eq_mod_add_div s]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hdiv_s : s / 2 < 2 ^ n := by omega
    have hdiv_c : (2 ^ (n + 1) - 1 - s) / 2 = 2 ^ n - 1 - s / 2 := by omega
    have hmod_c : (2 ^ (n + 1) - 1 - s) % 2 + s % 2 = 1 := by omega
    rw [hdiv_c]
    have hih := ih hdiv_s
    omega

/-- Splitting `twoWeight` across a bit-shift boundary: for `r < 2 ^ m`,
`twoWeight (2 ^ m * q + r) = twoWeight q + twoWeight r`. -/
theorem twoWeight_pow_two_mul_add {m q r : ℕ} (hr : r < 2 ^ m) :
    twoWeight (2 ^ m * q + r) = twoWeight q + twoWeight r := by
  induction m generalizing q r with
  | zero =>
    have : r = 0 := by omega
    subst this; simp
  | succ m ihm =>
    rw [twoWeight_eq_mod_add_div (2 ^ (m + 1) * q + r), twoWeight_eq_mod_add_div r]
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hmod' : (2 ^ (m + 1) * q + r) % 2 = r % 2 := by
      rw [h2, mul_assoc, Nat.mul_add_mod]
    have hdiv' : (2 ^ (m + 1) * q + r) / 2 = 2 ^ m * q + r / 2 := by
      rw [h2, mul_assoc]; omega
    rw [hmod', hdiv', ihm (by omega)]
    omega

/-- Subadditivity of `twoWeight` under natural-number addition. -/
theorem twoWeight_add_le (a b : ℕ) : twoWeight (a + b) ≤ twoWeight a + twoWeight b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | ind m ih =>
    by_cases hm : m = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb hm; simp
    · subst h
      rw [twoWeight_eq_mod_add_div (a + b), twoWeight_eq_mod_add_div a,
        twoWeight_eq_mod_add_div b]
      have hdiv : (a + b) / 2 = a / 2 + b / 2 + (a % 2 + b % 2) / 2 := by omega
      rw [hdiv]
      by_cases hc : a % 2 + b % 2 < 2
      · have hc0 : (a % 2 + b % 2) / 2 = 0 := by omega
        have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
        rw [hc0, add_zero, hmod]
        have hlt : a / 2 + b / 2 < a + b := by omega
        have hle := ih _ hlt (a / 2) (b / 2) rfl
        omega
      · have hc1 : (a % 2 + b % 2) / 2 = 1 := by omega
        have hmod : (a + b) % 2 = 0 := by omega
        have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 1 := by omega
        rw [hc1, hmod, ha1, hb1]
        have hlt1 : a / 2 + b / 2 + 1 < a + b := by omega
        have h1 := ih _ hlt1 (a / 2 + b / 2) 1 rfl
        have hlt2 : a / 2 + b / 2 < a + b := by omega
        have h2 := ih _ hlt2 (a / 2) (b / 2) rfl
        have hw1 : twoWeight 1 = 1 := by decide
        omega

/-- Reducing modulo `2 ^ n - 1` cannot increase `twoWeight`. -/
theorem twoWeight_mod_two_pow_sub_one_le {a n : ℕ} (hn : 1 ≤ n) :
    twoWeight (a % (2 ^ n - 1)) ≤ twoWeight a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases hlt : a < 2 ^ n - 1
    · rw [Nat.mod_eq_of_lt hlt]
    · push Not at hlt
      have h2n : 2 ≤ 2 ^ n := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      by_cases heq : a = 2 ^ n - 1
      · rw [heq, Nat.mod_self, twoWeight_zero]
        exact Nat.zero_le _
      · have hge : 2 ^ n ≤ a := by omega
        have hq : 0 < a / 2 ^ n := Nat.div_pos hge (by positivity)
        set q := a / 2 ^ n
        set r := a % 2 ^ n
        have ha_eq : 2 ^ n * q + r = a := Nat.div_add_mod a (2 ^ n)
        have hqr_lt : q + r < a := by nlinarith
        have hmod : a % (2 ^ n - 1) = (q + r) % (2 ^ n - 1) := by
          have h1 : a = (2 ^ n - 1) * q + (q + r) := by
            have : 1 ≤ 2 ^ n := by omega
            zify [this]
            zify at ha_eq
            linarith
          rw [h1, Nat.mul_add_mod]
        rw [hmod]
        refine (ih (q + r) hqr_lt).trans ?_
        have hr : r < 2 ^ n := Nat.mod_lt a (by positivity)
        rw [← ha_eq, twoWeight_pow_two_mul_add hr]
        exact twoWeight_add_le q r

/-- Multiplying by `2` modulo `2 ^ n - 1` preserves `twoWeight` on `{0, ..., 2 ^ n - 2}`. -/
theorem twoWeight_two_mul_mod_eq {s n : ℕ} (hn : 1 ≤ n) (hs : s < 2 ^ n - 1) :
    twoWeight ((2 * s) % (2 ^ n - 1)) = twoWeight s := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  by_cases hhalf : 2 * s < 2 ^ n
  · have hlt : 2 * s < 2 ^ n - 1 := by
      have : 2 * s ≠ 2 ^ n - 1 := by
        have heven : Even (2 ^ n) := Even.pow_of_ne_zero even_two (by omega)
        rcases heven with ⟨t, ht⟩
        omega
      omega
    rw [Nat.mod_eq_of_lt hlt, twoWeight_two_mul]
  · push Not at hhalf
    have hlt2 : 2 * s < 2 * (2 ^ n - 1) := by omega
    have hmod : (2 * s) % (2 ^ n - 1) = 2 * s - (2 ^ n - 1) := by
      have hsub : 2 * s = (2 ^ n - 1) + (2 * s - (2 ^ n - 1)) := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ']
    have hsub2 : 2 * s - (2 ^ n - 1) = 2 * (s - 2 ^ (n - 1)) + 1 := by omega
    rw [hsub2, twoWeight_eq_mod_add_div]
    have hm1 : (2 * (s - 2 ^ (n - 1)) + 1) % 2 = 1 := by omega
    have hd1 : (2 * (s - 2 ^ (n - 1)) + 1) / 2 = s - 2 ^ (n - 1) := by omega
    rw [hm1, hd1]
    have hs_eq : s = 2 ^ (n - 1) * 1 + (s - 2 ^ (n - 1)) := by omega
    have hrem : s - 2 ^ (n - 1) < 2 ^ (n - 1) := by omega
    have hsplit : ∀ (m q r : ℕ), r < 2 ^ m →
        twoWeight (2 ^ m * q + r) = twoWeight q + twoWeight r := by
      intro m
      induction m with
      | zero =>
        intro q r hr
        have : r = 0 := by omega
        subst this; simp
      | succ m ihm =>
        intro q r hr
        rw [twoWeight_eq_mod_add_div (2 ^ (m + 1) * q + r), twoWeight_eq_mod_add_div r]
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have hmod' : (2 ^ (m + 1) * q + r) % 2 = r % 2 := by
          rw [h2, mul_assoc, Nat.mul_add_mod]
        have hdiv' : (2 ^ (m + 1) * q + r) / 2 = 2 ^ m * q + r / 2 := by
          rw [h2, mul_assoc]; omega
        rw [hmod', hdiv', ihm q (r / 2) (by omega)]
        omega
    have hw1 : twoWeight 1 = 1 := by decide
    have := hsplit (n - 1) 1 (s - 2 ^ (n - 1)) hrem
    rw [← hs_eq, hw1] at this
    omega

/-! ### Algebraic Degree API -/

private lemma algDegSet_bddAbove {F : Type*} [Field F] [Fintype F] (f : F → F) :
    BddAbove {w : ℕ | ∃ i < Fintype.card F, (polyRepr f).coeff i ≠ 0 ∧ twoWeight i = w} := by
  refine ⟨((Finset.range (Fintype.card F)).image twoWeight).sup id, ?_⟩
  rintro w ⟨i, hi, _, rfl⟩
  exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)

/-- Characterization of `hasTermOfAlgDeg f r` via nonzero coefficients of `polyRepr f`. -/
theorem hasTermOfAlgDeg_iff_exists {F : Type*} [Field F] [Fintype F] (f : F → F) (r : ℕ) :
    hasTermOfAlgDeg f r ↔ ∃ i < Fintype.card F, (polyRepr f).coeff i ≠ 0 ∧ twoWeight i = r := by
  rfl

/-- If `f` has a term of algebraic degree `r`, then `r ≤ algDeg f`. -/
theorem le_algDeg_of_hasTermOfAlgDeg {F : Type*} [Field F] [Fintype F]
    {f : F → F} {r : ℕ} (h : hasTermOfAlgDeg f r) : r ≤ algDeg f :=
  le_csSup (algDegSet_bddAbove f) h

/-- Characterization of `algDeg f ≤ d`. -/
theorem algDeg_le_iff {F : Type*} [Field F] [Fintype F] (f : F → F) (d : ℕ) :
    algDeg f ≤ d ↔ ∀ i < Fintype.card F, (polyRepr f).coeff i ≠ 0 → twoWeight i ≤ d := by
  constructor
  · intro h i hi hne
    exact (le_algDeg_of_hasTermOfAlgDeg ⟨i, hi, hne, rfl⟩).trans h
  · intro h
    by_cases hne : {w : ℕ | ∃ i < Fintype.card F, (polyRepr f).coeff i ≠ 0 ∧
        twoWeight i = w}.Nonempty
    · exact csSup_le hne (by rintro w ⟨i, hi, hc, rfl⟩; exact h i hi hc)
    · unfold algDeg
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- If `algDeg f > 0`, then `f` has a term of algebraic degree `algDeg f`. -/
theorem hasTermOfAlgDeg_algDeg {F : Type*} [Field F] [Fintype F]
    {f : F → F} (hpos : 0 < algDeg f) : hasTermOfAlgDeg f (algDeg f) := by
  have hne : {w : ℕ | ∃ i < Fintype.card F, (polyRepr f).coeff i ≠ 0 ∧
      twoWeight i = w}.Nonempty := by
    by_contra hempty
    have h0 : algDeg f = 0 := by
      unfold algDeg
      rw [Set.not_nonempty_iff_eq_empty.mp hempty]
      simp
    omega
  exact Nat.sSup_mem hne (algDegSet_bddAbove f)

/-- `algDeg (f + g) ≤ max (algDeg f) (algDeg g)`. -/
theorem algDeg_add_le {F : Type*} [Field F] [Fintype F] (f g : F → F) :
    algDeg (fun x ↦ f x + g x) ≤ max (algDeg f) (algDeg g) := by
  rw [algDeg_le_iff]
  intro i hi hne
  rw [polyRepr_add, coeff_add] at hne
  by_cases hf : (polyRepr f).coeff i = 0
  · rw [hf, zero_add] at hne
    exact (le_algDeg_of_hasTermOfAlgDeg ⟨i, hi, hne, rfl⟩).trans (le_max_right _ _)
  · exact (le_algDeg_of_hasTermOfAlgDeg ⟨i, hi, hf, rfl⟩).trans (le_max_left _ _)

/-- If `algDeg g < algDeg f`, then `algDeg (f + g) = algDeg f`. -/
theorem algDeg_add_eq_left_of_lt {F : Type*} [Field F] [Fintype F]
    {f g : F → F} (hlt : algDeg g < algDeg f) :
    algDeg (fun x ↦ f x + g x) = algDeg f := by
  apply le_antisymm
  · exact (algDeg_add_le f g).trans (max_le le_rfl hlt.le)
  · rcases hasTermOfAlgDeg_algDeg (Nat.zero_le (algDeg g) |>.trans_lt hlt) with ⟨i, hi, hne, hw⟩
    have hg0 : (polyRepr g).coeff i = 0 := by
      by_contra hgn
      have := le_algDeg_of_hasTermOfAlgDeg ⟨i, hi, hgn, hw⟩
      omega
    have hfg : (polyRepr (fun x ↦ f x + g x)).coeff i ≠ 0 := by
      rw [polyRepr_add, coeff_add, hg0, add_zero]
      exact hne
    exact le_algDeg_of_hasTermOfAlgDeg ⟨i, hi, hfg, hw⟩

/-- Algebraic degree of a power function `x ↦ x ^ e` with `e < Fintype.card F` is `twoWeight e`. -/
theorem algDeg_pow {F : Type*} [Field F] [Fintype F] {e : ℕ} (he : e < Fintype.card F) :
    algDeg (fun x : F ↦ x ^ e) = twoWeight e := by
  apply le_antisymm
  · rw [algDeg_le_iff]
    intro i hi hne
    rw [polyRepr_pow he, coeff_X_pow] at hne
    have : i = e := by
      by_contra h; simp [h] at hne
    subst this; exact le_rfl
  · refine le_algDeg_of_hasTermOfAlgDeg ⟨e, he, ?_, rfl⟩
    rw [polyRepr_pow he, coeff_X_pow_self]
    exact one_ne_zero

/-- Algebraic degree of a constant function is `0`. -/
theorem algDeg_const {F : Type*} [Field F] [Fintype F] (c : F) :
    algDeg (fun _ : F ↦ c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [algDeg_le_iff]
  intro i hi hne
  have hpr : polyRepr (fun _ : F ↦ c) = C c := by
    simpa using polyRepr_monomial (F := F) c (e := 0) Fintype.card_pos
  rw [hpr, coeff_C] at hne
  have : i = 0 := by
    by_contra h; simp [h] at hne
  subst this; simp

/-- Every function on `𝔽_{2^n}` has algebraic degree at most `n`. -/
theorem algDeg_le_card_exp {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hcard : Fintype.card F = 2 ^ n) (f : F → F) :
    algDeg f ≤ n := by
  rw [algDeg_le_iff]
  intro i hi _
  rw [hcard] at hi
  exact twoWeight_le_of_lt_pow hi

/-- Every permutation on `𝔽_{2^n}` (`n ≥ 2`) has algebraic degree at most `n - 1`. -/
theorem algDeg_le_sub_one_of_bijective {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card F = 2 ^ n)
    {f : F → F} (hf : Function.Bijective f) :
    algDeg f ≤ n - 1 := by
  rw [algDeg_le_iff]
  intro i hi hne
  have hle : twoWeight i ≤ n := twoWeight_le_of_lt_pow (hcard ▸ hi)
  by_contra hgt
  have hwi : twoWeight i = n := by omega
  have hi_eq : i = 2 ^ n - 1 := by
    have hcomp := twoWeight_complement_add (s := i) (n := n) (hcard ▸ hi)
    have h0 : twoWeight (2 ^ n - 1 - i) = 0 := by omega
    have hz : 2 ^ n - 1 - i = 0 := (twoWeight_eq_zero_iff _).mp h0
    have : i < 2 ^ n := hcard ▸ hi
    omega
  subst hi_eq
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcoeff := sum_mul_pow_eq_coeff_polyRepr f (s := 0) (by omega)
  simp only [pow_zero, mul_one, Nat.sub_zero, hcard] at hcoeff
  have hsum : ∑ x : F, f x = ∑ y : F, y :=
    Fintype.sum_bijective f hf _ _ fun _ ↦ rfl
  have hsum0 : ∑ y : F, y = 0 := by
    have h1 : (∑ y : F, y ^ 1) = 0 := by
      rw [sum_pow_eq_ite]
      have hnot : ¬ (0 < 1 ∧ (Fintype.card F - 1) ∣ 1) := by
        rintro ⟨_, hdvd⟩
        have hlt : 1 < Fintype.card F - 1 := by
          rw [hcard]
          have : 4 ≤ 2 ^ n := by
            calc
              4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
          omega
        exact Nat.not_dvd_of_pos_of_lt (by norm_num) hlt hdvd
      rw [ite_eq_right (fun h ↦ (hnot h).elim)]
    simpa using h1
  rw [hsum, hsum0] at hcoeff
  exact hne hcoeff.symm

/-! ### Dobbertin Construction API -/

/-- The Dobbertin exponent satisfies `0 < dobbertinExp k` for `k ≥ 1`. -/
theorem dobbertinExp_pos {k : ℕ} (hk : 1 ≤ k) : 0 < dobbertinExp k := by
  unfold dobbertinExp
  have h1 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 0 ≤ 2 ^ (2 * k) := Nat.zero_le _
  have h3 : 0 ≤ 2 ^ (3 * k) := Nat.zero_le _
  have h4 : 0 ≤ 2 ^ (4 * k) := Nat.zero_le _
  omega

/-- Additive form `dobbertinExp k + 1 = 2^(4k) + 2^(3k) + 2^(2k) + 2^k`. -/
theorem dobbertinExp_add_one (k : ℕ) :
    dobbertinExp k + 1 = 2 ^ (4 * k) + 2 ^ (3 * k) + 2 ^ (2 * k) + 2 ^ k := by
  unfold dobbertinExp
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 0 ≤ 2 ^ (2 * k) := Nat.zero_le _
  have h3 : 0 ≤ 2 ^ (3 * k) := Nat.zero_le _
  have h4 : 0 ≤ 2 ^ (4 * k) := Nat.zero_le _
  omega

/-- Additive form `dobbertinExp k + 2 = 2^(4k) + 2^(3k) + 2^(2k) + 2^k + 1`. -/
theorem dobbertinExp_add_two (k : ℕ) :
    dobbertinExp k + 2 = 2 ^ (4 * k) + 2 ^ (3 * k) + 2 ^ (2 * k) + 2 ^ k + 1 := by
  have h := dobbertinExp_add_one k
  omega

/-- Over any finite field `F`, the power map `x ↦ x ^ e` (`e ≥ 1`) is bijective if and only if
`Nat.Coprime e (Fintype.card F - 1)`. -/
theorem bijective_pow_iff_coprime {F : Type*} [Field F] [Fintype F] {e : ℕ} (he : 1 ≤ e) :
    Function.Bijective (fun x : F ↦ x ^ e) ↔ Nat.Coprime e (Fintype.card F - 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcardU : Nat.card Fˣ = Fintype.card F - 1 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  constructor
  · intro hbij
    by_contra hnc
    have hg1 : 1 < Nat.gcd e (Fintype.card F - 1) := by
      have hne1 : Nat.gcd e (Fintype.card F - 1) ≠ 1 := hnc
      have hpos : 0 < Nat.gcd e (Fintype.card F - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      omega
    set g := Nat.gcd e (Fintype.card F - 1)
    have hge : g ∣ e := Nat.gcd_dvd_left _ _
    have hgq : g ∣ Fintype.card F - 1 := Nat.gcd_dvd_right _ _
    rcases IsCyclic.exists_generator (α := Fˣ) with ⟨u, hu⟩
    have hord : orderOf u = Fintype.card F - 1 := by
      rw [← hcardU, orderOf_eq_card_of_forall_mem_zpowers hu]
    set m := (Fintype.card F - 1) / g
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hgq) (by omega)
    have hm_lt : m < orderOf u := by
      rw [hord]
      exact Nat.div_lt_self (by omega) hg1
    have hum_ne : u ^ m ≠ 1 := pow_ne_one_of_lt_orderOf hm_pos.ne' hm_lt
    have hum_pow : ((u ^ m : Fˣ) : F) ^ e = (1 : F) ^ e := by
      rw [one_pow, ← Units.val_pow_eq_pow_val, ← pow_mul]
      rcases hge with ⟨t, ht⟩
      have hmul : m * e = (Fintype.card F - 1) * t := by
        rw [ht, ← mul_assoc, Nat.div_mul_cancel hgq]
      rw [hmul, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, Units.val_one]
    have heq := hbij.injective hum_pow
    exact hum_ne (Units.ext heq)
  · intro hcop
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    dsimp only at hxy
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by omega)] at hxy
      exact (eq_zero_of_pow_eq_zero hxy.symm).symm
    · by_cases hy : y = 0
      · subst hy
        rw [zero_pow (by omega)] at hxy
        exact eq_zero_of_pow_eq_zero hxy
      · have hdiv_ne : x / y ≠ 0 := div_ne_zero hx hy
        have hpe : (x / y) ^ e = 1 := by
          rw [div_pow, hxy, div_self (pow_ne_zero e hy)]
        have hpq : (x / y) ^ (Fintype.card F - 1) = 1 :=
          FiniteField.pow_card_sub_one_eq_one _ hdiv_ne
        have hdvd : orderOf (x / y) ∣ Nat.gcd e (Fintype.card F - 1) :=
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpe) (orderOf_dvd_of_pow_eq_one hpq)
        rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
        have h1 : x / y = 1 := orderOf_eq_one_iff.mp hdvd
        exact (div_eq_one_iff_eq hy).mp h1

/-- Upper bound `dobbertinExp k + s < 2^(5k) - 1` for all `s < 2^k` and `k ≥ 1`. -/
theorem dobbertinExp_add_lt {k s : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k) :
    dobbertinExp k + s < 2 ^ (5 * k) - 1 := by
  unfold dobbertinExp
  set q := 2 ^ k
  have hq : 2 ≤ q := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hq2 : 2 ^ (2 * k) = q ^ 2 := by rw [mul_comm, pow_mul]
  have hq3 : 2 ^ (3 * k) = q ^ 3 := by rw [mul_comm, pow_mul]
  have hq4 : 2 ^ (4 * k) = q ^ 4 := by rw [mul_comm, pow_mul]
  have hq5 : 2 ^ (5 * k) = q ^ 5 := by rw [mul_comm, pow_mul]
  rw [hq2, hq3, hq4, hq5]
  have h2 : 2 * q ≤ q ^ 2 := by nlinarith
  have h3 : q ^ 2 + 2 * q ≤ q ^ 3 := by nlinarith
  have h4 : q ^ 3 + q ^ 2 + 2 * q ≤ q ^ 4 := by nlinarith
  have h5 : 2 * q ^ 4 ≤ q ^ 5 := by nlinarith
  have hpos1 : 1 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q := by nlinarith
  have hpos5 : 1 ≤ q ^ 5 := by nlinarith
  omega

/-- Over the subfield `K ≃ 𝔽_{2^k}`, the Dobbertin power `x^d` agrees with `x^3`. -/
theorem pow_dobbertinExp_eq_cube_of_mem {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {k : ℕ} (hk : 1 ≤ k) (hcardK : Fintype.card K = 2 ^ k) (y : K) :
    (algebraMap K L y) ^ dobbertinExp k = algebraMap K L (y ^ 3) := by
  rw [← map_pow]
  congr 1
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (dobbertinExp_pos hk).ne', zero_pow (by norm_num)]
  · have hpow : ∀ m : ℕ, y ^ (2 ^ (m * k)) = y := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have : 2 ^ ((m + 1) * k) = 2 ^ (m * k) * 2 ^ k := by
          rw [← pow_add]; congr 1; ring
        rw [this, pow_mul, ih]
        simpa [hcardK] using FiniteField.pow_card y
    have hd : dobbertinExp k + 1 =
        2 ^ (4 * k) + 2 ^ (3 * k) + 2 ^ (2 * k) + 2 ^ (1 * k) := by
      unfold dobbertinExp
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 0 ≤ 2 ^ (2 * k) := Nat.zero_le _
      have h3 : 0 ≤ 2 ^ (3 * k) := Nat.zero_le _
      have h4 : 0 ≤ 2 ^ (4 * k) := Nat.zero_le _
      rw [one_mul]; omega
    have hmul : y ^ dobbertinExp k * y = y ^ 3 * y := by
      calc
        y ^ dobbertinExp k * y = y ^ (dobbertinExp k + 1) := (pow_succ y _).symm
        _ = y ^ (2 ^ (4 * k)) * y ^ (2 ^ (3 * k)) * y ^ (2 ^ (2 * k)) * y ^ (2 ^ (1 * k)) := by
          rw [hd, pow_add, pow_add, pow_add]
        _ = y * y * y * y := by rw [hpow 4, hpow 3, hpow 2, hpow 1]
        _ = y ^ 3 * y := by ring
    exact mul_right_cancel₀ hy hmul

/-- Subfield membership characterization: `x ∈ range (algebraMap K L)` iff `x^(2^k) = x`. -/
theorem mem_range_algebraMap_iff_pow_eq {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {k : ℕ} (hcardK : Fintype.card K = 2 ^ k) (x : L) :
    x ∈ Set.range (algebraMap K L) ↔ x ^ (2 ^ k) = x := by
  rw [← hcardK]
  exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := K) (L := L) x).symm

/-- Value of `extendSubfield` on `algebraMap K L y`. -/
theorem extendSubfield_algebraMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    (g : K → K) (y : K) :
    extendSubfield K L g (algebraMap K L y) = algebraMap K L (g y) := by
  classical
  unfold extendSubfield
  have hex : ∃ z : K, algebraMap K L z = algebraMap K L y := ⟨y, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  exact congrArg g ((algebraMap K L).injective hex.choose_spec)

/-- The formula `G(x) + (G(x) + x^d)(x + x^(2^k))^(2^(5k) - 1)` is independent of the choice of
extension `G : L → L` of `g : K → K` outside `K`. -/
theorem dobbertinModified_eq_formula {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (g : K → K) (G : L → L) (hG : ∀ y : K, G (algebraMap K L y) = algebraMap K L (g y)) (x : L) :
    dobbertinModified K L k g x =
      G x + (G x + x ^ dobbertinExp k) * (x + x ^ (2 ^ k)) ^ (2 ^ (5 * k) - 1) := by
  unfold dobbertinModified
  by_cases hx : x ∈ Set.range (algebraMap K L)
  · rcases hx with ⟨y, rfl⟩
    have hpow : (algebraMap K L y) ^ (2 ^ k) = algebraMap K L y :=
      (mem_range_algebraMap_iff_pow_eq hcardK _).mp ⟨y, rfl⟩
    have h0 : algebraMap K L y + (algebraMap K L y) ^ (2 ^ k) = 0 := by
      rw [hpow, add_self_eq_zero_charTwo]
    have hne : 2 ^ (5 * k) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (5 * k) := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0, zero_pow hne, mul_zero, mul_zero, add_zero, add_zero,
      extendSubfield_algebraMap, hG y]
  · have hne0 : x + x ^ (2 ^ k) ≠ 0 := by
      intro h0
      have hpow : x ^ (2 ^ k) = x := (eq_of_add_eq_zero_charTwo h0).symm
      exact hx ((mem_range_algebraMap_iff_pow_eq hcardK x).mpr hpow)
    have h1 : (x + x ^ (2 ^ k)) ^ (2 ^ (5 * k) - 1) = 1 := by
      rw [← hcardL]
      exact FiniteField.pow_card_sub_one_eq_one _ hne0
    rw [h1, mul_one, mul_one]
    have hcancel : ∀ a b : L, a + (a + b) = b := fun a b ↦ by
      rw [← add_assoc, add_self_eq_zero_charTwo, zero_add]
    rw [hcancel, hcancel]

/-- On the subfield `K`, `dobbertinModified K L k g` equals `g`. -/
theorem dobbertinModified_algebraMap {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (g : K → K) (y : K) :
    dobbertinModified K L k g (algebraMap K L y) = algebraMap K L (g y) := by
  unfold dobbertinModified
  have hpow : (algebraMap K L y) ^ (2 ^ k) = algebraMap K L y :=
    (mem_range_algebraMap_iff_pow_eq hcardK _).mp ⟨y, rfl⟩
  have h0 : algebraMap K L y + (algebraMap K L y) ^ (2 ^ k) = 0 := by
    rw [hpow, add_self_eq_zero_charTwo]
  have hne : 2 ^ (5 * k) - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ (5 * k) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [h0, zero_pow hne, mul_zero, add_zero, extendSubfield_algebraMap]

/-- Outside the subfield `K`, `dobbertinModified K L k g` equals `x ^ dobbertinExp k`. -/
theorem dobbertinModified_of_notMem {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ}
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (g : K → K) {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    dobbertinModified K L k g x = x ^ dobbertinExp k := by
  unfold dobbertinModified
  have hne0 : x + x ^ (2 ^ k) ≠ 0 := by
    intro h0
    have hpow : x ^ (2 ^ k) = x := (eq_of_add_eq_zero_charTwo h0).symm
    exact hx ((mem_range_algebraMap_iff_pow_eq hcardK x).mpr hpow)
  have h1 : (x + x ^ (2 ^ k)) ^ (2 ^ (5 * k) - 1) = 1 := by
    rw [← hcardL]
    exact FiniteField.pow_card_sub_one_eq_one _ hne0
  rw [h1, mul_one, ← add_assoc, add_self_eq_zero_charTwo, zero_add]

end Papers.arxiv_2103_10687

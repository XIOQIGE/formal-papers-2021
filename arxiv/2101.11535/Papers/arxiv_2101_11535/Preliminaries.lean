module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijing Zheng, Haibin Kan, Yanjun Li, Jie
   Peng, Deng Tang, "Constructing New APN Functions Through Relative Trace Functions",
   arXiv:2101.11535v1, https://arxiv.org/abs/2101.11535v1, DOI:
   https://doi.org/10.1109/tit.2022.3186899. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CubicEquations
public import PaperLib.FieldTheory.Finite.DifferentialUniformity

/-!
# Preliminaries on Quadratic Subfields, Relative Traces, and APN Pair Functions

Foundational definitions and structural lemmas for constructing quadratic APN functions via
relative traces over binary extension fields `E` of order `2 ^ (2 * m)` (`arXiv:2101.11535v1`):

1. **Half-degree subfield (`subFieldHalf`)**: the Frobenius-fixed intermediate field
   `{x : E | x ^ (2 ^ m) = x}` over `ZMod 2`, its degree `m`, cardinality `2 ^ m`, quadratic
   extension structure `Algebra.IsQuadraticExtension (subFieldHalf E m) E`, universal cubeness for
   odd `m`, and coprime-Frobenius fixed-point reductions to `{0, 1}`.
2. **Relative trace (`relTraceHalf`)**: `x ↦ x + x ^ (2 ^ m)`, additivity and
   Frobenius commutation in characteristic `2`, `(subFieldHalf E m)`-linearity, kernel and image
   identifications, and identification with `Algebra.trace (subFieldHalf E m) E`.
3. **Relative trace pair functions (`relativeTracePairFn`)**: functions of the form
   `x ↦ a * relTraceHalf m (F x) + a ^ (2 ^ m) * relTraceHalf m (G x)` with algebraic degree
   bound `≤ 2` and the quadratic APN characterization (`isAPN_relativeTracePairFn_iff`,
   `isAPN_relativeTracePairFn_iff_of_isQuadratic`).
4. **Paper function families**: Gold-type pairs (`goldPairFn`), general quadratic binomial pairs
   (`binomialPairFn`), cubic-binomial pairs (`cubicBinomialPairFn`),
   Budaghyan–Helleseth–Kaleyski quadrinomials (`bhkQuadrinomial`), and family F10
   representatives (`f10FamilyFn`).

## Main declarations

- `subFieldHalf`, `subFieldHalf_def`, `mem_subFieldHalf`, `pow_two_pow_mul_two_eq_self`,
  `finrank_subFieldHalf`, `natCard_subFieldHalf`, `isQuadraticExtension_subFieldHalf`,
  `isCube_of_mem_subFieldHalf`, `mem_bot_of_mem_subFieldHalf_one`,
  `pow_two_pow_eq_self_of_coprime_mem_subFieldHalf`, `pow_two_pow_subFieldHalf_coprime`.
- `relTraceHalf`, `relTraceHalf_def`, `relTraceHalf_apply`, `relTraceHalf_zero`,
  `relTraceHalf_add`, `relTraceHalf_pow_two_pow`, `relTraceHalf_mul_of_mem`,
  `relTraceHalf_eq_zero_iff_mem_subFieldHalf`, `relTraceHalf_mem_subFieldHalf`,
  `relTraceHalf_eq_algebraTrace`.
- `relativeTracePairFn`, `relativeTracePairFn_def`, `relativeTracePairFn_apply`,
  `relativeTracePairFn_zero`, `quadDelta_relativeTracePairFn`,
  `algebraicDegree_comp_pow_two_pow_right`, `algebraicDegree_relativeTracePairFn_le`,
  `isAPN_relativeTracePairFn_iff`, `isAPN_relativeTracePairFn_iff_of_isQuadratic`.
- `goldPairFn`, `goldPairFn_def`, `goldPairFn_apply`, `goldPairFn_eq_relativeTracePairFn`,
  `algebraicDegree_monomial_two_pow_add_one_le`, `isAPN_goldPairFn_iff`.
- `binomialPairFn`, `binomialPairFn_def`, `binomialPairFn_apply`,
  `algebraicDegree_binomialPairFn_le`, `isAPN_binomialPairFn_iff`, `cubicBinomialPairFn`,
  `cubicBinomialPairFn_def`, `cubicBinomialPairFn_apply`,
  `cubicBinomialPairFn_eq_relativeTracePairFn`, `isAPN_cubicBinomialPairFn_iff`.
- `bhkQuadrinomial`, `bhkQuadrinomial_def`, `bhkQuadrinomial_apply`, `f10FamilyFn`,
  `f10FamilyFn_def`, `f10FamilyFn_apply`.

## Source correspondence

- `main.tex` (`arXiv:2101.11535v1`):
  - Section 1 (`g_s(x)`, equation `(1)`): `bhkQuadrinomial`, `relativeTracePairFn`, `goldPairFn`,
    `binomialPairFn`, `cubicBinomialPairFn`.
  - Section 2 (Lemma 2.1, system `(2)`):
    `isAPN_relativeTracePairFn_iff`, `isAPN_relativeTracePairFn_iff_of_isQuadratic`.
  - Section 3 (Remark 3.7, equations `(10)` and `(11)`):
    `f10FamilyFn`, `isAPN_goldPairFn_iff`, `isAPN_binomialPairFn_iff`,
    `isAPN_cubicBinomialPairFn_iff`.
-/

public section

namespace Papers.arxiv_2101_11535

open FiniteField

/-! ### 1. Quadratic Subfield `subFieldHalf` -/

section SubFieldHalf

/-- The half-degree Frobenius-fixed subfield `{x : E | x ^ (2 ^ m) = x}` over `ZMod 2`. -/
@[expose]
noncomputable def subFieldHalf (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) :
    IntermediateField (ZMod 2) E :=
  IntermediateField.frobeniusPow (ZMod 2) E m
theorem subFieldHalf_def (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) :
    subFieldHalf E m = IntermediateField.frobeniusPow (ZMod 2) E m := rfl
@[simp, grind =]
theorem mem_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ} {x : E} :
    x ∈ subFieldHalf E m ↔ x ^ (2 ^ m) = x := by
  rw [subFieldHalf_def, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

private lemma pos_of_natCard_eq_two_pow_two_mul {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) : 0 < m := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hlt : 1 < Nat.card E := Finite.one_lt_card
  rw [hE] at hlt
  by_contra hm0
  have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
  rw [hm', mul_zero, pow_zero] at hlt; omega

/-- In a field of cardinality `2 ^ (2 * m)`, every element satisfies `x ^ (2 ^ (2 * m)) = x`. -/
theorem pow_two_pow_mul_two_eq_self {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) : x ^ (2 ^ (2 * m)) = x := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have : Fintype E := Fintype.ofFinite E
  rw [← hE, Nat.card_eq_fintype_card]; exact FiniteField.pow_card x

private lemma pow_two_pow_pow_two_pow {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) : (x ^ (2 ^ m)) ^ (2 ^ m) = x := by
  rw [← pow_mul, ← pow_add, ← two_mul, pow_two_pow_mul_two_eq_self hE]

private lemma finrank_zmod_two_eq {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (hE : Nat.card E = 2 ^ n) : Module.finrank (ZMod 2) E = n := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E)
  rw [Nat.card_zmod, hE] at hcard; exact (Nat.pow_right_injective le_rfl hcard).symm

/-- When `Nat.card E = 2 ^ (2 * m)`, `subFieldHalf E m` has degree `m` over `ZMod 2`. -/
theorem finrank_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) : Module.finrank (ZMod 2) (subFieldHalf E m) = m := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hdvd : m ∣ Module.finrank (ZMod 2) E := by
    rw [finrank_zmod_two_eq hE]; exact dvd_mul_left m 2
  rw [subFieldHalf_def]; exact IntermediateField.finrank_frobeniusPow_of_dvd hdvd

/-- When `Nat.card E = 2 ^ (2 * m)`, `subFieldHalf E m` has cardinality `2 ^ m`. -/
theorem natCard_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) : Nat.card (subFieldHalf E m) = 2 ^ m := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have : Finite (subFieldHalf E m) := Subtype.finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_subFieldHalf hE, Nat.card_zmod]

/-- When `Nat.card E = 2 ^ (2 * m)`, `E` is a quadratic extension of `subFieldHalf E m`. -/
theorem isQuadraticExtension_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) : Algebra.IsQuadraticExtension (subFieldHalf E m) E := by
  have hm : 0 < m := pos_of_natCard_eq_two_pow_two_mul hE
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hmul := Module.finrank_mul_finrank (ZMod 2) (subFieldHalf E m) E
  rw [finrank_subFieldHalf hE, finrank_zmod_two_eq hE, mul_comm 2 m] at hmul
  exact {
    toFree := Module.Free.of_divisionRing _ _
    finrank_eq_two' := Nat.eq_of_mul_eq_mul_left hm hmul }

/-- When `Odd m` and `Nat.card E = 2 ^ (2 * m)`, every element of `subFieldHalf E m` is a cube
in `E`. -/
theorem isCube_of_mem_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E}
    (hx : x ∈ subFieldHalf E m) : IsCube x :=
  (isCube_of_natCard_eq_two_pow_odd (natCard_subFieldHalf hE) hodd ⟨x, hx⟩).map
    (subFieldHalf E m).val

private lemma eq_zero_or_one_of_sq_eq_self {E : Type*} [Field E] {x : E} (hx : x ^ 2 = x) :
    x = 0 ∨ x = 1 := by
  have hmul : x * (x - 1) = 0 := by linear_combination hx
  rcases mul_eq_zero.mp hmul with rfl | h1
  · exact Or.inl rfl
  · exact Or.inr (sub_eq_zero.mp h1)

/-- An element belongs to `subFieldHalf E 1` if and only if it equals `0` or `1`. -/
theorem mem_bot_of_mem_subFieldHalf_one {E : Type*} [Field E] [Algebra (ZMod 2) E] {x : E} :
    x ∈ subFieldHalf E 1 ↔ x = 0 ∨ x = 1 := by
  rw [mem_subFieldHalf, pow_one]
  exact ⟨eq_zero_or_one_of_sq_eq_self, by rintro (rfl | rfl) <;> simp⟩

private lemma pow_two_pow_mul_eq_self {M : Type*} [Monoid M] {x : M} {d : ℕ}
    (hx : x ^ (2 ^ d) = x) (u : ℕ) : x ^ (2 ^ (d * u)) = x := by
  induction u with
  | zero => simp
  | succ u ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

private lemma pow_sq_of_mul_eq_mul_add_one {M : Type*} [Monoid M] {x : M} {a b u v : ℕ}
    (ha : x ^ (2 ^ a) = x) (hb : x ^ (2 ^ b) = x) (hnat : a * u = b * v + 1) : x ^ 2 = x := by
  have h1 := pow_two_pow_mul_eq_self ha u
  have h2 := pow_two_pow_mul_eq_self hb v
  rwa [hnat, pow_succ, pow_mul, h2] at h1

private lemma pow_sq_eq_self_of_coprime {M : Type*} [Monoid M] {x : M} {a b : ℕ}
    (ha : x ^ (2 ^ a) = x) (hb : x ^ (2 ^ b) = x) (hcop : Nat.Coprime a b) : x ^ 2 = x := by
  have hbez : (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab a b
  set u := Nat.gcdA a b; set v := Nat.gcdB a b
  by_cases hu : 0 ≤ u
  · by_cases hv : 0 ≤ v
    · have hnat : a * u.toNat + b * v.toNat = 1 := by
        zify; rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv]; exact hbez.symm
      rcases Nat.eq_zero_or_pos (a * u.toNat) with hau | hau
      · have hbv : b * v.toNat = 1 := by omega
        simpa [Nat.eq_one_of_dvd_one ⟨v.toNat, hbv.symm⟩] using hb
      · have hau1 : a * u.toNat = 1 := by omega
        simpa [Nat.eq_one_of_dvd_one ⟨u.toNat, hau1.symm⟩] using ha
    · have hnv : 0 ≤ -v := by omega
      refine pow_sq_of_mul_eq_mul_add_one ha hb (u := u.toNat) (v := (-v).toNat) ?_
      zify; rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hnv]; linarith [hbez]
  · have hv : 0 ≤ v := by
      by_contra hnv
      have h1 : (a : ℤ) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by omega)
      have h2 : (b : ℤ) * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by omega)
      linarith
    have hnu : 0 ≤ -u := by omega
    refine pow_sq_of_mul_eq_mul_add_one hb ha (u := v.toNat) (v := (-u).toNat) ?_
    zify; rw [Int.toNat_of_nonneg hv, Int.toNat_of_nonneg hnu]; linarith [hbez]

/-- If `Nat.card E = 2 ^ (2 * m)` and `Nat.Coprime k (2 * m)`, then any `x : E` satisfying
`x ^ (2 ^ k) = x` equals `0` or `1`. -/
theorem pow_two_pow_eq_self_of_coprime_mem_subFieldHalf {E : Type*} [Field E] {m k : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (hk : Nat.Coprime k (2 * m))
    {x : E} (hx : x ^ (2 ^ k) = x) : x = 0 ∨ x = 1 :=
  eq_zero_or_one_of_sq_eq_self (pow_sq_eq_self_of_coprime hx (pow_two_pow_mul_two_eq_self hE x) hk)

/-- If `x ∈ subFieldHalf E m`, `Nat.Coprime k m`, and `x ^ (2 ^ k) = x`, then `x = 0 ∨ x = 1`. -/
theorem pow_two_pow_subFieldHalf_coprime {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m k : ℕ} {x : E} (hx : x ∈ subFieldHalf E m) (hk : Nat.Coprime k m)
    (hxk : x ^ (2 ^ k) = x) : x = 0 ∨ x = 1 :=
  eq_zero_or_one_of_sq_eq_self (pow_sq_eq_self_of_coprime hxk (mem_subFieldHalf.mp hx) hk)

end SubFieldHalf

/-! ### 2. Relative Trace `relTraceHalf` -/

section RelTraceHalf

private lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (a : ℕ) (x y : R) :
    (x + y) ^ (2 ^ a) = x ^ (2 ^ a) + y ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

/-- The relative trace map `x ↦ x + x ^ (2 ^ m)` on a commutative ring. -/
@[expose]
def relTraceHalf {E : Type*} [CommRing E] (m : ℕ) (x : E) : E := x + x ^ (2 ^ m)
theorem relTraceHalf_def {E : Type*} [CommRing E] (m : ℕ) :
    (relTraceHalf m : E → E) = fun x ↦ x + x ^ (2 ^ m) := rfl
@[simp, grind =]
theorem relTraceHalf_apply {E : Type*} [CommRing E] (m : ℕ) (x : E) :
    relTraceHalf m x = x + x ^ (2 ^ m) := rfl
theorem relTraceHalf_zero {E : Type*} [CommRing E] (m : ℕ) : relTraceHalf m (0 : E) = 0 := by
  simp [zero_pow (pow_ne_zero m two_ne_zero)]
theorem relTraceHalf_add {E : Type*} [CommRing E] [CharP E 2] (m : ℕ) (x y : E) :
    relTraceHalf m (x + y) = relTraceHalf m x + relTraceHalf m y := by
  simp only [relTraceHalf_apply, add_pow_two_pow]; ring
theorem relTraceHalf_pow_two_pow {E : Type*} [CommRing E] [CharP E 2] (m k : ℕ) (x : E) :
    relTraceHalf m (x ^ (2 ^ k)) = (relTraceHalf m x) ^ (2 ^ k) := by
  simp only [relTraceHalf_apply, add_pow_two_pow, ← pow_mul, mul_comm (2 ^ k) (2 ^ m)]

private lemma relTraceHalf_pow_two_pow_half {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) :
    relTraceHalf m (x ^ (2 ^ m)) = relTraceHalf m x := by
  rw [relTraceHalf_apply, relTraceHalf_apply, pow_two_pow_pow_two_pow hE, add_comm]

/-- Scaling by an element of `subFieldHalf E m` commutes with `relTraceHalf m`. -/
theorem relTraceHalf_mul_of_mem {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ} {x : E}
    (hx : x ∈ subFieldHalf E m) (y : E) : relTraceHalf m (x * y) = x * relTraceHalf m y := by
  rw [relTraceHalf_apply, relTraceHalf_apply, mul_pow, mem_subFieldHalf.mp hx, mul_add]

theorem relTraceHalf_eq_zero_iff_mem_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} {x : E} : relTraceHalf m x = 0 ↔ x ∈ subFieldHalf E m := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [relTraceHalf_apply, CharTwo.add_eq_zero, mem_subFieldHalf, eq_comm]

/-- When `Nat.card E = 2 ^ (2 * m)`, `relTraceHalf m x` lies in `subFieldHalf E m`. -/
theorem relTraceHalf_mem_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) : relTraceHalf m x ∈ subFieldHalf E m := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [mem_subFieldHalf, ← relTraceHalf_pow_two_pow, relTraceHalf_pow_two_pow_half hE]

/-- When `Nat.card E = 2 ^ (2 * m)`, `relTraceHalf m x` coincides with the field trace
`Algebra.trace (subFieldHalf E m) E x` coerced to `E`. -/
theorem relTraceHalf_eq_algebraTrace {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) :
    relTraceHalf m x = ((Algebra.trace (subFieldHalf E m) E x : subFieldHalf E m) : E) := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have : Finite (subFieldHalf E m) := Subtype.finite
  have : Algebra.IsQuadraticExtension (subFieldHalf E m) E :=
    isQuadraticExtension_subFieldHalf hE
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (subFieldHalf E m) E x
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (subFieldHalf E m) E,
    natCard_subFieldHalf hE, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, pow_one] at htr
  exact htr.symm

end RelTraceHalf

/-! ### 3. Relative Trace Pair Functions and Fundamental APN Criterion -/

section RelativeTracePairFn

/-- Relative trace pair function
`x ↦ a * relTraceHalf m (F x) + a ^ (2 ^ m) * relTraceHalf m (G x)`. -/
@[expose]
def relativeTracePairFn {E : Type*} [CommRing E] (m : ℕ) (a : E) (F G : E → E) (x : E) : E :=
  a * relTraceHalf m (F x) + a ^ (2 ^ m) * relTraceHalf m (G x)
theorem relativeTracePairFn_def {E : Type*} [CommRing E] (m : ℕ) (a : E) (F G : E → E) :
    relativeTracePairFn m a F G =
      fun x ↦ a * relTraceHalf m (F x) + a ^ (2 ^ m) * relTraceHalf m (G x) := rfl
@[simp, grind =]
theorem relativeTracePairFn_apply {E : Type*} [CommRing E] (m : ℕ) (a : E)
    (F G : E → E) (x : E) :
    relativeTracePairFn m a F G x =
      a * relTraceHalf m (F x) + a ^ (2 ^ m) * relTraceHalf m (G x) := rfl
theorem relativeTracePairFn_zero {E : Type*} [CommRing E] (m : ℕ) (a : E) {F G : E → E}
    (hF : F 0 = 0) (hG : G 0 = 0) : relativeTracePairFn m a F G 0 = 0 := by simp [hF, hG]

/-- In characteristic `2`, the quadratic difference `quadDelta` of `relativeTracePairFn m a F G`
evaluates to the relative trace pair of `quadDelta F d` and `quadDelta G d`. -/
theorem quadDelta_relativeTracePairFn {E : Type*} [CommRing E] [CharP E 2]
    (m : ℕ) (a : E) (F G : E → E) (d x : E) :
    quadDelta (relativeTracePairFn m a F G) d x =
      a * relTraceHalf m (quadDelta F d x) + a ^ (2 ^ m) * relTraceHalf m (quadDelta G d x) := by
  simp only [quadDelta_apply, relativeTracePairFn_apply, relTraceHalf_add]; ring

/-- In characteristic `2`, postcomposing with `x ↦ x ^ (2 ^ m)` preserves algebraic degree. -/
theorem algebraicDegree_comp_pow_two_pow_right {E : Type*} [Field E] [Finite E] [CharP E 2]
    (m : ℕ) (h : E → E) : algebraicDegree (fun x ↦ (h x) ^ (2 ^ m)) = algebraicDegree h := by
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    have heq : (fun x : E ↦ (h x) ^ (2 ^ (m + 1))) = fun x ↦ ((h x) ^ 2) ^ (2 ^ m) :=
      funext fun x ↦ by rw [pow_succ', pow_mul]
    rw [heq, ih (fun x ↦ (h x) ^ 2), algebraicDegree_pow_two_comp]

/-- If `F` and `G` have algebraic degree at most `2` in characteristic `2`, then so does
`relativeTracePairFn m a F G`. -/
theorem algebraicDegree_relativeTracePairFn_le {E : Type*} [Field E] [Finite E] [CharP E 2]
    (m : ℕ) (a : E) {F G : E → E} (hF : algebraicDegree F ≤ 2) (hG : algebraicDegree G ≤ 2) :
    algebraicDegree (relativeTracePairFn m a F G) ≤ 2 := by
  have heq : relativeTracePairFn m a F G =
      (a • (F + fun x ↦ (F x) ^ (2 ^ m))) + (a ^ (2 ^ m) • (G + fun x ↦ (G x) ^ (2 ^ m))) := by
    ext x; simp [relTraceHalf_apply]; ring
  rw [heq]
  refine (algebraicDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (algebraicDegree_smul_le _ _).trans ((algebraicDegree_add_le _ _).trans ?_)
    rw [algebraicDegree_comp_pow_two_pow_right]; exact max_le hF hF
  · refine (algebraicDegree_smul_le _ _).trans ((algebraicDegree_add_le _ _).trans ?_)
    rw [algebraicDegree_comp_pow_two_pow_right]; exact max_le hG hG

private lemma quadDelta_relativeTracePairFn_eq_zero_iff {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) {a : E}
    (ha : a ∉ subFieldHalf E m) (F G : E → E) (d x : E) :
    quadDelta (relativeTracePairFn m a F G) d x = 0 ↔
      quadDelta F d x ∈ subFieldHalf E m ∧ quadDelta G d x ∈ subFieldHalf E m := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [quadDelta_relativeTracePairFn]
  set u := relTraceHalf m (quadDelta F d x); set v := relTraceHalf m (quadDelta G d x)
  have hu_pow : u ^ (2 ^ m) = u := mem_subFieldHalf.mp (relTraceHalf_mem_subFieldHalf hE _)
  have hv_pow : v ^ (2 ^ m) = v := mem_subFieldHalf.mp (relTraceHalf_mem_subFieldHalf hE _)
  have htr : relTraceHalf m a ≠ 0 := relTraceHalf_eq_zero_iff_mem_subFieldHalf.not.mpr ha
  rw [← relTraceHalf_eq_zero_iff_mem_subFieldHalf (x := quadDelta F d x),
    ← relTraceHalf_eq_zero_iff_mem_subFieldHalf (x := quadDelta G d x)]
  refine ⟨fun h1 ↦ ?_, fun ⟨hu0, hv0⟩ ↦ by dsimp only [u, v]; rw [hu0, hv0]; ring⟩
  have h2 : a ^ (2 ^ m) * u + a * v = 0 := by
    have hp := congrArg (fun t : E ↦ t ^ (2 ^ m)) h1
    rw [add_pow_two_pow, mul_pow, mul_pow, hu_pow, hv_pow, pow_two_pow_pow_two_pow hE a,
      zero_pow (pow_ne_zero m two_ne_zero)] at hp
    exact hp
  have hsum : relTraceHalf m a * (u + v) = 0 := by
    rw [relTraceHalf_apply]; linear_combination h1 + h2
  have huv : u = v := CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left htr)
  have hu_mul : relTraceHalf m a * u = 0 := by
    rw [relTraceHalf_apply, add_mul]; nth_rw 2 [huv]; exact h1
  have hu0 : u = 0 := (mul_eq_zero.mp hu_mul).resolve_left htr
  exact ⟨hu0, huv.symm.trans hu0⟩

/-- **Relative trace pair APN characterization (generalized)**: over `E` of order `2 ^ (2 * m)`,
if `F, G : E → E` vanish at `0` and have algebraic degree at most `2`, and `a ∉ subFieldHalf E m`,
then `relativeTracePairFn m a F G` is APN iff for every `d ≠ 0`,
`quadDelta F d x ∈ subFieldHalf E m` and `quadDelta G d x ∈ subFieldHalf E m` imply
`x = 0 ∨ x = 1`. -/
theorem isAPN_relativeTracePairFn_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) {a : E} (ha : a ∉ subFieldHalf E m)
    {F G : E → E} (hFdeg : algebraicDegree F ≤ 2) (hGdeg : algebraicDegree G ≤ 2)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    Function.IsAPN (relativeTracePairFn m a F G) ↔
      ∀ d : E, d ≠ 0 → ∀ x : E,
        quadDelta F d x ∈ subFieldHalf E m → quadDelta G d x ∈ subFieldHalf E m →
          x = 0 ∨ x = 1 := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [isAPN_iff_quadDelta_eq_zero (algebraicDegree_relativeTracePairFn_le m a hFdeg hGdeg)
    (relativeTracePairFn_zero m a hF0 hG0)]
  refine ⟨fun h d hd x hxF hxG ↦ h d hd x
    ((quadDelta_relativeTracePairFn_eq_zero_iff hE ha F G d x).mpr ⟨hxF, hxG⟩),
    fun h d hd x hx ↦ h d hd x
      (quadDelta_relativeTracePairFn_eq_zero_iff hE ha F G d x |>.mp hx).1
      (quadDelta_relativeTracePairFn_eq_zero_iff hE ha F G d x |>.mp hx).2⟩

/-- **Relative trace pair APN characterization for quadratic functions**: specialization of
`isAPN_relativeTracePairFn_iff` when `IsQuadratic F` and `IsQuadratic G`. -/
theorem isAPN_relativeTracePairFn_iff_of_isQuadratic {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m))
    {a : E} (ha : a ∉ subFieldHalf E m) {F G : E → E}
    (hF : IsQuadratic F) (hG : IsQuadratic G) (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    Function.IsAPN (relativeTracePairFn m a F G) ↔
      ∀ d : E, d ≠ 0 → ∀ x : E,
        quadDelta F d x ∈ subFieldHalf E m → quadDelta G d x ∈ subFieldHalf E m →
          x = 0 ∨ x = 1 :=
  isAPN_relativeTracePairFn_iff hE ha
    (isQuadratic_iff.mp hF).le (isQuadratic_iff.mp hG).le hF0 hG0

end RelativeTracePairFn

/-! ### 4. Paper Function Families -/

section Families

private lemma pow_two_pow_mod_eq {E : Type*} [Field E] {n : ℕ} (hE : Nat.card E = 2 ^ n)
    (s : ℕ) (y : E) : y ^ (2 ^ s) = y ^ (2 ^ (s % n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
    have : Fintype E := Fintype.ofFinite E
    have hy : y ^ (2 ^ n) = y := by
      rw [← hE, Nat.card_eq_fintype_card]; exact FiniteField.pow_card y
    have hmul : y ^ (2 ^ (n * (s / n))) = y := pow_two_pow_mul_eq_self hy (s / n)
    conv_lhs => rw [← Nat.div_add_mod s n, pow_add, pow_mul, hmul]

/-- Over a finite field of cardinality `2 ^ (2 * m)`, every Gold-type monomial
`y ↦ c * y ^ (2 ^ s + 1)` has algebraic degree at most `2`. -/
theorem algebraicDegree_monomial_two_pow_add_one_le {E : Type*} [Field E] [Finite E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (c : E) (s : ℕ) :
    algebraicDegree (fun y : E ↦ c * y ^ (2 ^ s + 1)) ≤ 2 := by
  have hm : 0 < m := pos_of_natCard_eq_two_pow_two_mul hE
  have heq : (fun y : E ↦ c * y ^ (2 ^ s + 1)) = fun y ↦ c * y ^ (2 ^ (s % (2 * m)) + 1) :=
    funext fun y ↦ by rw [pow_succ, pow_succ, pow_two_pow_mod_eq hE s y]
  rw [heq]
  have hmod : s % (2 * m) ≤ 2 * m - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt s (by omega))
  have hpow_le : 2 ^ (s % (2 * m)) ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide) hmod
  have hpow_gt : 1 < 2 ^ (2 * m - 1) := Nat.one_lt_pow (by omega) (by decide)
  have hlt : 2 ^ (s % (2 * m)) + 1 < Nat.card E := by
    conv_rhs => rw [hE, show 2 * m = (2 * m - 1) + 1 by omega, pow_succ', two_mul]
    exact Nat.add_lt_add_of_le_of_lt hpow_le hpow_gt
  exact (algebraicDegree_monomial_le c hlt).trans (binaryWeight_two_pow_add_one_le _)

private lemma quadDelta_monomial_two_pow_add_one {E : Type*} [CommRing E] [CharP E 2]
    (c : E) (s : ℕ) (d x : E) :
    quadDelta (fun y : E ↦ c * y ^ (2 ^ s + 1)) d x =
      c * d ^ (2 ^ s + 1) * (x + x ^ (2 ^ s)) := by
  simp only [quadDelta_apply, pow_succ, mul_pow, add_pow_two_pow]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination (c * d ^ (2 ^ s) * d * (x ^ (2 ^ s) * x + 1)) * h2

private lemma quadDelta_fn_add {E : Type*} [CommRing E] (f g : E → E) (d x : E) :
    quadDelta (fun y ↦ f y + g y) d x = quadDelta f d x + quadDelta g d x := by
  simp only [quadDelta_apply]; ring

/-- Gold-type relative trace pair function
`x ↦ a * relTraceHalf m (b * x ^ 3) + a ^ (2 ^ m) * relTraceHalf m (c * x ^ (2 ^ s + 1))`. -/
@[expose]
def goldPairFn {E : Type*} [CommRing E] (m : ℕ) (a b c : E) (s : ℕ) (x : E) : E :=
  relativeTracePairFn m a (fun y ↦ b * y ^ 3) (fun y ↦ c * y ^ (2 ^ s + 1)) x
theorem goldPairFn_def {E : Type*} [CommRing E] (m : ℕ) (a b c : E) (s : ℕ) :
    goldPairFn m a b c s =
      fun x ↦ relativeTracePairFn m a (fun y ↦ b * y ^ 3) (fun y ↦ c * y ^ (2 ^ s + 1)) x := rfl
@[simp, grind =]
theorem goldPairFn_apply {E : Type*} [CommRing E] (m : ℕ) (a b c : E) (s : ℕ) (x : E) :
    goldPairFn m a b c s x =
      relativeTracePairFn m a (fun y ↦ b * y ^ 3) (fun y ↦ c * y ^ (2 ^ s + 1)) x := rfl
theorem goldPairFn_eq_relativeTracePairFn {E : Type*} [CommRing E]
    (m : ℕ) (a b c : E) (s : ℕ) :
    goldPairFn m a b c s =
      relativeTracePairFn m a (fun y ↦ b * y ^ 3) (fun y ↦ c * y ^ (2 ^ s + 1)) := rfl

/-- APN criterion for `goldPairFn m a b c s` via `isAPN_relativeTracePairFn_iff`. -/
theorem isAPN_goldPairFn_iff {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {a : E} (ha : a ∉ subFieldHalf E m) (b c : E) (s : ℕ) :
    Function.IsAPN (goldPairFn m a b c s) ↔
      ∀ d : E, d ≠ 0 → ∀ x : E,
        b * d ^ 3 * (x + x ^ 2) ∈ subFieldHalf E m →
        c * d ^ (2 ^ s + 1) * (x + x ^ (2 ^ s)) ∈ subFieldHalf E m → x = 0 ∨ x = 1 := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hFdeg : algebraicDegree (fun y : E ↦ b * y ^ 3) ≤ 2 := by
    simpa using algebraicDegree_monomial_two_pow_add_one_le hE b 1
  rw [goldPairFn_eq_relativeTracePairFn, isAPN_relativeTracePairFn_iff hE ha hFdeg
    (algebraicDegree_monomial_two_pow_add_one_le hE c s) (by simp) (by simp)]
  have hqd1 : ∀ d x : E, quadDelta (fun y : E ↦ b * y ^ 3) d x = b * d ^ 3 * (x + x ^ 2) :=
    fun d x ↦ by simpa using quadDelta_monomial_two_pow_add_one b 1 d x
  simp_rw [hqd1, quadDelta_monomial_two_pow_add_one]

/-- Quadratic-binomial relative trace pair function. -/
@[expose]
def binomialPairFn {E : Type*} [CommRing E] (m : ℕ) (a : E) (i s : ℕ)
    (b c g e : E) (x : E) : E :=
  relativeTracePairFn m a
    (fun y ↦ b * y ^ (2 ^ i + 1) + c * y ^ (2 ^ (i + m) + 1))
    (fun y ↦ g * y ^ (2 ^ s + 1) + e * y ^ (2 ^ (s + m) + 1)) x
theorem binomialPairFn_def {E : Type*} [CommRing E] (m : ℕ) (a : E) (i s : ℕ) (b c g e : E) :
    binomialPairFn m a i s b c g e = fun x ↦
      relativeTracePairFn m a
        (fun y ↦ b * y ^ (2 ^ i + 1) + c * y ^ (2 ^ (i + m) + 1))
        (fun y ↦ g * y ^ (2 ^ s + 1) + e * y ^ (2 ^ (s + m) + 1)) x := rfl
@[simp, grind =]
theorem binomialPairFn_apply {E : Type*} [CommRing E] (m : ℕ) (a : E) (i s : ℕ)
    (b c g e x : E) :
    binomialPairFn m a i s b c g e x =
      relativeTracePairFn m a
        (fun y ↦ b * y ^ (2 ^ i + 1) + c * y ^ (2 ^ (i + m) + 1))
        (fun y ↦ g * y ^ (2 ^ s + 1) + e * y ^ (2 ^ (s + m) + 1)) x := rfl

private lemma algebraicDegree_binomial_pair_arm_le {E : Type*} [Field E] [Finite E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (k : ℕ) (u v : E) :
    algebraicDegree (fun y : E ↦ u * y ^ (2 ^ k + 1) + v * y ^ (2 ^ (k + m) + 1)) ≤ 2 := by
  have hsum : (fun y : E ↦ u * y ^ (2 ^ k + 1) + v * y ^ (2 ^ (k + m) + 1)) =
      (fun y : E ↦ u * y ^ (2 ^ k + 1)) + fun y : E ↦ v * y ^ (2 ^ (k + m) + 1) := rfl
  rw [hsum]
  exact (algebraicDegree_add_le _ _).trans (max_le
    (algebraicDegree_monomial_two_pow_add_one_le hE u k)
    (algebraicDegree_monomial_two_pow_add_one_le hE v (k + m)))

/-- In characteristic `2` with `Nat.card E = 2 ^ (2 * m)`, `binomialPairFn` has algebraic degree
at most `2`. -/
theorem algebraicDegree_binomialPairFn_le {E : Type*} [Field E] [Finite E] [CharP E 2]
    {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) (a : E) (i s : ℕ) (b c g e : E) :
    algebraicDegree (binomialPairFn m a i s b c g e) ≤ 2 :=
  algebraicDegree_relativeTracePairFn_le m a
    (algebraicDegree_binomial_pair_arm_le hE i b c)
    (algebraicDegree_binomial_pair_arm_le hE s g e)

/-- APN criterion for `binomialPairFn m a i s b c g e` via `isAPN_relativeTracePairFn_iff`. -/
theorem isAPN_binomialPairFn_iff {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) {a : E} (ha : a ∉ subFieldHalf E m)
    (i s : ℕ) (b c g e : E) :
    Function.IsAPN (binomialPairFn m a i s b c g e) ↔
      ∀ d : E, d ≠ 0 → ∀ x : E,
        b * d ^ (2 ^ i + 1) * (x + x ^ (2 ^ i)) +
          c * d ^ (2 ^ (i + m) + 1) * (x + x ^ (2 ^ (i + m))) ∈ subFieldHalf E m →
        g * d ^ (2 ^ s + 1) * (x + x ^ (2 ^ s)) +
          e * d ^ (2 ^ (s + m) + 1) * (x + x ^ (2 ^ (s + m))) ∈ subFieldHalf E m →
          x = 0 ∨ x = 1 := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have heq : binomialPairFn m a i s b c g e =
      relativeTracePairFn m a
        (fun y ↦ b * y ^ (2 ^ i + 1) + c * y ^ (2 ^ (i + m) + 1))
        (fun y ↦ g * y ^ (2 ^ s + 1) + e * y ^ (2 ^ (s + m) + 1)) := rfl
  rw [heq, isAPN_relativeTracePairFn_iff hE ha
    (algebraicDegree_binomial_pair_arm_le hE i b c)
    (algebraicDegree_binomial_pair_arm_le hE s g e) (by simp) (by simp)]
  simp_rw [quadDelta_fn_add, quadDelta_monomial_two_pow_add_one]

/-- Cubic-binomial relative trace pair function `binomialPairFn m a 1 s b 0 g e`. -/
@[expose]
def cubicBinomialPairFn {E : Type*} [CommRing E] (m : ℕ) (a b g e : E) (s : ℕ) (x : E) : E :=
  binomialPairFn m a 1 s b 0 g e x
theorem cubicBinomialPairFn_def {E : Type*} [CommRing E] (m : ℕ) (a b g e : E) (s : ℕ) :
    cubicBinomialPairFn m a b g e s = fun x ↦ binomialPairFn m a 1 s b 0 g e x := rfl
theorem cubicBinomialPairFn_eq_relativeTracePairFn {E : Type*} [CommRing E]
    (m : ℕ) (a b g e : E) (s : ℕ) :
    cubicBinomialPairFn m a b g e s =
      relativeTracePairFn m a (fun y ↦ b * y ^ 3)
        (fun y ↦ g * y ^ (2 ^ s + 1) + e * y ^ (2 ^ (s + m) + 1)) := by
  ext x; change binomialPairFn m a 1 s b 0 g e x = _; rw [binomialPairFn_apply]; simp
@[simp, grind =]
theorem cubicBinomialPairFn_apply {E : Type*} [CommRing E]
    (m : ℕ) (a b g e : E) (s : ℕ) (x : E) :
    cubicBinomialPairFn m a b g e s x =
      relativeTracePairFn m a (fun y ↦ b * y ^ 3)
        (fun y ↦ g * y ^ (2 ^ s + 1) + e * y ^ (2 ^ (s + m) + 1)) x := by
  rw [cubicBinomialPairFn_eq_relativeTracePairFn]

/-- APN criterion for `cubicBinomialPairFn m a b g e s`. -/
theorem isAPN_cubicBinomialPairFn_iff {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) {a : E} (ha : a ∉ subFieldHalf E m)
    (b g e : E) (s : ℕ) :
    Function.IsAPN (cubicBinomialPairFn m a b g e s) ↔
      ∀ d : E, d ≠ 0 → ∀ x : E,
        b * d ^ 3 * (x + x ^ 2) ∈ subFieldHalf E m →
        g * d ^ (2 ^ s + 1) * (x + x ^ (2 ^ s)) +
          e * d ^ (2 ^ (s + m) + 1) * (x + x ^ (2 ^ (s + m))) ∈ subFieldHalf E m →
          x = 0 ∨ x = 1 := by
  have heq : cubicBinomialPairFn m a b g e s = binomialPairFn m a 1 s b 0 g e := rfl
  rw [heq, isAPN_binomialPairFn_iff hE ha 1 s b 0 g e]; simp

/-- Budaghyan–Helleseth–Kaleyski quadrinomial
`x ↦ x ^ 3 + ω * x ^ (2 ^ s + 1) + ω ^ 2 * x ^ (3 * 2 ^ m) + x ^ ((2 ^ s + 1) * 2 ^ m)`. -/
@[expose]
def bhkQuadrinomial {E : Type*} [CommRing E] (m : ℕ) (ω : E) (s : ℕ) (x : E) : E :=
  x ^ 3 + ω * x ^ (2 ^ s + 1) + ω ^ 2 * x ^ (3 * 2 ^ m) + x ^ ((2 ^ s + 1) * 2 ^ m)
theorem bhkQuadrinomial_def {E : Type*} [CommRing E] (m : ℕ) (ω : E) (s : ℕ) :
    bhkQuadrinomial m ω s = fun x ↦
      x ^ 3 + ω * x ^ (2 ^ s + 1) + ω ^ 2 * x ^ (3 * 2 ^ m) + x ^ ((2 ^ s + 1) * 2 ^ m) := rfl
@[simp, grind =]
theorem bhkQuadrinomial_apply {E : Type*} [CommRing E] (m : ℕ) (ω : E) (s : ℕ) (x : E) :
    bhkQuadrinomial m ω s x =
      x ^ 3 + ω * x ^ (2 ^ s + 1) + ω ^ 2 * x ^ (3 * 2 ^ m) + x ^ ((2 ^ s + 1) * 2 ^ m) := rfl

/-- Family F10 polynomial `x ↦ d * x ^ (2 ^ m + 1) + relTraceHalf m (b * x ^ (2 ^ i + 1))`. -/
@[expose]
def f10FamilyFn {E : Type*} [CommRing E] (m : ℕ) (d b : E) (i : ℕ) (x : E) : E :=
  d * x ^ (2 ^ m + 1) + relTraceHalf m (b * x ^ (2 ^ i + 1))
theorem f10FamilyFn_def {E : Type*} [CommRing E] (m : ℕ) (d b : E) (i : ℕ) :
    f10FamilyFn m d b i =
      fun x ↦ d * x ^ (2 ^ m + 1) + relTraceHalf m (b * x ^ (2 ^ i + 1)) := rfl
@[simp, grind =]
theorem f10FamilyFn_apply {E : Type*} [CommRing E] (m : ℕ) (d b : E) (i : ℕ) (x : E) :
    f10FamilyFn m d b i x =
      d * x ^ (2 ^ m + 1) + relTraceHalf m (b * x ^ (2 ^ i + 1)) := rfl

end Families

end Papers.arxiv_2101_11535

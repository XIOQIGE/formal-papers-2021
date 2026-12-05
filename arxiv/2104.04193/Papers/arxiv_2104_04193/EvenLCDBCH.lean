module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinmei Huang, Qin Yue, Yansheng Wu,
   Xiaoping Shi, "Ternary primitive LCD BCH codes", arXiv:2104.04193 (v1),
   https://arxiv.org/abs/2104.04193. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04193.TraceWeightBCH
public import Papers.arxiv_2104_04193.LCDBCH

/-!
# Even-Degree Ternary Primitive LCD BCH Codes

This module completes Section 4.2 (`\subsection{Ternary LCD BCH Codes}`) of Huang, Yue, Wu, and
Shi, *Ternary primitive LCD BCH codes* (`arXiv:2104.04193v1`), formalizing the two even-degree
families of ternary primitive LCD cyclic and BCH codes (for even $m \ge 2$ at $\delta_2 =
(3^m - 1)/4$, and for $m \ge 6$ with $m \equiv 2 \pmod 4$ at $\delta_3$) together with the $m = 4$
specialization under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_04193.bchDefiningSet_theorem_4_6`,
  `Papers.arxiv_2104_04193.isPrimitiveRoot_pow_delta2Even`,
  `Papers.arxiv_2104_04193.theorem_4_6`,
  `Papers.arxiv_2104_04193.example_4`,
  `Papers.arxiv_2104_04193.exists_example_4`:
  the $[3^m - 1, 3, (3^m - 1)/2]$ ternary LCD BCH code $\mathcal{C}_{(3, 3^m - 1, 2\delta_2,
  -\delta_2)}$ for all even $m \ge 2$, its quadratic subfield $\mathbb{F}_9 =
  \mathbb{F}_3(\alpha^{\delta_2})$ trace parametrization, its four-weight Table 3 distribution
  $1 + 12 z^{(3^m - 1)/2} + 8 z^{3(3^m - 1)/4} + 6 z^{3^m - 1}$, and its $m = 4$ ($n = 80$)
  specialization.
- `Papers.arxiv_2104_04193.definingSetFourSeven`,
  `Papers.arxiv_2104_04193.bchDefiningSet_4_7_eq_compl`,
  `Papers.arxiv_2104_04193.definingSetFourSeven_eq_compl`,
  `Papers.arxiv_2104_04193.definingSetFourSeven_ne_bchDefiningSet`,
  `Papers.arxiv_2104_04193.finrank_bchCode_4_7_eq`,
  `Papers.arxiv_2104_04193.gcd_delta3ModFourTwo_ternaryLen`,
  `Papers.arxiv_2104_04193.theorem_4_7`,
  `Papers.arxiv_2104_04193.exists_theorem_4_7_m6`:
  the $[3^m - 1, 2m, \ge 2\delta_3]$ ternary LCD cyclic code for $m \ge 6$ with
  $m \equiv 2 \pmod 4$, semi-primitivity of $\beta = \alpha^{\delta_3}$ ($\gcd(\delta_3,
  3^m - 1) = 2$), both bijective trace parametrizations over $\mathbb{F}_{3^m} \times
  \mathbb{F}_{3^m}$, and a concrete $m = 6$ ($n = 728$) witness.

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 4.2, Theorem 4.6 and Table 3 (``, ``, lines 690–749):
    `bchDefiningSet_theorem_4_6`, `isPrimitiveRoot_pow_delta2Even`, `theorem_4_6`.
  - Section 4.2, Example 4 (lines 751–754): `example_4`, `exists_example_4`.
  - Section 4.2, Theorem 4.7 (lines 760–775): `definingSetFourSeven`,
    `bchDefiningSet_4_7_eq_compl`, `definingSetFourSeven_eq_compl`,
    `definingSetFourSeven_ne_bchDefiningSet`, `finrank_bchCode_4_7_eq`,
    `gcd_delta3ModFourTwo_ternaryLen`, `theorem_4_7`, `exists_theorem_4_7_m6`.

## Formalization Notes

- In the proof of Theorem 4.6 (line 718 of `arXiv:2104.04193v1`), the text writes
  "By $m \equiv 0 \pmod 4$, $8 \mid 3^m - 1$", whereas $8 \mid 3^m - 1$ holds for every even $m$
  and Theorem 4.6 holds verbatim for all even $m \ge 2$ (`theorem_4_6`).
- In Example 4 (line 752), the length at $p = 3, m = 4$ is printed as $n = p^m - 1 = 81$ instead
  of $3^4 - 1 = 80$, while the weight enumerator on the same line uses the true length $80$
  ($1 + 12 z^{40} + 8 z^{60} + 6 z^{80}$, proved in `example_4`).
- In Theorem 4.7 (lines 760–763), $\delta_3$ uses $3^{m - 6}$ so $m \equiv 2 \pmod 4$ tacitly
  requires $m \ge 6$; moreover, the subscript notation $\mathcal{C}_{(3, 3^m - 1, 2\delta_3,
  -\delta_3)}$ omits $C_{\delta_1} \cup C_{\delta_2}$ and has dimension $2m + 3$, whereas the
  explicit defining set $Z = (\bigcup_{|s| < \delta_3} C_s) \cup C_{\delta_1} \cup C_{\delta_2}$
  has the stated dimension $2m$ (`definingSetFourSeven_ne_bchDefiningSet`,
  `finrank_bchCode_4_7_eq`, `theorem_4_7`).
-/

public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2104_04193

local instance instFactPrimeThreeEvenLCD : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### Even-$m$ Four-Weight Ternary LCD BCH Code ($\delta_2 = (3^m - 1)/4$) -/

section Theorem46

private lemma isUnit_ternaryLen_zmod_three_even {m : ℕ} (hm : 0 < m) :
    IsUnit ((ternaryLen m : ℕ) : ZMod 3) := by
  have h1 : ((ternaryLen m + 1 : ℕ) : ZMod 3) = ((3 ^ m : ℕ) : ZMod 3) := by
    rw [ternaryLen_add_one]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, show ((3 : ℕ) : ZMod 3) = 0 by decide,
    zero_pow hm.ne'] at h1
  rw [eq_neg_of_add_eq_zero_left h1]
  exact IsUnit.neg isUnit_one

private lemma pow_delta1_eq_neg_one_even {m : ℕ} (hm : 0 < m) {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    α ^ delta1 m = -1 := by
  have hsq : (α ^ delta1 m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, two_mul_delta1, hα.pow_eq_one]
  have hne1 : α ^ delta1 m ≠ 1 :=
    hα.pow_ne_one_of_pos_of_lt (delta1_pos hm).ne' (delta1_lt_ternaryLen hm)
  exact (sq_eq_one_iff.mp hsq).resolve_left hne1

private lemma two_mul_delta2Even {m : ℕ} (hme : Even m) :
    2 * delta2Even m = delta1 m := by
  have h4 := four_mul_delta2Even hme
  have h2 := two_mul_delta1 m
  omega

private lemma pow_delta2Even_sq {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    (α ^ delta2Even m) ^ 2 = -1 := by
  rw [← pow_mul, mul_comm, two_mul_delta2Even hme]
  exact pow_delta1_eq_neg_one_even (by omega) hα

/-- For even $m \ge 2$ and a primitive $(3^m - 1)$-th root of unity $\alpha \in E$,
$\zeta_4 = \alpha^{\delta_2}$ is a primitive $4$-th root of unity in $E$. -/
theorem isPrimitiveRoot_pow_delta2Even {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) {E : Type*} [Field E]
    {α : E} (hα : IsPrimitiveRoot α (ternaryLen m)) :
    IsPrimitiveRoot (α ^ delta2Even m) 4 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [← pow_mul, mul_comm, four_mul_delta2Even hme, hα.pow_eq_one]
  · rw [← pow_mul] at hl
    have hdvd := hα.dvd_of_pow_eq_one (delta2Even m * l) hl
    rw [← four_mul_delta2Even hme, mul_comm 4 (delta2Even m)] at hdvd
    exact (Nat.mul_dvd_mul_iff_left (delta2Even_pos hm2 hme)).mp hdvd

/-- For even $m \ge 2$ and $n = 3^m - 1$, the symmetric BCH defining set with designed distance
$2\delta_2$ and offset $-\delta_2$ equals
$\mathbb{Z}/n\mathbb{Z} \setminus (C_{\delta_1} \cup C_{\delta_2})$. -/
theorem bchDefiningSet_theorem_4_6 {m : ℕ} [NeZero m] (hm2 : 2 ≤ m) (hme : Even m) :
    bchDefiningSet (ternaryLen m) 3 (2 * delta2Even m) (-(delta2Even m : ℤ)) =
      Finset.univ \
        (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) ∪
          ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))) := by
  have hm : 0 < m := by omega
  have hcop := coprime_three_ternaryLen hm
  have hlt12 := delta2Even_lt_delta1 hm2 hme
  ext x
  rw [mem_bchDefiningSet_two_mul_neg_iff hm hlt12.le, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro hlt
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro (hx1 | hx2)
    · rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm] at hlt; omega
    · rw [absCosetLeader_eq_of_mem hcop hx2, absCosetLeader_delta2Even hm2 hme] at hlt; omega
  · rintro ⟨_, hnot⟩
    push Not at hnot
    exact absCosetLeader_lt_delta2Even hm2 hme hnot.1 hnot.2

private lemma monic_X_sq_add_one_zmod_three :
    (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
  simpa only [C_1] using monic_X_pow_add_C (1 : ZMod 3) (by decide : 2 ≠ 0)

private lemma natDegree_X_sq_add_one_zmod_three :
    (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
  compute_degree!

private lemma eval_X_sq_add_one_zmod_three_ne_zero (r : ZMod 3) :
    (X ^ 2 + 1 : (ZMod 3)[X]).eval r ≠ 0 := by
  simp only [eval_add, eval_pow, eval_X, eval_one]
  decide +revert

private lemma irreducible_X_sq_add_one_zmod_three :
    Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  have hmon := monic_X_sq_add_one_zmod_three
  have hdeg := natDegree_X_sq_add_one_zmod_three
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  by_cases ha : IsUnit a
  · exact Or.inl ha
  · by_cases hb : IsUnit b
    · exact Or.inr hb
    · exfalso
      have hp0 : (X ^ 2 + 1 : (ZMod 3)[X]) ≠ 0 := hmon.ne_zero
      have hab0 : a * b ≠ 0 := hab ▸ hp0
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      have ha_pos : 0 < a.natDegree := Nat.pos_of_ne_zero fun h0 ↦
        ha (Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
          IsUnit.mk0 _ (by
            intro hc0
            exact ha0 (Polynomial.eq_C_of_natDegree_eq_zero h0 |>.trans (by simp [hc0]))),
          (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩)
      have hb_pos : 0 < b.natDegree := Nat.pos_of_ne_zero fun h0 ↦
        hb (Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
          IsUnit.mk0 _ (by
            intro hc0
            exact hb0 (Polynomial.eq_C_of_natDegree_eq_zero h0 |>.trans (by simp [hc0]))),
          (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩)
      have hsum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have ha1 : a.natDegree = 1 := by omega
      have hc1 : a.coeff 1 ≠ 0 := by
        rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
      let r : ZMod 3 := -a.coeff 0 * (a.coeff 1)⁻¹
      have har : a.eval r = 0 := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le, eval_add, eval_mul, eval_C, eval_X,
          eval_C]
        dsimp only [r]
        rw [mul_comm (a.coeff 1), mul_assoc, inv_mul_cancel₀ hc1, mul_one, neg_add_cancel]
      have hpr : (X ^ 2 + 1 : (ZMod 3)[X]).eval r = 0 := by
        rw [hab, Polynomial.eval_mul, har, zero_mul]
      exact eval_X_sq_add_one_zmod_three_ne_zero r hpr

private lemma reverse_X_add_one_zmod_three :
    (X + 1 : (ZMod 3)[X]).reverse = X + 1 := by
  have hdeg : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by
    compute_degree!
  ext k
  rw [Polynomial.coeff_reverse, hdeg]
  by_cases hk : k ≤ 1
  · rw [Polynomial.revAt_le hk]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp only [coeff_add, coeff_X, coeff_one] <;> decide
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

private lemma reverse_X_add_one_mul_X_sq_add_one_zmod_three :
    ((X + 1) * (X ^ 2 + 1) : (ZMod 3)[X]).reverse = (X + 1) * (X ^ 2 + 1) := by
  have hexp : ((X + 1) * (X ^ 2 + 1) : (ZMod 3)[X]) = X ^ 3 + X ^ 2 + X + 1 := by ring
  rw [hexp]
  have hdeg : (X ^ 3 + X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree = 3 := by
    compute_degree!
  ext k
  rw [Polynomial.coeff_reverse, hdeg]
  by_cases hk : k ≤ 3
  · rw [Polynomial.revAt_le hk]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one] <;> decide
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

private lemma isCoprime_X_add_one_X_sq_add_one_zmod_three :
    IsCoprime (X + 1 : (ZMod 3)[X]) (X ^ 2 + 1) := by
  refine ⟨X - 1, -1, ?_⟩
  calc (X - 1 : (ZMod 3)[X]) * (X + 1) + (-1) * (X ^ 2 + 1)
      = -(1 + 1 : (ZMod 3)[X]) := by ring
    _ = C (-(1 + 1) : ZMod 3) := by rw [← C_1, ← map_add, ← map_neg]
    _ = 1 := by rw [show (-(1 + 1) : ZMod 3) = 1 by decide, map_one]

private lemma genPolyOfDefiningSet_coset_delta1 {m : ℕ} (hm : 0 < m)
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 3) E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    genPolyOfDefiningSet (ZMod 3) α
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))) = X + 1 := by
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  apply Polynomial.map_injective (algebraMap (ZMod 3) E) (RingHom.injective _)
  have hclosed : IsCosetClosed (ternaryLen m) (Fintype.card (ZMod 3))
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))) := by
    rw [ZMod.card 3]; exact isCosetClosed_cyclotomicCoset _
  rw [map_genPolyOfDefiningSet (ZMod 3) hα hclosed, cyclotomicCoset_delta1 hm,
    Finset.prod_singleton, ZMod.val_natCast_of_lt (delta1_lt_ternaryLen hm),
    pow_delta1_eq_neg_one_even hm hα, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
    map_neg, map_one, sub_neg_eq_add]

private lemma genPolyOfDefiningSet_coset_delta2Even {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m)
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 3) E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    genPolyOfDefiningSet (ZMod 3) α
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))) =
        X ^ 2 + 1 := by
  have hm : 0 < m := by omega
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  apply Polynomial.map_injective (algebraMap (ZMod 3) E) (RingHom.injective _)
  have hclosed : IsCosetClosed (ternaryLen m) (Fintype.card (ZMod 3))
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))) := by
    rw [ZMod.card 3]; exact isCosetClosed_cyclotomicCoset _
  have hd2_lt : delta2Even m < ternaryLen m :=
    (delta2Even_lt_delta1 hm2 hme).trans (delta1_lt_ternaryLen hm)
  have h3d2_lt : 3 * delta2Even m < ternaryLen m := by
    have h4 := four_mul_delta2Even hme
    have hpos := delta2Even_pos hm2 hme
    omega
  have hneg_eq : -(delta2Even m : ZMod (ternaryLen m)) =
      ((3 * delta2Even m : ℕ) : ZMod (ternaryLen m)) := by
    rw [neg_eq_iff_add_eq_zero]
    calc (delta2Even m : ZMod (ternaryLen m)) + ((3 * delta2Even m : ℕ) : ZMod (ternaryLen m))
        = ((4 * delta2Even m : ℕ) : ZMod (ternaryLen m)) := by push_cast; ring
      _ = 0 := by rw [four_mul_delta2Even hme, ZMod.natCast_self]
  rw [map_genPolyOfDefiningSet (ZMod 3) hα hclosed, cyclotomicCoset_delta2Even hm2 hme,
    Finset.prod_pair (natCast_delta2Even_ne_neg hm2 hme),
    ZMod.val_natCast_of_lt hd2_lt, hneg_eq, ZMod.val_natCast_of_lt h3d2_lt]
  have hp3 : α ^ (3 * delta2Even m) = -(α ^ delta2Even m) := by
    calc α ^ (3 * delta2Even m)
        = (α ^ delta2Even m) ^ 2 * α ^ delta2Even m := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
      _ = -(α ^ delta2Even m) := by rw [pow_delta2Even_sq hm2 hme hα, neg_one_mul]
  rw [hp3, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  calc (X - C (α ^ delta2Even m)) * (X - C (-(α ^ delta2Even m)))
      = X ^ 2 - C (α ^ delta2Even m) ^ 2 := by rw [map_neg]; ring
    _ = X ^ 2 + 1 := by
      rw [← map_pow, pow_delta2Even_sq hm2 hme hα, map_neg, map_one, sub_neg_eq_add]

private lemma trace_zeta4_sub_eq_zero {F9 : Type*} [Field F9] [Finite F9] [Algebra (ZMod 3) F9]
    {ζ : F9} (hζ_sq : ζ ^ 2 = -1) :
    Algebra.trace (ZMod 3) F9 ζ = 0 := by
  let _ : Fintype F9 := Fintype.ofFinite F9
  have _ : FiniteDimensional (ZMod 3) F9 := Module.Finite.of_finite
  have _ : CharP F9 3 :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 3) F9)) 3
  let φ : F9 →ₐ[ZMod 3] F9 :=
    { toRingHom := frobenius F9 3
      commutes' := fun c ↦ by
        change (algebraMap (ZMod 3) F9 c) ^ 3 = algebraMap (ZMod 3) F9 c
        rw [← map_pow, show c ^ 3 = c by decide +revert] }
  let σ : F9 ≃ₐ[ZMod 3] F9 :=
    AlgEquiv.ofBijective φ (Finite.injective_iff_bijective.mp φ.toRingHom.injective)
  have hσ_ζ : σ ζ = -ζ := by
    change ζ ^ 3 = -ζ
    calc ζ ^ 3 = ζ ^ 2 * ζ := by ring
      _ = -ζ := by rw [hζ_sq, neg_one_mul]
  have htr_eq : Algebra.trace (ZMod 3) F9 (σ ζ) = Algebra.trace (ZMod 3) F9 ζ :=
    Algebra.trace_eq_of_algEquiv σ ζ
  rw [hσ_ζ, map_neg] at htr_eq
  have hsum : Algebra.trace (ZMod 3) F9 ζ + Algebra.trace (ZMod 3) F9 ζ = 0 :=
    add_eq_zero_iff_neg_eq.mpr htr_eq
  have h2 : (2 : ZMod 3) * Algebra.trace (ZMod 3) F9 ζ = 0 := by
    rwa [two_mul]
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

private def evenBCHBlock (p : ZMod 3 × ZMod 3 × ZMod 3) (r : Fin 4) : ZMod 3 :=
  p.1 * (-1 : ZMod 3) ^ r.val +
    match r.val with
    | 0 => 2 * p.2.1
    | 1 => p.2.2
    | 2 => p.2.1
    | _ => 2 * p.2.2

private lemma card_evenBCHBlock_wt_zero :
    #{p : ZMod 3 × ZMod 3 × ZMod 3 | hammingNorm (evenBCHBlock p) = 0} = 1 := by
  decide

private lemma card_evenBCHBlock_wt_two :
    #{p : ZMod 3 × ZMod 3 × ZMod 3 | hammingNorm (evenBCHBlock p) = 2} = 12 := by
  decide

private lemma card_evenBCHBlock_wt_three :
    #{p : ZMod 3 × ZMod 3 × ZMod 3 | hammingNorm (evenBCHBlock p) = 3} = 8 := by
  decide

private lemma card_evenBCHBlock_wt_four :
    #{p : ZMod 3 × ZMod 3 × ZMod 3 | hammingNorm (evenBCHBlock p) = 4} = 6 := by
  decide

private lemma hammingNorm_evenBCHBlock_mem (p : ZMod 3 × ZMod 3 × ZMod 3) :
    hammingNorm (evenBCHBlock p) ∈ ({0, 2, 3, 4} : Finset ℕ) := by
  decide +revert

private lemma exists_evenBCHBlock_wt_two :
    ∃ p : ZMod 3 × ZMod 3 × ZMod 3, hammingNorm (evenBCHBlock p) = 2 := by
  decide

private lemma hammingNorm_periodic_four {d n : ℕ} (hn : 4 * d = n) (b : Fin 4 → ZMod 3) :
    hammingNorm (fun i : Fin n ↦ b ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩) =
      d * hammingNorm b := by
  let e : Fin d × Fin 4 ≃ Fin n :=
    { toFun := fun qr ↦ ⟨4 * qr.1.val + qr.2.val, by have := qr.1.isLt; have := qr.2.isLt; omega⟩
      invFun := fun i ↦ (⟨i.val / 4, by have := i.isLt; omega⟩,
        ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ ↦ by
        ext <;> dsimp <;> have := r.isLt <;> omega
      right_inv := fun i ↦ by
        ext; dsimp; omega }
  have hbij : #{i : Fin n | b ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ ≠ 0} =
      #{qr : Fin d × Fin 4 | b qr.2 ≠ 0} := by
    refine Finset.card_bij (fun i _ ↦ e.symm i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun qr hqr ↦ ⟨e qr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply qr⟩)
    have hmod : (4 * qr.1.val + qr.2.val) % 4 = qr.2.val := by have := qr.2.isLt; omega
    have hfin : (⟨(e qr).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = qr.2 :=
      Fin.ext hmod
    rw [hfin]
    exact (Finset.mem_filter.mp hqr).2
  have hprod : (Finset.univ.filter (fun qr : Fin d × Fin 4 ↦ b qr.2 ≠ 0)) =
      (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ.filter (fun r : Fin 4 ↦ b r ≠ 0)) := by
    ext ⟨q, r⟩
    simp
  rw [hammingNorm, hbij, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rfl

private lemma coordEquiv_F9 {F9 : Type*} [Field F9] [Finite F9] [Algebra (ZMod 3) F9]
    (hdim : Module.finrank (ZMod 3) F9 = 2) {ζ : F9}
    (hmin : minpoly (ZMod 3) ζ = X ^ 2 + 1) :
    Function.Bijective (fun uv : ZMod 3 × ZMod 3 ↦
      algebraMap (ZMod 3) F9 uv.1 + algebraMap (ZMod 3) F9 uv.2 * ζ) := by
  let _ : Fintype F9 := Fintype.ofFinite F9
  let f : ZMod 3 × ZMod 3 →ₗ[ZMod 3] F9 :=
    { toFun := fun uv ↦ algebraMap (ZMod 3) F9 uv.1 + algebraMap (ZMod 3) F9 uv.2 * ζ
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun r p ↦ by
        change algebraMap (ZMod 3) F9 (r * p.1) + algebraMap (ZMod 3) F9 (r * p.2) * ζ =
          r • (algebraMap (ZMod 3) F9 p.1 + algebraMap (ZMod 3) F9 p.2 * ζ)
        rw [Algebra.smul_def, map_mul, map_mul]
        ring }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    change algebraMap (ZMod 3) F9 u + algebraMap (ZMod 3) F9 v * ζ = 0 at huv
    by_cases hv : v = 0
    · subst hv
      rw [map_zero, zero_mul, add_zero] at huv
      exact Prod.ext ((RingHom.injective (algebraMap (ZMod 3) F9)) (by simpa using huv)) rfl
    · exfalso
      have hζ_eq : ζ = algebraMap (ZMod 3) F9 (-u * v⁻¹) := by
        have hv_ne : algebraMap (ZMod 3) F9 v ≠ 0 :=
          (map_ne_zero (algebraMap (ZMod 3) F9)).mpr hv
        apply mul_left_cancel₀ hv_ne
        rw [← map_mul, mul_comm v, mul_assoc, inv_mul_cancel₀ hv, mul_one, map_neg]
        exact eq_neg_of_add_eq_zero_right huv
      have haev : aeval ζ (X - C (-u * v⁻¹) : (ZMod 3)[X]) = 0 := by
        simp [hζ_eq]
      have hdvd : minpoly (ZMod 3) ζ ∣ (X - C (-u * v⁻¹) : (ZMod 3)[X]) :=
        minpoly.dvd (ZMod 3) ζ haev
      rw [hmin] at hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero _)
      rw [natDegree_X_sq_add_one_zmod_three, Polynomial.natDegree_X_sub_C] at hle
      omega
  have hcard : Fintype.card (ZMod 3 × ZMod 3) = Fintype.card F9 := by
    have _ : FiniteDimensional (ZMod 3) F9 := Module.Finite.of_finite
    rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := ZMod 3) (V := F9), hdim,
      ZMod.card 3, sq]
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩

private lemma trace_coord_zeta4_pow {F9 : Type*} [Field F9] [Finite F9] [Algebra (ZMod 3) F9]
    (hdim : Module.finrank (ZMod 3) F9 = 2) {ζ : F9} (hζ_sq : ζ ^ 2 = -1)
    (a u v : ZMod 3) (i : ℕ) :
    a * (-1 : ZMod 3) ^ i +
        Algebra.trace (ZMod 3) F9
          ((algebraMap (ZMod 3) F9 u + algebraMap (ZMod 3) F9 v * ζ) * ζ ^ i) =
      evenBCHBlock (a, u, v) ⟨i % 4, Nat.mod_lt _ (by decide)⟩ := by
  have _ : FiniteDimensional (ZMod 3) F9 := Module.Finite.of_finite
  have htr1 : Algebra.trace (ZMod 3) F9 1 = 2 := by
    have h : Algebra.trace (ZMod 3) F9 (algebraMap (ZMod 3) F9 1) = _ :=
      Algebra.trace_algebraMap (1 : ZMod 3)
    rw [map_one, hdim] at h
    simpa using h
  have htrζ : Algebra.trace (ZMod 3) F9 ζ = 0 := trace_zeta4_sub_eq_zero hζ_sq
  have htr_lin : ∀ x y : ZMod 3,
      Algebra.trace (ZMod 3) F9 (algebraMap (ZMod 3) F9 x + algebraMap (ZMod 3) F9 y * ζ) =
        2 * x := by
    intro x y
    have hx : algebraMap (ZMod 3) F9 x = x • (1 : F9) := by rw [Algebra.smul_def, mul_one]
    have hy : algebraMap (ZMod 3) F9 y * ζ = y • ζ := (Algebra.smul_def y ζ).symm
    rw [hx, hy, map_add, LinearMap.map_smul, LinearMap.map_smul, htr1, htrζ, smul_zero, add_zero,
      smul_eq_mul, mul_comm]
  have hζ4 : ζ ^ 4 = 1 := by
    calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hζ_sq, neg_one_sq]
  have hi_eq : i = 4 * (i / 4) + i % 4 := (Nat.div_add_mod i 4).symm
  have hpow_neg1 : (-1 : ZMod 3) ^ i = (-1 : ZMod 3) ^ (i % 4) := by
    conv_lhs => rw [hi_eq, pow_add, pow_mul, show (-1 : ZMod 3) ^ 4 = 1 by decide, one_pow,
      one_mul]
  have hpow_ζ : ζ ^ i = ζ ^ (i % 4) := by
    conv_lhs => rw [hi_eq, pow_add, pow_mul, hζ4, one_pow, one_mul]
  rw [hpow_neg1, hpow_ζ]
  let rFin : Fin 4 := ⟨i % 4, Nat.mod_lt i (by decide)⟩
  change a * (-1 : ZMod 3) ^ rFin.val +
      Algebra.trace (ZMod 3) F9
        ((algebraMap (ZMod 3) F9 u + algebraMap (ZMod 3) F9 v * ζ) * ζ ^ rFin.val) =
    evenBCHBlock (a, u, v) rFin
  have h2neg : ∀ x : ZMod 3, 2 * -x = x := by decide
  rcases rFin with ⟨r, hr⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · dsimp only [evenBCHBlock]
    rw [pow_zero, mul_one, pow_zero, mul_one, htr_lin]
    rfl
  · dsimp only
    have hmul : (algebraMap (ZMod 3) F9 u + algebraMap (ZMod 3) F9 v * ζ) * ζ ^ 1 =
        algebraMap (ZMod 3) F9 (-v) + algebraMap (ZMod 3) F9 u * ζ := by
      calc (algebraMap (ZMod 3) F9 u + algebraMap (ZMod 3) F9 v * ζ) * ζ ^ 1
          = algebraMap (ZMod 3) F9 v * ζ ^ 2 + algebraMap (ZMod 3) F9 u * ζ := by ring
        _ = algebraMap (ZMod 3) F9 (-v) + algebraMap (ZMod 3) F9 u * ζ := by
          rw [hζ_sq, map_neg]; ring
    rw [hmul, htr_lin, h2neg]
    rfl
  · dsimp only
    have hmul : (algebraMap (ZMod 3) F9 u + algebraMap (ZMod 3) F9 v * ζ) * ζ ^ 2 =
        algebraMap (ZMod 3) F9 (-u) + algebraMap (ZMod 3) F9 (-v) * ζ := by
      rw [hζ_sq, map_neg, map_neg]; ring
    rw [hmul, htr_lin, h2neg]
    rfl
  · dsimp only
    have hζ3 : ζ ^ 3 = -ζ := by
      calc ζ ^ 3 = ζ ^ 2 * ζ := by ring
        _ = -ζ := by rw [hζ_sq, neg_one_mul]
    have hmul : (algebraMap (ZMod 3) F9 u + algebraMap (ZMod 3) F9 v * ζ) * ζ ^ 3 =
        algebraMap (ZMod 3) F9 v + algebraMap (ZMod 3) F9 (-u) * ζ := by
      calc (algebraMap (ZMod 3) F9 u + algebraMap (ZMod 3) F9 v * ζ) * ζ ^ 3
          = -(algebraMap (ZMod 3) F9 v * ζ ^ 2) + -(algebraMap (ZMod 3) F9 u) * ζ := by
            rw [hζ3]; ring
        _ = algebraMap (ZMod 3) F9 v + algebraMap (ZMod 3) F9 (-u) * ζ := by
          rw [hζ_sq, map_neg]; ring
    rw [hmul, htr_lin]
    rfl

private lemma evenBCH_weights_and_enumerator {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m)
    {C : TauCeti.LinearCode (ZMod 3) (Fin (ternaryLen m))}
    (hdim_C : Module.finrank (ZMod 3) C = 3)
    {θ : ZMod 3 × ZMod 3 × ZMod 3 → Fin (ternaryLen m) → ZMod 3}
    (hθ_inj : Function.Injective θ)
    (hθ_range : Set.range θ = (C : Set (Fin (ternaryLen m) → ZMod 3)))
    (hθ_wt : ∀ p : ZMod 3 × ZMod 3 × ZMod 3,
      hammingNorm (θ p) = delta2Even m * hammingNorm (evenBCHBlock p)) :
    (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = (3 ^ m - 1) / 2 ∧
      (∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
        if w = 0 then 1
        else if w = (3 ^ m - 1) / 2 then 12
        else if w = 3 * (3 ^ m - 1) / 4 then 8
        else if w = ternaryLen m then 6
        else 0) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial ((3 ^ m - 1) / 2) 12 +
          Polynomial.monomial (3 * (3 ^ m - 1) / 4) 8 +
          Polynomial.monomial (ternaryLen m) 6 := by
  have hd2_pos : 0 < delta2Even m := delta2Even_pos hm2 hme
  have h4n : 4 * delta2Even m = ternaryLen m := four_mul_delta2Even hme
  have hw2_eq : 2 * delta2Even m = (3 ^ m - 1) / 2 := by
    have h4 := four_mul_delta2Even hme
    rw [ternaryLen_def] at h4; omega
  have hw3_eq : 3 * delta2Even m = 3 * (3 ^ m - 1) / 4 := by
    have h4 := four_mul_delta2Even hme
    rw [ternaryLen_def] at h4; omega
  have hdist : ∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
      if w = 0 then 1
      else if w = (3 ^ m - 1) / 2 then 12
      else if w = 3 * (3 ^ m - 1) / 4 then 8
      else if w = ternaryLen m then 6
      else 0 := by
    intro w
    rw [weightDistribution_eq_card_filter_of_range hθ_inj hθ_range w]
    have hflt_eq : ∀ k : ℕ,
        Finset.univ.filter (fun p : ZMod 3 × ZMod 3 × ZMod 3 ↦ hammingNorm (θ p) =
          delta2Even m * k) =
        Finset.univ.filter (fun p : ZMod 3 × ZMod 3 × ZMod 3 ↦
          hammingNorm (evenBCHBlock p) = k) := by
      intro k
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hθ_wt p,
        Nat.mul_right_inj hd2_pos.ne']
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left rfl, show (0 : ℕ) = delta2Even m * 0 by simp, hflt_eq 0,
        card_evenBCHBlock_wt_zero]
    · rw [ite_eq_right hw0]
      by_cases hw_half : w = (3 ^ m - 1) / 2
      · subst hw_half
        rw [ite_eq_left rfl, ← hw2_eq, mul_comm 2, hflt_eq 2, card_evenBCHBlock_wt_two]
      · rw [ite_eq_right hw_half]
        by_cases hw_three : w = 3 * (3 ^ m - 1) / 4
        · subst hw_three
          rw [ite_eq_left rfl, ← hw3_eq, mul_comm 3, hflt_eq 3, card_evenBCHBlock_wt_three]
        · rw [ite_eq_right hw_three]
          by_cases hwn : w = ternaryLen m
          · rw [ite_eq_left hwn]
            have hw_eq4 : w = delta2Even m * 4 := by omega
            rw [hw_eq4, hflt_eq 4, card_evenBCHBlock_wt_four]
          · rw [ite_eq_right hwn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p _ hp_eq
            have hmem := hammingNorm_evenBCHBlock_mem p
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rw [hθ_wt p] at hp_eq
            rcases hmem with h0 | h2 | h3 | h4
            · rw [h0, mul_zero] at hp_eq; exact hw0 hp_eq.symm
            · rw [h2, mul_comm, hw2_eq] at hp_eq; exact hw_half hp_eq.symm
            · rw [h3, mul_comm, hw3_eq] at hp_eq; exact hw_three hp_eq.symm
            · rw [h4, mul_comm, h4n] at hp_eq; exact hwn hp_eq.symm
  have hmin : (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = (3 ^ m - 1) / 2 := by
    have hC_ne_bot : C.toAddSubgroup ≠ ⊥ := fun hb ↦ by
      have hb' : C = ⊥ := Submodule.toAddSubgroup_injective hb
      rw [hb', finrank_bot] at hdim_C; omega
    apply le_antisymm
    · obtain ⟨p₂, hp₂⟩ := exists_evenBCHBlock_wt_two
      have hp₂_mem : θ p₂ ∈ (C : Set (Fin (ternaryLen m) → ZMod 3)) := by
        rw [← hθ_range]; exact ⟨p₂, rfl⟩
      have hp₂_wt : hammingNorm (θ p₂) = (3 ^ m - 1) / 2 := by
        rw [hθ_wt p₂, hp₂, mul_comm, hw2_eq]
      have hp₂_ne : θ p₂ ≠ 0 := fun h0 ↦ by
        rw [h0, hammingNorm_zero] at hp₂_wt; omega
      have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hp₂_mem hp₂_ne
      rwa [hp₂_wt] at hle
    · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne_bot]
      intro x hxC hx0
      change x ∈ (C : Set (Fin (ternaryLen m) → ZMod 3)) at hxC
      rw [← hθ_range] at hxC
      rcases hxC with ⟨p, rfl⟩
      have hmem := hammingNorm_evenBCHBlock_mem p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [hθ_wt p]
      rcases hmem with h0 | h2 | h3 | h4
      · exfalso
        have hzero : hammingNorm (θ p) = 0 := by rw [hθ_wt p, h0, mul_zero]
        exact hx0 (hammingNorm_eq_zero.mp hzero)
      · rw [h2]; omega
      · rw [h3]; omega
      · rw [h4]; omega
  have hpoly : (C : Set (Fin (ternaryLen m) → ZMod 3)).weightPolynomial =
      1 + Polynomial.monomial ((3 ^ m - 1) / 2) 12 +
        Polynomial.monomial (3 * (3 ^ m - 1) / 4) 8 +
        Polynomial.monomial (ternaryLen m) 6 := by
    set w₁ := (3 ^ m - 1) / 2
    set w₂ := 3 * (3 ^ m - 1) / 4
    have hlt_01 : 0 < w₁ := by omega
    have hlt_12 : w₁ < w₂ := by omega
    have hlt_23 : w₂ < ternaryLen m := by omega
    rw [weightPolynomial_eq_sum_of_support (C : Set (Fin (ternaryLen m) → ZMod 3))
      ({0, w₁, w₂, ternaryLen m} : Finset ℕ)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> omega)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [hdist w, ite_eq_right hw.1, ite_eq_right hw.2.1, ite_eq_right hw.2.2.1,
          ite_eq_right hw.2.2.2])]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_pair hlt_23.ne,
      hdist 0, ite_eq_left rfl,
      hdist w₁, ite_eq_right hlt_01.ne', ite_eq_left rfl,
      hdist w₂, ite_eq_right (by omega : w₂ ≠ 0), ite_eq_right hlt_12.ne', ite_eq_left rfl,
      hdist (ternaryLen m), ite_eq_right (by omega : ternaryLen m ≠ 0),
      ite_eq_right (by omega : ternaryLen m ≠ w₁), ite_eq_right hlt_23.ne', ite_eq_left rfl]
    simp only [Nat.cast_one, Nat.cast_ofNat, Polynomial.monomial_zero_left, C_1, add_assoc]
  exact ⟨hmin, hdist, hpoly⟩

private lemma sup_bchCode_delta2Even {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m)
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 3) E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    let F9 := IntermediateField.adjoin (ZMod 3) ({α ^ delta2Even m} : Set E)
    let ζ₄_sub : F9 := ⟨α ^ delta2Even m,
      IntermediateField.subset_adjoin (ZMod 3) ({α ^ delta2Even m} : Set E)
        (Set.mem_singleton _)⟩
    bchCode (ZMod 3) (ternaryLen m) α (2 * delta2Even m) (-(delta2Even m : ℤ)) =
      bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ)) ⊔
        TauCeti.cyclicEvalCode (ternaryLen m) ζ₄_sub (Algebra.trace (ZMod 3) F9) := by
  have hm : 0 < m := by omega
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  set n := ternaryLen m
  set F9 := IntermediateField.adjoin (ZMod 3) ({α ^ delta2Even m} : Set E)
  let ζ₄_sub : F9 := ⟨α ^ delta2Even m,
    IntermediateField.subset_adjoin (ZMod 3) ({α ^ delta2Even m} : Set E) (Set.mem_singleton _)⟩
  have _ : FiniteDimensional (ZMod 3) F9 := Module.Finite.of_finite
  have hcop : (Fintype.card (ZMod 3)).Coprime n := by
    rw [ZMod.card 3]; exact coprime_three_ternaryLen hm
  have hζ_sq : ζ₄_sub ^ 2 = -1 := by
    apply Subtype.ext
    simpa using pow_delta2Even_sq hm2 hme hα
  have hζ_root : aeval ζ₄_sub (X ^ 2 + 1 : (ZMod 3)[X]) = 0 := by
    simp [hζ_sq]
  have hdual2 : Submodule.euclideanDual
      (TauCeti.cyclicEvalCode n ζ₄_sub (Algebra.trace (ZMod 3) F9)) =
        TauCeti.cyclicCodeOfGenPoly n (X ^ 2 + 1) :=
    TauCeti.euclideanDual_cyclicEvalCode_of_irreducible (Algebra.trace_ne_zero (ZMod 3) F9)
      monic_X_sq_add_one_zmod_three irreducible_X_sq_add_one_zmod_three hζ_root
  have hZ1_closed : IsCosetClosed n (Fintype.card (ZMod 3))
      (bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta1 m) (-(delta1 m : ℤ))) :=
    isCosetClosed_bchDefiningSet _
  have hZ1_compl : Finset.univ \
      bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta1 m) (-(delta1 m : ℤ)) =
        ZMod.cyclotomicCoset n 3 (delta1 m : ZMod n) := by
    rw [ZMod.card 3, bchDefiningSet_theorem_4_4, cyclotomicCoset_delta1 hm]
    ext x; simp
  have hmul1 : (X + 1 : (ZMod 3)[X]) * genPolyOfDefiningSet (ZMod 3) α
      (bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta1 m) (-(delta1 m : ℤ))) = X ^ n - 1 := by
    have hm1 := genPolyOfDefiningSet_mul_compl (ZMod 3) hcop hα hZ1_closed
    rwa [hZ1_compl, genPolyOfDefiningSet_coset_delta1 hm hα, mul_comm] at hm1
  have hdual1 : Submodule.euclideanDual (bchCode (ZMod 3) n α (2 * delta1 m) (-(delta1 m : ℤ))) =
      TauCeti.cyclicCodeOfGenPoly n (X + 1) := by
    rw [bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) n hα,
      TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hmul1, reverse_X_add_one_zmod_three]
  have hZ_closed : IsCosetClosed n (Fintype.card (ZMod 3))
      (bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta2Even m) (-(delta2Even m : ℤ))) :=
    isCosetClosed_bchDefiningSet _
  have hZ_compl : Finset.univ \
      bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta2Even m) (-(delta2Even m : ℤ)) =
        ZMod.cyclotomicCoset n 3 (delta1 m : ZMod n) ∪
          ZMod.cyclotomicCoset n 3 (delta2Even m : ZMod n) := by
    rw [ZMod.card 3, bchDefiningSet_theorem_4_6 hm2 hme]
    ext x; dsimp only [n]; simp
  have hd12 : Disjoint (ZMod.cyclotomicCoset n 3 (delta1 m : ZMod n))
      (ZMod.cyclotomicCoset n 3 (delta2Even m : ZMod n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := absCosetLeader_eq_of_mem (coprime_three_ternaryLen hm) hx1
    have h2 := absCosetLeader_eq_of_mem (coprime_three_ternaryLen hm) hx2
    rw [absCosetLeader_delta1 hm] at h1
    rw [absCosetLeader_delta2Even hm2 hme] at h2
    have := delta2Even_lt_delta1 hm2 hme
    omega
  have hmulC : ((X + 1) * (X ^ 2 + 1) : (ZMod 3)[X]) * genPolyOfDefiningSet (ZMod 3) α
      (bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta2Even m) (-(delta2Even m : ℤ))) =
        X ^ n - 1 := by
    have hmC := genPolyOfDefiningSet_mul_compl (ZMod 3) hcop hα hZ_closed
    have hc1 : IsCosetClosed n (Fintype.card (ZMod 3))
        (ZMod.cyclotomicCoset n 3 (delta1 m : ZMod n)) := by
      rw [ZMod.card 3]; exact isCosetClosed_cyclotomicCoset _
    have hc2 : IsCosetClosed n (Fintype.card (ZMod 3))
        (ZMod.cyclotomicCoset n 3 (delta2Even m : ZMod n)) := by
      rw [ZMod.card 3]; exact isCosetClosed_cyclotomicCoset _
    rw [hZ_compl, ← genPolyOfDefiningSet_mul_of_disjoint (ZMod 3) hα hc1 hc2 hd12,
      genPolyOfDefiningSet_coset_delta1 hm hα, genPolyOfDefiningSet_coset_delta2Even hm2 hme hα,
      mul_comm] at hmC
    exact hmC
  have hdualC : Submodule.euclideanDual
      (bchCode (ZMod 3) n α (2 * delta2Even m) (-(delta2Even m : ℤ))) =
        TauCeti.cyclicCodeOfGenPoly n ((X + 1) * (X ^ 2 + 1)) := by
    rw [bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) n hα,
      TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hmulC,
      reverse_X_add_one_mul_X_sq_add_one_zmod_three]
  apply Submodule.euclideanDual_injective
  rw [Submodule.euclideanDual_sup, hdual1, hdual2, hdualC]
  ext v
  simp only [Submodule.mem_inf, TauCeti.mem_cyclicCodeOfGenPoly]
  exact ⟨fun hmul ↦ ⟨dvd_trans (dvd_mul_right _ _) hmul, dvd_trans (dvd_mul_left _ _) hmul⟩,
    fun ⟨h1d, h2d⟩ ↦ isCoprime_X_add_one_X_sq_add_one_zmod_three.mul_dvd h1d h2d⟩

/-- For even $m \ge 2$ and a primitive $(3^m - 1)$-th root of unity $\alpha$ in a finite extension
$E$ of $\mathbb{F}_3$, the BCH code $\mathcal{C}_{(3, 3^m - 1, 2\delta_2, -\delta_2)}$ with
$\delta_2 = (3^m - 1)/4$ is a $[3^m - 1, 3, (3^m - 1)/2]$ ternary LCD code, bijectively
parametrized over $\mathbb{F}_3 \times \mathbb{F}_9$ (where $\mathbb{F}_9 =
\mathbb{F}_3(\alpha^{\delta_2})$) by $(a, b) \mapsto (a(-1)^i +
\mathrm{Tr}_{\mathbb{F}_9/\mathbb{F}_3}(b \alpha^{\delta_2 i}))_{i = 0}^{n - 1}$, with weight
enumerator $1 + 12 z^{(3^m - 1)/2} + 8 z^{3(3^m - 1)/4} + 6 z^{3^m - 1}$. -/
theorem theorem_4_6 {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 3) E] {α : E} (hα : IsPrimitiveRoot α (ternaryLen m)) :
    let C := bchCode (ZMod 3) (ternaryLen m) α (2 * delta2Even m) (-(delta2Even m : ℤ))
    let F9 := IntermediateField.adjoin (ZMod 3) ({α ^ delta2Even m} : Set E)
    let ζ₄_sub : F9 := ⟨α ^ delta2Even m,
      IntermediateField.subset_adjoin (ZMod 3) ({α ^ delta2Even m} : Set E)
        (Set.mem_singleton _)⟩
    let ψ : ZMod 3 × F9 → Fin (ternaryLen m) → ZMod 3 :=
      fun p i ↦ p.1 * (-1 : ZMod 3) ^ i.val + Algebra.trace (ZMod 3) F9 (p.2 * ζ₄_sub ^ i.val)
    C.IsLCD ∧
      Module.finrank (ZMod 3) F9 = 2 ∧
      C = bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ)) ⊔
        TauCeti.cyclicEvalCode (ternaryLen m) ζ₄_sub (Algebra.trace (ZMod 3) F9) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)) = Set.range ψ ∧
      Function.Injective ψ ∧
      Module.finrank (ZMod 3) C = 3 ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = (3 ^ m - 1) / 2 ∧
      (∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
        if w = 0 then 1
        else if w = (3 ^ m - 1) / 2 then 12
        else if w = 3 * (3 ^ m - 1) / 4 then 8
        else if w = ternaryLen m then 6
        else 0) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial ((3 ^ m - 1) / 2) 12 +
          Polynomial.monomial (3 * (3 ^ m - 1) / 4) 8 +
          Polynomial.monomial (ternaryLen m) 6 := by
  have hm : 0 < m := by omega
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  set n := ternaryLen m
  set C := bchCode (ZMod 3) n α (2 * delta2Even m) (-(delta2Even m : ℤ))
  set F9 := IntermediateField.adjoin (ZMod 3) ({α ^ delta2Even m} : Set E)
  let ζ₄_sub : F9 := ⟨α ^ delta2Even m,
    IntermediateField.subset_adjoin (ZMod 3) ({α ^ delta2Even m} : Set E) (Set.mem_singleton _)⟩
  let ψ : ZMod 3 × F9 → Fin n → ZMod 3 :=
    fun p i ↦ p.1 * (-1 : ZMod 3) ^ i.val + Algebra.trace (ZMod 3) F9 (p.2 * ζ₄_sub ^ i.val)
  let _ : Fintype F9 := Fintype.ofFinite F9
  have _ : FiniteDimensional (ZMod 3) F9 := Module.Finite.of_finite
  have hcop : (Fintype.card (ZMod 3)).Coprime n := by
    rw [ZMod.card 3]; exact coprime_three_ternaryLen hm
  have hZ_closed : IsCosetClosed n (Fintype.card (ZMod 3))
      (bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta2Even m) (-(delta2Even m : ℤ))) :=
    isCosetClosed_bchDefiningSet _
  have hlcd : C.IsLCD := by
    dsimp only [C]
    rw [bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) n hα,
      isLCD_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff (ZMod 3)
      (isUnit_ternaryLen_zmod_three_even hm) hcop hα hZ_closed, ZMod.card 3,
      bchDefiningSet_theorem_4_6 hm2 hme]
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_union] at hi ⊢
    refine ⟨Finset.mem_univ _, fun hneg ↦ hi.2 ?_⟩
    rcases hneg with h1 | h2
    · left
      rw [cyclotomicCoset_delta1 hm, Finset.mem_singleton] at h1 ⊢
      have h := congrArg (-·) h1
      rwa [neg_neg, neg_natCast_delta1] at h
    · right
      rw [cyclotomicCoset_delta2Even hm2 hme, Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
      rcases h2 with h2 | h2
      · right; exact neg_eq_iff_eq_neg.mp h2
      · left; exact neg_inj.mp h2
  have hmin_E : minpoly (ZMod 3) (α ^ delta2Even m) = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one_zmod_three
      (by simp [pow_delta2Even_sq hm2 hme hα]) monic_X_sq_add_one_zmod_three).symm
  have hζ_sq : ζ₄_sub ^ 2 = -1 := by
    apply Subtype.ext; simpa using pow_delta2Even_sq hm2 hme hα
  have hmin_sub : minpoly (ZMod 3) ζ₄_sub = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one_zmod_three
      (by simp [hζ_sq]) monic_X_sq_add_one_zmod_three).symm
  have hdim_F9 : Module.finrank (ZMod 3) F9 = 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic _).isIntegral, hmin_E,
      natDegree_X_sq_add_one_zmod_three]
  have hsup : C = bchCode (ZMod 3) n α (2 * delta1 m) (-(delta1 m : ℤ)) ⊔
      TauCeti.cyclicEvalCode n ζ₄_sub (Algebra.trace (ZMod 3) F9) :=
    sup_bchCode_delta2Even hm2 hme hα
  have hd12 : Disjoint (ZMod.cyclotomicCoset n 3 (delta1 m : ZMod n))
      (ZMod.cyclotomicCoset n 3 (delta2Even m : ZMod n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := absCosetLeader_eq_of_mem (coprime_three_ternaryLen hm) hx1
    have h2 := absCosetLeader_eq_of_mem (coprime_three_ternaryLen hm) hx2
    rw [absCosetLeader_delta1 hm] at h1
    rw [absCosetLeader_delta2Even hm2 hme] at h2
    have := delta2Even_lt_delta1 hm2 hme
    omega
  have hn_ge8 : 8 ≤ n := by
    have hp : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm2
    dsimp [n]; rw [ternaryLen_def]; omega
  have hdim_C : Module.finrank (ZMod 3) C = 3 := by
    dsimp only [C]
    rw [finrank_bchCode (ZMod 3) n hα, ZMod.card 3, bchDefiningSet_theorem_4_6 hm2 hme,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      Finset.card_union_of_disjoint hd12, card_cyclotomicCoset_delta1 hm,
      card_cyclotomicCoset_delta2Even hm2 hme]
    omega
  have hrange1 := (theorem_4_4 hm hα).2.2.1
  have hrange : (C : Set (Fin n → ZMod 3)) = Set.range ψ := by
    ext v
    rw [SetLike.mem_coe, hsup, Submodule.mem_sup, Set.mem_range]
    constructor
    · rintro ⟨u, hu, w, hw, rfl⟩
      rw [← SetLike.mem_coe, hrange1] at hu
      rcases hu with ⟨a, rfl⟩
      rcases TauCeti.mem_cyclicEvalCode_iff.mp hw with ⟨b, rfl⟩
      exact ⟨(a, b), rfl⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      refine ⟨fun i ↦ a * (-1 : ZMod 3) ^ i.val, ?_,
        TauCeti.cyclicEvalMap n ζ₄_sub (Algebra.trace (ZMod 3) F9) b,
        TauCeti.cyclicEvalMap_mem_cyclicEvalCode _ _ _ b, rfl⟩
      rw [← SetLike.mem_coe, hrange1]
      exact ⟨a, rfl⟩
  let _ : Fintype C := Fintype.ofFinite C
  have hinj : Function.Injective ψ := by
    let ψC : ZMod 3 × F9 → C := fun p ↦ ⟨ψ p, by rw [← SetLike.mem_coe, hrange]; exact ⟨p, rfl⟩⟩
    have hsurj : Function.Surjective ψC := by
      rintro ⟨v, hv⟩
      rw [← SetLike.mem_coe, hrange] at hv
      rcases hv with ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    have hcard_eq : Fintype.card (ZMod 3 × F9) = Fintype.card C := by
      rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := ZMod 3) (V := F9), hdim_F9,
        Module.card_eq_pow_finrank (K := ZMod 3) (V := C), hdim_C, ZMod.card 3]
      decide
    have hbij : Function.Bijective ψC :=
      (Fintype.bijective_iff_surjective_and_card ψC).mpr ⟨hsurj, hcard_eq⟩
    exact fun p q hpq ↦ hbij.injective (Subtype.ext hpq)
  let eCoord : ZMod 3 × ZMod 3 ≃ F9 :=
    Equiv.ofBijective _ (coordEquiv_F9 hdim_F9 hmin_sub)
  let eTriple : ZMod 3 × ZMod 3 × ZMod 3 ≃ ZMod 3 × F9 :=
    Equiv.prodCongr (Equiv.refl (ZMod 3)) eCoord
  let θ : ZMod 3 × ZMod 3 × ZMod 3 → Fin n → ZMod 3 := ψ ∘ eTriple
  have hθ_inj : Function.Injective θ := hinj.comp eTriple.injective
  have hθ_range : Set.range θ = (C : Set (Fin n → ZMod 3)) := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hrange]
  have h4n : 4 * delta2Even m = n := four_mul_delta2Even hme
  have hθ_wt : ∀ p : ZMod 3 × ZMod 3 × ZMod 3,
      hammingNorm (θ p) = delta2Even m * hammingNorm (evenBCHBlock p) := by
    intro p
    have hfun : θ p = fun i : Fin n ↦ evenBCHBlock p ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ := by
      ext i
      exact trace_coord_zeta4_pow hdim_F9 hζ_sq p.1 p.2.1 p.2.2 i.val
    rw [hfun]
    exact hammingNorm_periodic_four h4n (evenBCHBlock p)
  obtain ⟨hmin, hdist, hpoly⟩ :=
    evenBCH_weights_and_enumerator hm2 hme hdim_C hθ_inj hθ_range hθ_wt
  exact ⟨hlcd, hdim_F9, hsup, hrange, hinj, hdim_C, hmin, hdist, hpoly⟩

/-- At $m = 4$, the code length is $n = 3^4 - 1 = 80$ ($\neq 81$), and the ternary LCD BCH code
$\mathcal{C}_{(3, 80, 2\delta_2, -\delta_2)}$ has parameters $[80, 3, 40]$ and weight enumerator
$1 + 12 z^{40} + 8 z^{60} + 6 z^{80}$. -/
theorem example_4 {E : Type*} [Field E] [Finite E] [Algebra (ZMod 3) E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen 4)) :
    let C := bchCode (ZMod 3) (ternaryLen 4) α (2 * delta2Even 4) (-(delta2Even 4 : ℤ))
    ternaryLen 4 = 80 ∧
      ternaryLen 4 ≠ 81 ∧
      C.IsLCD ∧
      Module.finrank (ZMod 3) C = 3 ∧
      (C : Set (Fin (ternaryLen 4) → ZMod 3)).hammingMinDist = 40 ∧
      (C : Set (Fin (ternaryLen 4) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial 40 12 + Polynomial.monomial 60 8 + Polynomial.monomial 80 6 := by
  obtain ⟨hlcd, _, _, _, _, hdim, hmin, _, hpoly⟩ :=
    theorem_4_6 (m := 4) (by decide) (by decide) hα
  have hlen : ternaryLen 4 = 80 := by rw [ternaryLen_def]; decide
  refine ⟨hlen, by rw [hlen]; decide, hlcd, hdim, ?_, ?_⟩
  · simpa using hmin
  · refine hpoly.trans ?_
    rw [hlen]
    norm_num

/-- Non-vacuous finite-field witness at $m = 4$ ($|E| = 81$, $n = 80$) for the $[80, 3, 40]$
ternary LCD BCH code with weight enumerator $1 + 12 z^{40} + 8 z^{60} + 6 z^{80}$. -/
theorem exists_example_4 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (α : E),
      Fintype.card E = 3 ^ 4 ∧
      IsPrimitiveRoot α (ternaryLen 4) ∧
      ternaryLen 4 = 80 ∧
      ternaryLen 4 ≠ 81 ∧
      (bchCode (ZMod 3) (ternaryLen 4) α (2 * delta2Even 4) (-(delta2Even 4 : ℤ))).IsLCD ∧
      Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen 4) α (2 * delta2Even 4) (-(delta2Even 4 : ℤ))) = 3 ∧
      (bchCode (ZMod 3) (ternaryLen 4) α (2 * delta2Even 4) (-(delta2Even 4 : ℤ)) :
        Set (Fin (ternaryLen 4) → ZMod 3)).hammingMinDist = 40 ∧
      (bchCode (ZMod 3) (ternaryLen 4) α (2 * delta2Even 4) (-(delta2Even 4 : ℤ)) :
        Set (Fin (ternaryLen 4) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial 40 12 + Polynomial.monomial 60 8 + Polynomial.monomial 80 6 := by
  obtain ⟨E, _, _, _, _, _, hcard, α, hα⟩ :=
    exists_field_card_three_pow_and_primitiveRoot 4 (by decide)
  obtain ⟨hlen, hne81, hlcd, hdim, hmin, hpoly⟩ := example_4 hα
  exact ⟨E, inferInstance, inferInstance, inferInstance, α, hcard, hα, hlen, hne81, hlcd, hdim,
    hmin, hpoly⟩

end Theorem46

/-! ### Even-$m$ ($m \equiv 2 \pmod 4$, $m \ge 6$) Ternary LCD Cyclic Code at $\delta_3$ -/

section Theorem47

/-- Explicit defining set $Z = \left(\bigcup_{|s| < \delta_3} C_s\right) \cup C_{\delta_1} \cup
C_{\delta_2}$ modulo $n = 3^m - 1$ for $m \equiv 2 \pmod 4$ ($m \ge 6$). -/
def definingSetFourSeven (m : ℕ) : Finset (ZMod (ternaryLen m)) :=
  bchDefiningSet (ternaryLen m) 3 (2 * delta3ModFourTwo m) (-(delta3ModFourTwo m : ℤ)) ∪
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) ∪
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))

/-- Definitional unfolding of `definingSetFourSeven`. -/
lemma definingSetFourSeven_def (m : ℕ) :
    definingSetFourSeven m =
      bchDefiningSet (ternaryLen m) 3 (2 * delta3ModFourTwo m) (-(delta3ModFourTwo m : ℤ)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) := by
  rfl

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, the pure symmetric BCH defining set with designed
distance $2\delta_3$ and offset $-\delta_3$ equals
$\mathbb{Z}/n\mathbb{Z} \setminus (C_{\delta_1} \cup C_{\delta_2} \cup C_{\delta_3} \cup
C_{-\delta_3})$. -/
theorem bchDefiningSet_4_7_eq_compl {m : ℕ} [NeZero m] (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    bchDefiningSet (ternaryLen m) 3 (2 * delta3ModFourTwo m) (-(delta3ModFourTwo m : ℤ)) =
      Finset.univ \
        (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) ∪
          ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) ∪
          ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) ∪
          ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m)))) := by
  have hm : 0 < m := by omega
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have hcop := coprime_three_ternaryLen hm
  have hd3_lt2 := delta3ModFourTwo_lt_delta2Even hm6 hmod
  have hd2_lt1 := delta2Even_lt_delta1 (by omega) hme
  ext x
  rw [mem_bchDefiningSet_two_mul_neg_iff hm (hd3_lt2.trans hd2_lt1).le, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_union, Finset.mem_union]
  constructor
  · intro hlt
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro (((hx1 | hx2) | hx3) | hx3n)
    · rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm] at hlt; omega
    · rw [absCosetLeader_eq_of_mem hcop hx2, absCosetLeader_delta2Even (by omega) hme] at hlt
      omega
    · rw [absCosetLeader_eq_of_mem hcop hx3, absCosetLeader_delta3ModFourTwo hm6 hmod] at hlt
      omega
    · rw [absCosetLeader_eq_of_mem hcop hx3n, absCosetLeader_neg_delta3ModFourTwo hm6 hmod] at hlt
      omega
  · rintro ⟨_, hnot⟩
    push Not at hnot
    exact absCosetLeader_lt_delta3ModFourTwo hm6 hmod hnot.1.1.1 hnot.1.1.2 hnot.1.2 hnot.2

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, `definingSetFourSeven m` equals
$\mathbb{Z}/n\mathbb{Z} \setminus (C_{\delta_3} \cup C_{-\delta_3})$. -/
theorem definingSetFourSeven_eq_compl {m : ℕ} [NeZero m] (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    definingSetFourSeven m =
      Finset.univ \
        (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) ∪
          ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m)))) := by
  have hm : 0 < m := by omega
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have hcop := coprime_three_ternaryLen hm
  have hd3_lt2 := delta3ModFourTwo_lt_delta2Even hm6 hmod
  have hd2_lt1 := delta2Even_lt_delta1 (by omega) hme
  rw [definingSetFourSeven_def, bchDefiningSet_4_7_eq_compl hm6 hmod]
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ((h | hx1) | hx2)
    · exact fun hx3 ↦ h (Or.rec (fun h3 ↦ Or.inl (Or.inr h3)) Or.inr hx3)
    · have hl1 : absCosetLeader (ternaryLen m) 3 x = delta1 m := by
        rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm]
      rintro (hx3 | hx3n)
      · rw [absCosetLeader_eq_of_mem hcop hx3, absCosetLeader_delta3ModFourTwo hm6 hmod] at hl1
        omega
      · rw [absCosetLeader_eq_of_mem hcop hx3n, absCosetLeader_neg_delta3ModFourTwo hm6 hmod] at hl1
        omega
    · have hl2 : absCosetLeader (ternaryLen m) 3 x = delta2Even m := by
        rw [absCosetLeader_eq_of_mem hcop hx2, absCosetLeader_delta2Even (by omega) hme]
      rintro (hx3 | hx3n)
      · rw [absCosetLeader_eq_of_mem hcop hx3, absCosetLeader_delta3ModFourTwo hm6 hmod] at hl2
        omega
      · rw [absCosetLeader_eq_of_mem hcop hx3n, absCosetLeader_neg_delta3ModFourTwo hm6 hmod] at hl2
        omega
  · intro hnot
    by_cases hx2 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))
    · exact Or.inr hx2
    · by_cases hx1 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))
      · exact Or.inl (Or.inr hx1)
      · refine Or.inl (Or.inl ?_)
        rintro (((h1 | h2) | h3) | h3n)
        · exact hx1 h1
        · exact hx2 h2
        · exact hnot (Or.inl h3)
        · exact hnot (Or.inr h3n)

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, `definingSetFourSeven m` strictly contains the pure
BCH defining set `bchDefiningSet (ternaryLen m) 3 (2 * delta3ModFourTwo m)
(-(delta3ModFourTwo m : ℤ))` (which omits $C_{\delta_1} \cup C_{\delta_2}$). -/
theorem definingSetFourSeven_ne_bchDefiningSet {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    definingSetFourSeven m ≠
      bchDefiningSet (ternaryLen m) 3 (2 * delta3ModFourTwo m) (-(delta3ModFourTwo m : ℤ)) := by
  have hm : 0 < m := by omega
  have hme : Even m := Nat.even_iff.mpr (by omega)
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  intro heq
  have hmem : (delta1 m : ZMod (ternaryLen m)) ∈ definingSetFourSeven m :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ZMod.self_mem_cyclotomicCoset _ 3 _))
  have hd3_lt1 : delta3ModFourTwo m < delta1 m :=
    (delta3ModFourTwo_lt_delta2Even hm6 hmod).trans (delta2Even_lt_delta1 (by omega) hme)
  rw [heq, mem_bchDefiningSet_two_mul_neg_iff hm hd3_lt1.le, absCosetLeader_delta1 hm] at hmem
  omega

private lemma two_mul_add_three_le_ternaryLen_ge6 {m : ℕ} (hm6 : 6 ≤ m) :
    2 * m + 3 ≤ ternaryLen m := by
  rw [ternaryLen_def]
  have hpow : ∀ k : ℕ, 6 ≤ k → 2 * k + 4 ≤ 3 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with hk6 | hgt
      · rw [← hk6]; decide
      · have ih' := ih (by omega)
        rw [pow_succ']
        omega
  have := hpow m hm6
  omega

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, the pure BCH code
`bchCode (ZMod 3) (ternaryLen m) α (2 * delta3ModFourTwo m) (-(delta3ModFourTwo m : ℤ))`
(without adjoining $C_{\delta_1} \cup C_{\delta_2}$) has dimension $2m + 3 \neq 2m$. -/
theorem finrank_bchCode_4_7_eq {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) {E : Type*} [Field E]
    [Algebra (ZMod 3) E] {α : E} (hα : IsPrimitiveRoot α (ternaryLen m)) :
    Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen m) α (2 * delta3ModFourTwo m)
          (-(delta3ModFourTwo m : ℤ))) =
      2 * m + 3 := by
  have hm : 0 < m := by omega
  have hme : Even m := Nat.even_iff.mpr (by omega)
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [finrank_bchCode (ZMod 3) (ternaryLen m) hα, ZMod.card 3,
    bchDefiningSet_4_7_eq_compl hm6 hmod]
  set C1 := ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))
  set C2 := ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))
  set C3 := ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m))
  set C3n := ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m)))
  have hcop3 := coprime_three_ternaryLen hm
  have hd3_lt2 := delta3ModFourTwo_lt_delta2Even hm6 hmod
  have hd2_lt1 := delta2Even_lt_delta1 (by omega) hme
  have hd12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h1 := absCosetLeader_eq_of_mem hcop3 hx1
    have h2 := absCosetLeader_eq_of_mem hcop3 hx2
    rw [absCosetLeader_delta1 hm] at h1
    rw [absCosetLeader_delta2Even (by omega) hme] at h2
    omega
  have hd13 : Disjoint C1 C3 := Finset.disjoint_left.mpr fun x hx1 hx3 ↦ by
    have h1 := absCosetLeader_eq_of_mem hcop3 hx1
    have h3 := absCosetLeader_eq_of_mem hcop3 hx3
    rw [absCosetLeader_delta1 hm] at h1
    rw [absCosetLeader_delta3ModFourTwo hm6 hmod] at h3
    omega
  have hd23 : Disjoint C2 C3 := Finset.disjoint_left.mpr fun x hx2 hx3 ↦ by
    have h2 := absCosetLeader_eq_of_mem hcop3 hx2
    have h3 := absCosetLeader_eq_of_mem hcop3 hx3
    rw [absCosetLeader_delta2Even (by omega) hme] at h2
    rw [absCosetLeader_delta3ModFourTwo hm6 hmod] at h3
    omega
  have hd13n : Disjoint C1 C3n := Finset.disjoint_left.mpr fun x hx1 hx3n ↦ by
    have h1 := absCosetLeader_eq_of_mem hcop3 hx1
    have h3 := absCosetLeader_eq_of_mem hcop3 hx3n
    rw [absCosetLeader_delta1 hm] at h1
    rw [absCosetLeader_neg_delta3ModFourTwo hm6 hmod] at h3
    omega
  have hd23n : Disjoint C2 C3n := Finset.disjoint_left.mpr fun x hx2 hx3n ↦ by
    have h2 := absCosetLeader_eq_of_mem hcop3 hx2
    have h3 := absCosetLeader_eq_of_mem hcop3 hx3n
    rw [absCosetLeader_delta2Even (by omega) hme] at h2
    rw [absCosetLeader_neg_delta3ModFourTwo hm6 hmod] at h3
    omega
  have hd_12_3 : Disjoint (C1 ∪ C2) C3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hd_123_3n : Disjoint (C1 ∪ C2 ∪ C3) C3n :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hd13n, hd23n⟩,
        disjoint_cyclotomicCoset_delta3ModFourTwo hm6 hmod⟩
  have hcard_u : (C1 ∪ C2 ∪ C3 ∪ C3n).card = 2 * m + 3 := by
    rw [Finset.card_union_of_disjoint hd_123_3n, Finset.card_union_of_disjoint hd_12_3,
      Finset.card_union_of_disjoint hd12, card_cyclotomicCoset_delta1 hm,
      card_cyclotomicCoset_delta2Even (by omega) hme,
      card_cyclotomicCoset_delta3ModFourTwo hm6 hmod,
      card_cyclotomicCoset_neg_delta3ModFourTwo hm6 hmod]
    omega
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hcard_u]
  have hle := two_mul_add_three_le_ternaryLen_ge6 hm6
  omega

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, $\gcd(\delta_3, 3^m - 1) = 2$. -/
theorem gcd_delta3ModFourTwo_ternaryLen {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    Nat.gcd (delta3ModFourTwo m) (ternaryLen m) = 2 := by
  have hm : 0 < m := by omega
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  obtain ⟨s, _, hs_cop, hs_eq⟩ := exists_coprime_two_mul_eq_delta3ModFourTwo hm6 hmod
  have hmod_n : delta3ModFourTwo m % ternaryLen m = (2 * s) % ternaryLen m := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hs_eq
  calc Nat.gcd (delta3ModFourTwo m) (ternaryLen m)
      = Nat.gcd (ternaryLen m) (delta3ModFourTwo m) := Nat.gcd_comm _ _
    _ = Nat.gcd (delta3ModFourTwo m % ternaryLen m) (ternaryLen m) := Nat.gcd_rec _ _
    _ = Nat.gcd ((2 * s) % ternaryLen m) (ternaryLen m) := by rw [hmod_n]
    _ = Nat.gcd (ternaryLen m) (2 * s) := (Nat.gcd_rec _ _).symm
    _ = Nat.gcd (ternaryLen m) 2 := hs_cop.gcd_mul_right_cancel_right 2
    _ = Nat.gcd 2 (ternaryLen m) := Nat.gcd_comm _ _
    _ = 2 := Nat.gcd_eq_left ⟨delta1 m, by rw [two_mul_delta1]⟩

private lemma pow_alpha_eq_sq_of_mod_eq {n s d : ℕ} (hn : 0 < n) {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveRoot α n) (hmod_eq : (d : ZMod n) = ((2 * s : ℕ) : ZMod n)) :
    α ^ d = (α ^ s) ^ 2 := by
  have hα0 : α ≠ 0 := hα.ne_zero hn.ne'
  have hdiv : ((d : ℤ) : ZMod n) = (((2 * s : ℕ) : ℤ) : ZMod n) := by
    simpa only [Int.cast_natCast] using hmod_eq
  have hdvd : (n : ℤ) ∣ (d : ℤ) - ((2 * s : ℕ) : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hdiv.symm
  rcases hdvd with ⟨k, hk⟩
  have hz : (d : ℤ) = ((2 * s : ℕ) : ℤ) + (n : ℤ) * k := by omega
  calc α ^ d = α ^ (d : ℤ) := (zpow_natCast α d).symm
    _ = α ^ (2 * s) := by
      rw [hz, zpow_add₀ hα0, zpow_mul, zpow_natCast, zpow_natCast, hα.pow_eq_one, one_zpow,
        mul_one]
    _ = (α ^ s) ^ 2 := by rw [← pow_mul, mul_comm]

private lemma pow_neg_val_eq_inv_even {n : ℕ} [NeZero n] {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveRoot α n) (γ : ZMod n) :
    α ^ (-γ).val = (α ^ γ.val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add]
  have hdvd : n ∣ (-γ).val + γ.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      neg_add_cancel]
  rcases hdvd with ⟨c, hc⟩
  rw [hc, pow_mul, hα.pow_eq_one, one_pow]

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, $|E| = 3^m$, and a primitive $(3^m - 1)$-th root of
unity $\alpha \in E$, the cyclic code $C$ with defining set `definingSetFourSeven m` is a
$[3^m - 1, 2m, \ge 2\delta_3]$ ternary LCD cyclic code, $\beta = \alpha^{\delta_3}$ satisfies
$\gcd(\delta_3, 3^m - 1) = 2$ and has multiplicative order $(3^m - 1)/2$ (semi-primitive root in
$E^\times$), and $C$ admits both bijective trace parametrizations
$(a, b) \mapsto (\mathrm{Tr}_{3^m/3}(a \beta^i + b \beta^{-i}))_{i = 0}^{n - 1}$ and
$(a, b) \mapsto (\mathrm{Tr}_{3^m/3}(a (\gamma^i)^2 + b (\gamma^i)^{-2}))_{i = 0}^{n - 1}$ for a
primitive $(3^m - 1)$-th root of unity $\gamma \in E$. -/
theorem theorem_4_7 {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen m)
      (genPolyOfDefiningSet (ZMod 3) α (definingSetFourSeven m))
    let β := α ^ delta3ModFourTwo m
    let ψ : E × E → Fin (ternaryLen m) → ZMod 3 :=
      fun p i ↦ Algebra.trace (ZMod 3) E (p.1 * β ^ i.val + p.2 * (β ^ i.val)⁻¹)
    C.IsLCD ∧
      Nat.gcd (delta3ModFourTwo m) (ternaryLen m) = 2 ∧
      orderOf β = ternaryLen m / 2 ∧
      IsPrimitiveRoot β (delta1 m) ∧
      C = TauCeti.cyclicEvalCode (ternaryLen m) β (Algebra.trace (ZMod 3) E) ⊔
        TauCeti.cyclicEvalCode (ternaryLen m) β⁻¹ (Algebra.trace (ZMod 3) E) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)) = Set.range ψ ∧
      Function.Injective ψ ∧
      (∃ γ : E, IsPrimitiveRoot γ (ternaryLen m) ∧
        ∀ p : E × E, ψ p = fun i : Fin (ternaryLen m) ↦
          Algebra.trace (ZMod 3) E (p.1 * (γ ^ i.val) ^ 2 + p.2 * ((γ ^ i.val) ^ 2)⁻¹)) ∧
      Module.finrank (ZMod 3) C = 2 * m ∧
      2 * delta3ModFourTwo m ≤ (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist := by
  have hm : 0 < m := by omega
  have hme : Even m := Nat.even_iff.mpr (by omega)
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  set n := ternaryLen m
  set C := TauCeti.cyclicCodeOfGenPoly n (genPolyOfDefiningSet (ZMod 3) α (definingSetFourSeven m))
  set β := α ^ delta3ModFourTwo m
  let ψ : E × E → Fin n → ZMod 3 :=
    fun p i ↦ Algebra.trace (ZMod 3) E (p.1 * β ^ i.val + p.2 * (β ^ i.val)⁻¹)
  have hcop : (Fintype.card (ZMod 3)).Coprime n := by
    rw [ZMod.card 3]; exact coprime_three_ternaryLen hm
  have hclosed : IsCosetClosed n (Fintype.card (ZMod 3)) (definingSetFourSeven m) := by
    rw [ZMod.card 3, definingSetFourSeven_def]
    exact ((isCosetClosed_bchDefiningSet _).union (isCosetClosed_cyclotomicCoset _)).union
      (isCosetClosed_cyclotomicCoset _)
  have hlcd : C.IsLCD := by
    rw [isLCD_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff (ZMod 3)
      (isUnit_ternaryLen_zmod_three_even hm) hcop hα hclosed,
      definingSetFourSeven_eq_compl hm6 hmod]
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_union] at hi ⊢
    refine ⟨Finset.mem_univ _, fun hneg ↦ hi.2 ?_⟩
    rcases hneg with h1 | h2
    · right
      rw [ZMod.cyclotomicCoset_neg, Finset.mem_image]
      exact ⟨-i, h1, neg_neg i⟩
    · left
      have himg : -(-i) ∈ (ZMod.cyclotomicCoset n 3 (-(delta3ModFourTwo m : ZMod n))).image (-·) :=
        Finset.mem_image_of_mem (-·) h2
      rwa [neg_neg, ← ZMod.cyclotomicCoset_neg, neg_neg] at himg
  obtain ⟨s, _, hs_cop, hs_eq⟩ := exists_coprime_two_mul_eq_delta3ModFourTwo hm6 hmod
  let γ := α ^ s
  have hγ_prim : IsPrimitiveRoot γ n := hα.pow_of_coprime s hs_cop
  have hβ_eq_sq : β = γ ^ 2 := pow_alpha_eq_sq_of_mod_eq (ternaryLen_pos hm) hα hs_eq
  have hβ_prim : IsPrimitiveRoot β (delta1 m) := by
    rw [hβ_eq_sq, IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [← pow_mul, two_mul_delta1, hγ_prim.pow_eq_one]
    · rw [← pow_mul] at hl
      have hdvd := hγ_prim.dvd_of_pow_eq_one (2 * l) hl
      rw [show n = 2 * delta1 m from (two_mul_delta1 m).symm] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
  have hord_β : orderOf β = n / 2 := by
    rw [← hβ_prim.eq_orderOf, delta1_eq_half]
  have hdim : Module.finrank (ZMod 3) C = 2 * m := by
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet (ZMod 3) hcop hα hclosed,
      definingSetFourSeven_eq_compl hm6 hmod, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, ZMod.card,
      Finset.card_union_of_disjoint (disjoint_cyclotomicCoset_delta3ModFourTwo hm6 hmod),
      card_cyclotomicCoset_delta3ModFourTwo hm6 hmod,
      card_cyclotomicCoset_neg_delta3ModFourTwo hm6 hmod]
    have hle := two_mul_add_three_le_ternaryLen_ge6 hm6
    omega
  have hd3_lt_n : delta3ModFourTwo m < n :=
    (delta3ModFourTwo_lt_delta2Even hm6 hmod).trans
      ((delta2Even_lt_delta1 (by omega) hme).trans (delta1_lt_ternaryLen hm))
  set γ₁ : ZMod n := (delta3ModFourTwo m : ZMod n)
  have hsup : C = TauCeti.cyclicEvalCode n β (Algebra.trace (ZMod 3) E) ⊔
      TauCeti.cyclicEvalCode n β⁻¹ (Algebra.trace (ZMod 3) E) := by
    have hγ1_val : α ^ γ₁.val = β := by
      dsimp only [γ₁, β]; rw [ZMod.val_natCast_of_lt hd3_lt_n]
    have hγ2_val : α ^ (-γ₁).val = β⁻¹ := by
      rw [pow_neg_val_eq_inv_even hα γ₁, hγ1_val]
    have hdisj : Disjoint (ZMod.cyclotomicCoset n (Fintype.card (ZMod 3)) γ₁)
        (ZMod.cyclotomicCoset n (Fintype.card (ZMod 3)) (-γ₁)) := by
      rw [ZMod.card 3]; exact disjoint_cyclotomicCoset_delta3ModFourTwo hm6 hmod
    have htr := (cyclicEvalCode_trace_sup_eq_genPolyOfDefiningSet_compl (ZMod 3) hcop hα hdisj).symm
    rw [hγ1_val, hγ2_val, neg_neg, ZMod.card 3, Finset.union_comm,
      ← definingSetFourSeven_eq_compl hm6 hmod] at htr
    exact htr
  obtain ⟨hrange, hinj⟩ := range_trace_pair_and_injective hcard hsup hdim
  have hγ_form : ∃ γ' : E, IsPrimitiveRoot γ' n ∧
      ∀ p : E × E, ψ p = fun i : Fin n ↦
        Algebra.trace (ZMod 3) E (p.1 * (γ' ^ i.val) ^ 2 + p.2 * ((γ' ^ i.val) ^ 2)⁻¹) := by
    refine ⟨γ, hγ_prim, fun p ↦ ?_⟩
    ext i
    have hpow : β ^ i.val = (γ ^ i.val) ^ 2 := by
      rw [hβ_eq_sq, ← pow_mul, mul_comm 2 i.val, pow_mul]
    simp only [ψ, hpow]
  have hd3_pos := delta3ModFourTwo_pos hm6
  have hne_bot : C ≠ ⊥ := fun hb ↦ by
    rw [hb, finrank_bot] at hdim; omega
  have hbch : 2 * delta3ModFourTwo m ≤ (C : Set (Fin n → ZMod 3)).hammingMinDist := by
    refine bch_le_hammingMinDist_genPolyOfDefiningSet (ZMod 3) hα hclosed hne_bot
      (-(delta3ModFourTwo m : ℤ)) (by omega) fun j hj ↦ ?_
    rw [definingSetFourSeven_def]
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    exact cyclotomicCoset_subset_bchDefiningSet (by omega) (by omega)
      (ZMod.self_mem_cyclotomicCoset _ 3 _)
  exact ⟨hlcd, gcd_delta3ModFourTwo_ternaryLen hm6 hmod, hord_β, hβ_prim, hsup, hrange, hinj,
    hγ_form, hdim, hbch⟩

/-- Non-vacuous finite-field witness at $m = 6$ ($|E| = 729$, $n = 728$, $2m = 12$,
$2\delta_3 = 284$) for `definingSetFourSeven 6`. -/
theorem exists_theorem_4_7_m6 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (α : E),
      Fintype.card E = 3 ^ 6 ∧
      IsPrimitiveRoot α (ternaryLen 6) ∧
      ternaryLen 6 = 728 ∧
      2 * delta3ModFourTwo 6 = 284 ∧
      (TauCeti.cyclicCodeOfGenPoly (ternaryLen 6)
        (genPolyOfDefiningSet (ZMod 3) α (definingSetFourSeven 6))).IsLCD ∧
      Module.finrank (ZMod 3) (TauCeti.cyclicCodeOfGenPoly (ternaryLen 6)
        (genPolyOfDefiningSet (ZMod 3) α (definingSetFourSeven 6))) = 12 ∧
      284 ≤ (TauCeti.cyclicCodeOfGenPoly (ternaryLen 6)
        (genPolyOfDefiningSet (ZMod 3) α (definingSetFourSeven 6)) :
          Set (Fin (ternaryLen 6) → ZMod 3)).hammingMinDist := by
  obtain ⟨E, _, _, _, _, _, hcard, α, hα⟩ :=
    exists_field_card_three_pow_and_primitiveRoot 6 (by decide)
  obtain ⟨hlcd, _, _, _, _, _, _, _, hdim, hbch⟩ :=
    theorem_4_7 (m := 6) (by decide) (by decide) hcard hα
  have hlen : ternaryLen 6 = 728 := by rw [ternaryLen_def]; decide
  have hd3 : 2 * delta3ModFourTwo 6 = 284 := by rw [delta3ModFourTwo_def]; decide
  refine ⟨E, inferInstance, inferInstance, inferInstance, α, hcard, hα, hlen, hd3, hlcd, ?_, ?_⟩
  · simpa using hdim
  · rwa [hd3] at hbch

end Theorem47

end Papers.arxiv_2104_04193

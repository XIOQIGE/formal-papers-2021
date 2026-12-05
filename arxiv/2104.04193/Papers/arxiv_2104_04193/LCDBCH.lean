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

public import Papers.arxiv_2104_04193.BCHCodes
public import Papers.arxiv_2104_04193.ThirdCosetLeaderModTwo
public import PaperLib.NumberTheory.Kloosterman.Defs
public import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound

/-!
# Ternary Primitive LCD BCH Codes

This module formalizes Section 4.2 (`\subsection{Ternary LCD BCH Codes}`) of Huang, Yue, Wu, and
Shi, *Ternary primitive LCD BCH codes* (`arXiv:2104.04193v1`), establishing the defining sets,
Yang–Massey LCD property, trace/subfield codeword parametrizations, dimensions, minimum distances,
weight distributions, and Kloosterman-sum bounds for four classes of ternary primitive LCD cyclic
and BCH codes under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_04193.mem_bchDefiningSet_two_mul_neg`,
  `Papers.arxiv_2104_04193.range_trace_pair_and_injective`:
  symmetric BCH defining-set characterization $x \in Z_{(q, n, 2\delta, -\delta)} \iff
  \mathrm{absCosetLeader}(n, q, x) < \delta$ whenever $2\delta \le n$ and $\gcd(q, n) = 1$, and
  two-term trace evaluation code parametrization.
- `Papers.arxiv_2104_04193.bchDefiningSet_theorem_4_4`,
  `Papers.arxiv_2104_04193.theorem_4_4`,
  `Papers.arxiv_2104_04193.theorem_4_4_literal_trace_code_ne`,
  `Papers.arxiv_2104_04193.theorem_4_4_literal_counterexample_m2`:
  the $[3^m - 1, 1, 3^m - 1]$ ternary LCD BCH code for $\delta_1 = (3^m - 1)/2$, its weight
  enumerator $1 + 2 z^{3^m - 1}$, and the dimension-$m$ counterexample to the literal trace-code
  formula for $m \ge 2$.
- `Papers.arxiv_2104_04193.definingSetFourFive`,
  `Papers.arxiv_2104_04193.definingSetFourFive_eq_compl`,
  `Papers.arxiv_2104_04193.definingSetFourFive_ne_bchDefiningSet`,
  `Papers.arxiv_2104_04193.finrank_bchCode_4_5_eq`,
  `Papers.arxiv_2104_04193.theorem_4_5`:
  the $[3^m - 1, 2m, \ge 2\delta_2]$ ternary LCD cyclic code for odd $m \ge 3$ and its bijective
  two-term trace parametrization over $\mathbb{F}_{3^m} \times \mathbb{F}_{3^m}$.
- `Papers.arxiv_2104_04193.three_mul_hammingNorm_kloosterman`,
  `Papers.arxiv_2104_04193.corollary_kloosterman_bound`,
  `Papers.arxiv_2104_04193.corollary_kloosterman_counterexample_m1`,
  `Papers.arxiv_2104_04193.remark_kloosterman_bound_not_tight`:
  the Hamming-weight / Kloosterman-sum identity $3 w_H(c(a, b)) = 2n - 2 K_m(a, b)$, the upper
  bound $K_m(a, b) \le (3^m + 2 \cdot 3^{m - 1} - 1)/4$ for odd $m \ge 3$, the $m = 1$
  counterexample $K_1(1, 2) = 2 > 1$, and strict non-tightness via Weil's $2\sqrt{3^m}$ bound.
  (The even-$m$ LCD BCH families, Theorems 4.6–4.7 and Example 4, are formalized in
  `Papers.arxiv_2104_04193.EvenLCDBCH`.)

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 4.2, Theorem 4.4 (lines 627–637): `bchDefiningSet_theorem_4_4`, `theorem_4_4`,
    `theorem_4_4_literal_trace_code_ne`, `theorem_4_4_literal_counterexample_m2`.
  - Section 4.2, Theorem 4.5 (``, lines 641–655): `definingSetFourFive`,
    `definingSetFourFive_eq_compl`, `definingSetFourFive_ne_bchDefiningSet`,
    `finrank_bchCode_4_5_eq`, `theorem_4_5`.
  - Section 4.2, Corollary and Remark (lines 661–688): `three_mul_hammingNorm_kloosterman`,
    `corollary_kloosterman_bound`, `corollary_kloosterman_counterexample_m1`,
    `remark_kloosterman_bound_not_tight`.

## Formalization Notes

- In Theorem 4.4 (line 629 of `arXiv:2104.04193v1`), the display writes
  $\{(\mathrm{Tr}_{3^m/3}(a x))_{x \in \mathbb{F}_{3^m}^*} : a \in \mathbb{F}_{3^m}\}$, which has
  $\mathbb{F}_3$-dimension $m$ rather than $1$ for every $m \ge 2$
  (`theorem_4_4_literal_trace_code_ne`, `theorem_4_4_literal_counterexample_m2`); the proof on
  line 634 gives the intended $1$-dimensional code $\{a(-1)^i : a \in \mathbb{F}_3\}$
  (`theorem_4_4`).
- In Theorem 4.5 (line 641) and its Corollary (line 667), odd $m$ requires $m \ge 3$: at $m = 1$
  over $\mathbb{F}_3$, $K_1(1, 2) = 2 > (3^1 + 2 \cdot 3^0 - 1)/4 = 1$
  (`corollary_kloosterman_counterexample_m1`). Moreover, the subscript notation
  $\mathcal{C}_{(3, 3^m - 1, 2\delta_2, -\delta_2)}$ omits $C_{\delta_1}$ and has dimension
  $2m + 1$, whereas the explicit defining set $Z = (\bigcup_{|s| < \delta_2} C_s) \cup
  C_{\delta_1}$ has dimension $2m$ (`definingSetFourFive_ne_bchDefiningSet`,
  `finrank_bchCode_4_5_eq`).
-/

public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2104_04193

local instance instFactPrimeThreeLCD : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### Shared Symmetric BCH Defining-Set and Finite-Field Lemmas -/

section SharedHelpers

/-- For $\gcd(q, n) = 1$ and $2\delta \le n$, an element $x \in \mathbb{Z}/n\mathbb{Z}$ belongs to
the symmetric BCH defining set `bchDefiningSet n q (2 * δ) (-(δ : ℤ))` if and only if its absolute
coset leader is strictly less than $\delta$. -/
theorem mem_bchDefiningSet_two_mul_neg {n q δ : ℕ} [NeZero n] (hcop : q.Coprime n)
    (hδ : 2 * δ ≤ n) (x : ZMod n) :
    x ∈ bchDefiningSet n q (2 * δ) (-(δ : ℤ)) ↔ absCosetLeader n q x < δ := by
  have hn_pos : 0 < n := NeZero.pos n
  rw [mem_bchDefiningSet]
  constructor
  · rintro ⟨i, hi1, hi2, hx⟩
    rw [absCosetLeader_eq_of_mem hcop hx]
    by_cases hi0 : 0 ≤ i
    · let k : ℕ := i.toNat
      have hk_eq : (k : ℤ) = i := Int.toNat_of_nonneg hi0
      have hk_lt_δ : k < δ := by omega
      have hk_lt_n : k < n := by omega
      have hcast : (i : ZMod n) = (k : ZMod n) := by rw [← hk_eq, Int.cast_natCast]
      rw [hcast]
      exact (absCosetLeader_le_val (ZMod.self_mem_cyclotomicCoset n q _)).trans_lt
        (by rw [ZMod.val_natCast_of_lt hk_lt_n]; exact hk_lt_δ)
    · let k : ℕ := (-i).toNat
      have hk_eq : (k : ℤ) = -i := Int.toNat_of_nonneg (by omega)
      have hk_lt_δ : k < δ := by omega
      have hk_lt_n : k < n := by omega
      have hcast : (i : ZMod n) = -(k : ZMod n) := by
        have hi_eq : i = -(k : ℤ) := by omega
        rw [hi_eq, Int.cast_neg, Int.cast_natCast]
      rw [hcast, absCosetLeader_neg]
      exact (absCosetLeader_le_val (ZMod.self_mem_cyclotomicCoset n q _)).trans_lt
        (by rw [ZMod.val_natCast_of_lt hk_lt_n]; exact hk_lt_δ)
  · intro hlt
    set k := absCosetLeader n q x
    rcases natCast_absCosetLeader_mem_or_neg_mem n q x with hk | hk
    · exact ⟨(k : ℤ), by omega, by omega, by
        rw [Int.cast_natCast]; exact (ZMod.mem_cyclotomicCoset_comm hcop).mp hk⟩
    · exact ⟨-(k : ℤ), by omega, by omega, by
        rw [Int.cast_neg, Int.cast_natCast]; exact (ZMod.mem_cyclotomicCoset_comm hcop).mp hk⟩

private lemma isUnit_ternaryLen_zmod_three {m : ℕ} (hm : 0 < m) :
    IsUnit ((ternaryLen m : ℕ) : ZMod 3) := by
  have h1 : ((ternaryLen m + 1 : ℕ) : ZMod 3) = ((3 ^ m : ℕ) : ZMod 3) := by
    rw [ternaryLen_add_one]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, show ((3 : ℕ) : ZMod 3) = 0 by decide,
    zero_pow hm.ne'] at h1
  have heq : ((ternaryLen m : ℕ) : ZMod 3) = -1 := eq_neg_of_add_eq_zero_left h1
  rw [heq]
  exact IsUnit.neg isUnit_one

private lemma pow_delta1_eq_neg_one {m : ℕ} (hm : 0 < m) {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    α ^ delta1 m = -1 := by
  have hsq : (α ^ delta1 m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, two_mul_delta1, hα.pow_eq_one]
  have hne1 : α ^ delta1 m ≠ 1 :=
    hα.pow_ne_one_of_pos_of_lt (delta1_pos hm).ne' (delta1_lt_ternaryLen hm)
  exact (sq_eq_one_iff.mp hsq).resolve_left hne1

private lemma finrank_zmod_three_of_card {m : ℕ} {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) :
    Module.finrank (ZMod 3) E = m := by
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  have hc := Module.card_eq_pow_finrank (K := ZMod 3) (V := E)
  rw [ZMod.card 3, hcard] at hc
  exact Nat.pow_right_injective (by decide : 1 < 3) hc.symm

private lemma adjoin_eq_top_of_isPrimitiveRoot {n : ℕ} [NeZero n] {F E : Type*} [Field F]
    [Field E] [Fintype E] [Algebra F E] (hcard : Fintype.card E = n + 1) {α : E}
    (hα : IsPrimitiveRoot α n) :
    IntermediateField.adjoin F ({α} : Set E) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · subst hx; exact zero_mem _
  · let u : Eˣ := Units.mk0 x hx
    obtain ⟨i, hi⟩ := (primitiveRootEquivUnits hcard hα).surjective u
    have hval : α ^ i.val = x := by
      simpa only [primitiveRootEquivUnits_apply, u, Units.val_mk0] using congrArg Units.val hi
    rw [← hval]
    exact pow_mem (IntermediateField.subset_adjoin F ({α} : Set E) (Set.mem_singleton α)) i.val

private lemma pow_neg_val_eq_inv {n : ℕ} [NeZero n] {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveRoot α n) (γ : ZMod n) :
    α ^ (-γ).val = (α ^ γ.val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add]
  have hdvd : n ∣ (-γ).val + γ.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      neg_add_cancel]
  rcases hdvd with ⟨c, hc⟩
  rw [hc, pow_mul, hα.pow_eq_one, one_pow]

private lemma consecutive_roots_mem_bchDefiningSet {n q δ : ℕ} [NeZero n] (b : ℤ)
    {j : ℕ} (hj : j < δ - 1) :
    ((b + 1 + (j : ℤ) : ℤ) : ZMod n) ∈ bchDefiningSet n q δ b :=
  cyclotomicCoset_subset_bchDefiningSet (by omega) (by omega)
    (ZMod.self_mem_cyclotomicCoset n q _)

/-- Two-term trace evaluation code parametrization and injectivity when the sum of two single-root
trace evaluation codes has full dimension $2m$. -/
theorem range_trace_pair_and_injective {m : ℕ} {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) {β : E}
    {C : TauCeti.LinearCode (ZMod 3) (Fin (ternaryLen m))}
    (hsup : C = TauCeti.cyclicEvalCode (ternaryLen m) β (Algebra.trace (ZMod 3) E) ⊔
      TauCeti.cyclicEvalCode (ternaryLen m) β⁻¹ (Algebra.trace (ZMod 3) E))
    (hdim : Module.finrank (ZMod 3) C = 2 * m) :
    let ψ : E × E → Fin (ternaryLen m) → ZMod 3 :=
      fun p i ↦ Algebra.trace (ZMod 3) E (p.1 * β ^ i.val + p.2 * (β ^ i.val)⁻¹)
    (C : Set (Fin (ternaryLen m) → ZMod 3)) = Set.range ψ ∧ Function.Injective ψ := by
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  let ψ : E × E → Fin (ternaryLen m) → ZMod 3 :=
    fun p i ↦ Algebra.trace (ZMod 3) E (p.1 * β ^ i.val + p.2 * (β ^ i.val)⁻¹)
  have hψ_eq : ∀ p : E × E,
      ψ p = TauCeti.cyclicEvalMap (ternaryLen m) β (Algebra.trace (ZMod 3) E) p.1 +
        TauCeti.cyclicEvalMap (ternaryLen m) β⁻¹ (Algebra.trace (ZMod 3) E) p.2 := by
    intro p
    ext i
    simp only [ψ, Pi.add_apply, TauCeti.cyclicEvalMap_apply, ← map_add, inv_pow]
  have hrange : (C : Set (Fin (ternaryLen m) → ZMod 3)) = Set.range ψ := by
    ext v
    rw [SetLike.mem_coe, hsup, Submodule.mem_sup, Set.mem_range]
    constructor
    · rintro ⟨u, hu, w, hw, rfl⟩
      rcases TauCeti.mem_cyclicEvalCode_iff.mp hu with ⟨a, rfl⟩
      rcases TauCeti.mem_cyclicEvalCode_iff.mp hw with ⟨b, rfl⟩
      exact ⟨(a, b), hψ_eq (a, b)⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      rw [hψ_eq]
      exact ⟨_, TauCeti.cyclicEvalMap_mem_cyclicEvalCode _ _ _ a,
        _, TauCeti.cyclicEvalMap_mem_cyclicEvalCode _ _ _ b, rfl⟩
  refine ⟨hrange, ?_⟩
  let ψC : E × E → C := fun p ↦ ⟨ψ p, by rw [← SetLike.mem_coe, hrange]; exact ⟨p, rfl⟩⟩
  have hsurj : Function.Surjective ψC := by
    rintro ⟨v, hv⟩
    rw [← SetLike.mem_coe, hrange] at hv
    rcases hv with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  have _ : Fintype C := Fintype.ofFinite C
  have hcard_eq : Fintype.card (E × E) = Fintype.card C := by
    rw [Fintype.card_prod, hcard, ← pow_add, ← two_mul,
      Module.card_eq_pow_finrank (K := ZMod 3) (V := C), ZMod.card 3, hdim]
  have hbij : Function.Bijective ψC :=
    (Fintype.bijective_iff_surjective_and_card ψC).mpr ⟨hsurj, hcard_eq⟩
  intro p q hpq
  exact hbij.injective (Subtype.ext hpq)

end SharedHelpers

/-! ### First LCD BCH Code Family ($\delta_1 = (3^m - 1)/2$) and Trace-Code Erratum -/

section Theorem44

/-- For every $m \ge 1$ and $n = 3^m - 1$, the symmetric BCH defining set with designed distance
$2\delta_1 = n$ and offset $-\delta_1$ equals $\mathbb{Z}/n\mathbb{Z} \setminus \{\delta_1\}$. -/
theorem bchDefiningSet_theorem_4_4 {m : ℕ} [NeZero m] :
    bchDefiningSet (ternaryLen m) 3 (2 * delta1 m) (-(delta1 m : ℤ)) =
      Finset.univ \ {(delta1 m : ZMod (ternaryLen m))} := by
  have hm : 0 < m := NeZero.pos m
  ext x
  rw [mem_bchDefiningSet_two_mul_neg (coprime_three_ternaryLen hm) (two_mul_delta1 m).le,
    Finset.mem_sdiff, Finset.mem_singleton]
  refine ⟨fun hlt ↦ ⟨Finset.mem_univ _, fun h ↦ ?_⟩, fun ⟨_, hne⟩ ↦ absCosetLeader_lt_delta1 hm hne⟩
  rw [h, absCosetLeader_delta1 hm] at hlt
  exact lt_irrefl _ hlt

private lemma codewordToPoly_neg_one_pow_mul_X_add_one {n : ℕ} (hne : Even n) :
    TauCeti.codewordToPoly (fun i : Fin n ↦ (-1 : ZMod 3) ^ i.val) * (X + 1) =
      -(X ^ n - 1) := by
  rcases hne with ⟨k, rfl⟩
  have hk_even : ∀ r : ℕ,
      (∑ j ∈ Finset.range (2 * r), C ((-1 : ZMod 3) ^ j) * X ^ j) * (X + 1) =
        -(X ^ (2 * r) - 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        pow_succ, show (-1 : ZMod 3) ^ (2 * r) = 1 by
          rw [pow_mul, show (-1 : ZMod 3) ^ 2 = 1 by decide, one_pow]]
      calc (∑ x ∈ Finset.range (2 * r), C ((-1 : ZMod 3) ^ x) * X ^ x +
            C (1 : ZMod 3) * X ^ (2 * r) + C (1 * -1 : ZMod 3) * X ^ (2 * r + 1)) * (X + 1)
          = (∑ x ∈ Finset.range (2 * r), C ((-1 : ZMod 3) ^ x) * X ^ x) * (X + 1) +
              (X ^ (2 * r) - X ^ (2 * r + 1)) * (X + 1) := by
            rw [map_one, one_mul, one_mul, map_neg, map_one]; ring
        _ = -(X ^ (2 * r) - 1) + (X ^ (2 * r) - X ^ (2 * r + 1)) * (X + 1) := by rw [ih]
        _ = -(X ^ (2 * r + 1 + 1) - 1) := by ring
  have hpoly : TauCeti.codewordToPoly (fun i : Fin (k + k) ↦ (-1 : ZMod 3) ^ i.val) =
      ∑ j ∈ Finset.range (2 * k), C ((-1 : ZMod 3) ^ j) * X ^ j := by
    ext d
    conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hd : d < k + k
    · have hd2 : d < 2 * k := by omega
      rw [TauCeti.coeff_codewordToPoly _ ⟨d, hd⟩, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_range.mpr hd2)]
    · have hd2 : ¬ d < 2 * k := by omega
      rw [TauCeti.coeff_codewordToPoly_of_ge _ (by omega), Finset.sum_ite_eq,
        ite_eq_right (by simpa [Finset.mem_range] using hd2)]
  rw [hpoly, show k + k = 2 * k by omega, hk_even k]

private lemma genPolyOfDefiningSet_singleton_delta1 {m : ℕ} (hm : 0 < m)
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 3) E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    genPolyOfDefiningSet (ZMod 3) α ({(delta1 m : ZMod (ternaryLen m))} :
      Finset (ZMod (ternaryLen m))) = X + 1 := by
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  apply Polynomial.map_injective (algebraMap (ZMod 3) E) (RingHom.injective _)
  have hclosed : IsCosetClosed (ternaryLen m) (Fintype.card (ZMod 3))
      ({(delta1 m : ZMod (ternaryLen m))} : Finset (ZMod (ternaryLen m))) := by
    rw [ZMod.card 3, ← cyclotomicCoset_delta1 hm]
    exact isCosetClosed_cyclotomicCoset _
  rw [map_genPolyOfDefiningSet (ZMod 3) hα hclosed, Finset.prod_singleton,
    ZMod.val_natCast_of_lt (delta1_lt_ternaryLen hm), pow_delta1_eq_neg_one hm hα,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, map_neg, map_one, sub_neg_eq_add]

/-- For $m \ge 1$ and a primitive $(3^m - 1)$-th root of unity $\alpha$ in a finite extension $E$ of
$\mathbb{F}_3$, the BCH code $\mathcal{C}_{(3, 3^m - 1, 2\delta_1, -\delta_1)}$ is a ternary LCD
code of designed distance $2\delta_1 = 3^m - 1$, coincides with
$\{(a(-1)^i)_{i = 0}^{n - 1} : a \in \mathbb{F}_3\}$, has parameters $[3^m - 1, 1, 3^m - 1]$, and
has weight enumerator $1 + 2 z^{3^m - 1}$. -/
theorem theorem_4_4 {m : ℕ} (hm : 0 < m) {E : Type*} [Field E] [Finite E] [Algebra (ZMod 3) E]
    {α : E} (hα : IsPrimitiveRoot α (ternaryLen m)) :
    let C := bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ))
    C.IsLCD ∧
      2 * delta1 m = ternaryLen m ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)) =
        Set.range (fun a : ZMod 3 ↦ fun i : Fin (ternaryLen m) ↦ a * (-1 : ZMod 3) ^ i.val) ∧
      Module.finrank (ZMod 3) C = 1 ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = ternaryLen m ∧
      (∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
        if w = 0 then 1 else if w = ternaryLen m then 2 else 0) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial (ternaryLen m) 2 := by
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  set n := ternaryLen m
  set C := bchCode (ZMod 3) n α (2 * delta1 m) (-(delta1 m : ℤ))
  have hcop : (Fintype.card (ZMod 3)).Coprime n := by
    rw [ZMod.card 3]; exact coprime_three_ternaryLen hm
  have hZ_eq : bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta1 m) (-(delta1 m : ℤ)) =
      Finset.univ \ {(delta1 m : ZMod n)} := by
    rw [ZMod.card 3]; exact bchDefiningSet_theorem_4_4
  have hZ_closed : IsCosetClosed n (Fintype.card (ZMod 3))
      (bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta1 m) (-(delta1 m : ℤ))) :=
    isCosetClosed_bchDefiningSet _
  have hlcd : C.IsLCD := by
    dsimp only [C]
    rw [bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) n hα,
      isLCD_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff (ZMod 3)
      (isUnit_ternaryLen_zmod_three hm) hcop hα hZ_closed, hZ_eq]
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi ⊢
    refine ⟨Finset.mem_univ _, fun hneg ↦ hi.2 ?_⟩
    have h := congrArg (-·) hneg
    rwa [neg_neg, neg_natCast_delta1] at h
  have hdim : Module.finrank (ZMod 3) C = 1 := by
    rw [finrank_bchCode (ZMod 3) n hα, hZ_eq,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, Finset.card_singleton]
    have hn2 := two_le_ternaryLen hm
    omega
  set g := genPolyOfDefiningSet (ZMod 3) α
    (bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta1 m) (-(delta1 m : ℤ)))
  have hg_mul : g * (X + 1) = X ^ n - 1 := by
    have hcompl : Finset.univ \
        bchDefiningSet n (Fintype.card (ZMod 3)) (2 * delta1 m) (-(delta1 m : ℤ)) =
          {(delta1 m : ZMod n)} := by
      rw [hZ_eq]; ext x; simp
    have hmul := genPolyOfDefiningSet_mul_compl (ZMod 3) hcop hα hZ_closed
    rwa [hcompl, genPolyOfDefiningSet_singleton_delta1 hm hα] at hmul
  let φ : ZMod 3 →ₗ[ZMod 3] (Fin n → ZMod 3) :=
    { toFun := fun a i ↦ a * (-1 : ZMod 3) ^ i.val
      map_add' := fun a b ↦ funext fun i ↦ add_mul a b _
      map_smul' := fun r a ↦ funext fun i ↦ by simp [mul_assoc] }
  have hv1_mem : φ 1 ∈ C := by
    dsimp only [C]
    rw [bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) n hα, TauCeti.mem_cyclicCodeOfGenPoly]
    have hphi1 : φ 1 = fun i : Fin n ↦ (-1 : ZMod 3) ^ i.val := funext fun i ↦ one_mul _
    rw [hphi1]
    have heven : Even n := ⟨delta1 m, by have := two_mul_delta1 m; omega⟩
    have hcw := codewordToPoly_neg_one_pow_mul_X_add_one heven
    have hx1_ne : (X + 1 : (ZMod 3)[X]) ≠ 0 := by
      simpa only [C_1] using (monic_X_add_C (1 : ZMod 3)).ne_zero
    have heq : TauCeti.codewordToPoly (fun i : Fin n ↦ (-1 : ZMod 3) ^ i.val) = -g := by
      apply mul_right_cancel₀ hx1_ne
      rw [hcw, neg_mul, hg_mul]
    exact ⟨-1, by rw [heq, mul_neg, mul_one]⟩
  have hle : LinearMap.range φ ≤ C := by
    rintro _ ⟨a, rfl⟩
    have hsmul : φ a = a • φ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsmul]
    exact C.smul_mem a hv1_mem
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have h0 := congrFun hab ⟨0, ternaryLen_pos hm⟩
    simpa [φ] using h0
  have hrange_eq : LinearMap.range φ = C :=
    Submodule.eq_of_le_of_finrank_eq hle
      (by rw [(LinearEquiv.ofInjective φ hφ_inj).symm.finrank_eq, Module.finrank_self, hdim])
  have hset_eq : (C : Set (Fin n → ZMod 3)) =
      Set.range (fun a : ZMod 3 ↦ fun i : Fin n ↦ a * (-1 : ZMod 3) ^ i.val) := by
    rw [← hrange_eq]; rfl
  have hwt_const : ∀ x ∈ (C : Set (Fin n → ZMod 3)), x ≠ 0 → hammingNorm x = n := by
    intro x hx hx0
    rw [hset_eq] at hx
    rcases hx with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ hx0 (funext fun i ↦ by simp [h])
    have hall : ∀ i : Fin n, a * (-1 : ZMod 3) ^ i.val ≠ 0 := fun i ↦
      mul_ne_zero ha0 (pow_ne_zero _ (by decide))
    rw [hammingNorm, Finset.filter_true_of_mem (fun i _ ↦ hall i), Finset.card_univ,
      Fintype.card_fin]
  have hne_bot : C ≠ ⊥ := fun hb ↦ by
    rw [hb, finrank_bot] at hdim; exact zero_ne_one hdim
  have hC_ne_bot : C.toAddSubgroup ≠ ⊥ := fun hb ↦
    hne_bot (Submodule.toAddSubgroup_injective hb)
  have hmin : (C : Set (Fin n → ZMod 3)).hammingMinDist = n := by
    apply le_antisymm
    · exact (Set.hammingMinDist_le_card).trans_eq (Fintype.card_fin n)
    · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne_bot]
      intro x hx hx0
      exact (hwt_const x hx hx0).ge
  have _ : Fintype C := Fintype.ofFinite C
  have hcard_C : Nat.card (C : Set (Fin n → ZMod 3)) = 3 := by
    rw [SetLike.coe_sort_coe, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 3) (V := C), ZMod.card 3, hdim, pow_one]
  have hdist : ∀ w : ℕ, (C : Set (Fin n → ZMod 3)).weightDistribution w =
      if w = 0 then 1 else if w = n then 2 else 0 := by
    intro w
    rw [TauCeti.weightDistribution_eq_of_constant_weight (Set.toFinite _) C.zero_mem hwt_const w,
      hcard_C]
  have hpoly_wt : (C : Set (Fin n → ZMod 3)).weightPolynomial =
      1 + Polynomial.monomial n 2 := by
    rw [Set.weightPolynomial_def, Fintype.card_fin]
    have hn_pos : 0 < n := ternaryLen_pos hm
    have hcongr : ∑ w ∈ Finset.range (n + 1),
        Polynomial.monomial w ((C : Set (Fin n → ZMod 3)).weightDistribution w : ℤ) =
        ∑ w ∈ Finset.range (n + 1),
          (if w = 0 then (1 : ℤ[X]) else if w = n then Polynomial.monomial n 2 else 0) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hdist w]
      by_cases hw0 : w = 0
      · subst hw0; simp
      · by_cases hwn : w = n <;> simp [hw0, hwn, hn_pos.ne']
    rw [hcongr, Finset.sum_range_succ]
    have hlow : ∑ x ∈ Finset.range n,
        (if x = 0 then (1 : ℤ[X]) else if x = n then Polynomial.monomial n 2 else 0) = 1 := by
      calc ∑ x ∈ Finset.range n,
            (if x = 0 then (1 : ℤ[X]) else if x = n then Polynomial.monomial n 2 else 0)
          = ∑ x ∈ Finset.range n, (if x = 0 then (1 : ℤ[X]) else 0) :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hne : x ≠ n := (Finset.mem_range.mp hx).ne
              simp [hne]
        _ = 1 := by simp [Finset.mem_range, hn_pos]
    rw [hlow]
    simp [hn_pos.ne']
  exact ⟨hlcd, two_mul_delta1 m, hset_eq, hdim, hmin, hdist, hpoly_wt⟩

/-- Discrepancy witness for line 629 of `arXiv:2104.04193v1`: for every $m \ge 2$, $|E| = 3^m$, and
primitive $(3^m - 1)$-th root $\alpha \in E$, the literal trace evaluation code
$\{(\mathrm{Tr}_{3^m/3}(a x))_{x \in \mathbb{F}_{3^m}^\times} : a \in \mathbb{F}_{3^m}\}$ has
$\mathbb{F}_3$-dimension $m \neq 1$, and therefore does not equal
$\mathcal{C}_{(3, 3^m - 1, 2\delta_1, -\delta_1)}$. -/
theorem theorem_4_4_literal_trace_code_ne {m : ℕ} (hm2 : 2 ≤ m) {E : Type*} [Field E]
    [Fintype E] [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    Module.finrank (ZMod 3)
        (TauCeti.cyclicEvalCode (ternaryLen m) α (Algebra.trace (ZMod 3) E)) = m ∧
      TauCeti.cyclicEvalCode (ternaryLen m) α (Algebra.trace (ZMod 3) E) ≠
        bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ)) := by
  have hm : 0 < m := by omega
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  have hcard' : Fintype.card E = ternaryLen m + 1 := by rw [ternaryLen_add_one, hcard]
  have hadj : IntermediateField.adjoin (ZMod 3) ({α} : Set E) = ⊤ :=
    adjoin_eq_top_of_isPrimitiveRoot hcard' hα
  have hdim_tr : Module.finrank (ZMod 3)
      (TauCeti.cyclicEvalCode (ternaryLen m) α (Algebra.trace (ZMod 3) E)) = m := by
    rw [TauCeti.finrank_cyclicEvalCode_eq_finrank hα.pow_eq_one hadj
      (Algebra.trace_ne_zero (ZMod 3) E), finrank_zmod_three_of_card hcard]
  have hdim_bch : Module.finrank (ZMod 3)
      (bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ))) = 1 :=
    (theorem_4_4 hm hα).2.2.2.1
  refine ⟨hdim_tr, fun heq ↦ ?_⟩
  have h1 : m = 1 := by
    have := congrArg (fun S : TauCeti.LinearCode (ZMod 3) (Fin (ternaryLen m)) ↦
      Module.finrank (ZMod 3) S) heq
    rwa [hdim_tr, hdim_bch] at this
  omega

/-- Concrete counterexample at $m = 2$ ($n = 8$, $|E| = 9$) to the literal trace-code formula in
line 629 of `arXiv:2104.04193v1`. -/
theorem theorem_4_4_literal_counterexample_m2 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (α : E),
      Fintype.card E = 3 ^ 2 ∧
      IsPrimitiveRoot α (ternaryLen 2) ∧
      Module.finrank (ZMod 3)
        (TauCeti.cyclicEvalCode (ternaryLen 2) α (Algebra.trace (ZMod 3) E)) = 2 ∧
      Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen 2) α (2 * delta1 2) (-(delta1 2 : ℤ))) = 1 ∧
      TauCeti.cyclicEvalCode (ternaryLen 2) α (Algebra.trace (ZMod 3) E) ≠
        bchCode (ZMod 3) (ternaryLen 2) α (2 * delta1 2) (-(delta1 2 : ℤ)) := by
  obtain ⟨E, hF, hFin, _, _, hAlg, hcard, α, hα⟩ :=
    exists_field_card_three_pow_and_primitiveRoot 2 (by decide)
  exact ⟨E, hF, hFin, hAlg, α, hcard, hα,
    (theorem_4_4_literal_trace_code_ne (by decide) hcard hα).1,
    (theorem_4_4 (by decide) hα).2.2.2.1,
    (theorem_4_4_literal_trace_code_ne (by decide) hcard hα).2⟩

end Theorem44

/-! ### Second LCD Cyclic Code Family (Odd $m \ge 3$) and Kloosterman-Sum Bound -/

section Theorem45AndKloosterman

/-- Explicit defining set $Z = \left(\bigcup_{|s| < \delta_2} C_s\right) \cup C_{\delta_1}$ modulo
$n = 3^m - 1$ for odd $m \ge 3$. -/
def definingSetFourFive (m : ℕ) : Finset (ZMod (ternaryLen m)) :=
  bchDefiningSet (ternaryLen m) 3 (2 * delta2Odd m) (-(delta2Odd m : ℤ)) ∪
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))

/-- Definitional unfolding of `definingSetFourFive`. -/
lemma definingSetFourFive_def (m : ℕ) :
    definingSetFourFive m =
      bchDefiningSet (ternaryLen m) 3 (2 * delta2Odd m) (-(delta2Odd m : ℤ)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) := by
  rfl

private lemma bchDefiningSet_4_5_eq_compl {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) (hmo : Odd m) :
    bchDefiningSet (ternaryLen m) 3 (2 * delta2Odd m) (-(delta2Odd m : ℤ)) =
      Finset.univ \
        (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) ∪
          ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) ∪
          ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m)))) := by
  have hm : 0 < m := by omega
  have hcop := coprime_three_ternaryLen hm
  have h4 := four_mul_delta2Odd_add hm3 hmo
  have hlt12 := delta2Odd_lt_delta1 hm3 hmo
  ext x
  rw [mem_bchDefiningSet_two_mul_neg hcop (by omega), Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_union]
  constructor
  · intro hlt
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro ((hx1 | hx2) | hx2n)
    · rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm] at hlt; omega
    · rw [absCosetLeader_eq_of_mem hcop hx2, absCosetLeader_delta2Odd hm3 hmo] at hlt; omega
    · rw [absCosetLeader_eq_of_mem hcop hx2n, absCosetLeader_neg_delta2Odd hm3 hmo] at hlt; omega
  · rintro ⟨_, hnot⟩
    push Not at hnot
    exact absCosetLeader_lt_delta2Odd hm3 hmo hnot.1.1 hnot.1.2 hnot.2

/-- For odd $m \ge 3$, `definingSetFourFive m` equals
$\mathbb{Z}/n\mathbb{Z} \setminus (C_{\delta_2} \cup C_{-\delta_2})$. -/
theorem definingSetFourFive_eq_compl {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) (hmo : Odd m) :
    definingSetFourFive m =
      Finset.univ \
        (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) ∪
          ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m)))) := by
  have hm : 0 < m := by omega
  have hcop := coprime_three_ternaryLen hm
  have hlt12 := delta2Odd_lt_delta1 hm3 hmo
  rw [definingSetFourFive_def, bchDefiningSet_4_5_eq_compl hm3 hmo]
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (h | hx1)
    · exact fun hx2 ↦ h (Or.rec (fun h2 ↦ Or.inl (Or.inr h2)) Or.inr hx2)
    · have hl1 : absCosetLeader (ternaryLen m) 3 x = delta1 m := by
        rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm]
      rintro (hx2 | hx2n)
      · rw [absCosetLeader_eq_of_mem hcop hx2, absCosetLeader_delta2Odd hm3 hmo] at hl1; omega
      · rw [absCosetLeader_eq_of_mem hcop hx2n, absCosetLeader_neg_delta2Odd hm3 hmo] at hl1; omega
  · intro hnot
    by_cases hx1 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))
    · exact Or.inr hx1
    · refine Or.inl ?_
      rintro ((h1 | h2) | h2n)
      · exact hx1 h1
      · exact hnot (Or.inl h2)
      · exact hnot (Or.inr h2n)

/-- For odd $m \ge 3$, `definingSetFourFive m` strictly contains the pure BCH defining set
`bchDefiningSet (ternaryLen m) 3 (2 * delta2Odd m) (-(delta2Odd m : ℤ))` (which omits
$\delta_1$). -/
theorem definingSetFourFive_ne_bchDefiningSet {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    definingSetFourFive m ≠
      bchDefiningSet (ternaryLen m) 3 (2 * delta2Odd m) (-(delta2Odd m : ℤ)) := by
  have hm : 0 < m := by omega
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  intro heq
  have hmem : (delta1 m : ZMod (ternaryLen m)) ∈ definingSetFourFive m :=
    Finset.mem_union_right _ (ZMod.self_mem_cyclotomicCoset _ 3 _)
  rw [heq, mem_bchDefiningSet_two_mul_neg (coprime_three_ternaryLen hm)
    (by have := four_mul_delta2Odd_add hm3 hmo; omega), absCosetLeader_delta1 hm] at hmem
  have := delta2Odd_lt_delta1 hm3 hmo
  omega

private lemma two_mul_add_three_le_ternaryLen {m : ℕ} (hm3 : 3 ≤ m) :
    2 * m + 3 ≤ ternaryLen m := by
  rw [ternaryLen_def]
  have hpow : ∀ k : ℕ, 3 ≤ k → 2 * k + 4 ≤ 3 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with hk3 | hgt
      · rw [← hk3]; decide
      · have ih' := ih (by omega)
        rw [pow_succ']
        omega
  have := hpow m hm3
  omega

/-- For odd $m \ge 3$, the pure BCH code `bchCode (ZMod 3) (ternaryLen m) α (2 * delta2Odd m)
(-(delta2Odd m : ℤ))` (without adjoining $C_{\delta_1}$) has dimension $2m + 1 \neq 2m$. -/
theorem finrank_bchCode_4_5_eq {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) {E : Type*} [Field E]
    [Algebra (ZMod 3) E] {α : E} (hα : IsPrimitiveRoot α (ternaryLen m)) :
    Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen m) α (2 * delta2Odd m) (-(delta2Odd m : ℤ))) =
      2 * m + 1 := by
  have hm : 0 < m := by omega
  let _ : NeZero m := ⟨hm.ne'⟩
  rw [finrank_bchCode (ZMod 3) (ternaryLen m) hα, ZMod.card 3,
    bchDefiningSet_4_5_eq_compl hm3 hmo]
  set C1 := ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))
  set C2 := ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m))
  set C2n := ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m)))
  have hcop3 := coprime_three_ternaryLen hm
  have hlt12 := delta2Odd_lt_delta1 hm3 hmo
  have hd12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h1 := absCosetLeader_eq_of_mem hcop3 hx1
    have h2 := absCosetLeader_eq_of_mem hcop3 hx2
    rw [absCosetLeader_delta1 hm] at h1
    rw [absCosetLeader_delta2Odd hm3 hmo] at h2
    omega
  have hd12n : Disjoint C1 C2n := Finset.disjoint_left.mpr fun x hx1 hx2n ↦ by
    have h1 := absCosetLeader_eq_of_mem hcop3 hx1
    have h2 := absCosetLeader_eq_of_mem hcop3 hx2n
    rw [absCosetLeader_delta1 hm] at h1
    rw [absCosetLeader_neg_delta2Odd hm3 hmo] at h2
    omega
  have hd_union : Disjoint (C1 ∪ C2) C2n :=
    Finset.disjoint_union_left.mpr ⟨hd12n, disjoint_cyclotomicCoset_delta2Odd hm3 hmo⟩
  have hcard_u : (C1 ∪ C2 ∪ C2n).card = 2 * m + 1 := by
    rw [Finset.card_union_of_disjoint hd_union, Finset.card_union_of_disjoint hd12,
      card_cyclotomicCoset_delta1 hm, card_cyclotomicCoset_delta2Odd hm3 hmo,
      card_cyclotomicCoset_neg_delta2Odd hm3 hmo]
    omega
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hcard_u]
  have hle := two_mul_add_three_le_ternaryLen hm3
  omega

/-- For odd $m \ge 3$, $|E| = 3^m$, and a primitive $(3^m - 1)$-th root of unity $\alpha \in E$,
the cyclic code $C$ with defining set `definingSetFourFive m` is a ternary LCD cyclic code of
dimension $2m$ and minimum distance $\ge 2\delta_2$, $\beta = \alpha^{\delta_2}$ is a primitive
$(3^m - 1)$-th root of unity, and $(a, b) \mapsto (\mathrm{Tr}_{3^m/3}(a \beta^i +
b \beta^{-i}))_{i = 0}^{n - 1}$ is a bijection from $E \times E$ onto $C$. -/
theorem theorem_4_5 {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen m)
      (genPolyOfDefiningSet (ZMod 3) α (definingSetFourFive m))
    let β := α ^ delta2Odd m
    let ψ : E × E → Fin (ternaryLen m) → ZMod 3 :=
      fun p i ↦ Algebra.trace (ZMod 3) E (p.1 * β ^ i.val + p.2 * (β ^ i.val)⁻¹)
    C.IsLCD ∧
      IsPrimitiveRoot β (ternaryLen m) ∧
      C = TauCeti.cyclicEvalCode (ternaryLen m) β (Algebra.trace (ZMod 3) E) ⊔
        TauCeti.cyclicEvalCode (ternaryLen m) β⁻¹ (Algebra.trace (ZMod 3) E) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)) = Set.range ψ ∧
      Function.Injective ψ ∧
      Module.finrank (ZMod 3) C = 2 * m ∧
      2 * delta2Odd m ≤ (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist := by
  have hm : 0 < m := by omega
  let _ : NeZero m := ⟨hm.ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  set n := ternaryLen m
  set C := TauCeti.cyclicCodeOfGenPoly n (genPolyOfDefiningSet (ZMod 3) α (definingSetFourFive m))
  set β := α ^ delta2Odd m
  have hcop : (Fintype.card (ZMod 3)).Coprime n := by
    rw [ZMod.card 3]; exact coprime_three_ternaryLen hm
  have hclosed : IsCosetClosed n (Fintype.card (ZMod 3)) (definingSetFourFive m) := by
    rw [ZMod.card 3, definingSetFourFive_def]
    exact (isCosetClosed_bchDefiningSet _).union (isCosetClosed_cyclotomicCoset _)
  have hlcd : C.IsLCD := by
    rw [isLCD_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff (ZMod 3)
      (isUnit_ternaryLen_zmod_three hm) hcop hα hclosed, definingSetFourFive_eq_compl hm3 hmo]
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_union] at hi ⊢
    refine ⟨Finset.mem_univ _, fun hneg ↦ hi.2 ?_⟩
    rcases hneg with h1 | h2
    · right
      rw [ZMod.cyclotomicCoset_neg, Finset.mem_image]
      exact ⟨-i, h1, neg_neg i⟩
    · left
      have himg : -(-i) ∈ (ZMod.cyclotomicCoset n 3 (-(delta2Odd m : ZMod n))).image (-·) :=
        Finset.mem_image_of_mem (-·) h2
      rwa [neg_neg, ← ZMod.cyclotomicCoset_neg, neg_neg] at himg
  have hβ_prim : IsPrimitiveRoot β n :=
    hα.pow_of_coprime (delta2Odd m) (coprime_delta2Odd_ternaryLen hm3 hmo)
  have hdim : Module.finrank (ZMod 3) C = 2 * m := by
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet (ZMod 3) hcop hα hclosed,
      definingSetFourFive_eq_compl hm3 hmo, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, ZMod.card,
      Finset.card_union_of_disjoint (disjoint_cyclotomicCoset_delta2Odd hm3 hmo),
      card_cyclotomicCoset_delta2Odd hm3 hmo, card_cyclotomicCoset_neg_delta2Odd hm3 hmo]
    have hle := two_mul_add_three_le_ternaryLen hm3
    omega
  have hδ2_lt : delta2Odd m < n := (delta2Odd_lt_delta1 hm3 hmo).trans (delta1_lt_ternaryLen hm)
  set γ₁ : ZMod n := (delta2Odd m : ZMod n)
  have hsup : C = TauCeti.cyclicEvalCode n β (Algebra.trace (ZMod 3) E) ⊔
      TauCeti.cyclicEvalCode n β⁻¹ (Algebra.trace (ZMod 3) E) := by
    have hγ1_val : α ^ γ₁.val = β := by
      dsimp only [γ₁, β]; rw [ZMod.val_natCast_of_lt hδ2_lt]
    have hγ2_val : α ^ (-γ₁).val = β⁻¹ := by
      rw [pow_neg_val_eq_inv hα γ₁, hγ1_val]
    have hdisj : Disjoint (ZMod.cyclotomicCoset n (Fintype.card (ZMod 3)) γ₁)
        (ZMod.cyclotomicCoset n (Fintype.card (ZMod 3)) (-γ₁)) := by
      rw [ZMod.card 3]; exact disjoint_cyclotomicCoset_delta2Odd hm3 hmo
    have htr := (cyclicEvalCode_trace_sup_eq_genPolyOfDefiningSet_compl (ZMod 3) hcop hα hdisj).symm
    rw [hγ1_val, hγ2_val, neg_neg, ZMod.card 3, Finset.union_comm,
      ← definingSetFourFive_eq_compl hm3 hmo] at htr
    exact htr
  obtain ⟨hrange, hinj⟩ := range_trace_pair_and_injective hcard hsup hdim
  have hδ2_pos : 0 < delta2Odd m := by
    have h4 := four_mul_delta2Odd_add hm3 hmo
    have hp : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm3
    have hm0 : ternaryLen m + 1 = 9 * 3 ^ (m - 2) := by
      rw [ternaryLen_add_one]
      calc 3 ^ m = 3 ^ ((m - 2) + 2) := by congr 1; omega
        _ = 3 ^ (m - 2) * 3 ^ 2 := pow_add _ _ _
        _ = 9 * 3 ^ (m - 2) := by ring
    rw [ternaryLen_def] at h4 hm0
    omega
  have hne_bot : C ≠ ⊥ := fun hb ↦ by
    rw [hb, finrank_bot] at hdim; omega
  have hbch : 2 * delta2Odd m ≤ (C : Set (Fin n → ZMod 3)).hammingMinDist := by
    refine bch_le_hammingMinDist_genPolyOfDefiningSet (ZMod 3) hα hclosed hne_bot
      (-(delta2Odd m : ℤ)) (by omega) fun j hj ↦ ?_
    rw [definingSetFourFive_def]
    exact Finset.mem_union_left _ (consecutive_roots_mem_bchDefiningSet _ hj)
  exact ⟨hlcd, hβ_prim, hsup, hrange, hinj, hdim, hbch⟩

/-- **Hamming-weight / Kloosterman-sum identity**: for $m \ge 1$, $|E| = 3^m$, a primitive
$(3^m - 1)$-th root of unity $\beta \in E$, and any $a, b \in E$,
$3\,w_H((\mathrm{Tr}_{3^m/3}(a \beta^i + b \beta^{-i}))_{i = 0}^{n - 1}) =
2(3^m - 1) - 2\,\mathrm{Re}(K_m(a, b))$. -/
theorem three_mul_hammingNorm_kloosterman {m : ℕ} (hm : 0 < m) {E : Type*} [Field E] [Fintype E]
    [Fintype Eˣ] [CharP E 3] [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) {β : E}
    (hβ : IsPrimitiveRoot β (ternaryLen m)) (a b : E) :
    3 * (hammingNorm (fun i : Fin (ternaryLen m) ↦
        Algebra.trace (ZMod 3) E (a * β ^ i.val + b * (β ^ i.val)⁻¹)) : ℝ) =
      2 * (ternaryLen m : ℝ) -
        2 * (AddChar.kloostermanSum (FiniteField.traceAddChar 3 E) a b).re := by
  classical
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  set n := ternaryLen m
  let v : Fin n → ZMod 3 := fun i ↦ Algebra.trace (ZMod 3) E (a * β ^ i.val + b * (β ^ i.val)⁻¹)
  have hcard' : Fintype.card E = n + 1 := by rw [ternaryLen_add_one, hcard]
  have hinner : ∀ y : ZMod 3,
      ∑ i : Fin n, ZMod.stdAddChar (y * v i) =
        AddChar.kloostermanSum (FiniteField.traceAddChar 3 E)
          (algebraMap (ZMod 3) E y * a) (algebraMap (ZMod 3) E y * b) := by
    intro y
    have h1 : ∑ i : Fin n, ZMod.stdAddChar (y * v i) =
        ∑ i : Fin n, FiniteField.traceAddChar 3 E
          ((algebraMap (ZMod 3) E y * a) * β ^ i.val +
            (algebraMap (ZMod 3) E y * b) * (β ^ i.val)⁻¹) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [stdAddChar_mul_trace_eq_traceAddChar]
      congr 1; ring
    have h2 : ∑ i : Fin n, FiniteField.traceAddChar 3 E
        ((algebraMap (ZMod 3) E y * a) * β ^ i.val +
          (algebraMap (ZMod 3) E y * b) * (β ^ i.val)⁻¹) =
        ∑ u : Eˣ, FiniteField.traceAddChar 3 E
          ((algebraMap (ZMod 3) E y * a) * (u : E) +
            (algebraMap (ZMod 3) E y * b) * (u : E)⁻¹) := by
      convert sum_fin_pow_eq_sum_units hcard' hβ
        (fun x : E ↦ FiniteField.traceAddChar 3 E
          ((algebraMap (ZMod 3) E y * a) * x + (algebraMap (ZMod 3) E y * b) * x⁻¹))
    rw [h1, h2, AddChar.kloostermanSum_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Units.val_inv_eq_inv_val]
  have hc := three_mul_hammingNorm_ternary v
  have hpair : ∑ y ∈ ({1, 2} : Finset (ZMod 3)), ∑ i : Fin n, ZMod.stdAddChar (y * v i) =
      2 * AddChar.kloostermanSum (FiniteField.traceAddChar 3 E) a b := by
    rw [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), hinner 1, hinner 2, map_one, one_mul,
      one_mul, show (2 : ZMod 3) = -1 by decide, map_neg, map_one, neg_one_mul, neg_one_mul,
      AddChar.kloostermanSum_neg, two_mul]
  rw [hpair] at hc
  have hre := congrArg Complex.re hc
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, mul_zero, zero_mul,
    sub_zero] using hre

/-- **Kloosterman-sum upper bound for odd $m \ge 3$**: for any finite field $E$ of characteristic
$3$ with $|E| = 3^m$ ($m \ge 3$ odd) and any $(a, b) \neq (0, 0)$ in $E \times E$,
$K_m(a, b) \in \mathbb{R}$ and $K_m(a, b) \le (3^m + 2 \cdot 3^{m - 1} - 1)/4$. -/
theorem corollary_kloosterman_bound {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) {E : Type*} [Field E]
    [Fintype E] [Fintype Eˣ] [CharP E 3] (hcard : Fintype.card E = 3 ^ m) {a b : E}
    (hab : (a, b) ≠ (0, 0)) :
    (AddChar.kloostermanSum (FiniteField.traceAddChar 3 E) a b).im = 0 ∧
      (AddChar.kloostermanSum (FiniteField.traceAddChar 3 E) a b).re ≤
        ((3 ^ m + 2 * 3 ^ (m - 1) - 1 : ℕ) : ℝ) / 4 := by
  classical
  let _ : Algebra (ZMod 3) E := ZMod.algebra E 3
  have hm : 0 < m := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = ternaryLen m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card,
      hcard, ternaryLen_def]
  have hα : IsPrimitiveRoot (g : E) (ternaryLen m) := by
    rw [← hord, IsPrimitiveRoot.iff_def]
    refine ⟨by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one], fun l hl ↦ ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← Units.val_one, Units.val_inj] at hl
    exact orderOf_dvd_of_pow_eq_one hl
  obtain ⟨_, hβ_prim, _, hrange, hinj, _, hbch⟩ := theorem_4_5 hm3 hmo hcard hα
  set β := (g : E) ^ delta2Odd m
  let ψ : E × E → Fin (ternaryLen m) → ZMod 3 :=
    fun p i ↦ Algebra.trace (ZMod 3) E (p.1 * β ^ i.val + p.2 * (β ^ i.val)⁻¹)
  have hmem : ψ (a, b) ∈
      TauCeti.cyclicCodeOfGenPoly (ternaryLen m)
        (genPolyOfDefiningSet (ZMod 3) (g : E) (definingSetFourFive m)) := by
    rw [← SetLike.mem_coe, hrange]; exact ⟨(a, b), rfl⟩
  have hψ0 : ψ (0, 0) = 0 := funext fun i ↦ by simp [ψ]
  have hne0 : ψ (a, b) ≠ 0 := fun hz ↦ hab (hinj (hz.trans hψ0.symm))
  have hwt_ge : 2 * delta2Odd m ≤ hammingNorm (ψ (a, b)) :=
    hbch.trans (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hmem hne0)
  have hkloos := three_mul_hammingNorm_kloosterman hm hcard hβ_prim a b
  have h4 := four_mul_delta2Odd_add hm3 hmo
  have hm1 : 3 ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
  have hm0 : 3 ^ m = 9 * 3 ^ (m - 2) := by
    calc 3 ^ m = 3 ^ ((m - 2) + 2) := by congr 1; omega
      _ = 3 ^ (m - 2) * 3 ^ 2 := pow_add _ _ _
      _ = 9 * 3 ^ (m - 2) := by ring
  have hpos1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hnat_id : 4 * ternaryLen m = 12 * delta2Odd m + (3 ^ m + 2 * 3 ^ (m - 1) - 1) := by
    rw [ternaryLen_def] at h4 ⊢
    omega
  have hreal_id : 4 * (ternaryLen m : ℝ) =
      12 * (delta2Odd m : ℝ) + ((3 ^ m + 2 * 3 ^ (m - 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat_id
  have hwt_real : (2 * delta2Odd m : ℝ) ≤ (hammingNorm (ψ (a, b)) : ℝ) := by exact_mod_cast hwt_ge
  exact ⟨AddChar.im_kloostermanSum_eq_zero _ _ _, by linarith [hkloos, hreal_id, hwt_real]⟩

/-- Counterexample at $m = 1$ ($\mathbb{F}_3 = \mathbb{Z}/3\mathbb{Z}$) to the Kloosterman bound
without $m \ge 3$: $(1, 2) \neq (0, 0)$ in $\mathbb{F}_3^2$, yet $K_1(1, 2) = 2 > 1 =
(3^1 + 2 \cdot 3^{1 - 1} - 1)/4$. -/
theorem corollary_kloosterman_counterexample_m1 :
    ((1 : ZMod 3), (2 : ZMod 3)) ≠ (0, 0) ∧
      (AddChar.kloostermanSum (FiniteField.traceAddChar 3 (ZMod 3))
        (1 : ZMod 3) (2 : ZMod 3)).im = 0 ∧
      (AddChar.kloostermanSum (FiniteField.traceAddChar 3 (ZMod 3))
        (1 : ZMod 3) (2 : ZMod 3)).re = 2 ∧
      ¬ ((AddChar.kloostermanSum (FiniteField.traceAddChar 3 (ZMod 3))
          (1 : ZMod 3) (2 : ZMod 3)).re ≤
        ((3 ^ 1 + 2 * 3 ^ (1 - 1) - 1 : ℕ) : ℝ) / 4) := by
  have hsum0 : ∀ u : (ZMod 3)ˣ, (1 : ZMod 3) * (u : ZMod 3) + (2 : ZMod 3) * ↑u⁻¹ = 0 := by
    decide
  have hk : AddChar.kloostermanSum (FiniteField.traceAddChar 3 (ZMod 3))
      (1 : ZMod 3) (2 : ZMod 3) = 2 := by
    rw [AddChar.kloostermanSum_def]
    have hcongr : ∑ u : (ZMod 3)ˣ,
        FiniteField.traceAddChar 3 (ZMod 3) ((1 : ZMod 3) * (u : ZMod 3) + (2 : ZMod 3) * ↑u⁻¹) =
        ∑ _ : (ZMod 3)ˣ, (1 : ℂ) :=
      Finset.sum_congr rfl fun u _ ↦ by rw [hsum0 u, AddChar.map_zero_eq_one]
    rw [hcongr, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      show Nat.totient 3 = 2 by decide]
    norm_num
  have hre : (AddChar.kloostermanSum (FiniteField.traceAddChar 3 (ZMod 3))
      (1 : ZMod 3) (2 : ZMod 3)).re = 2 := by rw [hk]; norm_num
  refine ⟨by decide, AddChar.im_kloostermanSum_eq_zero _ _ _, hre, ?_⟩
  rw [hre]
  norm_num

/-- **Strict non-tightness of the BCH Kloosterman bound**: by Weil's bound
$\|K_m(a, b)\| \le 2\sqrt{3^m}$, for *every* $m \ge 3$ (in particular, every odd $m \ge 3$),
$|E| = 3^m$, and $(a, b) \neq (0, 0)$, $K_m(a, b) \in \mathbb{R}$ and
$K_m(a, b) < (3^m + 2 \cdot 3^{m - 1} - 1)/4$. -/
theorem remark_kloosterman_bound_not_tight {m : ℕ} (hm3 : 3 ≤ m) {E : Type*}
    [Field E] [Fintype E] [Fintype Eˣ] [CharP E 3] (hcard : Fintype.card E = 3 ^ m) {a b : E}
    (hab : (a, b) ≠ (0, 0)) :
    (AddChar.kloostermanSum (FiniteField.traceAddChar 3 E) a b).im = 0 ∧
      (AddChar.kloostermanSum (FiniteField.traceAddChar 3 E) a b).re <
        ((3 ^ m + 2 * 3 ^ (m - 1) - 1 : ℕ) : ℝ) / 4 := by
  have hab_or : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hab (Prod.ext h.1 h.2)
  have hweil := AddChar.norm_kloostermanSum_le_two_mul_sqrt_card
    (FiniteField.traceAddChar_ne_one 3 E) hab_or
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hweil
  have hre_le : (AddChar.kloostermanSum (FiniteField.traceAddChar 3 E) a b).re ≤
      2 * Real.sqrt ((3 : ℝ) ^ m) :=
    (Complex.re_le_norm _).trans hweil
  have hm1_ge : (9 : ℝ) ≤ (3 : ℝ) ^ (m - 1) := by
    have hnat : 3 ^ 2 ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hm_eq : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hrhs_cast : ((3 ^ m + 2 * 3 ^ (m - 1) - 1 : ℕ) : ℝ) = 5 * (3 : ℝ) ^ (m - 1) - 1 := by
    have hge1 : 1 ≤ 3 ^ m + 2 * 3 ^ (m - 1) := by
      have := Nat.one_le_pow m 3 (by decide); omega
    rw [Nat.cast_sub hge1]
    push_cast
    linarith [hm_eq]
  have hsq_lt : (8 * Real.sqrt ((3 : ℝ) ^ m)) ^ 2 < (5 * (3 : ℝ) ^ (m - 1) - 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hm_eq]
    nlinarith [hm1_ge]
  have h8_lt : 8 * Real.sqrt ((3 : ℝ) ^ m) < 5 * (3 : ℝ) ^ (m - 1) - 1 :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith [hm1_ge]) hsq_lt
  refine ⟨AddChar.im_kloostermanSum_eq_zero _ _ _, ?_⟩
  rw [hrhs_cast]
  linarith [hre_le, h8_lt]

end Theorem45AndKloosterman

end Papers.arxiv_2104_04193

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Della Fiore and Marco Dalai,
   "A note on $\overline{2}$-separable codes and $B_2$ codes", arXiv:2106.13196 (v1),
   https://arxiv.org/abs/2106.13196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SeparableCode.Basic
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound

/-!
# Asymptotic Rate Upper Bounds and Moment Constructions for $q$-ary $B_2$ Codes

This module formalizes the information-theoretic upper bound on the asymptotic rate of $q$-ary
$B_2$ codes due to Della Fiore and Dalai (`arXiv:2106.13196v1`, Section 3), together with
comparisons against the $\overline{2}$-separable rate bound and an explicit positive-rate $q$-ary
$B_2$ moment code family for every alphabet size $q \ge 2$:

1. **Integer difference alphabet**: defines `Papers.arxiv_2106_13196.B2DiffAlphabet`
   representing $D = \{-q + 1, \dots, q - 1\} \subseteq \mathbb{Z}$ of cardinality $2q - 1$, its
   distinguished zero symbol `Papers.arxiv_2106_13196.b2DiffZero`, and the coordinate difference
   map `Papers.arxiv_2106_13196.b2DiffPhi` sending $(x, y) \in \{0, \dots, q - 1\}^2$ to
   $x - y \in D$.
2. **Vector difference map and same-prefix injectivity**: defines
   `Papers.arxiv_2106_13196.b2DiffMap` applying `b2DiffPhi` coordinatewise to suffixes, and
   proves that on any $q$-ary $B_2$ code the suffix difference map is injective on distinct ordered
   pairs sharing a common prefix (`Papers.arxiv_2106_13196.injOn_b2DiffMap_samePrefixPairs`,
   `Papers.arxiv_2106_13196.injOn_b2DiffMap_prefixBucket`).
3. **Constrained maximum entropy and finite-length bounds**: evaluates
   `InformationTheory.constrainedMaxEntropy` on `B2DiffAlphabet q` at mass lower bound $1 / q$ in
   closed form (`Papers.arxiv_2106_13196.constrainedMaxEntropy_b2DiffAlphabet`) and derives
   finite-length same-prefix pair and code-size bounds
   (`Papers.arxiv_2106_13196.log_card_samePrefixPairs_le_of_isB2Code`,
   `Papers.arxiv_2106_13196.logb_card_le_of_isB2Code`).
4. **Asymptotic $B_2$ rate upper bound and comparisons**: defines
   `Papers.arxiv_2106_13196.b2RateBound`
   $$\frac{q + (q - 1) \log_q 2}{2q + (q - 1) \log_q 2},$$
   proves that it equals $3 / 5$ at $q = 2$ and lies strictly below $(2q - 1) / (3q - 1)$ for all
   $q \ge 3$, and proves the asymptotic rate upper bound for arbitrary `Finset` and `Set` families
   of $q$-ary $B_2$ codes (`Papers.arxiv_2106_13196.eventually_codeRate_le_of_isB2Code`,
   `Papers.arxiv_2106_13196.limsup_codeRate_le_of_isB2Code`,
   `Papers.arxiv_2106_13196.limsup_setCodeRate_le_of_isB2Code`,
   `Papers.arxiv_2106_13196.limsup_div_logb_ncard_le_of_isB2Code`).
5. **Explicit positive-rate $q$-ary $B_2$ code family**: constructs
   `Papers.arxiv_2106_13196.momentB2Code` of cardinality $q^{\lfloor n / 3 \rfloor}$ by encoding
   base-$q$ expansions of $x$ and $x^2$ for $0 \le x < q^{\lfloor n / 3 \rfloor}$, proving that it
   is a $q$-ary $B_2$ (and hence $\overline{2}$-separable) code family achieving asymptotic rate
   $1 / 3$ for every $q \ge 2$.

## Main declarations

* `Papers.arxiv_2106_13196.B2DiffAlphabet`,
  `Papers.arxiv_2106_13196.instDecidableEqB2DiffAlphabet`,
  `Papers.arxiv_2106_13196.instFintypeB2DiffAlphabet`,
  `Papers.arxiv_2106_13196.B2DiffAlphabet.ext`, `Papers.arxiv_2106_13196.card_b2DiffAlphabet`,
  `Papers.arxiv_2106_13196.le_card_b2DiffAlphabet`: the integer difference alphabet
  $\{-q + 1, \dots, q - 1\}$ and its cardinality.
* `Papers.arxiv_2106_13196.b2DiffZero`, `Papers.arxiv_2106_13196.b2DiffZero_def`,
  `Papers.arxiv_2106_13196.val_b2DiffZero`, `Papers.arxiv_2106_13196.b2DiffPhi`,
  `Papers.arxiv_2106_13196.b2DiffPhi_def`, `Papers.arxiv_2106_13196.val_b2DiffPhi`,
  `Papers.arxiv_2106_13196.b2DiffPhi_self`, `Papers.arxiv_2106_13196.b2DiffPhi_eq_zero_iff`:
  zero element and symbolwise integer difference map on `Fin q`.
* `Papers.arxiv_2106_13196.b2DiffMap`, `Papers.arxiv_2106_13196.b2DiffMap_def`,
  `Papers.arxiv_2106_13196.b2DiffMap_apply`,
  `Papers.arxiv_2106_13196.b2DiffMap_eq_const_zero_iff`,
  `Papers.arxiv_2106_13196.injOn_b2DiffMap_samePrefixPairs`,
  `Papers.arxiv_2106_13196.injOn_b2DiffMap_prefixBucket`: coordinatewise vector difference map
  and off-diagonal same-prefix injectivity on $B_2$ codes.
* `Papers.arxiv_2106_13196.constrainedMaxEntropy_b2DiffAlphabet`,
  `Papers.arxiv_2106_13196.log_card_samePrefixPairs_le_of_isB2Code`,
  `Papers.arxiv_2106_13196.logb_card_le_of_isB2Code`: closed-form constrained maximum entropy on
  `B2DiffAlphabet q` and finite-$n$ cardinality bounds.
* `Papers.arxiv_2106_13196.b2RateBound`, `Papers.arxiv_2106_13196.b2RateBound_def`,
  `Papers.arxiv_2106_13196.b2RateBound_two`, `Papers.arxiv_2106_13196.b2RateBound_pos`,
  `Papers.arxiv_2106_13196.b2RateBound_lt_separable_bound`,
  `Papers.arxiv_2106_13196.b2RateBound_le_separable_bound`,
  `Papers.arxiv_2106_13196.eventually_codeRate_le_of_isB2Code`,
  `Papers.arxiv_2106_13196.limsup_codeRate_le_of_isB2Code`,
  `Papers.arxiv_2106_13196.limsup_setCodeRate_le_of_isB2Code`,
  `Papers.arxiv_2106_13196.limsup_div_logb_ncard_le_of_isB2Code`: the Della Fiore–Dalai
  asymptotic rate bound for $q$-ary $B_2$ codes and rate comparisons.
* `Papers.arxiv_2106_13196.momentB2Codeword`, `Papers.arxiv_2106_13196.momentB2Codeword_def`,
  `Papers.arxiv_2106_13196.momentB2Codeword_apply`,
  `Papers.arxiv_2106_13196.momentB2Codeword_injective`,
  `Papers.arxiv_2106_13196.momentB2Code`, `Papers.arxiv_2106_13196.momentB2Code_def`,
  `Papers.arxiv_2106_13196.card_momentB2Code`, `Papers.arxiv_2106_13196.isB2Code_momentB2Code`,
  `Papers.arxiv_2106_13196.isSeparableCode_two_momentB2Code`,
  `Papers.arxiv_2106_13196.codeRate_momentB2Code`,
  `Papers.arxiv_2106_13196.limsup_codeRate_momentB2Code`,
  `Papers.arxiv_2106_13196.one_third_le_limsup_codeRate_momentB2Code`: explicit positive-rate
  $q$-ary $B_2$ and $\overline{2}$-separable code family for every $q \ge 2$.

## Source correspondence

In `unformat_2_separable_codes.tex` (`arXiv:2106.13196v1`,
Section 3, lines 180–203):
* Definition of $q$-ary $B_2$ codes and binary $\overline{2}$-separability remark (lines 182–185):
  `Set.IsB2Code`, `Set.isB2Code_iff_isSeparableCode_two` (imported from
  `PaperLib.InformationTheory.SeparableCode.Basic`), and `b2RateBound_two`.
* Proof setup $D = \{-q + 1, \dots, q - 1\}$, $|D| = 2q - 1$, and $\Phi(w_1, w_2) = w_1 - w_2$
  with off-diagonal same-prefix injectivity (lines 196–200): `B2DiffAlphabet`,
  `card_b2DiffAlphabet`, `b2DiffZero`, `b2DiffPhi`, `b2DiffMap`,
  `injOn_b2DiffMap_samePrefixPairs`, `injOn_b2DiffMap_prefixBucket`,
  `constrainedMaxEntropy_b2DiffAlphabet`, `log_card_samePrefixPairs_le_of_isB2Code`,
  `logb_card_le_of_isB2Code`.
* Main $B_2$ rate theorem (``, lines 190–193): `b2RateBound`,
  `b2RateBound_lt_separable_bound`, `b2RateBound_le_separable_bound`,
  `eventually_codeRate_le_of_isB2Code`, `limsup_codeRate_le_of_isB2Code`,
  `limsup_setCodeRate_le_of_isB2Code`, `limsup_div_logb_ncard_le_of_isB2Code`.
* Explicit positive-rate $q$-ary $B_2$ family witness for all $q \ge 2$: `momentB2Code`,
  `isB2Code_momentB2Code`, `isSeparableCode_two_momentB2Code`, `limsup_codeRate_momentB2Code`,
  `one_third_le_limsup_codeRate_momentB2Code`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Set
export PaperLib.Set (IsB2Code IsSeparableCode)
end Set

namespace Papers.arxiv_2106_13196

open PaperLib.InformationTheory
open InformationTheory
open scoped BigOperators

/-! ### 1. Integer difference alphabet and coordinate difference map -/

section DiffAlphabet

/-- The integer difference alphabet $D = \{-q + 1, \dots, q - 1\} \subseteq \mathbb{Z}$ for
$q$-ary $B_2$ codes. -/
def B2DiffAlphabet (q : ℕ) : Type :=
  {z : ℤ // -(q : ℤ) + 1 ≤ z ∧ z ≤ (q : ℤ) - 1}

/-- Decidable equality on `B2DiffAlphabet q`. -/
instance instDecidableEqB2DiffAlphabet (q : ℕ) : DecidableEq (B2DiffAlphabet q) :=
  inferInstanceAs (DecidableEq {z : ℤ // -(q : ℤ) + 1 ≤ z ∧ z ≤ (q : ℤ) - 1})

/-- Finite-type structure on `B2DiffAlphabet q` via the integer interval
`Finset.Icc (-q + 1) (q - 1)`. -/
instance instFintypeB2DiffAlphabet (q : ℕ) : Fintype (B2DiffAlphabet q) :=
  Fintype.subtype (Finset.Icc (-(q : ℤ) + 1) ((q : ℤ) - 1)) fun _ ↦ Finset.mem_Icc

/-- Extensionality for `B2DiffAlphabet q` via underlying integer values. -/
@[ext]
theorem B2DiffAlphabet.ext {q : ℕ} {a b : B2DiffAlphabet q} (h : a.val = b.val) : a = b :=
  Subtype.ext h

/-- For `1 ≤ q`, the integer difference alphabet `B2DiffAlphabet q` has cardinality `2 * q - 1`. -/
theorem card_b2DiffAlphabet {q : ℕ} (hq : 1 ≤ q) :
    Fintype.card (B2DiffAlphabet q) = 2 * q - 1 :=
  (@Fintype.card_of_subtype ℤ (fun z ↦ -(q : ℤ) + 1 ≤ z ∧ z ≤ (q : ℤ) - 1)
      (Finset.Icc (-(q : ℤ) + 1) ((q : ℤ) - 1)) (fun _ ↦ Finset.mem_Icc)
      (instFintypeB2DiffAlphabet q)).trans
    (by rw [Int.card_Icc]; omega)

/-- For `2 ≤ q`, the alphabet size `q` is at most `Fintype.card (B2DiffAlphabet q)`. -/
theorem le_card_b2DiffAlphabet {q : ℕ} (hq : 2 ≤ q) :
    q ≤ Fintype.card (B2DiffAlphabet q) := by
  rw [card_b2DiffAlphabet (by omega)]
  omega

/-- The distinguished zero difference `0 ∈ B2DiffAlphabet q` when `1 ≤ q`. -/
def b2DiffZero {q : ℕ} (hq : 1 ≤ q) : B2DiffAlphabet q :=
  ⟨0, by omega, by omega⟩

/-- Definitional unfolding of `b2DiffZero`. -/
theorem b2DiffZero_def {q : ℕ} (hq : 1 ≤ q) :
    b2DiffZero hq = ⟨0, by omega, by omega⟩ :=
  rfl

@[simp, grind =]
theorem val_b2DiffZero {q : ℕ} (hq : 1 ≤ q) : (b2DiffZero hq).val = 0 :=
  rfl

/-- Symbolwise integer difference map sending `x, y : Fin q` to `(x : ℤ) - (y : ℤ)` in
`B2DiffAlphabet q`. -/
def b2DiffPhi {q : ℕ} (x y : Fin q) : B2DiffAlphabet q :=
  ⟨(x : ℤ) - (y : ℤ), by omega, by omega⟩

/-- Definitional unfolding of `b2DiffPhi`. -/
theorem b2DiffPhi_def {q : ℕ} (x y : Fin q) :
    b2DiffPhi x y = ⟨(x : ℤ) - (y : ℤ), by omega, by omega⟩ :=
  rfl

@[simp, grind =]
theorem val_b2DiffPhi {q : ℕ} (x y : Fin q) :
    (b2DiffPhi x y).val = (x : ℤ) - (y : ℤ) :=
  rfl

@[simp, grind =]
theorem b2DiffPhi_self {q : ℕ} (hq : 1 ≤ q) (x : Fin q) :
    b2DiffPhi x x = b2DiffZero hq := by
  ext
  simp

@[simp, grind =]
theorem b2DiffPhi_eq_zero_iff {q : ℕ} (hq : 1 ≤ q) (x y : Fin q) :
    b2DiffPhi x y = b2DiffZero hq ↔ x = y := by
  rw [B2DiffAlphabet.ext_iff, val_b2DiffPhi, val_b2DiffZero, sub_eq_zero, Fin.ext_iff]
  omega

end DiffAlphabet

/-! ### 2. Vector difference map and off-diagonal same-prefix injectivity -/

section VectorDiffMap

/-- Coordinatewise vector difference map sending `w₁, w₂ : Fin f → Fin q` to
`fun j ↦ b2DiffPhi (w₁ j) (w₂ j)` in `Fin f → B2DiffAlphabet q`. -/
def b2DiffMap {q f : ℕ} (w₁ w₂ : Fin f → Fin q) : Fin f → B2DiffAlphabet q :=
  fun j ↦ b2DiffPhi (w₁ j) (w₂ j)

/-- Definitional unfolding of `b2DiffMap`. -/
theorem b2DiffMap_def {q f : ℕ} (w₁ w₂ : Fin f → Fin q) :
    b2DiffMap w₁ w₂ = fun j ↦ b2DiffPhi (w₁ j) (w₂ j) :=
  rfl

@[simp, grind =]
theorem b2DiffMap_apply {q f : ℕ} (w₁ w₂ : Fin f → Fin q) (j : Fin f) :
    b2DiffMap w₁ w₂ j = b2DiffPhi (w₁ j) (w₂ j) :=
  rfl

@[simp, grind =]
theorem b2DiffMap_eq_const_zero_iff {q f : ℕ} (hq : 1 ≤ q) (w₁ w₂ : Fin f → Fin q) :
    b2DiffMap w₁ w₂ = Function.const (Fin f) (b2DiffZero hq) ↔ w₁ = w₂ := by
  simp only [funext_iff, b2DiffMap_apply, Function.const_apply, b2DiffPhi_eq_zero_iff]

/-- On any $q$-ary $B_2$ code `C : Finset (Fin n → Fin q)` with `e ≤ n`, the suffix vector
difference map `(c₁, c₂) ↦ b2DiffMap (suffixRestrict he c₁) (suffixRestrict he c₂)` is injective on
distinct ordered pairs in `samePrefixPairs he C`. -/
theorem injOn_b2DiffMap_samePrefixPairs {q n e : ℕ} (he : e ≤ n)
    (C : Finset (Fin n → Fin q)) (hC : (C : Set (Fin n → Fin q)).IsB2Code) :
    Set.InjOn
      (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
        b2DiffMap (suffixRestrict he p.1) (suffixRestrict he p.2))
      {p ∈ (samePrefixPairs he C : Set _) | p.1 ≠ p.2} := by
  intro p₁ hp₁ p₂ hp₂ hmap
  rcases hp₁ with ⟨hp₁_mem, hne₁⟩
  rcases hp₂ with ⟨hp₂_mem, -⟩
  rw [Finset.mem_coe, mem_samePrefixPairs] at hp₁_mem hp₂_mem
  rcases hp₁_mem with ⟨⟨hc₁₁, hc₁₂⟩, hpref₁⟩
  rcases hp₂_mem with ⟨⟨hc₂₁, hc₂₂⟩, hpref₂⟩
  have hdiff : ∀ i : Fin n, (p₁.1 i : ℤ) - (p₁.2 i : ℤ) = (p₂.1 i : ℤ) - (p₂.2 i : ℤ) := by
    intro i
    by_cases hi : i.1 < e
    · have h1 := congrFun hpref₁ ⟨i.1, hi⟩
      have h2 := congrFun hpref₂ ⟨i.1, hi⟩
      simp only [prefixRestrict_apply] at h1 h2
      have hi_eq : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [hi_eq] at h1 h2
      rw [h1, h2, sub_self, sub_self]
    · have hj := congrArg Subtype.val (congrFun hmap ⟨i.1 - e, by omega⟩)
      simp only [b2DiffMap_apply, val_b2DiffPhi, suffixRestrict_apply] at hj
      have hi_eq : (⟨e + (i.1 - e), by omega⟩ : Fin n) = i := by
        ext
        dsimp
        omega
      rwa [hi_eq] at hj
  obtain ⟨heq₁, heq₂⟩ :=
    PaperLib.Set.isB2Code_iff_int_sub.mp hC hc₁₁ hc₁₂ hc₂₁ hc₂₂ hne₁ hdiff
  exact Prod.ext heq₁ heq₂

/-- Single-bucket specialization of `injOn_b2DiffMap_samePrefixPairs`: for every `e`-prefix
`l : Fin e → Fin q`, the suffix vector difference map is injective on distinct ordered pairs in
`prefixBucket he C l ×ˢ prefixBucket he C l`. -/
theorem injOn_b2DiffMap_prefixBucket {q n e : ℕ} (he : e ≤ n)
    (C : Finset (Fin n → Fin q)) (hC : (C : Set (Fin n → Fin q)).IsB2Code)
    (l : Fin e → Fin q) :
    Set.InjOn
      (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
        b2DiffMap (suffixRestrict he p.1) (suffixRestrict he p.2))
      {p ∈ ((prefixBucket he C l ×ˢ prefixBucket he C l : Finset _) : Set _) | p.1 ≠ p.2} := by
  refine (injOn_b2DiffMap_samePrefixPairs he C hC).mono ?_
  rintro ⟨c₁, c₂⟩ ⟨hp, hne⟩
  rw [Finset.mem_coe, Finset.mem_product, mem_prefixBucket, mem_prefixBucket] at hp
  exact ⟨Finset.mem_coe.mpr (mem_samePrefixPairs.mpr ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.trans hp.2.2.symm⟩),
    hne⟩

end VectorDiffMap

/-! ### 3. Constrained maximum entropy and finite-$n$ cardinality bounds -/

section EntropyAndFiniteBounds

private lemma b2Diff_beta_eq {q : ℕ} (hq : 2 ≤ q) :
    (1 + ((q : ℝ) - 1) *
        Real.logb q ((q : ℝ) * ((Fintype.card (B2DiffAlphabet q) : ℝ) - 1) / ((q : ℝ) - 1))) /
      (q : ℝ) =
      ((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) / (q : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hcard : (Fintype.card (B2DiffAlphabet q) : ℝ) - 1 = 2 * ((q : ℝ) - 1) := by
    rw [card_b2DiffAlphabet (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    ring
  have harg : (q : ℝ) * ((Fintype.card (B2DiffAlphabet q) : ℝ) - 1) / ((q : ℝ) - 1) =
      (q : ℝ) * 2 := by
    rw [hcard]
    field_simp [hq1_ne]
  rw [harg, Real.logb_mul hq_pos.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.logb_self_eq_one hq1]
  ring

/-- Closed-form value of `constrainedMaxEntropy` on `B2DiffAlphabet q` at zero-symbol mass lower
bound `1 / q` for `2 ≤ q`. -/
theorem constrainedMaxEntropy_b2DiffAlphabet {q : ℕ} (hq : 2 ≤ q) :
    constrainedMaxEntropy (Fintype.card (B2DiffAlphabet q)) (1 / (q : ℝ)) =
      (((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) / (q : ℝ)) * Real.log q := by
  rw [constrainedMaxEntropy_inv_natCast hq (le_card_b2DiffAlphabet hq), b2Diff_beta_eq hq]

/-- Finite-length entropy upper bound on `Real.log (samePrefixPairs he C).card` for a nonempty
$q$-ary $B_2$ code `C : Finset (Fin n → Fin q)` with `2 ≤ q` and `e ≤ n`. -/
theorem log_card_samePrefixPairs_le_of_isB2Code {q n e : ℕ} (hq : 2 ≤ q) (he : e ≤ n)
    (C : Finset (Fin n → Fin q)) (hC_ne : C.Nonempty)
    (hC : (C : Set (Fin n → Fin q)).IsB2Code) :
    Real.log ((samePrefixPairs he C).card : ℝ) ≤
      (n - e : ℝ) * ((((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) / (q : ℝ)) * Real.log q) +
        ((q : ℝ) ^ e / C.card) * Real.log C.card := by
  have h := log_card_samePrefixPairs_le hq (le_card_b2DiffAlphabet hq)
    (b2DiffZero (by omega)) b2DiffPhi (b2DiffPhi_eq_zero_iff (by omega)) he C hC_ne
    (injOn_b2DiffMap_samePrefixPairs he C hC)
  rwa [constrainedMaxEntropy_b2DiffAlphabet hq] at h

/-- Finite-length upper bound on `Real.logb q C.card` for any $q$-ary $B_2$ code
`C : Finset (Fin n → Fin q)` with `2 ≤ q` and `4 ≤ C.card`. -/
theorem logb_card_le_of_isB2Code {q n : ℕ} (hq : 2 ≤ q)
    (C : Finset (Fin n → Fin q)) (hC_card : 4 ≤ C.card)
    (hC : (C : Set (Fin n → Fin q)).IsB2Code) :
    Real.logb q C.card ≤
      (((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) /
          (2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2)) * n +
        (((q : ℝ) - 1) * Real.logb q 2 * (Real.logb q (Real.logb 2 C.card) + 1) +
            2 * (q : ℝ) * Real.logb q 2) /
          (2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) := by
  have hraw := logb_card_le_of_samePrefix_injOn hq (le_card_b2DiffAlphabet hq)
    (b2DiffZero (by omega)) b2DiffPhi (b2DiffPhi_eq_zero_iff (by omega)) C hC_card
    (fun e he ↦ injOn_b2DiffMap_samePrefixPairs he C hC)
  dsimp only at hraw
  rw [b2Diff_beta_eq hq] at hraw
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog_pos : 0 < Real.logb q 2 := Real.logb_pos hq1 (by norm_num)
  have hden_pos : 0 < 2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2 := by nlinarith
  refine hraw.trans_eq ?_
  field_simp [hq_pos.ne', hden_pos.ne']
  ring

end EntropyAndFiniteBounds

/-! ### 4. Asymptotic $B_2$ rate bound and comparison with $\overline{2}$-separable bounds -/

section RateBound

/-- The Della Fiore–Dalai asymptotic upper bound
$(q + (q - 1) \log_q 2) / (2q + (q - 1) \log_q 2)$ on the base-$q$ rate of $q$-ary $B_2$ codes. -/
noncomputable def b2RateBound (q : ℕ) : ℝ :=
  ((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) /
    (2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2)

/-- Definitional unfolding of `b2RateBound`. -/
theorem b2RateBound_def (q : ℕ) :
    b2RateBound q =
      ((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) /
        (2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) :=
  rfl

/-- At `q = 2`, `b2RateBound 2 = 3 / 5`, matching the binary $\overline{2}$-separable rate bound. -/
@[simp]
theorem b2RateBound_two : b2RateBound 2 = 3 / 5 := by
  rw [b2RateBound_def]
  norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- For every alphabet size `2 ≤ q`, `b2RateBound q` is strictly positive. -/
theorem b2RateBound_pos {q : ℕ} (hq : 2 ≤ q) : 0 < b2RateBound q := by
  rw [b2RateBound_def]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog_pos : 0 < Real.logb q 2 := Real.logb_pos hq1 (by norm_num)
  exact div_pos (by nlinarith) (by nlinarith)

/-- For every alphabet size `3 ≤ q`, the $B_2$ rate bound `b2RateBound q` is strictly smaller than
the $\overline{2}$-separable rate bound `(2 * q - 1) / (3 * q - 1)`. -/
theorem b2RateBound_lt_separable_bound {q : ℕ} (hq : 3 ≤ q) :
    b2RateBound q < (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1) := by
  rw [b2RateBound_def]
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  have hlog_pos : 0 < Real.logb q 2 := Real.logb_pos hq1 (by norm_num)
  have hlog_lt_one : Real.logb q 2 < 1 := by
    rw [← Real.logb_self_eq_one hq1]
    exact Real.logb_lt_logb hq1 (by norm_num) (by linarith)
  rw [div_lt_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_pos (show (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) by nlinarith)
    (sub_pos.mpr hlog_lt_one)]

/-- For every alphabet size `2 ≤ q`, `b2RateBound q ≤ (2 * q - 1) / (3 * q - 1)`. -/
theorem b2RateBound_le_separable_bound {q : ℕ} (hq : 2 ≤ q) :
    b2RateBound q ≤ (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1) := by
  rcases eq_or_lt_of_le hq with rfl | hq3
  · norm_num [b2RateBound_two]
  · exact (b2RateBound_lt_separable_bound hq3).le

private lemma b2Diff_beta_div_eq {q : ℕ} (hq : 2 ≤ q) :
    let β : ℝ :=
      (1 + ((q : ℝ) - 1) *
          Real.logb q ((q : ℝ) * ((Fintype.card (B2DiffAlphabet q) : ℝ) - 1) / ((q : ℝ) - 1))) /
        (q : ℝ)
    β / (β + 1) =
      ((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) /
        (2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) := by
  dsimp only
  rw [b2Diff_beta_eq hq]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog_pos : 0 < Real.logb q 2 := Real.logb_pos hq1 (by norm_num)
  have hden_pos : 0 < 2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2 := by nlinarith
  field_simp [hq_pos.ne', hden_pos.ne']
  ring

/-- Eventual upper bound on `codeRate q (C n)` for any `Finset` family of $q$-ary $B_2$ codes with
`2 ≤ q` and any `ε > 0`. -/
theorem eventually_codeRate_le_of_isB2Code {q : ℕ} (hq : 2 ≤ q)
    (C : ∀ n : ℕ, Finset (Fin n → Fin q))
    (hC : ∀ n : ℕ, (C n : Set (Fin n → Fin q)).IsB2Code)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      codeRate q (C n) ≤
        ((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) /
          (2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) + ε := by
  have hev := eventually_codeRate_le_of_samePrefix_injOn hq (le_card_b2DiffAlphabet hq)
    (b2DiffZero (by omega)) b2DiffPhi (b2DiffPhi_eq_zero_iff (by omega)) C
    (fun n e he ↦ injOn_b2DiffMap_samePrefixPairs he (C n) (hC n)) hε
  dsimp only at hev
  rwa [b2Diff_beta_div_eq hq] at hev

/-- Asymptotic `limsup` rate upper bound for any `Finset` family of $q$-ary $B_2$ codes with
`2 ≤ q`. -/
theorem limsup_codeRate_le_of_isB2Code {q : ℕ} (hq : 2 ≤ q)
    (C : ∀ n : ℕ, Finset (Fin n → Fin q))
    (hC : ∀ n : ℕ, (C n : Set (Fin n → Fin q)).IsB2Code) :
    Filter.limsup (fun n ↦ codeRate q (C n)) Filter.atTop ≤
      ((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) /
        (2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) :=
  limsup_codeRate_le_of_eventually hq fun _ hε ↦ eventually_codeRate_le_of_isB2Code hq C hC hε

/-- Asymptotic `limsup` rate upper bound for any `Set` family of $q$-ary $B_2$ codes with
`2 ≤ q`. -/
theorem limsup_setCodeRate_le_of_isB2Code {q : ℕ} (hq : 2 ≤ q)
    (C : ∀ n : ℕ, Set (Fin n → Fin q))
    (hC : ∀ n : ℕ, (C n).IsB2Code) :
    Filter.limsup (fun n ↦ setCodeRate q (C n)) Filter.atTop ≤
      ((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) /
        (2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) := by
  let C' : ∀ n : ℕ, Finset (Fin n → Fin q) := fun n ↦ (C n).toFinite.toFinset
  have hC' : ∀ n : ℕ, (C' n : Set (Fin n → Fin q)).IsB2Code := fun n ↦ by
    simpa [C'] using hC n
  have hrate : (fun n ↦ setCodeRate q (C n)) = fun n ↦ codeRate q (C' n) := by
    funext n
    rw [← (C n).toFinite.coe_toFinset, setCodeRate_coe]
  rw [hrate]
  exact limsup_codeRate_le_of_isB2Code hq C' hC'

/-- Asymptotic upper bound on $\limsup_{n \to \infty} \frac{1}{n} \log_q |C_n|$ for any family
`C : ∀ n : ℕ, Set (Fin n → Fin q)` of $q$-ary $B_2$ codes with `2 ≤ q`. -/
theorem limsup_div_logb_ncard_le_of_isB2Code {q : ℕ} (hq : 2 ≤ q)
    (C : ∀ n : ℕ, Set (Fin n → Fin q))
    (hC : ∀ n : ℕ, (C n).IsB2Code) :
    Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb q (C n).ncard) Filter.atTop ≤
      ((q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) /
        (2 * (q : ℝ) + ((q : ℝ) - 1) * Real.logb q 2) := by
  have hfn : (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb q (C n).ncard) =
      fun n : ℕ ↦ setCodeRate q (C n) := by
    funext n
    rw [setCodeRate_def, one_div_mul_eq_div]
  rw [hfn]
  exact limsup_setCodeRate_le_of_isB2Code hq C hC

end RateBound

/-! ### 5. Explicit positive-rate $q$-ary $B_2$ moment code family -/

section MomentB2Code

private lemma sum_digits_mul_pow_eq {q : ℕ} (hq : 0 < q) :
    ∀ (L m : ℕ), m < q ^ L →
      (∑ j : Fin L, ((m / q ^ j.1) % q) * q ^ j.1) = m
  | 0, m, hm => by
    simp only [pow_zero, Nat.lt_one_iff] at hm
    simp [hm]
  | L + 1, m, hm => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hstep : (∑ j : Fin L, ((m / q ^ (j.1 + 1)) % q) * q ^ (j.1 + 1)) =
        (∑ j : Fin L, (((m / q) / q ^ j.1) % q) * q ^ j.1) * q := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_comm q (q ^ j.1), mul_assoc]
    have hdiv_lt : m / q < q ^ L :=
      (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [← pow_succ])
    rw [hstep, sum_digits_mul_pow_eq hq L (m / q) hdiv_lt, mul_comm (m / q) q, Nat.mod_add_div]

/-- Codeword of the base-$q$ moment $B_2$ code of length `n` indexed by
`x : Fin (q ^ (n / 3))`, storing the `n / 3` base-$q$ digits of `x` in coordinates `0 ..< n / 3`,
the `2 * (n / 3)` base-$q$ digits of `x ^ 2` in coordinates `n / 3 ..< 3 * (n / 3)`, and `0` on
remaining coordinates. -/
def momentB2Codeword {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (x : Fin (q ^ (n / 3))) : Fin n → Fin q :=
  fun i ↦
    if i.1 < n / 3 then
      ⟨(x.1 / q ^ i.1) % q, Nat.mod_lt _ (by omega)⟩
    else if i.1 < 3 * (n / 3) then
      ⟨(x.1 ^ 2 / q ^ (i.1 - n / 3)) % q, Nat.mod_lt _ (by omega)⟩
    else
      ⟨0, by omega⟩

/-- Definitional unfolding of `momentB2Codeword`. -/
theorem momentB2Codeword_def {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (x : Fin (q ^ (n / 3))) :
    momentB2Codeword hq n x =
      fun i ↦
        if i.1 < n / 3 then
          ⟨(x.1 / q ^ i.1) % q, Nat.mod_lt _ (by omega)⟩
        else if i.1 < 3 * (n / 3) then
          ⟨(x.1 ^ 2 / q ^ (i.1 - n / 3)) % q, Nat.mod_lt _ (by omega)⟩
        else
          ⟨0, by omega⟩ :=
  rfl

@[simp, grind =]
theorem momentB2Codeword_apply {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (x : Fin (q ^ (n / 3))) (i : Fin n) :
    momentB2Codeword hq n x i =
      if i.1 < n / 3 then
        ⟨(x.1 / q ^ i.1) % q, Nat.mod_lt _ (by omega)⟩
      else if i.1 < 3 * (n / 3) then
        ⟨(x.1 ^ 2 / q ^ (i.1 - n / 3)) % q, Nat.mod_lt _ (by omega)⟩
      else
        ⟨0, by omega⟩ :=
  rfl

private lemma sum_first_block_momentB2Codeword {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    (x : Fin (q ^ (n / 3))) :
    (∑ j : Fin (n / 3), (momentB2Codeword hq n x ⟨j.1, by omega⟩ : ℕ) * q ^ j.1) = x.1 := by
  have hcongr : (∑ j : Fin (n / 3), (momentB2Codeword hq n x ⟨j.1, by omega⟩ : ℕ) * q ^ j.1) =
      ∑ j : Fin (n / 3), ((x.1 / q ^ j.1) % q) * q ^ j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hcongr]
  exact sum_digits_mul_pow_eq (by omega) (n / 3) x.1 x.isLt

private lemma sum_second_block_momentB2Codeword {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    (x : Fin (q ^ (n / 3))) :
    (∑ j : Fin (2 * (n / 3)),
        (momentB2Codeword hq n x ⟨n / 3 + j.1, by omega⟩ : ℕ) * q ^ j.1) = x.1 ^ 2 := by
  have hcongr : (∑ j : Fin (2 * (n / 3)),
        (momentB2Codeword hq n x ⟨n / 3 + j.1, by omega⟩ : ℕ) * q ^ j.1) =
      ∑ j : Fin (2 * (n / 3)), ((x.1 ^ 2 / q ^ j.1) % q) * q ^ j.1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (n / 3 + j.1 < n / 3) := by omega
    have hlt : n / 3 + j.1 < 3 * (n / 3) := by omega
    simp [hnot, hlt]
  have hsq_lt : x.1 ^ 2 < q ^ (2 * (n / 3)) := by
    calc
      x.1 ^ 2 < (q ^ (n / 3)) ^ 2 := Nat.pow_lt_pow_left x.isLt (by norm_num)
      _ = q ^ (2 * (n / 3)) := by rw [← pow_mul, mul_comm]
  rw [hcongr]
  exact sum_digits_mul_pow_eq (by omega) (2 * (n / 3)) (x.1 ^ 2) hsq_lt

/-- The codeword encoding `momentB2Codeword hq n` is injective. -/
theorem momentB2Codeword_injective {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Function.Injective (momentB2Codeword hq n) := by
  intro x y hxy
  apply Fin.ext
  rw [← sum_first_block_momentB2Codeword hq n x, ← sum_first_block_momentB2Codeword hq n y, hxy]

/-- Explicit $q$-ary moment $B_2$ code of block length `n` and cardinality `q ^ (n / 3)` for
`2 ≤ q`. -/
def momentB2Code {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.image (momentB2Codeword hq n)

/-- Definitional unfolding of `momentB2Code`. -/
theorem momentB2Code_def {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    momentB2Code hq n = Finset.univ.image (momentB2Codeword hq n) :=
  rfl

/-- The moment $B_2$ code `momentB2Code hq n` has exact cardinality `q ^ (n / 3)`. -/
@[simp]
theorem card_momentB2Code {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (momentB2Code hq n).card = q ^ (n / 3) := by
  rw [momentB2Code_def, Finset.card_image_of_injective _ (momentB2Codeword_injective hq n),
    Finset.card_univ, Fintype.card_fin]

/-- For every `2 ≤ q` and every block length `n`, `momentB2Code hq n` is a $q$-ary $B_2$ code. -/
theorem isB2Code_momentB2Code {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (momentB2Code hq n : Set (Fin n → Fin q)).IsB2Code := by
  rw [PaperLib.Set.isB2Code_iff_nat_add]
  intro a ha b hb c hc d hd hsum
  rw [momentB2Code_def, Finset.coe_image, Finset.coe_univ, Set.image_univ] at ha hb hc hd
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  rcases hc with ⟨u, rfl⟩
  rcases hd with ⟨v, rfl⟩
  have h1 : x.1 + y.1 = u.1 + v.1 := by
    rw [← sum_first_block_momentB2Codeword hq n x, ← sum_first_block_momentB2Codeword hq n y,
      ← sum_first_block_momentB2Codeword hq n u, ← sum_first_block_momentB2Codeword hq n v,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, ← add_mul, hsum ⟨j.1, by omega⟩]
  have h2 : x.1 ^ 2 + y.1 ^ 2 = u.1 ^ 2 + v.1 ^ 2 := by
    rw [← sum_second_block_momentB2Codeword hq n x, ← sum_second_block_momentB2Codeword hq n y,
      ← sum_second_block_momentB2Codeword hq n u, ← sum_second_block_momentB2Codeword hq n v,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, ← add_mul, hsum ⟨n / 3 + j.1, by omega⟩]
  have h1z : (x.1 : ℤ) + (y.1 : ℤ) = (u.1 : ℤ) + (v.1 : ℤ) := by exact_mod_cast h1
  have h2z : (x.1 : ℤ) ^ 2 + (y.1 : ℤ) ^ 2 = (u.1 : ℤ) ^ 2 + (v.1 : ℤ) ^ 2 := by
    exact_mod_cast h2
  have hprod : ((x.1 : ℤ) - (u.1 : ℤ)) * ((x.1 : ℤ) - (v.1 : ℤ)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with hxu | hxv
  · have hx_eq : x = u := Fin.ext (by omega)
    have hy_eq : y = v := Fin.ext (by omega)
    exact Or.inl ⟨congrArg _ hx_eq, congrArg _ hy_eq⟩
  · have hx_eq : x = v := Fin.ext (by omega)
    have hy_eq : y = u := Fin.ext (by omega)
    exact Or.inr ⟨congrArg _ hx_eq, congrArg _ hy_eq⟩

/-- For every `2 ≤ q` and every block length `n`, `momentB2Code hq n` is
$\overline{2}$-separable. -/
theorem isSeparableCode_two_momentB2Code {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (momentB2Code hq n : Set (Fin n → Fin q)).IsSeparableCode 2 :=
  (isB2Code_momentB2Code hq n).isSeparableCode_two

/-- Exact base-$q$ code rate `((n / 3 : ℕ) : ℝ) / n` of `momentB2Code hq n` for `2 ≤ q`. -/
theorem codeRate_momentB2Code {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    codeRate q (momentB2Code hq n) = ((n / 3 : ℕ) : ℝ) / (n : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  rw [codeRate_def, card_momentB2Code, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq1,
    mul_one]

/-- For every `2 ≤ q`, the asymptotic rate of `momentB2Code hq` is at least `1 / 3`. -/
theorem one_third_le_limsup_codeRate_momentB2Code {q : ℕ} (hq : 2 ≤ q) :
    (1 / 3 : ℝ) ≤ Filter.limsup (fun n ↦ codeRate q (momentB2Code hq n)) Filter.atTop := by
  refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_codeRate hq (momentB2Code hq))
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨3 * (N + 1), by omega, ?_⟩
  rw [codeRate_momentB2Code hq (3 * (N + 1)), show 3 * (N + 1) / 3 = N + 1 by omega]
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by field_simp [hpos.ne'])

/-- For every `2 ≤ q`, the asymptotic `limsup` rate of `momentB2Code hq` equals `1 / 3`. -/
theorem limsup_codeRate_momentB2Code {q : ℕ} (hq : 2 ≤ q) :
    Filter.limsup (fun n ↦ codeRate q (momentB2Code hq n)) Filter.atTop = 1 / 3 := by
  refine le_antisymm ?_ (one_third_le_limsup_codeRate_momentB2Code hq)
  refine Filter.limsup_le_of_le (isCoboundedUnder_codeRate hq (momentB2Code hq))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [codeRate_momentB2Code hq n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num)]
    have hle : 3 * (n / 3) ≤ n := by omega
    have hle_r : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith

end MomentB2Code

end Papers.arxiv_2106_13196

end

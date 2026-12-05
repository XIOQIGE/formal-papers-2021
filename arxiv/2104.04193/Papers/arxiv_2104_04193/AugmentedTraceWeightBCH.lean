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
# Five-Weight Augmented Ternary Trace BCH Codes

This module formalizes the third class of ternary cyclic/BCH codes and its five-weight distribution
in Section 4.1 (`\subsection{Three classes of BCH Codes and their weight distributions}`,
Theorem 4.3, Table 2, and Example 3) of Huang, Yue, Wu, and Shi, *Ternary primitive LCD BCH codes*
(`arXiv:2104.04193v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_04193.theorem_4_3_literal_bchDefiningSet_eq_compl_delta1`,
  `Papers.arxiv_2104_04193.theorem_4_3_literal_bchCode_finrank_eq_one`,
  `Papers.arxiv_2104_04193.theorem_4_3_literal_counterexample_m6`:
  degeneration of the literal BCH defining set $\bigcup_{-\delta_3 < s < \delta_1} C_s$ to
  $(\mathbb{Z}/(3^m - 1)\mathbb{Z}) \setminus \{\delta_1\}$ and collapse of the literal BCH code
  $\mathcal{C}_{(3, 3^m - 1, \delta_1 + \delta_3, -\delta_3)}$ to dimension $1 \neq m + 1$.
- `Papers.arxiv_2104_04193.definingSet4_3`,
  `Papers.arxiv_2104_04193.definingSet4_3_def`,
  `Papers.arxiv_2104_04193.definingSet4_3_eq_union`:
  the parity-check defining set $(\mathbb{Z}/(3^m - 1)\mathbb{Z}) \setminus (C_{\delta_1} \cup
  C_{-\delta_3})$ and its coset decomposition $Z_{(3, n, 2\delta_3, -\delta_3)} \cup C_{\delta_2}
  \cup C_{\delta_3}$.
- `Papers.arxiv_2104_04193.augmentedTraceCodeword`,
  `Papers.arxiv_2104_04193.sum_stdAddChar_augmentedTraceCodeword`,
  `Papers.arxiv_2104_04193.hammingNorm_augmentedTraceCodeword`:
  the augmented trace codeword map $(a, b) \mapsto (a(-1)^i + \mathrm{Tr}_{E/\mathbb{F}_3}(b
  \alpha^{\delta_3 i}))_{i=0}^{n-1}$, its factored exponential-sum identity via the
  shift-by-$\delta_2$ involution, and its exact Hamming weight formula across all
  $(a, b) \in \mathbb{F}_3 \times E$.
- `Papers.arxiv_2104_04193.theorem_4_3`,
  `Papers.arxiv_2104_04193.example_3`,
  `Papers.arxiv_2104_04193.exists_example_3`:
  the $[3^m - 1, m + 1, \frac{2}{3}(3^m - 3^{m/2})]$ five-weight ternary cyclic code for
  $m \ge 6$ with $m \equiv 2 \pmod 4$, its complete weight distribution and weight enumerator,
  and the $m = 6$ specialization $1 + 364 z^{468} + 728 z^{476} + 728 z^{494} + 364 z^{504} +
  2 z^{728}$.

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 4.1, Theorem 4.3 (``, Table 2 ``, lines 552–610):
    `theorem_4_3_literal_bchDefiningSet_eq_compl_delta1`,
    `theorem_4_3_literal_bchCode_finrank_eq_one`,
    `theorem_4_3_literal_counterexample_m6`,
    `definingSet4_3`, `definingSet4_3_def`, `definingSet4_3_eq_union`,
    `augmentedTraceCodeword`, `sum_stdAddChar_augmentedTraceCodeword`,
    `hammingNorm_augmentedTraceCodeword`, `theorem_4_3`.
  - Section 4.1, Example 3 (lines 614–618): `example_3`, `exists_example_3`.

## Formalization Notes

- In Theorem 4.3 (``, lines 552–572) and Example 3 (lines 614–618) of
  `arXiv:2104.04193v1`, the condition $m \ge 6$ is tacitly assumed (since $\delta_3$ uses
  $3^{m - 6}$ and cites Theorem 3.3(2)). Moreover, for every $m \ge 6$ with $m \equiv 2 \pmod 4$,
  $(3^m + 1)/5 \in C_{-\delta_3} \cap (0, \delta_1)$, so the literal BCH defining set
  $Z = \bigcup_{-\delta_3 < s < \delta_1} C_s$ includes $C_{-\delta_3}$ and equals
  $(\mathbb{Z}/(3^m - 1)\mathbb{Z}) \setminus \{\delta_1\}$, causing the literal BCH code
  $\mathcal{C}_{(3, 3^m - 1, \delta_1 + \delta_3, -\delta_3)}$ to collapse to the $1$-dimensional
  alternating code $\mathcal{C}_{(3, 3^m - 1, 2\delta_1, -\delta_1)}$ of dimension $1 \neq m + 1$
  (`theorem_4_3_literal_bchDefiningSet_eq_compl_delta1`,
  `theorem_4_3_literal_bchCode_finrank_eq_one`, `theorem_4_3_literal_counterexample_m6`). Using the
  parity-check polynomial $h(x) = (x + 1) \prod_{i \in C_{n - \delta_3}} (x - \alpha^i)$ on line 574
  — i.e., defining set `definingSet4_3 m = Finset.univ \ (C_{δ₁} ∪ C_{-δ₃})` — yields the stated
  $[3^m - 1, m + 1, \frac{2}{3}(3^m - 3^{m/2})]$ five-weight code and the Table 2 weight
  distribution (`theorem_4_3`, `example_3`).
-/

public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2104_04193

local instance instFactPrimeThreeAugmented : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### Literal BCH Defining-Set Degeneration and Counterexample -/

section LiteralDegeneration

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, the literal BCH defining set
$\bigcup_{-\delta_3 < s < \delta_1} C_s$ equals $(\mathbb{Z}/(3^m - 1)\mathbb{Z}) \setminus
\{\delta_1\}$ because $\frac{3^m + 1}{5} \in C_{-\delta_3} \cap (0, \delta_1)$ while $\delta_1$ has
no representative in $(-\delta_3, \delta_1)$. -/
theorem theorem_4_3_literal_bchDefiningSet_eq_compl_delta1 {m : ℕ} [NeZero m] (hm6 : 6 ≤ m)
    (hmod : m % 4 = 2) :
    bchDefiningSet (ternaryLen m) 3 (delta1 m + delta3ModFourTwo m)
        (-(delta3ModFourTwo m : ℤ)) =
      Finset.univ \ {(delta1 m : ZMod (ternaryLen m))} := by
  have hm : 0 < m := NeZero.pos m
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have hcop := coprime_three_ternaryLen hm
  have hd3_pos := delta3ModFourTwo_pos hm6
  have hd3_lt2 := delta3ModFourTwo_lt_delta2Even hm6 hmod
  have hd2_lt1 := delta2Even_lt_delta1 (by omega) hme
  apply Finset.Subset.antisymm
  · rw [← bchDefiningSet_theorem_4_4]
    intro x hx
    rcases mem_bchDefiningSet.mp hx with ⟨i, hi1, hi2, hxi⟩
    exact mem_bchDefiningSet.mpr ⟨i, by omega, by omega, hxi⟩
  · intro x hx
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
    have hx1 : x ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) := by
      rw [cyclotomicCoset_delta1 hm, Finset.mem_singleton]
      exact hx.2
    by_cases hx2 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))
    · exact (cyclotomicCoset_subset_bchDefiningSet (s := (delta2Even m : ℤ)) (by omega) (by omega))
        (by rw [Int.cast_natCast]; exact hx2)
    · by_cases hx3 :
        x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m))
      · exact (cyclotomicCoset_subset_bchDefiningSet (s := (delta3ModFourTwo m : ℤ))
          (by omega) (by omega)) (by rw [Int.cast_natCast]; exact hx3)
      · by_cases hx3n :
          x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m)))
        · have hk := one_le_three_pow_add_one_div_five_lt_delta1 hm6 hmod
          have hk_mem := three_pow_add_one_div_five_mem_cyclotomicCoset_neg_delta3ModFourTwo
            hm6 hmod
          have hx_k : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3
              (((3 ^ m + 1) / 5 : ℕ) : ZMod (ternaryLen m)) := by
            rwa [ZMod.cyclotomicCoset_eq_of_mem hcop hk_mem]
          exact (cyclotomicCoset_subset_bchDefiningSet (s := (((3 ^ m + 1) / 5 : ℕ) : ℤ))
            (by omega) (by omega)) (by rw [Int.cast_natCast]; exact hx_k)
        · have hlt := absCosetLeader_lt_delta3ModFourTwo hm6 hmod hx1 hx2 hx3 hx3n
          have hmem := (mem_bchDefiningSet_two_mul_neg_iff hm (hd3_lt2.trans hd2_lt1).le).mpr hlt
          rcases mem_bchDefiningSet.mp hmem with ⟨i, hi1, hi2, hxi⟩
          exact mem_bchDefiningSet.mpr ⟨i, hi1, by omega, hxi⟩

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, the literal BCH code
$\mathcal{C}_{(3, 3^m - 1, \delta_1 + \delta_3, -\delta_3)}$ coincides with
$\mathcal{C}_{(3, 3^m - 1, 2\delta_1, -\delta_1)}$ and has dimension $1 \neq m + 1$. -/
theorem theorem_4_3_literal_bchCode_finrank_eq_one {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 3) E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    bchCode (ZMod 3) (ternaryLen m) α (delta1 m + delta3ModFourTwo m)
        (-(delta3ModFourTwo m : ℤ)) =
      bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ)) ∧
    Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen m) α (delta1 m + delta3ModFourTwo m)
          (-(delta3ModFourTwo m : ℤ))) = 1 ∧
    Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen m) α (delta1 m + delta3ModFourTwo m)
          (-(delta3ModFourTwo m : ℤ))) ≠ m + 1 := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  have heq : bchCode (ZMod 3) (ternaryLen m) α (delta1 m + delta3ModFourTwo m)
      (-(delta3ModFourTwo m : ℤ)) =
      bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ)) := by
    rw [bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) (ternaryLen m) hα,
      bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) (ternaryLen m) hα, ZMod.card 3,
      theorem_4_3_literal_bchDefiningSet_eq_compl_delta1 hm6 hmod, bchDefiningSet_theorem_4_4]
  have hdim : Module.finrank (ZMod 3)
      (bchCode (ZMod 3) (ternaryLen m) α (delta1 m + delta3ModFourTwo m)
        (-(delta3ModFourTwo m : ℤ))) = 1 := by
    rw [heq]
    exact (theorem_4_4 hm hα).2.2.2.1
  exact ⟨heq, hdim, by omega⟩

/-- Concrete $m = 6$ counterexample ($n = 728$) showing that the literal BCH code
$\mathcal{C}_{(3, 728, \delta_1 + \delta_3, -\delta_3)}$ has $\mathbb{F}_3$-dimension $1 \neq 7$. -/
theorem theorem_4_3_literal_counterexample_m6 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (α : E),
      Fintype.card E = 3 ^ 6 ∧ IsPrimitiveRoot α (ternaryLen 6) ∧
      Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen 6) α
          (delta1 6 + delta3ModFourTwo 6) (-(delta3ModFourTwo 6 : ℤ))) = 1 ∧
      Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen 6) α
          (delta1 6 + delta3ModFourTwo 6) (-(delta3ModFourTwo 6 : ℤ))) ≠ 7 := by
  obtain ⟨E, _, _, _, _, _, hcard, α, hα⟩ :=
    exists_field_card_three_pow_and_primitiveRoot 6 (by decide)
  obtain ⟨_, hdim, hne⟩ :=
    theorem_4_3_literal_bchCode_finrank_eq_one (m := 6) (by decide) (by decide) hα
  exact ⟨E, inferInstance, inferInstance, inferInstance, α, hcard, hα, hdim, hne⟩

end LiteralDegeneration

/-! ### Repaired Defining Set and Augmented Trace Codeword Map -/

section RepairedDefiningSetAndWeights

/-- Complement defining set $(\mathbb{Z}/(3^m - 1)\mathbb{Z}) \setminus (C_{\delta_1} \cup
C_{-\delta_3})$ for $m \equiv 2 \pmod 4$, corresponding to the parity-check polynomial
$h(x) = (x + 1) \prod_{i \in C_{-\delta_3}} (x - \alpha^i)$. -/
def definingSet4_3 (m : ℕ) : Finset (ZMod (ternaryLen m)) :=
  if h : 0 < m then
    let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos h).ne'⟩
    Finset.univ \
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m))))
  else ∅

/-- Definitional unfolding of `definingSet4_3` for nonzero $m$. -/
lemma definingSet4_3_def (m : ℕ) [NeZero m] :
    definingSet4_3 m =
      Finset.univ \
        (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) ∪
          ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m)))) := by
  have hm : 0 < m := NeZero.pos m
  dsimp [definingSet4_3]
  rw [dite_eq_left hm]

/-- Decomposition of `definingSet4_3 m` as `bchDefiningSet n 3 (2 * δ₃) (-δ₃) ∪ C_{δ₂} ∪ C_{δ₃}`. -/
theorem definingSet4_3_eq_union {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    definingSet4_3 m =
      bchDefiningSet (ternaryLen m) 3 (2 * delta3ModFourTwo m) (-(delta3ModFourTwo m : ℤ)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have hcop := coprime_three_ternaryLen hm
  have hd3_lt2 := delta3ModFourTwo_lt_delta2Even hm6 hmod
  have hd2_lt1 := delta2Even_lt_delta1 (by omega) hme
  ext x
  simp only [definingSet4_3_def, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    not_or, mem_bchDefiningSet_two_mul_neg_iff hm (hd3_lt2.trans hd2_lt1).le]
  constructor
  · rintro ⟨hx1, hx3n⟩
    by_cases hx2 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))
    · exact Or.inl (Or.inr hx2)
    · by_cases hx3 :
        x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m))
      · exact Or.inr hx3
      · exact Or.inl (Or.inl (absCosetLeader_lt_delta3ModFourTwo hm6 hmod hx1 hx2 hx3 hx3n))
  · rintro ((hlt | hx2) | hx3)
    · refine ⟨fun hx1 ↦ ?_, fun hx3n ↦ ?_⟩
      · rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm] at hlt
        omega
      · rw [absCosetLeader_eq_of_mem hcop hx3n, absCosetLeader_neg_delta3ModFourTwo hm6 hmod] at hlt
        exact lt_irrefl _ hlt
    · have h2 : absCosetLeader (ternaryLen m) 3 x = delta2Even m := by
        rw [absCosetLeader_eq_of_mem hcop hx2, absCosetLeader_delta2Even (by omega) hme]
      refine ⟨fun hx1 ↦ ?_, fun hx3n ↦ ?_⟩
      · have h1 : absCosetLeader (ternaryLen m) 3 x = delta1 m := by
          rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm]
        omega
      · have h3 : absCosetLeader (ternaryLen m) 3 x = delta3ModFourTwo m := by
          rw [absCosetLeader_eq_of_mem hcop hx3n, absCosetLeader_neg_delta3ModFourTwo hm6 hmod]
        omega
    · refine ⟨fun hx1 ↦ ?_,
        Finset.disjoint_left.mp (disjoint_cyclotomicCoset_delta3ModFourTwo hm6 hmod) hx3⟩
      have h1 : absCosetLeader (ternaryLen m) 3 x = delta1 m := by
        rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm]
      have h3 : absCosetLeader (ternaryLen m) 3 x = delta3ModFourTwo m := by
        rw [absCosetLeader_eq_of_mem hcop hx3, absCosetLeader_delta3ModFourTwo hm6 hmod]
      omega

/-- The augmented ternary trace codeword
$c(a, b) = (a(-1)^i + \mathrm{Tr}_{E/\mathbb{F}_3}(b \alpha^{\delta_3 i}))_{i=0}^{n-1}$
for $(a, b) \in \mathbb{F}_3 \times E$ and $n = 3^m - 1$. -/
def augmentedTraceCodeword (m : ℕ) {E : Type*} [Field E] [Algebra (ZMod 3) E]
    (α : E) (p : ZMod 3 × E) (i : Fin (ternaryLen m)) : ZMod 3 :=
  p.1 * (-1 : ZMod 3) ^ i.val +
    Algebra.trace (ZMod 3) E (p.2 * (α ^ delta3ModFourTwo m) ^ i.val)

/-- Definitional unfolding of `augmentedTraceCodeword`. -/
lemma augmentedTraceCodeword_def (m : ℕ) {E : Type*} [Field E] [Algebra (ZMod 3) E]
    (α : E) :
    augmentedTraceCodeword m α = fun (p : ZMod 3 × E) (i : Fin (ternaryLen m)) ↦
      p.1 * (-1 : ZMod 3) ^ i.val +
        Algebra.trace (ZMod 3) E (p.2 * (α ^ delta3ModFourTwo m) ^ i.val) := by
  rfl

/-- Coordinatewise application formula for `augmentedTraceCodeword`. -/
@[simp, grind =]
lemma augmentedTraceCodeword_apply (m : ℕ) {E : Type*} [Field E] [Algebra (ZMod 3) E]
    (α : E) (p : ZMod 3 × E) (i : Fin (ternaryLen m)) :
    augmentedTraceCodeword m α p i =
      p.1 * (-1 : ZMod 3) ^ i.val +
        Algebra.trace (ZMod 3) E (p.2 * (α ^ delta3ModFourTwo m) ^ i.val) := by
  rfl

private lemma even_delta2Even_and_ternaryLen {m : ℕ} (hme : Even m) :
    Even (delta2Even m) ∧ Even (ternaryLen m) := by
  have h8 : 3 ^ m % 8 = 1 := by
    rcases hme with ⟨k, rfl⟩
    have h9 : ∀ r : ℕ, 9 ^ r % 8 = 1 := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [show k + k = 2 * k by omega, pow_mul, show (3 : ℕ) ^ 2 = 9 from rfl, h9]
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  rw [delta2Even_def, ternaryLen_def, Nat.even_iff, Nat.even_iff]
  omega

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (hmod : a % 2 = b % 2) :
    (-1 : ZMod 3) ^ a = (-1 : ZMod 3) ^ b := by
  have hpow : ∀ k : ℕ, (-1 : ZMod 3) ^ k = (-1 : ZMod 3) ^ (k % 2) := fun k ↦ by
    conv_lhs => rw [← Nat.mod_add_div k 2]
    rw [pow_add, pow_mul, show (-1 : ZMod 3) ^ 2 = 1 by decide, one_pow, mul_one]
  rw [hpow a, hpow b, hmod]

private lemma pow_alpha_delta1_eq_neg_one {m : ℕ} (hm : 0 < m) {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    α ^ delta1 m = -1 := by
  have hsq : (α ^ delta1 m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, two_mul_delta1, hα.pow_eq_one]
  have hne1 : α ^ delta1 m ≠ 1 :=
    hα.pow_ne_one_of_pos_of_lt (delta1_pos hm).ne' (delta1_lt_ternaryLen hm)
  exact (sq_eq_one_iff.mp hsq).resolve_left hne1

private lemma pow_delta3ModFourTwo_pow_delta2Even {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {E : Type*} [Field E] {α : E} (hα : IsPrimitiveRoot α (ternaryLen m)) :
    (α ^ delta3ModFourTwo m) ^ delta2Even m = -1 := by
  have hm : 0 < m := by omega
  have hme : Even m := Nat.even_iff.mpr (by omega)
  obtain ⟨s, hs_odd, _, hs_eq⟩ := exists_coprime_two_mul_eq_delta3ModFourTwo hm6 hmod
  rw [pow_alpha_delta3ModFourTwo_eq_pow_two_mul hm hα hs_eq]
  have h2d2 : 2 * delta2Even m = delta1 m := by
    have h4 := four_mul_delta2Even hme
    have h2 := two_mul_delta1 m
    omega
  have hmul : 2 * s * delta2Even m = delta1 m * s := by
    calc 2 * s * delta2Even m = (2 * delta2Even m) * s := by ring
      _ = delta1 m * s := by rw [h2d2]
  rw [← pow_mul, hmul, pow_mul, pow_alpha_delta1_eq_neg_one hm hα, hs_odd.neg_one_pow]

private def shiftDelta2Equiv {m : ℕ} [NeZero m] : Fin (ternaryLen m) ≃ Fin (ternaryLen m) :=
  let e : Fin (ternaryLen m) ≃ ZMod (ternaryLen m) :=
    { toFun := fun i ↦ (i.val : ZMod (ternaryLen m))
      invFun := fun x ↦ ⟨x.val, x.val_lt⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  e.trans ((Equiv.addRight (delta2Even m : ZMod (ternaryLen m))).trans e.symm)

private lemma shiftDelta2Equiv_val {m : ℕ} [NeZero m] (i : Fin (ternaryLen m)) :
    (shiftDelta2Equiv i).val = (i.val + delta2Even m) % ternaryLen m := by
  change ((i.val : ZMod (ternaryLen m)) + (delta2Even m : ZMod (ternaryLen m))).val = _
  rw [← Nat.cast_add, ZMod.val_natCast]

private lemma stdAddChar_add_neg_zmod_three {x : ZMod 3} (hx : x ≠ 0) :
    ZMod.stdAddChar x + ZMod.stdAddChar (-x) = -1 := by
  have hchar1 : (ZMod.stdAddChar (N := 3)) ≠ 1 := by
    simpa [AddChar.mulShift_one] using
      ZMod.isPrimitive_stdAddChar 3 (by decide : (1 : ZMod 3) ≠ 0)
  have hsum : ∑ z : ZMod 3, ZMod.stdAddChar z = 0 :=
    AddChar.sum_eq_zero_of_ne_one hchar1
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    AddChar.map_zero_eq_one] at hsum
  have h12 : ZMod.stdAddChar (1 : ZMod 3) + ZMod.stdAddChar (2 : ZMod 3) = -1 := by
    linear_combination hsum
  have hcases : x = 1 ∨ x = 2 := by decide +revert
  rcases hcases with rfl | rfl
  · simpa [show -(1 : ZMod 3) = 2 by decide] using h12
  · rw [show -(2 : ZMod 3) = 1 by decide, add_comm]
    exact h12

private lemma sum_stdAddChar_pair_zmod_three_of_ne_zero {a : ZMod 3} (ha : a ≠ 0) :
    ∑ y ∈ ({1, 2} : Finset (ZMod 3)), ZMod.stdAddChar (y * a) = -1 := by
  rw [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), one_mul,
    show (2 : ZMod 3) = -1 by decide, neg_one_mul]
  exact stdAddChar_add_neg_zmod_three ha

private lemma sum_units_traceAddChar_algebraMap_mul_sq {m : ℕ} (hme : Even m) {E : Type*}
    [Field E] [Fintype E] [DecidableEq E] [CharP E 3] [Algebra (ZMod 3) E]
    (hcard : Fintype.card E = 3 ^ m) {y : ZMod 3} (hy : y ≠ 0) (b : E) :
    ∑ u : Eˣ, FiniteField.traceAddChar 3 E ((algebraMap (ZMod 3) E y * b) * (u : E) ^ 2) =
      ∑ u : Eˣ, FiniteField.traceAddChar 3 E (b * (u : E) ^ 2) := by
  rcases isSquare_algebraMap_zmod_three_of_even hme hcard y with ⟨r, hr⟩
  have hy0 : algebraMap (ZMod 3) E y ≠ 0 := (map_ne_zero (algebraMap (ZMod 3) E)).mpr hy
  have hr0 : r ≠ 0 := fun h0 ↦ hy0 (by rw [hr, h0, mul_zero])
  let ur : Eˣ := Units.mk0 r hr0
  refine Fintype.sum_equiv (Equiv.mulLeft ur) _ _ fun u ↦ ?_
  congr 1
  have hval : ((Equiv.mulLeft ur u : Eˣ) : E) = r * (u : E) := rfl
  rw [hval, hr]
  ring

/-- Factored exponential-sum identity for augmented ternary trace codewords when $m \ge 6$ and
$m \equiv 2 \pmod 4$: averaging over the shift $i \mapsto i + \delta_2 \pmod n$ separates the
$(-1)^i$ sign from the quadratic trace exponential sum. -/
theorem sum_stdAddChar_augmentedTraceCodeword {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [CharP E 3] [Algebra (ZMod 3) E]
    (hcard : Fintype.card E = 3 ^ m) {α : E} (hα : IsPrimitiveRoot α (ternaryLen m))
    (a : ZMod 3) (b : E) :
    ∑ y ∈ ({1, 2} : Finset (ZMod 3)),
        ∑ i : Fin (ternaryLen m),
          ZMod.stdAddChar (y * augmentedTraceCodeword m α (a, b) i) =
      (∑ y ∈ ({1, 2} : Finset (ZMod 3)), ZMod.stdAddChar (y * a)) *
        (∑ u : Eˣ, FiniteField.traceAddChar 3 E (b * (u : E) ^ 2)) := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have hcard_n1 : Fintype.card E = ternaryLen m + 1 := by rw [hcard, ← ternaryLen_add_one m]
  obtain ⟨s, _, hs_cop, hs_eq⟩ := exists_coprime_two_mul_eq_delta3ModFourTwo hm6 hmod
  have hα_d3 : α ^ delta3ModFourTwo m = α ^ (2 * s) :=
    pow_alpha_delta3ModFourTwo_eq_pow_two_mul hm hα hs_eq
  let t : Fin (ternaryLen m) → ZMod 3 :=
    fun i ↦ Algebra.trace (ZMod 3) E (b * (α ^ delta3ModFourTwo m) ^ i.val)
  have ht_sum : ∀ y : ZMod 3, y ≠ 0 →
      ∑ i : Fin (ternaryLen m), ZMod.stdAddChar (y * t i) =
        ∑ u : Eˣ, FiniteField.traceAddChar 3 E (b * (u : E) ^ 2) := by
    intro y hy
    have hstep : ∑ i : Fin (ternaryLen m), ZMod.stdAddChar (y * t i) =
        ∑ i : Fin (ternaryLen m), FiniteField.traceAddChar 3 E
          ((algebraMap (ZMod 3) E y * b) * (α ^ (2 * s)) ^ i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [t]
      rw [hα_d3, stdAddChar_mul_trace_eq_traceAddChar E y, mul_assoc]
    rw [hstep, sum_fin_pow_two_mul_eq_sum_units_sq hcard_n1 hα hs_cop
      (fun x ↦ FiniteField.traceAddChar 3 E ((algebraMap (ZMod 3) E y * b) * x)),
      sum_units_traceAddChar_algebraMap_mul_sq hme hcard hy b]
  by_cases ha : a = 0
  · subst ha
    have hinner : ∀ y ∈ ({1, 2} : Finset (ZMod 3)),
        ∑ i : Fin (ternaryLen m),
            ZMod.stdAddChar (y * augmentedTraceCodeword m α (0, b) i) =
          ∑ u : Eˣ, FiniteField.traceAddChar 3 E (b * (u : E) ^ 2) := by
      intro y hy
      have hy0 : y ≠ 0 := by decide +revert
      rw [← ht_sum y hy0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [t]
    have hrhs : ∑ y ∈ ({1, 2} : Finset (ZMod 3)), ZMod.stdAddChar (y * (0 : ZMod 3)) = 2 := by
      rw [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), mul_zero, mul_zero,
        AddChar.map_zero_eq_one]
      norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const,
      show #({1, 2} : Finset (ZMod 3)) = 2 by decide, nsmul_eq_mul, Nat.cast_ofNat, hrhs]
  · obtain ⟨hev_d2, hev_n⟩ := even_delta2Even_and_ternaryLen hme
    have hβ_n : (α ^ delta3ModFourTwo m) ^ ternaryLen m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
    have hβ_d2 := pow_delta3ModFourTwo_pow_delta2Even hm6 hmod hα
    have ht_shift : ∀ i : Fin (ternaryLen m), t (shiftDelta2Equiv i) = -t i := by
      intro i
      dsimp only [t]
      rw [shiftDelta2Equiv_val]
      have hpow_mod : (α ^ delta3ModFourTwo m) ^ ((i.val + delta2Even m) % ternaryLen m) =
          (α ^ delta3ModFourTwo m) ^ (i.val + delta2Even m) := by
        conv_rhs => rw [← Nat.mod_add_div (i.val + delta2Even m) (ternaryLen m)]
        rw [pow_add, pow_mul, hβ_n, one_pow, mul_one]
      rw [hpow_mod, pow_add, hβ_d2, mul_neg, mul_one, mul_neg, map_neg]
    have hsign_shift : ∀ i : Fin (ternaryLen m),
        (-1 : ZMod 3) ^ (shiftDelta2Equiv i).val = (-1 : ZMod 3) ^ i.val := by
      intro i
      rw [shiftDelta2Equiv_val]
      apply neg_one_pow_eq_of_mod_two
      rcases even_iff_two_dvd.mp hev_n with ⟨kn, hkn⟩
      rcases even_iff_two_dvd.mp hev_d2 with ⟨kd, hkd⟩
      rw [Nat.mod_mod_of_dvd _ ⟨kn, hkn⟩, hkd]
      omega
    have hS1 : ∑ i : Fin (ternaryLen m),
        ZMod.stdAddChar ((1 : ZMod 3) * augmentedTraceCodeword m α (a, b) i) =
      ∑ i : Fin (ternaryLen m),
        ZMod.stdAddChar (a * (-1 : ZMod 3) ^ i.val) * ZMod.stdAddChar (-t i) := by
      rw [← Fintype.sum_equiv shiftDelta2Equiv
        (fun i ↦ ZMod.stdAddChar ((1 : ZMod 3) *
          augmentedTraceCodeword m α (a, b) (shiftDelta2Equiv i)))
        (fun i ↦ ZMod.stdAddChar ((1 : ZMod 3) * augmentedTraceCodeword m α (a, b) i))
        (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ZMod.stdAddChar ((1 : ZMod 3) *
        (a * (-1 : ZMod 3) ^ (shiftDelta2Equiv i).val + t (shiftDelta2Equiv i))) = _
      rw [one_mul, hsign_shift i, ht_shift i, AddChar.map_add_eq_mul]
    have hS2 : ∑ i : Fin (ternaryLen m),
        ZMod.stdAddChar ((2 : ZMod 3) * augmentedTraceCodeword m α (a, b) i) =
      ∑ i : Fin (ternaryLen m),
        ZMod.stdAddChar (-(a * (-1 : ZMod 3) ^ i.val)) * ZMod.stdAddChar (-t i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ZMod.stdAddChar ((2 : ZMod 3) * (a * (-1 : ZMod 3) ^ i.val + t i)) = _
      have h2 : (2 : ZMod 3) * (a * (-1 : ZMod 3) ^ i.val + t i) =
          -(a * (-1 : ZMod 3) ^ i.val) + -t i := by
        rw [show (2 : ZMod 3) = -1 by decide]
        ring
      rw [h2, AddChar.map_add_eq_mul]
    rw [Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), hS1, hS2, ← Finset.sum_add_distrib]
    have hcomb : ∑ x : Fin (ternaryLen m),
        (ZMod.stdAddChar (a * (-1 : ZMod 3) ^ x.val) * ZMod.stdAddChar (-t x) +
          ZMod.stdAddChar (-(a * (-1 : ZMod 3) ^ x.val)) * ZMod.stdAddChar (-t x)) =
      -∑ x : Fin (ternaryLen m), ZMod.stdAddChar ((2 : ZMod 3) * t x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_mul]
      have hx0 : a * (-1 : ZMod 3) ^ i.val ≠ 0 :=
        mul_ne_zero ha (pow_ne_zero _ (by decide : (-1 : ZMod 3) ≠ 0))
      rw [stdAddChar_add_neg_zmod_three hx0, neg_one_mul,
        show -t i = (2 : ZMod 3) * t i by rw [show (2 : ZMod 3) = -1 by decide]; ring]
    rw [hcomb, ht_sum 2 (by decide), sum_stdAddChar_pair_zmod_three_of_ne_zero ha, neg_one_mul]

/-- Exact Hamming weight formula for `augmentedTraceCodeword m α (a, b)` across all
$(a, b) \in \mathbb{F}_3 \times E$ when $m \ge 6$ and $m \equiv 2 \pmod 4$. -/
theorem hammingNorm_augmentedTraceCodeword {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 3) E]
    (hcard : Fintype.card E = 3 ^ m) {α : E} (hα : IsPrimitiveRoot α (ternaryLen m))
    (a : ZMod 3) (b : E) :
    hammingNorm (augmentedTraceCodeword m α (a, b)) =
      if b = 0 then
        if a = 0 then 0 else ternaryLen m
      else if a = 0 then
        if IsSquare b then 2 * (3 ^ m - 3 ^ (m / 2)) / 3
        else 2 * (3 ^ m + 3 ^ (m / 2)) / 3
      else
        if IsSquare b then (2 * 3 ^ m + 3 ^ (m / 2)) / 3 - 1
        else (2 * 3 ^ m - 3 ^ (m / 2)) / 3 - 1 := by
  have _ : CharP E 3 :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 3) E)) 3
  by_cases hb : b = 0
  · subst hb
    rw [ite_eq_left rfl]
    by_cases ha : a = 0
    · subst ha
      rw [ite_eq_left rfl]
      have hzero : augmentedTraceCodeword m α (0, 0) = 0 := by ext i; simp
      rw [hzero, hammingNorm_zero]
    · rw [ite_eq_right ha]
      have h3 := three_mul_hammingNorm_ternary (augmentedTraceCodeword m α (a, 0))
      rw [sum_stdAddChar_augmentedTraceCodeword hm6 hmod hcard hα a 0,
        sum_stdAddChar_pair_zmod_three_of_ne_zero ha] at h3
      have h0sum : ∑ u : Eˣ, FiniteField.traceAddChar 3 E ((0 : E) * (u : E) ^ 2) =
          (ternaryLen m : ℂ) := by
        simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_units, hcard, ← ternaryLen_add_one m, Nat.add_sub_cancel, nsmul_eq_mul,
          mul_one]
      rw [h0sum] at h3
      have h3' : (3 : ℂ) * (hammingNorm (augmentedTraceCodeword m α (a, 0)) : ℂ) =
          (3 : ℂ) * (ternaryLen m : ℂ) := by
        linear_combination h3
      exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h3')
  · rw [ite_eq_right hb]
    by_cases ha : a = 0
    · subst ha
      rw [ite_eq_left rfl]
      have heq : augmentedTraceCodeword m α (0, b) =
          TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta3ModFourTwo m)
            (Algebra.trace (ZMod 3) E) b := by
        ext i
        simp [TauCeti.cyclicEvalMap_apply]
      rw [heq]
      exact hammingNorm_cyclicEvalMap_delta3ModFourTwo hm6 hmod hcard hα hb
    · rw [ite_eq_right ha]
      have h3 := three_mul_hammingNorm_ternary (augmentedTraceCodeword m α (a, b))
      rw [sum_stdAddChar_augmentedTraceCodeword hm6 hmod hcard hα a b,
        sum_stdAddChar_pair_zmod_three_of_ne_zero ha,
        sum_traceAddChar_mul_sq_units hmod hcard hb] at h3
      have hn_cast : (ternaryLen m : ℂ) + 1 = (3 : ℂ) ^ m := by
        have := congrArg (Nat.cast (R := ℂ)) (ternaryLen_add_one m)
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using this
      have h3m_dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have h3h_dvd : 3 ∣ 3 ^ (m / 2) := dvd_pow_self 3 (by omega)
      have hlt : 3 ^ (m / 2) ≤ 3 ^ m :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show m / 2 ≤ m by omega)
      have h3_pos : 27 ≤ 3 ^ (m / 2) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show 3 ≤ m / 2 by omega)
      by_cases hsq : IsSquare b
      · rw [ite_eq_left hsq]
        have hη : quadraticCharC E b = 1 := by
          rw [quadraticCharC_apply, (quadraticChar_one_iff_isSquare hb).mpr hsq, Int.cast_one]
        rw [hη, one_mul] at h3
        set q := (2 * 3 ^ m + 3 ^ (m / 2)) / 3
        have h3q : 3 * q = 2 * 3 ^ m + 3 ^ (m / 2) :=
          Nat.mul_div_cancel' (dvd_add (dvd_mul_of_dvd_right h3m_dvd 2) h3h_dvd)
        have h3sub : 3 * (q - 1) + 3 = 2 * 3 ^ m + 3 ^ (m / 2) := by omega
        have hcast : (3 : ℂ) * ((q - 1 : ℕ) : ℂ) =
            2 * (ternaryLen m : ℂ) - (-1 * ((3 ^ (m / 2) : ℂ) - 1)) := by
          have hc := congrArg (Nat.cast (R := ℂ)) h3sub
          push_cast at hc
          linear_combination hc - 2 * hn_cast
        rw [← hcast] at h3
        exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h3)
      · rw [ite_eq_right hsq]
        have hη : quadraticCharC E b = -1 := by
          rw [quadraticCharC_apply, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
          norm_num
        rw [hη] at h3
        set q := (2 * 3 ^ m - 3 ^ (m / 2)) / 3
        have h3q : 3 * q = 2 * 3 ^ m - 3 ^ (m / 2) :=
          Nat.mul_div_cancel' (Nat.dvd_sub (dvd_mul_of_dvd_right h3m_dvd 2) h3h_dvd)
        have hq1 : 1 ≤ q :=
          Nat.le_of_mul_le_mul_left (by rw [h3q]; omega : 3 * 1 ≤ 3 * q) (by decide)
        have h3sub : 3 * (q - 1) + 3 + 3 ^ (m / 2) = 2 * 3 ^ m := by
          calc 3 * (q - 1) + 3 + 3 ^ (m / 2)
              = 3 * (q - 1 + 1) + 3 ^ (m / 2) := by ring
            _ = 3 * q + 3 ^ (m / 2) := by rw [Nat.sub_add_cancel hq1]
            _ = 2 * 3 ^ m := by rw [h3q]; omega
        have hcast : (3 : ℂ) * ((q - 1 : ℕ) : ℂ) =
            2 * (ternaryLen m : ℂ) - (-1 * (-1 * (3 ^ (m / 2) : ℂ) - 1)) := by
          have hc := congrArg (Nat.cast (R := ℂ)) h3sub
          push_cast at hc
          linear_combination hc - 2 * hn_cast
        rw [← hcast] at h3
        exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h3)

end RepairedDefiningSetAndWeights

/-! ### Five-Weight Augmented Trace BCH Code and Specialization at $m = 6$ -/

section MainTheoremAndExample

private lemma card_filter_eq_prod {α β : Type*} [Fintype α] [Fintype β]
    (R : α × β → Prop) (P : α → Prop) (Q : β → Prop)
    [DecidablePred R] [DecidablePred P] [DecidablePred Q]
    (hiff : ∀ a b, R (a, b) ↔ P a ∧ Q b) :
    #{p : α × β | R p} = #{a : α | P a} * #{b : β | Q b} := by
  have heq : Finset.univ.filter R = Finset.univ.filter P ×ˢ Finset.univ.filter Q := by
    ext ⟨a, b⟩
    simp [hiff a b]
  rw [heq, Finset.card_product]

private lemma six_weight_branch_iff {α β : Type*} [Zero α] [Zero β] [DecidableEq α] [DecidableEq β]
    (S : β → Prop) [DecidablePred S] {u₁ u₂ u₃ u₄ n : ℕ}
    (hord : 0 < u₁ ∧ u₁ < u₄ ∧ u₄ < u₃ ∧ u₃ < u₂ ∧ u₂ < n) (a : α) (b : β) :
    let wt := if b = 0 then (if a = 0 then 0 else n)
      else if a = 0 then (if S b then u₁ else u₂)
      else (if S b then u₃ else u₄)
    (wt = 0 ↔ a = 0 ∧ b = 0) ∧
      (wt = u₁ ↔ a = 0 ∧ (b ≠ 0 ∧ S b)) ∧
      (wt = u₄ ↔ a ≠ 0 ∧ (b ≠ 0 ∧ ¬ S b)) ∧
      (wt = u₃ ↔ a ≠ 0 ∧ (b ≠ 0 ∧ S b)) ∧
      (wt = u₂ ↔ a = 0 ∧ (b ≠ 0 ∧ ¬ S b)) ∧
      (wt = n ↔ a ≠ 0 ∧ b = 0) ∧
      (wt = 0 ∨ wt = u₁ ∨ wt = u₄ ∨ wt = u₃ ∨ wt = u₂ ∨ wt = n) ∧
      (¬ (b = 0 ∧ a = 0) → u₁ ≤ wt) := by
  dsimp only
  by_cases hb : b = 0 <;> by_cases ha : a = 0 <;> by_cases hs : S b <;>
    simp [hb, ha, hs] <;> omega

private lemma weightPolynomial_of_six_weights {n u₁ u₂ u₃ u₄ : ℕ}
    {C : Set (Fin n → ZMod 3)} {f₁ f₂ f₃ f₄ fn : ℕ}
    (hord : 0 < u₁ ∧ u₁ < u₄ ∧ u₄ < u₃ ∧ u₃ < u₂ ∧ u₂ < n)
    (hdist : ∀ w : ℕ, C.weightDistribution w =
      if w = 0 then 1
      else if w = u₁ then f₁
      else if w = u₄ then f₄
      else if w = u₃ then f₃
      else if w = u₂ then f₂
      else if w = n then fn
      else 0) :
    C.weightPolynomial =
      1 + Polynomial.monomial u₁ (f₁ : ℤ) +
        Polynomial.monomial u₄ (f₄ : ℤ) +
        Polynomial.monomial u₃ (f₃ : ℤ) +
        Polynomial.monomial u₂ (f₂ : ℤ) +
        Polynomial.monomial n (fn : ℤ) := by
  let S : Finset ℕ := {0, u₁, u₄, u₃, u₂, n}
  rw [weightPolynomial_eq_sum_of_support C S
    (fun w hw ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun w hw ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      rcases hw with ⟨hn0, hnu1, hnu4, hnu3, hnu2, hnun⟩
      rw [hdist w, ite_eq_right hn0, ite_eq_right hnu1, ite_eq_right hnu4,
        ite_eq_right hnu3, ite_eq_right hnu2, ite_eq_right hnun])]
  dsimp only [S]
  rw [Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega),
    Finset.sum_pair (by omega : u₂ ≠ n)]
  have hd0 : C.weightDistribution 0 = 1 := by rw [hdist 0, ite_eq_left rfl]
  have hdu1 : C.weightDistribution u₁ = f₁ := by
    rw [hdist u₁, ite_eq_right (by omega), ite_eq_left rfl]
  have hdu4 : C.weightDistribution u₄ = f₄ := by
    rw [hdist u₄, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hdu3 : C.weightDistribution u₃ = f₃ := by
    rw [hdist u₃, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
  have hdu2 : C.weightDistribution u₂ = f₂ := by
    rw [hdist u₂, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
  have hdun : C.weightDistribution n = fn := by
    rw [hdist n, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  rw [hd0, hdu1, hdu4, hdu3, hdu2, hdun, Nat.cast_one, Polynomial.monomial_zero_left, C_1]
  abel

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, $|E| = 3^m$, and a primitive $(3^m - 1)$-th root of
unity $\alpha \in E$, the cyclic code $C$ with defining set `definingSet4_3 m` equals the supremum
of $\mathcal{C}_{(3, 3^m - 1, 2\delta_1, -\delta_1)}$ and the $\alpha^{\delta_3}$ trace evaluation
code, is parameterized bijectively by `augmentedTraceCodeword m α`, and is a five-weight
$[3^m - 1, m + 1, \frac{2}{3}(3^m - 3^{m/2})]$ ternary code with nonzero weights
$\frac{2}{3}(3^m - 3^{m/2})$, $\frac{1}{3}(2 \cdot 3^m - 3^{m/2}) - 1$,
$\frac{1}{3}(2 \cdot 3^m + 3^{m/2}) - 1$, $\frac{2}{3}(3^m + 3^{m/2})$, and $3^m - 1$. -/
theorem theorem_4_3 {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen m)
      (genPolyOfDefiningSet (ZMod 3) α (definingSet4_3 m))
    let w₁ := 2 * (3 ^ m - 3 ^ (m / 2)) / 3
    let w₂ := 2 * (3 ^ m + 3 ^ (m / 2)) / 3
    let w₃ := (2 * 3 ^ m + 3 ^ (m / 2)) / 3 - 1
    let w₄ := (2 * 3 ^ m - 3 ^ (m / 2)) / 3 - 1
    C = bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ)) ⊔
        TauCeti.cyclicEvalCode (ternaryLen m) (α ^ delta3ModFourTwo m)
          (Algebra.trace (ZMod 3) E) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)) = Set.range (augmentedTraceCodeword m α) ∧
      Function.Injective (augmentedTraceCodeword m α) ∧
      Module.finrank (ZMod 3) C = m + 1 ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = w₁ ∧
      (∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
        if w = 0 then 1
        else if w = w₁ then (3 ^ m - 1) / 2
        else if w = w₄ then 3 ^ m - 1
        else if w = w₃ then 3 ^ m - 1
        else if w = w₂ then (3 ^ m - 1) / 2
        else if w = ternaryLen m then 2
        else 0) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial w₁ (((3 ^ m - 1) / 2 : ℕ) : ℤ) +
          Polynomial.monomial w₄ ((3 ^ m - 1 : ℕ) : ℤ) +
          Polynomial.monomial w₃ ((3 ^ m - 1 : ℕ) : ℤ) +
          Polynomial.monomial w₂ (((3 ^ m - 1) / 2 : ℕ) : ℤ) +
          Polynomial.monomial (ternaryLen m) 2 := by
  classical
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  have hcop3 := coprime_three_ternaryLen hm
  have hcop : (Fintype.card (ZMod 3)).Coprime (ternaryLen m) := by
    rw [ZMod.card 3]; exact hcop3
  have hd3_lt2 := delta3ModFourTwo_lt_delta2Even hm6 hmod
  have hd2_lt1 := delta2Even_lt_delta1 (by omega) hme
  have hd1_lt_n := delta1_lt_ternaryLen hm
  have hd3_lt_n : delta3ModFourTwo m < ternaryLen m := hd3_lt2.trans (hd2_lt1.trans hd1_lt_n)
  let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen m)
    (genPolyOfDefiningSet (ZMod 3) α (definingSet4_3 m))
  let w₁ := 2 * (3 ^ m - 3 ^ (m / 2)) / 3
  let w₂ := 2 * (3 ^ m + 3 ^ (m / 2)) / 3
  let w₃ := (2 * 3 ^ m + 3 ^ (m / 2)) / 3 - 1
  let w₄ := (2 * 3 ^ m - 3 ^ (m / 2)) / 3 - 1
  have hdisj_pos : Disjoint
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)))
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m))) := by
    rw [cyclotomicCoset_delta1 hm, Finset.disjoint_singleton_left]
    intro hmem
    have h1 := absCosetLeader_eq_of_mem hcop3 hmem
    rw [absCosetLeader_delta1 hm, absCosetLeader_delta3ModFourTwo hm6 hmod] at h1
    omega
  have hdisj_neg : Disjoint
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)))
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m)))) := by
    rw [cyclotomicCoset_delta1 hm, Finset.disjoint_singleton_left]
    intro hmem
    have h1 := absCosetLeader_eq_of_mem hcop3 hmem
    rw [absCosetLeader_delta1 hm, absCosetLeader_neg_delta3ModFourTwo hm6 hmod] at h1
    omega
  have hd1_eval : TauCeti.cyclicEvalCode (ternaryLen m)
      (α ^ ((delta1 m : ZMod (ternaryLen m)).val)) (Algebra.trace (ZMod 3) E) =
      bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ)) := by
    rw [cyclicEvalCode_trace_eq_genPolyOfDefiningSet_compl (ZMod 3) hcop hα
      (delta1 m : ZMod (ternaryLen m)),
      bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) (ternaryLen m) hα, ZMod.card 3, neg_natCast_delta1,
      cyclotomicCoset_delta1 hm, bchDefiningSet_theorem_4_4]
  have hC_sup : C = bchCode (ZMod 3) (ternaryLen m) α (2 * delta1 m) (-(delta1 m : ℤ)) ⊔
      TauCeti.cyclicEvalCode (ternaryLen m) (α ^ delta3ModFourTwo m)
        (Algebra.trace (ZMod 3) E) := by
    have hsup := cyclicEvalCode_trace_sup_eq_genPolyOfDefiningSet_compl (ZMod 3) hcop hα
      (γ₁ := (delta1 m : ZMod (ternaryLen m)))
      (γ₂ := (delta3ModFourTwo m : ZMod (ternaryLen m)))
      (by rw [ZMod.card 3]; exact hdisj_pos)
    rw [hd1_eval, ZMod.val_natCast_of_lt hd3_lt_n, ZMod.card 3, neg_natCast_delta1,
      ← definingSet4_3_def m] at hsup
    exact hsup.symm
  have hrange : (C : Set (Fin (ternaryLen m) → ZMod 3)) =
      Set.range (augmentedTraceCodeword m α) := by
    have h44 := (theorem_4_4 hm hα).2.2.1
    ext v
    rw [SetLike.mem_coe, hC_sup, Submodule.mem_sup, Set.mem_range]
    constructor
    · rintro ⟨u, hu, w, hw, rfl⟩
      rw [← SetLike.mem_coe, h44, Set.mem_range] at hu
      rcases hu with ⟨a, rfl⟩
      rcases TauCeti.mem_cyclicEvalCode_iff.mp hw with ⟨b, rfl⟩
      refine ⟨(a, b), ?_⟩
      ext i
      simp [TauCeti.cyclicEvalMap_apply]
    · rintro ⟨⟨a, b⟩, rfl⟩
      refine ⟨fun i ↦ a * (-1 : ZMod 3) ^ i.val, ?_,
        TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta3ModFourTwo m)
          (Algebra.trace (ZMod 3) E) b,
        TauCeti.cyclicEvalMap_mem_cyclicEvalCode _ _ _ b, ?_⟩
      · rw [← SetLike.mem_coe, h44]
        exact ⟨a, rfl⟩
      · ext i
        simp [TauCeti.cyclicEvalMap_apply]
  have hclosed : IsCosetClosed (ternaryLen m) (Fintype.card (ZMod 3)) (definingSet4_3 m) := by
    rw [definingSet4_3_def, ZMod.card 3]
    exact (isCosetClosed_univ _ _).sdiff hcop3
      ((isCosetClosed_cyclotomicCoset _).union (isCosetClosed_cyclotomicCoset _))
  have hm1_le_n : m + 1 ≤ ternaryLen m := by
    have h3k : ∀ k : ℕ, k + 3 ≤ 3 ^ (k + 1) := fun k ↦ by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    have hle := h3k (m - 1)
    rw [show m - 1 + 1 = m by omega, show m - 1 + 3 = m + 2 by omega] at hle
    rw [ternaryLen_def]
    omega
  have hdim : Module.finrank (ZMod 3) C = m + 1 := by
    dsimp [C]
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet (ZMod 3) hcop hα hclosed,
      definingSet4_3_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      Finset.card_union_of_disjoint hdisj_neg, card_cyclotomicCoset_delta1 hm,
      card_cyclotomicCoset_neg_delta3ModFourTwo hm6 hmod]
    omega
  have hinj : Function.Injective (augmentedTraceCodeword m α) := by
    let ψC : ZMod 3 × E → C :=
      fun p ↦ ⟨augmentedTraceCodeword m α p, by rw [← SetLike.mem_coe, hrange]; exact ⟨p, rfl⟩⟩
    have hsurj : Function.Surjective ψC := by
      rintro ⟨v, hv⟩
      rw [← SetLike.mem_coe, hrange] at hv
      rcases hv with ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    have _ : Fintype C := Fintype.ofFinite C
    have hcard_eq : Fintype.card (ZMod 3 × E) = Fintype.card C := by
      rw [Fintype.card_prod, ZMod.card 3, hcard, ← pow_succ',
        Module.card_eq_pow_finrank (K := ZMod 3) (V := C), ZMod.card 3, hdim, add_comm]
    have hbij : Function.Bijective ψC :=
      (Fintype.bijective_iff_surjective_and_card ψC).mpr ⟨hsurj, hcard_eq⟩
    intro p q hpq
    exact hbij.injective (Subtype.ext hpq)
  have hord : 0 < w₁ ∧ w₁ < w₄ ∧ w₄ < w₃ ∧ w₃ < w₂ ∧ w₂ < ternaryLen m := by
    have h3m_dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have h3h_dvd : 3 ∣ 3 ^ (m / 2) := dvd_pow_self 3 (by omega)
    have h27 : 27 ≤ 3 ^ (m / 2) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show 3 ≤ m / 2 by omega)
    have h3m_ge : 27 * 3 ^ (m / 2) ≤ 3 ^ m := by
      have hsq : 3 ^ m = 3 ^ (m / 2) * 3 ^ (m / 2) := by
        rw [← pow_add, show m / 2 + m / 2 = m by omega]
      rw [hsq]
      exact Nat.mul_le_mul_right _ h27
    have h3w1 : 3 * w₁ = 2 * (3 ^ m - 3 ^ (m / 2)) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right (Nat.dvd_sub h3m_dvd h3h_dvd) 2)
    have h3w2 : 3 * w₂ = 2 * (3 ^ m + 3 ^ (m / 2)) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right (dvd_add h3m_dvd h3h_dvd) 2)
    have h3q3 : 3 * ((2 * 3 ^ m + 3 ^ (m / 2)) / 3) = 2 * 3 ^ m + 3 ^ (m / 2) :=
      Nat.mul_div_cancel' (dvd_add (dvd_mul_of_dvd_right h3m_dvd 2) h3h_dvd)
    have h3q4 : 3 * ((2 * 3 ^ m - 3 ^ (m / 2)) / 3) = 2 * 3 ^ m - 3 ^ (m / 2) :=
      Nat.mul_div_cancel' (Nat.dvd_sub (dvd_mul_of_dvd_right h3m_dvd 2) h3h_dvd)
    have h3w3 : 3 * w₃ + 3 = 2 * 3 ^ m + 3 ^ (m / 2) := by dsimp [w₃]; omega
    have h3w4 : 3 * w₄ + 3 + 3 ^ (m / 2) = 2 * 3 ^ m := by dsimp [w₄]; omega
    have hn_def : ternaryLen m = 3 ^ m - 1 := ternaryLen_def m
    omega
  have hC_ne_bot : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hbot' : C = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hbot', finrank_bot] at hdim
    omega
  have hmin : (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = w₁ := by
    apply le_antisymm
    · let v1 := augmentedTraceCodeword m α (0, 1)
      have hv1_mem : v1 ∈ (C : Set (Fin (ternaryLen m) → ZMod 3)) := by
        rw [hrange]; exact ⟨(0, 1), rfl⟩
      have hv1_wt : hammingNorm v1 = w₁ := by
        have hw := hammingNorm_augmentedTraceCodeword hm6 hmod hcard hα 0 1
        simpa [v1, w₁, one_ne_zero, IsSquare.one] using hw
      have hv1_ne : v1 ≠ 0 := fun h0 ↦ by
        rw [h0, hammingNorm_zero] at hv1_wt
        exact hord.1.ne hv1_wt
      have hle := Set.hammingMinDist_le_hammingNorm
        (C := (C : Set (Fin (ternaryLen m) → ZMod 3))) C.zero_mem hv1_mem hv1_ne
      rwa [hv1_wt] at hle
    · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne_bot]
      intro x hxC hx0
      have hxC' : x ∈ (C : Set (Fin (ternaryLen m) → ZMod 3)) := hxC
      rw [hrange] at hxC'
      rcases hxC' with ⟨⟨a, b⟩, rfl⟩
      have hne00 : ¬ (b = 0 ∧ a = 0) := by
        rintro ⟨rfl, rfl⟩
        exact hx0 (by ext i; simp)
      rw [hammingNorm_augmentedTraceCodeword hm6 hmod hcard hα a b]
      exact (six_weight_branch_iff IsSquare hord a b).2.2.2.2.2.2.2 hne00
  have hcard_sq : #{b : E | b ≠ 0 ∧ IsSquare b} = (3 ^ m - 1) / 2 := by
    rw [← card_isSquare_units_eq_half hcard]
    refine Finset.card_bij (fun b hb ↦ Units.mk0 b (Finset.mem_filter.mp hb).2.1)
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u hu ↦ ⟨(u : E), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero,
        (Finset.mem_filter.mp hu).2⟩, Units.ext rfl⟩)
  have hcard_nsq : #{b : E | b ≠ 0 ∧ ¬ IsSquare b} = (3 ^ m - 1) / 2 := by
    rw [← card_not_isSquare_units_eq_half hcard]
    refine Finset.card_bij (fun b hb ↦ Units.mk0 b (Finset.mem_filter.mp hb).2.1)
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u hu ↦ ⟨(u : E), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero,
        (Finset.mem_filter.mp hu).2⟩, Units.ext rfl⟩)
  have hcard_b0 : #{b : E | b = 0} = 1 := by
    have hf : Finset.univ.filter (fun b : E ↦ b = 0) = {0} := by ext b; simp
    rw [hf, Finset.card_singleton]
  have hcard_a0 : #{a : ZMod 3 | a = 0} = 1 := by decide
  have hcard_ane : #{a : ZMod 3 | a ≠ 0} = 2 := by decide
  have htwo_half : 2 * ((3 ^ m - 1) / 2) = 3 ^ m - 1 := by
    rw [← delta1_def, two_mul_delta1, ternaryLen_def]
  have hdist : ∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
      if w = 0 then 1
      else if w = w₁ then (3 ^ m - 1) / 2
      else if w = w₄ then 3 ^ m - 1
      else if w = w₃ then 3 ^ m - 1
      else if w = w₂ then (3 ^ m - 1) / 2
      else if w = ternaryLen m then 2
      else 0 := by
    intro w
    rw [weightDistribution_eq_card_filter_of_range hinj hrange.symm w]
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left rfl,
        card_filter_eq_prod _ (fun a : ZMod 3 ↦ a = 0) (fun b : E ↦ b = 0) fun a b ↦ by
          rw [hammingNorm_augmentedTraceCodeword hm6 hmod hcard hα a b]
          exact (six_weight_branch_iff IsSquare hord a b).1,
        hcard_a0, hcard_b0, mul_one]
    · rw [ite_eq_right hw0]
      by_cases hww1 : w = w₁
      · subst hww1
        rw [ite_eq_left rfl,
          card_filter_eq_prod _ (fun a : ZMod 3 ↦ a = 0)
            (fun b : E ↦ b ≠ 0 ∧ IsSquare b) fun a b ↦ by
              rw [hammingNorm_augmentedTraceCodeword hm6 hmod hcard hα a b]
              exact (six_weight_branch_iff IsSquare hord a b).2.1,
          hcard_a0, hcard_sq, one_mul]
      · rw [ite_eq_right hww1]
        by_cases hww4 : w = w₄
        · subst hww4
          rw [ite_eq_left rfl,
            card_filter_eq_prod _ (fun a : ZMod 3 ↦ a ≠ 0)
              (fun b : E ↦ b ≠ 0 ∧ ¬ IsSquare b) fun a b ↦ by
                rw [hammingNorm_augmentedTraceCodeword hm6 hmod hcard hα a b]
                exact (six_weight_branch_iff IsSquare hord a b).2.2.1,
            hcard_ane, hcard_nsq, htwo_half]
        · rw [ite_eq_right hww4]
          by_cases hww3 : w = w₃
          · subst hww3
            rw [ite_eq_left rfl,
              card_filter_eq_prod _ (fun a : ZMod 3 ↦ a ≠ 0)
                (fun b : E ↦ b ≠ 0 ∧ IsSquare b) fun a b ↦ by
                  rw [hammingNorm_augmentedTraceCodeword hm6 hmod hcard hα a b]
                  exact (six_weight_branch_iff IsSquare hord a b).2.2.2.1,
              hcard_ane, hcard_sq, htwo_half]
          · rw [ite_eq_right hww3]
            by_cases hww2 : w = w₂
            · subst hww2
              rw [ite_eq_left rfl,
                card_filter_eq_prod _ (fun a : ZMod 3 ↦ a = 0)
                  (fun b : E ↦ b ≠ 0 ∧ ¬ IsSquare b) fun a b ↦ by
                    rw [hammingNorm_augmentedTraceCodeword hm6 hmod hcard hα a b]
                    exact (six_weight_branch_iff IsSquare hord a b).2.2.2.2.1,
                hcard_a0, hcard_nsq, one_mul]
            · rw [ite_eq_right hww2]
              by_cases hwwn : w = ternaryLen m
              · subst hwwn
                rw [ite_eq_left rfl,
                  card_filter_eq_prod _ (fun a : ZMod 3 ↦ a ≠ 0) (fun b : E ↦ b = 0) fun a b ↦ by
                    rw [hammingNorm_augmentedTraceCodeword hm6 hmod hcard hα a b]
                    exact (six_weight_branch_iff IsSquare hord a b).2.2.2.2.2.1,
                  hcard_ane, hcard_b0, mul_one]
              · rw [ite_eq_right hwwn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                rintro ⟨a, b⟩ _ heq
                rw [hammingNorm_augmentedTraceCodeword hm6 hmod hcard hα a b] at heq
                rcases (six_weight_branch_iff IsSquare hord a b).2.2.2.2.2.2.1 with
                  h0 | h1 | h4 | h3 | h2 | hn
                · exact hw0 (heq.symm.trans h0)
                · exact hww1 (heq.symm.trans h1)
                · exact hww4 (heq.symm.trans h4)
                · exact hww3 (heq.symm.trans h3)
                · exact hww2 (heq.symm.trans h2)
                · exact hwwn (heq.symm.trans hn)
  exact ⟨hC_sup, hrange, hinj, hdim, hmin, hdist, weightPolynomial_of_six_weights hord hdist⟩

/-- At $m = 6$ ($n = 3^6 - 1 = 728$), the cyclic code with defining set `definingSet4_3 6` has
parameters $[728, 7, 468]$ and weight enumerator
$1 + 364 z^{468} + 728 z^{476} + 728 z^{494} + 364 z^{504} + 2 z^{728}$. -/
theorem example_3 {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 3) E]
    (hcard : Fintype.card E = 3 ^ 6) {α : E} (hα : IsPrimitiveRoot α (ternaryLen 6)) :
    let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen 6)
      (genPolyOfDefiningSet (ZMod 3) α (definingSet4_3 6))
    ternaryLen 6 = 728 ∧
      Module.finrank (ZMod 3) C = 7 ∧
      (C : Set (Fin (ternaryLen 6) → ZMod 3)).hammingMinDist = 468 ∧
      (C : Set (Fin (ternaryLen 6) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial 468 364 + Polynomial.monomial 476 728 +
          Polynomial.monomial 494 728 + Polynomial.monomial 504 364 +
          Polynomial.monomial 728 2 := by
  obtain ⟨_, _, _, hdim, hmin, _, hpoly⟩ :=
    theorem_4_3 (m := 6) (by decide) (by decide) hcard hα
  have hlen : ternaryLen 6 = 728 := by rw [ternaryLen_def]; decide
  refine ⟨hlen, hdim, ?_, ?_⟩
  · simpa using hmin
  · conv at hpoly => rhs; rw [hlen]
    simpa using hpoly

/-- Non-vacuous finite-field witness at $m = 6$ ($n = 728$) for `definingSet4_3 6`. -/
theorem exists_example_3 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (α : E),
      Fintype.card E = 3 ^ 6 ∧ IsPrimitiveRoot α (ternaryLen 6) ∧
      ternaryLen 6 = 728 ∧
      Module.finrank (ZMod 3)
        (TauCeti.cyclicCodeOfGenPoly (ternaryLen 6)
          (genPolyOfDefiningSet (ZMod 3) α (definingSet4_3 6))) = 7 ∧
      (TauCeti.cyclicCodeOfGenPoly (ternaryLen 6)
        (genPolyOfDefiningSet (ZMod 3) α (definingSet4_3 6)) :
          Set (Fin (ternaryLen 6) → ZMod 3)).hammingMinDist = 468 ∧
      (TauCeti.cyclicCodeOfGenPoly (ternaryLen 6)
        (genPolyOfDefiningSet (ZMod 3) α (definingSet4_3 6)) :
          Set (Fin (ternaryLen 6) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial 468 364 + Polynomial.monomial 476 728 +
          Polynomial.monomial 494 728 + Polynomial.monomial 504 364 +
          Polynomial.monomial 728 2 := by
  obtain ⟨E, _, _, _, _, _, hcard, α, hα⟩ :=
    exists_field_card_three_pow_and_primitiveRoot 6 (by decide)
  obtain ⟨hlen, hdim, hmin, hpoly⟩ := example_3 hcard hα
  exact ⟨E, inferInstance, inferInstance, inferInstance, α, hcard, hα, hlen, hdim, hmin, hpoly⟩

end MainTheoremAndExample

end Papers.arxiv_2104_04193

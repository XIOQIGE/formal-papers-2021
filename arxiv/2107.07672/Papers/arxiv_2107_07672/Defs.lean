module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Andrii Riazanov,
   "Linear Programming Bounds for Almost-Balanced Binary Codes", arXiv:2107.07672 (v1),
   https://arxiv.org/abs/2107.07672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Krawtchouk.Binary
public import PaperLib.InformationTheory.Coding.BinaryMacWilliams
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.KrawtchoukPositivity
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Almost-Balanced Binary Codes, Krawtchouk Polynomials, and Delsarte's Linear Programs

This module formalizes Sections 1 and 2 of Venkatesan Guruswami and Andrii Riazanov,
*"Linear Programming Bounds for Almost-Balanced Binary Codes"* (`arXiv:2107.07672v1`):

1. **Almost-balanced and self-complementary binary codes (Section 1)**:
   - `IsAlmostBalancedCode` (specialized from `TauCeti.IsPrescribedDistCode`) and extremal
     cardinality `maxAlmostBalancedCodeCard n d` ($B(n, d)$).
   - Two-way correspondence between almost-balanced binary codes and self-complementary binary
     codes (`IsSelfComplementaryCode`), proving the exact factor-of-2 size relationship.
   - Base-2 binary entropy `binEntropyBase2`, Gilbert–Varshamov rate `gilbertVarshamovRate`,
     first MRRW rate `mrrwFirstRate`, and asymptotic almost-balanced rate
     `almostBalancedCodeRate` ($R^{\mathrm{bal}}(\delta)$).
2. **Real Krawtchouk polynomials and symmetries (Section 2)**:
   - Univariate real polynomial `krawtchoukPoly n s` extending `TauCeti.krawtchouk 2 n s x`
     with exact degree `s`, explicit low-degree formulas ($s = 0, 1, 2$), reflection parity around
     `n / 2` (Fact 1), degree reflection (Fact 2), MacWilliams reciprocity (Fact 3), binomial
     orthogonality, and three-term recurrence.
3. **Delsarte's primal and dual linear programs for almost-balanced codes (Section 2)**:
   - `IsAlmostBalancedLPPrimalFeasible` ($\mathcal{BP}$), `IsAlmostBalancedLPDualFeasible`
     ($\mathcal{BD}$), weak duality, optimal value `almostBalancedLPBound n d` ($B_{LP}(n, d)$),
     the coding bound $B(n, d) \le B_{LP}(n, d)$, and the asymptotic rate bound
     $R^{\mathrm{bal}}(\delta) \le R^{\mathrm{bal}}_{LP}(\delta)$.

## Main declarations

- `IsAlmostBalancedCode`, `maxAlmostBalancedCodeCard`, `IsSelfComplementaryCode`,
  `selfComplementaryUnion`, `card_and_dist_selfComplementaryUnion`,
  `exists_almostBalanced_of_selfComplementary`
- `binEntropyBase2`, `gilbertVarshamovRate`, `mrrwFirstRate`, `almostBalancedCodeRate`
- `krawtchoukPoly`, `eval_krawtchoukPoly_nat`, `natDegree_krawtchoukPoly`,
  `krawtchoukPoly_eval_sub`, `krawtchoukPoly_three_term`
- `IsAlmostBalancedLPPrimalFeasible`, `IsAlmostBalancedLPDualFeasible`, `dualPoly`,
  `almostBalancedLPBound`, `sum_le_eval_dualPoly_zero_of_feasible`,
  `maxAlmostBalancedCodeCard_le_almostBalancedLPBound`, `almostBalancedLPRate`,
  `almostBalancedCodeRate_le_almostBalancedLPRate`

## Source correspondence

- `main.tex` (`arXiv:2107.07672v1`):
  - Section 1 (lines 176–223): `IsAlmostBalancedCode`, `maxAlmostBalancedCodeCard`,
    `IsSelfComplementaryCode`, `almostBalancedCodeRate`.
  - Section 2, eqs. `\eqref{eq:def_K}`, `\eqref{eq:orthog}`: `krawtchoukPoly`,
    `sum_binom_mul_krawtchouk_eq`.
  - Facts `\ref{cor:parity}`, `\ref{cor:symmetry}`, `\ref{cor:reciprocity}`:
    `krawtchoukPoly_eval_sub`, `krawtchouk_two_sub_left_real`, `krawtchouk_two_reciprocity_real`.
  - LPs `\eqref{bal_PLP}`, `\eqref{bal_LP}` and $B(n, d) \le B_{LP}(n, d)$:
    `IsAlmostBalancedLPPrimalFeasible`, `IsAlmostBalancedLPDualFeasible`,
    `almostBalancedLPBound`, `maxAlmostBalancedCodeCard_le_almostBalancedLPBound`,
    `almostBalancedCodeRate_le_almostBalancedLPRate`.

## Formalization Notes

None in Sections 1–2.
-/

@[expose] public section

namespace Papers.arxiv_2107_07672

open Finset Filter Polynomial Set TauCeti
open scoped Topology

/-! ### 1. Almost-Balanced Codes, Self-Complementary Codes, and Asymptotic Rates -/

section CodesAndRates

/-- A finite binary code `C ⊆ ι → α` of block length `n = Fintype.card ι` is almost-balanced with
distance `d` if every pair of distinct codewords has Hamming distance in `[d, n - d]`. -/
def IsAlmostBalancedCode {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) (C : Finset (ι → α)) : Prop :=
  IsPrescribedDistCode (Set.Icc d (Fintype.card ι - d)) C

/-- Definitional expansion of `IsAlmostBalancedCode`. -/
theorem isAlmostBalancedCode_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) (C : Finset (ι → α)) :
    IsAlmostBalancedCode d C = IsPrescribedDistCode (Set.Icc d (Fintype.card ι - d)) C :=
  rfl

/-- Equivalence characterization of `IsAlmostBalancedCode`. -/
@[simp, grind =]
theorem isAlmostBalancedCode_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {d : ℕ} {C : Finset (ι → α)} :
    IsAlmostBalancedCode d C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        d ≤ hammingDist x y ∧ hammingDist x y ≤ Fintype.card ι - d := by
  simp [isAlmostBalancedCode_def, isPrescribedDistCode_iff]

/-- The maximum cardinality $B(n, d)$ of an almost-balanced binary code of block length `n` and
distance `d`. -/
noncomputable def maxAlmostBalancedCodeCard (n d : ℕ) : ℕ :=
  maxPrescribedDistCodeCard 2 n (Set.Icc d (n - d))

/-- Definitional expansion of `maxAlmostBalancedCodeCard`. -/
theorem maxAlmostBalancedCodeCard_def (n d : ℕ) :
    maxAlmostBalancedCodeCard n d = maxPrescribedDistCodeCard 2 n (Set.Icc d (n - d)) :=
  rfl

/-- `maxAlmostBalancedCodeCard n d` is at least `1` (witnessed by any singleton code). -/
theorem one_le_maxAlmostBalancedCodeCard (n d : ℕ) :
    1 ≤ maxAlmostBalancedCodeCard n d := by
  rw [maxAlmostBalancedCodeCard_def]
  have hsing := isPrescribedDistCode_singleton (Set.Icc d (n - d)) (0 : Fin n → Fin 2)
  simpa using hsing.card_le_maxPrescribedDistCodeCard_fin

/-- Every almost-balanced binary code `C ⊆ ι → α` with `|ι| = n` and `|α| = 2` has cardinality at
most `maxAlmostBalancedCodeCard n d`. -/
theorem IsAlmostBalancedCode.card_le_maxAlmostBalancedCodeCard {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] {n d : ℕ} {C : Finset (ι → α)}
    (hC : IsAlmostBalancedCode d C) (hn : Fintype.card ι = n) (hα : Fintype.card α = 2) :
    C.card ≤ maxAlmostBalancedCodeCard n d := by
  rw [maxAlmostBalancedCodeCard_def]
  have hC' : IsPrescribedDistCode (Set.Icc d (n - d)) C := by
    rwa [isAlmostBalancedCode_def, hn] at hC
  exact hC'.card_le_maxPrescribedDistCodeCard hn hα

/-- Attainment of `maxAlmostBalancedCodeCard n d` by an almost-balanced code in
`Fin n → Fin 2`. -/
theorem exists_isAlmostBalancedCode_card_eq (n d : ℕ) :
    ∃ C : Finset (Fin n → Fin 2),
      IsAlmostBalancedCode d C ∧ C.card = maxAlmostBalancedCodeCard n d := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_isPrescribedDistCode_card_eq_maxPrescribedDistCodeCard 2 n (Set.Icc d (n - d))
  refine ⟨C, ?_, hcard⟩
  simpa [isAlmostBalancedCode_def, Fintype.card_fin] using hC

/-- Bitwise complement `u ↦ u + 1` on binary words `ι → ZMod 2`. -/
def bitCompl {ι : Type*} (u : ι → ZMod 2) : ι → ZMod 2 :=
  fun i ↦ u i + 1

/-- Definitional expansion of `bitCompl`. -/
theorem bitCompl_def {ι : Type*} (u : ι → ZMod 2) :
    bitCompl u = fun i ↦ u i + 1 :=
  rfl

/-- `bitCompl` is an involution on `ι → ZMod 2`. -/
@[simp]
theorem bitCompl_bitCompl {ι : Type*} (u : ι → ZMod 2) :
    bitCompl (bitCompl u) = u := by
  have hz : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
  ext i
  exact hz (u i)

/-- The Hamming distance between any binary word `u` and its bitwise complement `bitCompl u`
equals the block length `Fintype.card ι`. -/
@[simp]
theorem hammingDist_bitCompl_self {ι : Type*} [Fintype ι] (u : ι → ZMod 2) :
    hammingDist u (bitCompl u) = Fintype.card ι := by
  rw [hammingDist]
  have hfilt : (Finset.univ.filter fun i : ι ↦ u i ≠ bitCompl u i) = Finset.univ := by
    ext i
    simp [bitCompl]
  rw [hfilt, Finset.card_univ]

/-- Complementing one argument replaces Hamming distance `Δ(u, v)` by `n - Δ(u, v)`. -/
theorem hammingDist_bitCompl_right {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingDist u (bitCompl v) = Fintype.card ι - hammingDist u v := by
  classical
  have hz : ∀ a b : ZMod 2, (a ≠ b + 1) ↔ a = b := by decide
  rw [hammingDist, hammingDist]
  have hcomp :
      (Finset.univ.filter fun i : ι ↦ u i ≠ bitCompl v i) =
        Finset.univ \ (Finset.univ.filter fun i : ι ↦ u i ≠ v i) := by
    ext i
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ne_eq, not_not, bitCompl]
    exact hz (u i) (v i)
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

/-- Complementing both arguments preserves Hamming distance. -/
@[simp]
theorem hammingDist_bitCompl_bitCompl {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingDist (bitCompl u) (bitCompl v) = hammingDist u v := by
  rw [hammingDist_bitCompl_right, hammingDist_comm (bitCompl u) v,
    hammingDist_bitCompl_right, hammingDist_comm v u]
  exact Nat.sub_sub_self hammingDist_le_card_fintype

/-- A binary code `C ⊆ ι → ZMod 2` is self-complementary if `u ∈ C` implies `bitCompl u ∈ C`. -/
def IsSelfComplementaryCode {ι : Type*} (C : Finset (ι → ZMod 2)) : Prop :=
  ∀ u ∈ C, bitCompl u ∈ C

/-- Definitional expansion of `IsSelfComplementaryCode`. -/
theorem isSelfComplementaryCode_def {ι : Type*} (C : Finset (ι → ZMod 2)) :
    IsSelfComplementaryCode C = (∀ u ∈ C, bitCompl u ∈ C) :=
  rfl

/-- Equivalence characterization of `IsSelfComplementaryCode`. -/
@[simp, grind =]
theorem isSelfComplementaryCode_iff {ι : Type*} {C : Finset (ι → ZMod 2)} :
    IsSelfComplementaryCode C ↔ ∀ u ∈ C, bitCompl u ∈ C :=
  Iff.rfl

/-- The self-complementary extension `C' = C ∪ bitCompl '' C` of a binary code `C`. -/
noncomputable def selfComplementaryUnion {ι : Type*} (C : Finset (ι → ZMod 2)) :
    Finset (ι → ZMod 2) := by
  classical
  exact C ∪ C.image bitCompl

/-- Definitional expansion of `selfComplementaryUnion`. -/
theorem selfComplementaryUnion_def {ι : Type*} [DecidableEq (ι → ZMod 2)]
    (C : Finset (ι → ZMod 2)) :
    selfComplementaryUnion C = C ∪ C.image bitCompl := by
  ext u
  unfold selfComplementaryUnion
  simp

/-- `selfComplementaryUnion C` is always self-complementary. -/
theorem isSelfComplementaryCode_selfComplementaryUnion {ι : Type*}
    (C : Finset (ι → ZMod 2)) :
    IsSelfComplementaryCode (selfComplementaryUnion C) := by
  classical
  intro u hu
  rw [selfComplementaryUnion_def, Finset.mem_union, Finset.mem_image] at hu ⊢
  rcases hu with huC | ⟨v, hv, rfl⟩
  · exact Or.inr ⟨u, huC, rfl⟩
  · rw [bitCompl_bitCompl]
    exact Or.inl hv

/-- **Section 1 two-way correspondence (forward direction)**: for `1 ≤ d ≤ Fintype.card ι`,
if `C` is an almost-balanced binary code of distance `d`, then `selfComplementaryUnion C` is a
self-complementary code of minimum distance `d` and cardinality `2 * C.card`. -/
theorem card_and_dist_selfComplementaryUnion {ι : Type*} [Fintype ι]
    {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ Fintype.card ι) {C : Finset (ι → ZMod 2)}
    (hC : IsAlmostBalancedCode d C) :
    (selfComplementaryUnion C).card = 2 * C.card ∧
      IsPrescribedDistCode (Set.Ici d) (selfComplementaryUnion C) := by
  classical
  have hdisj : Disjoint C (C.image bitCompl) := by
    rw [Finset.disjoint_left]
    intro u huC huImg
    rcases Finset.mem_image.mp huImg with ⟨v, hvC, rfl⟩
    by_cases huv : bitCompl v = v
    · have h0 : hammingDist v (bitCompl v) = 0 := by rw [huv, hammingDist_self]
      rw [hammingDist_bitCompl_self] at h0
      omega
    · have hbound := (isAlmostBalancedCode_iff.mp hC (bitCompl v) huC v hvC huv).2
      rw [hammingDist_comm, hammingDist_bitCompl_self] at hbound
      omega
  have hinj : Function.Injective (bitCompl : (ι → ZMod 2) → (ι → ZMod 2)) :=
    Function.Involutive.injective bitCompl_bitCompl
  have hcard : (selfComplementaryUnion C).card = 2 * C.card := by
    rw [selfComplementaryUnion_def, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective C hinj, two_mul]
  refine ⟨hcard, ?_⟩
  intro x hx y hy hxy
  rw [Set.mem_Ici]
  rw [selfComplementaryUnion_def, Finset.mem_union, Finset.mem_image] at hx hy
  rcases hx with hxC | ⟨u, huC, rfl⟩ <;> rcases hy with hyC | ⟨v, hvC, rfl⟩
  · exact (isAlmostBalancedCode_iff.mp hC x hxC y hyC hxy).1
  · by_cases hxv : x = v
    · subst hxv
      rw [hammingDist_bitCompl_self]
      exact hdn
    · rw [hammingDist_bitCompl_right]
      have h2 := (isAlmostBalancedCode_iff.mp hC x hxC v hvC hxv).2
      omega
  · by_cases huy : u = y
    · subst huy
      rw [hammingDist_comm, hammingDist_bitCompl_self]
      exact hdn
    · rw [hammingDist_comm, hammingDist_bitCompl_right]
      have h2 := (isAlmostBalancedCode_iff.mp hC y hyC u huC (Ne.symm huy)).2
      omega
  · have huv : u ≠ v := fun h ↦ hxy (congrArg bitCompl h)
    rw [hammingDist_bitCompl_bitCompl]
    exact (isAlmostBalancedCode_iff.mp hC u huC v hvC huv).1

/-- **Section 1 two-way correspondence (reverse direction)**: for `1 ≤ Fintype.card ι`, every
self-complementary binary code `C'` of minimum distance `d` contains an almost-balanced subcode
`C ⊆ C'` of distance `d` with `2 * C.card = C'.card`. -/
theorem exists_almostBalanced_of_selfComplementary {ι : Type*} [Fintype ι]
    (hι : 1 ≤ Fintype.card ι) {d : ℕ} {C' : Finset (ι → ZMod 2)}
    (hsc : IsSelfComplementaryCode C') (hdist : IsPrescribedDistCode (Set.Ici d) C') :
    ∃ C : Finset (ι → ZMod 2),
      C ⊆ C' ∧ IsAlmostBalancedCode d C ∧ 2 * C.card = C'.card := by
  classical
  have hne_compl : ∀ u : ι → ZMod 2, u ≠ bitCompl u := by
    intro u h
    have h0 : hammingDist u (bitCompl u) = 0 := by rw [← h, hammingDist_self]
    rw [hammingDist_bitCompl_self] at h0
    omega
  let r : (ι → ZMod 2) → (ι → ZMod 2) → Prop :=
    fun u v ↦ u = v ∨ u = bitCompl v
  have hr_eqv : Equivalence r := by
    refine ⟨fun u ↦ Or.inl rfl, fun {u v} h ↦ ?_, fun {u v w} h1 h2 ↦ ?_⟩
    · rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (bitCompl_bitCompl _).symm
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (bitCompl_bitCompl _)
  let s : Setoid (ι → ZMod 2) := ⟨r, hr_eqv⟩
  let Q : Finset (Quotient s) := C'.image (Quotient.mk s)
  let C : Finset (ι → ZMod 2) := Q.image Quotient.out
  have hC_sub : C ⊆ C' := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk s u)) with heq | heq
    · rwa [heq]
    · rw [heq]
      exact hsc u hu
  have hpart : ∀ q ∈ Q, (C'.filter fun u ↦ Quotient.mk s u = q).card = 2 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
    have hset :
        (C'.filter fun v ↦ Quotient.mk s v = Quotient.mk s u) = {u, bitCompl u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hrel⟩
        exact Quotient.exact hrel
      · rintro (rfl | rfl)
        · exact ⟨hu, rfl⟩
        · exact ⟨hsc u hu, Quotient.sound (Or.inr rfl)⟩
    rw [hset, Finset.card_pair (hne_compl u)]
  have hcard_C' : C'.card = 2 * Q.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk s) (s := C') (t := Q)
      (fun u hu ↦ Finset.mem_image_of_mem _ hu)
    rw [hfib, Finset.sum_congr rfl hpart, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_C : C.card = Q.card :=
    Finset.card_image_of_injective Q Quotient.out_injective
  refine ⟨C, hC_sub, ?_, by omega⟩
  rw [isAlmostBalancedCode_iff]
  intro x hx y hy hxy
  have hq_ne : Quotient.mk s x ≠ Quotient.mk s y := by
    intro hq
    have hrel : r x y := Quotient.exact hq
    rcases hrel with rfl | rfl
    · exact hxy rfl
    · rcases Finset.mem_image.mp hx with ⟨qx, _, hqx⟩
      rcases Finset.mem_image.mp hy with ⟨qy, _, hqy⟩
      have hq_eq : Quotient.mk s qx.out = Quotient.mk s qy.out := by
        rw [hqx, hqy]
        exact hq
      rw [Quotient.out_eq qx, Quotient.out_eq qy] at hq_eq
      rw [← hqx, ← hqy, hq_eq] at hxy
      exact hxy rfl
  refine ⟨hdist x (hC_sub hx) y (hC_sub hy) hxy, ?_⟩
  have hdist_compl := hdist x (hC_sub hx) (bitCompl y) (hsc y (hC_sub hy)) (by
    intro h
    exact hq_ne (Quotient.sound (Or.inr h)))
  rw [Set.mem_Ici, hammingDist_bitCompl_right] at hdist_compl
  have hlen := hammingDist_le_card_fintype (x := x) (y := y)
  omega

/-- **Section 1 size-versus-distance translation (upper bound)**: for `1 ≤ n = Fintype.card ι`,
every self-complementary binary code `C' ⊆ ι → ZMod 2` of minimum distance `d` has cardinality at
most `2 * maxAlmostBalancedCodeCard n d` (`main.tex:196`). -/
theorem IsSelfComplementaryCode.card_le_two_mul_maxAlmostBalancedCodeCard {ι : Type*} [Fintype ι]
    {n d : ℕ} (hn : 1 ≤ n) (hcard_ι : Fintype.card ι = n) {C' : Finset (ι → ZMod 2)}
    (hsc : IsSelfComplementaryCode C') (hdist : IsPrescribedDistCode (Set.Ici d) C') :
    C'.card ≤ 2 * maxAlmostBalancedCodeCard n d := by
  obtain ⟨C, _, hC, h2C⟩ :=
    exists_almostBalanced_of_selfComplementary (hcard_ι ▸ hn) hsc hdist
  have hle := hC.card_le_maxAlmostBalancedCodeCard hcard_ι (ZMod.card 2)
  omega

/-- **Section 1 size-versus-distance translation (attainment)**: for `1 ≤ d ≤ n`, there exists a
self-complementary binary code `C' ⊆ Fin n → ZMod 2` of minimum distance `d` and cardinality
`2 * maxAlmostBalancedCodeCard n d` (`main.tex:196`). -/
theorem exists_isSelfComplementaryCode_card_eq_two_mul {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ∃ C' : Finset (Fin n → ZMod 2),
      IsSelfComplementaryCode C' ∧ IsPrescribedDistCode (Set.Ici d) C' ∧
        C'.card = 2 * maxAlmostBalancedCodeCard n d := by
  obtain ⟨C, hC, hcard⟩ := exists_isAlmostBalancedCode_card_eq n d
  let e : Fin 2 ≃ ZMod 2 := ZMod.finEquiv 2
  let liftWord : (Fin n → Fin 2) → (Fin n → ZMod 2) := fun x i ↦ e (x i)
  have hlift_inj : Function.Injective liftWord :=
    fun x y hxy ↦ funext fun i ↦ e.injective (congrFun hxy i)
  let C_z : Finset (Fin n → ZMod 2) := C.image liftWord
  have hC_z_card : C_z.card = C.card := Finset.card_image_of_injective C hlift_inj
  have hC_z : IsAlmostBalancedCode d C_z := by
    rw [isAlmostBalancedCode_iff] at hC ⊢
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    have hne₀ : x₀ ≠ y₀ := fun h ↦ hxy (congrArg liftWord h)
    have hdist_eq : hammingDist (liftWord x₀) (liftWord y₀) = hammingDist x₀ y₀ := by
      simp only [hammingDist, liftWord, ne_eq, e.injective.eq_iff]
    rw [hdist_eq]
    exact hC x₀ hx₀ y₀ hy₀ hne₀
  obtain ⟨h2card, hdist'⟩ :=
    card_and_dist_selfComplementaryUnion hd (by simpa using hdn) hC_z
  exact ⟨selfComplementaryUnion C_z, isSelfComplementaryCode_selfComplementaryUnion C_z,
    hdist', by omega⟩

/-- Base-2 binary entropy function
$H(\delta) = -\delta \log_2 \delta - (1 - \delta) \log_2(1 - \delta)$. -/
noncomputable def binEntropyBase2 (δ : ℝ) : ℝ :=
  Real.qaryEntropyBase 2 δ

/-- Definitional expansion of `binEntropyBase2`. -/
theorem binEntropyBase2_def (δ : ℝ) :
    binEntropyBase2 δ = Real.qaryEntropyBase 2 δ :=
  rfl

/-- Expression of `binEntropyBase2` in terms of `Real.binEntropy`. -/
theorem binEntropyBase2_eq_binEntropy_div_log_two (δ : ℝ) :
    binEntropyBase2 δ = Real.binEntropy δ / Real.log 2 := by
  rw [binEntropyBase2_def, Real.qaryEntropyBase_def, Real.qaryEntropy_two]
  norm_num

/-- Gilbert–Varshamov lower bound $R_{GV}(\delta) = 1 - H(\delta)$. -/
noncomputable def gilbertVarshamovRate (δ : ℝ) : ℝ :=
  1 - binEntropyBase2 δ

/-- Definitional expansion of `gilbertVarshamovRate`. -/
theorem gilbertVarshamovRate_def (δ : ℝ) :
    gilbertVarshamovRate δ = 1 - binEntropyBase2 δ :=
  rfl

/-- First MRRW upper bound
$R_{MRRW}(\delta) = H\left(\frac{1}{2} - \sqrt{\delta(1 - \delta)}\right)$. -/
noncomputable def mrrwFirstRate (δ : ℝ) : ℝ :=
  binEntropyBase2 (1 / 2 - Real.sqrt (δ * (1 - δ)))

/-- Definitional expansion of `mrrwFirstRate`. -/
theorem mrrwFirstRate_def (δ : ℝ) :
    mrrwFirstRate δ = binEntropyBase2 (1 / 2 - Real.sqrt (δ * (1 - δ))) :=
  rfl

/-- Asymptotic rate
$R^{\mathrm{bal}}(\delta) = \limsup_{n \to \infty} \frac{\log_2 B(n, \lfloor \delta n \rfloor)}{n}$
of almost-balanced binary codes of relative distance `δ`. -/
noncomputable def almostBalancedCodeRate (δ : ℝ) : ℝ :=
  limsup (fun n : ℕ ↦ Real.logb 2 (maxAlmostBalancedCodeCard n ⌊δ * n⌋₊ : ℝ) / n) atTop

/-- Definitional expansion of `almostBalancedCodeRate`. -/
theorem almostBalancedCodeRate_def (δ : ℝ) :
    almostBalancedCodeRate δ =
      limsup (fun n : ℕ ↦ Real.logb 2 (maxAlmostBalancedCodeCard n ⌊δ * n⌋₊ : ℝ) / n) atTop :=
  rfl

end CodesAndRates

/-! ### 2. Real Krawtchouk Polynomials and Symmetries (Section 2) -/

section KrawtchoukPolynomials

/-- The falling-factorial binomial polynomial
$\binom{X}{j} = \frac{1}{j!} \prod_{i=0}^{j-1}(X - i)$ in `ℝ[X]`. -/
noncomputable def choosePoly (j : ℕ) : ℝ[X] :=
  C ((j.factorial : ℝ)⁻¹) * descPochhammer ℝ j

/-- Definitional expansion of `choosePoly`. -/
theorem choosePoly_def (j : ℕ) :
    choosePoly j = C ((j.factorial : ℝ)⁻¹) * descPochhammer ℝ j :=
  rfl

/-- Evaluation of `choosePoly j` at a natural number `m` equals `(m.choose j : ℝ)`. -/
@[simp]
theorem eval_choosePoly_nat (j m : ℕ) :
    (choosePoly j).eval (m : ℝ) = (m.choose j : ℝ) := by
  rw [choosePoly_def, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
  have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp [hfac]

/-- `choosePoly j` has natural degree `j`. -/
@[simp]
theorem natDegree_choosePoly (j : ℕ) : (choosePoly j).natDegree = j := by
  rw [choosePoly_def, natDegree_C_mul (by positivity)]
  exact descPochhammer_natDegree ℝ j

/-- Leading coefficient of `choosePoly j` is `(j.factorial : ℝ)⁻¹`. -/
@[simp]
theorem leadingCoeff_choosePoly (j : ℕ) :
    (choosePoly j).leadingCoeff = (j.factorial : ℝ)⁻¹ := by
  rw [leadingCoeff, natDegree_choosePoly, choosePoly_def, coeff_C_mul]
  have hlc := (monic_descPochhammer (R := ℝ) j).coeff_natDegree
  rw [descPochhammer_natDegree] at hlc
  rw [hlc, mul_one]

/-- The binary Krawtchouk polynomial
$K_s(x) = \sum_{j=0}^s (-1)^j \binom{x}{j} \binom{n - x}{s - j}$
as a univariate polynomial in `ℝ[X]`. -/
noncomputable def krawtchoukPoly (n s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (s + 1),
    C ((-1 : ℝ) ^ j) * choosePoly j * (choosePoly (s - j)).comp (C (n : ℝ) - X)

/-- Definitional expansion of `krawtchoukPoly`. -/
theorem krawtchoukPoly_def (n s : ℕ) :
    krawtchoukPoly n s =
      ∑ j ∈ Finset.range (s + 1),
        C ((-1 : ℝ) ^ j) * choosePoly j * (choosePoly (s - j)).comp (C (n : ℝ) - X) :=
  rfl

/-- At integer points `x ≤ n`, `(krawtchoukPoly n s).eval x` coincides with
`(TauCeti.krawtchouk 2 n s x : ℝ)`. -/
@[simp]
theorem eval_krawtchoukPoly_nat (n s : ℕ) {x : ℕ} (hx : x ≤ n) :
    (krawtchoukPoly n s).eval (x : ℝ) = (TauCeti.krawtchouk 2 n s x : ℝ) := by
  rw [krawtchoukPoly_def, krawtchouk_def]
  change (Polynomial.evalRingHom (x : ℝ))
      (∑ j ∈ Finset.range (s + 1),
        C ((-1 : ℝ) ^ j) * choosePoly j * (choosePoly (s - j)).comp (C (n : ℝ) - X)) = _
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Polynomial.coe_evalRingHom]
  rw [eval_mul, eval_mul, eval_C, eval_choosePoly_nat, eval_comp, eval_sub, eval_C, eval_X,
    ← Nat.cast_sub hx, eval_choosePoly_nat, one_pow, mul_one]

/-- Degree-0 Krawtchouk polynomial is `1`. -/
@[simp]
theorem krawtchoukPoly_zero (n : ℕ) : krawtchoukPoly n 0 = 1 := by
  simp [krawtchoukPoly_def, choosePoly_def]

/-- Degree-1 Krawtchouk polynomial is `n - 2X`. -/
theorem krawtchoukPoly_one (n : ℕ) : krawtchoukPoly n 1 = C (n : ℝ) - 2 * X := by
  rw [krawtchoukPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, choosePoly_def, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, map_one, one_mul, descPochhammer_zero, descPochhammer_one, pow_zero,
    pow_one, one_comp, X_comp, map_neg]
  ring

/-- Helper: two polynomials in `ℝ[X]` of degree `≤ n` that agree on `0, 1, …, n` are equal. -/
theorem eq_of_natDegree_le_of_eval_nat_eq {n : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (heq : ∀ i ∈ Finset.range (n + 1), P.eval (i : ℝ) = Q.eval (i : ℝ)) :
    P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).natDegree ≤ n := (natDegree_sub_le P Q).trans (max_le hP hQ)
  have hroots : ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ)).card ≤ (P - Q).natDegree := by
    refine Polynomial.card_le_degree_of_subset_roots (p := P - Q) ?_
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_val.mp hx) with ⟨i, hi, rfl⟩
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, eval_sub, heq i hi, sub_self]
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hroots
  omega

/-- Each term in `krawtchoukPoly n s` has coefficient at `X^s` equal to
`(-1)^s * (s.choose j) / s!`. -/
private lemma coeff_krawtchoukPoly_self (n s : ℕ) :
    (krawtchoukPoly n s).coeff s = (-2 : ℝ) ^ s / (s.factorial : ℝ) := by
  rw [krawtchoukPoly_def, finsetSum_coeff]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (s + 1)) :
      (C ((-1 : ℝ) ^ j) * choosePoly j * (choosePoly (s - j)).comp (C (n : ℝ) - X)).coeff s =
        (-1 : ℝ) ^ s * (s.choose j : ℝ) / (s.factorial : ℝ) := by
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdeg1 : (C ((-1 : ℝ) ^ j) * choosePoly j).natDegree ≤ j :=
      (natDegree_C_mul_le _ _).trans (natDegree_choosePoly j).le
    have hlin : (C (n : ℝ) - X).natDegree = 1 := by
      have : C (n : ℝ) - X = -X + C (n : ℝ) := by ring
      rw [this, natDegree_add_C, natDegree_neg, natDegree_X]
    have hdeg2 : ((choosePoly (s - j)).comp (C (n : ℝ) - X)).natDegree ≤ s - j := by
      rw [natDegree_comp, natDegree_choosePoly, hlin, mul_one]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single j]
    · rw [coeff_C_mul]
      dsimp only
      have hlc := leadingCoeff_choosePoly j
      rw [leadingCoeff, natDegree_choosePoly] at hlc
      rw [hlc]
      have hcomp_coeff :
          ((choosePoly (s - j)).comp (C (n : ℝ) - X)).coeff (s - j) =
            ((s - j).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (s - j) := by
        have hc := coeff_comp_degree_mul_degree (p := choosePoly (s - j)) (q := C (n : ℝ) - X)
          (by rw [hlin]; exact one_ne_zero)
        rw [hlin, mul_one, natDegree_choosePoly] at hc
        rw [hc, leadingCoeff_choosePoly]
        have hlc : (C (n : ℝ) - X).leadingCoeff = -1 := by
          rw [leadingCoeff, hlin, coeff_sub, coeff_C, coeff_X]
          simp
        rw [hlc]
      rw [hcomp_coeff]
      have hfac_id : (s.choose j : ℝ) * (j.factorial : ℝ) * ((s - j).factorial : ℝ) =
          (s.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjs
      have hneg_pow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (s - j) = (-1 : ℝ) ^ s := by
        rw [← pow_add, Nat.add_sub_of_le hjs]
      have hs_fac : (s.factorial : ℝ) ≠ 0 := by positivity
      have hj_fac : (j.factorial : ℝ) ≠ 0 := by positivity
      have hsj_fac : ((s - j).factorial : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hs_fac]
      calc
        (-1 : ℝ) ^ j * (j.factorial : ℝ)⁻¹ * (((s - j).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (s - j)) *
            (s.factorial : ℝ)
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (s - j)) *
              ((s.choose j : ℝ) * (j.factorial : ℝ) * ((s - j).factorial : ℝ)) *
              ((j.factorial : ℝ)⁻¹ * ((s - j).factorial : ℝ)⁻¹) := by rw [hfac_id]; ring
        _ = (-1 : ℝ) ^ s * (s.choose j : ℝ) *
              ((j.factorial : ℝ) * (j.factorial : ℝ)⁻¹) *
              (((s - j).factorial : ℝ) * ((s - j).factorial : ℝ)⁻¹) := by rw [hneg_pow]; ring
        _ = (-1 : ℝ) ^ s * (s.choose j : ℝ) := by
              rw [mul_inv_cancel₀ hj_fac, mul_inv_cancel₀ hsj_fac, mul_one, mul_one]
    · intro k _ hkj
      by_cases hjk : j < k
      · rw [coeff_eq_zero_of_natDegree_lt (hdeg1.trans_lt hjk), zero_mul]
      · have hsk : s - j < s - k := by omega
        rw [coeff_eq_zero_of_natDegree_lt (hdeg2.trans_lt hsk), mul_zero]
    · intro hj_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjs)) hj_not
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum]
  have hbin : ∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ) = (2 : ℝ) ^ s := by
    exact_mod_cast Nat.sum_range_choose s
  rw [hbin, ← mul_pow]
  ring

/-- `krawtchoukPoly n s` has natural degree `s` for all `n, s : ℕ`. -/
@[simp]
theorem natDegree_krawtchoukPoly (n s : ℕ) : (krawtchoukPoly n s).natDegree = s := by
  have hle : (krawtchoukPoly n s).natDegree ≤ s := by
    rw [krawtchoukPoly_def]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le s, fun j hj ↦ ?_⟩
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (C ((-1 : ℝ) ^ j) * choosePoly j).natDegree ≤ j :=
      (natDegree_C_mul_le _ _).trans (natDegree_choosePoly j).le
    have hlin : (C (n : ℝ) - X).natDegree = 1 := by
      have : C (n : ℝ) - X = -X + C (n : ℝ) := by ring
      rw [this, natDegree_add_C, natDegree_neg, natDegree_X]
    have h2 : ((choosePoly (s - j)).comp (C (n : ℝ) - X)).natDegree ≤ s - j := by
      rw [natDegree_comp, natDegree_choosePoly, hlin, mul_one]
    exact (natDegree_mul_le).trans (by omega)
  have hge : s ≤ (krawtchoukPoly n s).natDegree := by
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_krawtchoukPoly_self]
    positivity
  omega

/-- Leading coefficient of `krawtchoukPoly n s` is `(-2)^s / s!`. -/
theorem leadingCoeff_krawtchoukPoly (n s : ℕ) :
    (krawtchoukPoly n s).leadingCoeff = (-2 : ℝ) ^ s / (s.factorial : ℝ) := by
  rw [leadingCoeff, natDegree_krawtchoukPoly, coeff_krawtchoukPoly_self]

/-- Degree-2 Krawtchouk polynomial is `2 X^2 - 2 n X + \binom{n}{2}`. -/
theorem krawtchoukPoly_two (n : ℕ) :
    krawtchoukPoly n 2 =
      C 2 * X ^ 2 - C (2 * (n : ℝ)) * X + C ((n.choose 2 : ℝ)) := by
  rw [krawtchoukPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, choosePoly_def,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, map_one, one_mul, descPochhammer_zero, descPochhammer_succ_right,
    one_comp, X_comp, mul_comp, sub_comp, natCast_comp, C_comp]
  have hn2 : (n.choose 2 : ℝ) = (2 : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h2 := congrArg (Int.cast (R := ℝ)) (TauCeti.two_mul_krawtchouk_two_two (n := n) (j := 0)
      (Nat.zero_le n))
    rw [Krawtchouk.tauCeti_two_eval_zero] at h2
    push_cast at h2
    linarith
  have hc2 : C (1 / 2 : ℝ) * 2 = 1 := by
    rw [← map_ofNat (C : ℝ →+* ℝ[X]), ← map_mul]
    norm_num
  rw [hn2]
  simp only [pow_zero, pow_one, sq, map_neg, map_one, map_ofNat, map_mul, map_sub, Nat.cast_zero]
  ring_nf
  rw [mul_right_comm (C (1 / 2 : ℝ)) (X ^ 2) 2,
    show C (1 / 2 : ℝ) * C (n : ℝ) * X * 2 = (C (1 / 2 : ℝ) * 2) * C (n : ℝ) * X by ring, hc2]
  ring

/-- **Fact 1 (reflection parity)**: for `s ≤ n` and every `x : ℝ`,
$K_s(n - x) = (-1)^s K_s(x)$. -/
theorem krawtchoukPoly_eval_sub {n s : ℕ} (hs : s ≤ n) (x : ℝ) :
    (krawtchoukPoly n s).eval ((n : ℝ) - x) = (-1 : ℝ) ^ s * (krawtchoukPoly n s).eval x := by
  have hpoly :
      (krawtchoukPoly n s).comp (C (n : ℝ) - X) = C ((-1 : ℝ) ^ s) * krawtchoukPoly n s := by
    refine eq_of_natDegree_le_of_eval_nat_eq (n := n) ?_ ?_ fun i hi ↦ ?_
    · rw [natDegree_comp, natDegree_krawtchoukPoly]
      have hlin : (C (n : ℝ) - X).natDegree = 1 := by
        have : C (n : ℝ) - X = -X + C (n : ℝ) := by ring
        rw [this, natDegree_add_C, natDegree_neg, natDegree_X]
      rw [hlin, mul_one]; exact hs
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_krawtchoukPoly n s).le.trans hs)
    · have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [eval_comp, eval_sub, eval_C, eval_X, ← Nat.cast_sub hin,
        eval_krawtchoukPoly_nat n s (Nat.sub_le n i), eval_mul, eval_C,
        eval_krawtchoukPoly_nat n s hin]
      exact_mod_cast Krawtchouk.tauCeti_two_sub_right hin
  have hev := congrArg (fun P : ℝ[X] ↦ P.eval x) hpoly
  simpa [eval_comp, eval_sub, eval_C, eval_X, eval_mul] using hev

/-- **Fact 1 (even/odd form around `n / 2`)**: for `s ≤ n` and `y : ℝ`,
$K_s(n/2 - y) = (-1)^s K_s(n/2 + y)$. -/
theorem krawtchoukPoly_parity_half {n s : ℕ} (hs : s ≤ n) (y : ℝ) :
    (krawtchoukPoly n s).eval ((n : ℝ) / 2 - y) =
      (-1 : ℝ) ^ s * (krawtchoukPoly n s).eval ((n : ℝ) / 2 + y) := by
  have h := krawtchoukPoly_eval_sub hs ((n : ℝ) / 2 + y)
  rwa [show (n : ℝ) - ((n : ℝ) / 2 + y) = (n : ℝ) / 2 - y by ring] at h

/-- **Fact 2 (degree reflection)**: for `s, i ≤ n`,
$K_{n - s}(i) = (-1)^i K_s(i)$. -/
theorem krawtchouk_two_sub_left_real {n s i : ℕ} (hs : s ≤ n) (hi : i ≤ n) :
    (TauCeti.krawtchouk 2 n (n - s) i : ℝ) =
      (-1 : ℝ) ^ i * (TauCeti.krawtchouk 2 n s i : ℝ) := by
  exact_mod_cast Krawtchouk.tauCeti_two_sub_left hs hi

/-- **Fact 3 (MacWilliams reciprocity)**: for `s, i ≤ n`,
$\binom{n}{s} K_i(s) = \binom{n}{i} K_s(i)$. -/
theorem krawtchouk_two_reciprocity_real {n s i : ℕ} (hs : s ≤ n) (hi : i ≤ n) :
    (n.choose s : ℝ) * (TauCeti.krawtchouk 2 n i s : ℝ) =
      (n.choose i : ℝ) * (TauCeti.krawtchouk 2 n s i : ℝ) := by
  exact_mod_cast (Krawtchouk.tauCeti_two_reciprocity hs hi).symm

/-- Discrete orthogonality of binary Krawtchouk polynomials (eq. `\eqref{eq:orthog}`):
for `s, t ≤ n`, $\sum_{j=0}^n \frac{\binom{n}{j}}{2^n} K_s(j) K_t(j) = \delta_{st} \binom{n}{s}$. -/
theorem sum_binom_mul_krawtchouk_eq {n s t : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    (∑ j ∈ Finset.range (n + 1),
      ((n.choose j : ℝ) / (2 : ℝ) ^ n) *
        (TauCeti.krawtchouk 2 n s j : ℝ) * (TauCeti.krawtchouk 2 n t j : ℝ)) =
      if s = t then (n.choose s : ℝ) else 0 := by
  have hZ := Krawtchouk.tauCeti_two_orthogonality hs ht
  have hR :
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (TauCeti.krawtchouk 2 n s j : ℝ) *
          (TauCeti.krawtchouk 2 n t j : ℝ)) =
      if s = t then (2 : ℝ) ^ n * (n.choose s : ℝ) else 0 := by
    have hc := congrArg (Int.cast (R := ℝ)) hZ
    push_cast at hc
    by_cases hst : s = t
    · simp only [hst, ↓reduceIte] at hc ⊢; exact hc
    · simp only [hst, ↓reduceIte] at hc ⊢; exact hc
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  calc
    ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) / (2 : ℝ) ^ n) *
          (TauCeti.krawtchouk 2 n s j : ℝ) * (TauCeti.krawtchouk 2 n t j : ℝ)
      = (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (TauCeti.krawtchouk 2 n s j : ℝ) *
            (TauCeti.krawtchouk 2 n t j : ℝ)) / (2 : ℝ) ^ n := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (if s = t then (2 : ℝ) ^ n * (n.choose s : ℝ) else 0) / (2 : ℝ) ^ n := by rw [hR]
    _ = if s = t then (n.choose s : ℝ) else 0 := by
          split_ifs <;> simp [h2]

/-- Three-term polynomial recurrence for `krawtchoukPoly`: for `1 ≤ q < n`,
$(q + 1) K_{q+1}(X) = (n - 2X) K_q(X) - (n - q + 1) K_{q-1}(X)$. -/
theorem krawtchoukPoly_three_term {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q < n) :
    C ((q : ℝ) + 1) * krawtchoukPoly n (q + 1) =
      (C (n : ℝ) - 2 * X) * krawtchoukPoly n q -
        C ((n : ℝ) - (q : ℝ) + 1) * krawtchoukPoly n (q - 1) := by
  refine eq_of_natDegree_le_of_eval_nat_eq (n := n) ?_ ?_ fun i hi ↦ ?_
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_krawtchoukPoly n (q + 1)).le.trans (by omega))
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have hlin : (C (n : ℝ) - 2 * X).natDegree ≤ 1 := by
        have : C (n : ℝ) - 2 * X = C (-2 : ℝ) * X + C (n : ℝ) := by
          simp only [map_neg, map_ofNat]
          ring
        rw [this, natDegree_add_C]
        exact (natDegree_C_mul_le _ _).trans (by simp)
      exact natDegree_mul_le.trans (by rw [natDegree_krawtchoukPoly]; omega)
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_krawtchoukPoly n (q - 1)).le.trans (by omega))
  · have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_ofNat,
      eval_krawtchoukPoly_nat n (q + 1) hin, eval_krawtchoukPoly_nat n q hin,
      eval_krawtchoukPoly_nat n (q - 1) hin]
    have hZ := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_three_term hin hq1)
    push_cast at hZ
    exact hZ

end KrawtchoukPolynomials

/-! ### 3. Delsarte's Linear Programs for Almost-Balanced Codes (Section 2) -/

section AlmostBalancedLP

/-- Feasibility predicate for Delsarte's primal linear program `(\mathcal{BP})` for
almost-balanced binary codes of block length `n` and distance `d`. -/
def IsAlmostBalancedLPPrimalFeasible (n d : ℕ) (a : Fin (n + 1) → ℝ) : Prop :=
  a 0 = 1 ∧
    (∀ i : Fin (n + 1), 1 ≤ i.1 → i.1 ≤ d - 1 → a i = 0) ∧
    (∀ i : Fin (n + 1), n - d < i.1 → a i = 0) ∧
    (∀ i : Fin (n + 1), 0 ≤ a i) ∧
    (∀ s : Fin (n + 1), 0 ≤ ∑ k : Fin (n + 1), a k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ))

/-- Definitional expansion of `IsAlmostBalancedLPPrimalFeasible`. -/
theorem isAlmostBalancedLPPrimalFeasible_def (n d : ℕ) (a : Fin (n + 1) → ℝ) :
    IsAlmostBalancedLPPrimalFeasible n d a =
      (a 0 = 1 ∧
        (∀ i : Fin (n + 1), 1 ≤ i.1 → i.1 ≤ d - 1 → a i = 0) ∧
        (∀ i : Fin (n + 1), n - d < i.1 → a i = 0) ∧
        (∀ i : Fin (n + 1), 0 ≤ a i) ∧
        (∀ s : Fin (n + 1), 0 ≤ ∑ k : Fin (n + 1), a k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ))) :=
  rfl

/-- Equivalence characterization of `IsAlmostBalancedLPPrimalFeasible`. -/
@[simp, grind =]
theorem isAlmostBalancedLPPrimalFeasible_iff {n d : ℕ} {a : Fin (n + 1) → ℝ} :
    IsAlmostBalancedLPPrimalFeasible n d a ↔
      a 0 = 1 ∧
        (∀ i : Fin (n + 1), 1 ≤ i.1 → i.1 ≤ d - 1 → a i = 0) ∧
        (∀ i : Fin (n + 1), n - d < i.1 → a i = 0) ∧
        (∀ i : Fin (n + 1), 0 ≤ a i) ∧
        (∀ s : Fin (n + 1), 0 ≤ ∑ k : Fin (n + 1), a k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ)) :=
  Iff.rfl

/-- Feasibility predicate for Delsarte's dual linear program `(\mathcal{BD})` for
almost-balanced binary codes of block length `n` and distance `d`. -/
def IsAlmostBalancedLPDualFeasible (n d : ℕ) (β : Fin (n + 1) → ℝ) : Prop :=
  β 0 = 1 ∧
    (∀ i : Fin (n + 1), 0 ≤ β i) ∧
    (∀ u : Fin (n + 1), d ≤ u.1 → u.1 ≤ n - d →
      ∑ k : Fin (n + 1), β k * (TauCeti.krawtchouk 2 n k.1 u.1 : ℝ) ≤ 0)

/-- Definitional expansion of `IsAlmostBalancedLPDualFeasible`. -/
theorem isAlmostBalancedLPDualFeasible_def (n d : ℕ) (β : Fin (n + 1) → ℝ) :
    IsAlmostBalancedLPDualFeasible n d β =
      (β 0 = 1 ∧
        (∀ i : Fin (n + 1), 0 ≤ β i) ∧
        (∀ u : Fin (n + 1), d ≤ u.1 → u.1 ≤ n - d →
          ∑ k : Fin (n + 1), β k * (TauCeti.krawtchouk 2 n k.1 u.1 : ℝ) ≤ 0)) :=
  rfl

/-- Equivalence characterization of `IsAlmostBalancedLPDualFeasible`. -/
@[simp, grind =]
theorem isAlmostBalancedLPDualFeasible_iff {n d : ℕ} {β : Fin (n + 1) → ℝ} :
    IsAlmostBalancedLPDualFeasible n d β ↔
      β 0 = 1 ∧
        (∀ i : Fin (n + 1), 0 ≤ β i) ∧
        (∀ u : Fin (n + 1), d ≤ u.1 → u.1 ≤ n - d →
          ∑ k : Fin (n + 1), β k * (TauCeti.krawtchouk 2 n k.1 u.1 : ℝ) ≤ 0) :=
  Iff.rfl

/-- The dual polynomial $\boldsymbol{\beta}(x) = \sum_{k=0}^n \beta_k K_k(x)$ associated to
dual coefficients `β : Fin (n + 1) → ℝ`. -/
noncomputable def dualPoly (n : ℕ) (β : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (n + 1), C (β k) * krawtchoukPoly n k.1

/-- Definitional expansion of `dualPoly`. -/
theorem dualPoly_def (n : ℕ) (β : Fin (n + 1) → ℝ) :
    dualPoly n β = ∑ k : Fin (n + 1), C (β k) * krawtchoukPoly n k.1 :=
  rfl

/-- Evaluation of `dualPoly n β` at an integer `u ≤ n`. -/
@[simp]
theorem eval_dualPoly_nat (n : ℕ) (β : Fin (n + 1) → ℝ) {u : ℕ} (hu : u ≤ n) :
    (dualPoly n β).eval (u : ℝ) =
      ∑ k : Fin (n + 1), β k * (TauCeti.krawtchouk 2 n k.1 u : ℝ) := by
  rw [dualPoly_def]
  change (Polynomial.evalRingHom (u : ℝ)) (∑ k : Fin (n + 1), C (β k) * krawtchoukPoly n k.1) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (C (β k) * krawtchoukPoly n k.1).eval (u : ℝ) =
    β k * (TauCeti.krawtchouk 2 n k.1 u : ℝ)
  rw [eval_mul, eval_C, eval_krawtchoukPoly_nat n k.1 hu]

/-- Evaluation of `dualPoly n β` at `0`:
$\boldsymbol{\beta}(0) = \sum_{k=0}^n \beta_k \binom{n}{k}$. -/
@[simp]
theorem eval_dualPoly_zero (n : ℕ) (β : Fin (n + 1) → ℝ) :
    (dualPoly n β).eval 0 = ∑ k : Fin (n + 1), β k * (n.choose k.1 : ℝ) := by
  have h := eval_dualPoly_nat n β (Nat.zero_le n)
  simp only [Nat.cast_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_eval_zero n k.1)
  push_cast at hk0
  rw [hk0]

/-- Weak duality between `(\mathcal{BP})` and `(\mathcal{BD})`: for every primal feasible `a` and
dual feasible `β`, $\sum_{k=0}^n a_k \le \boldsymbol{\beta}(0)$. -/
theorem sum_le_eval_dualPoly_zero_of_feasible {n d : ℕ}
    {a β : Fin (n + 1) → ℝ}
    (ha : IsAlmostBalancedLPPrimalFeasible n d a)
    (hβ : IsAlmostBalancedLPDualFeasible n d β) :
    ∑ k : Fin (n + 1), a k ≤ (dualPoly n β).eval 0 := by
  obtain ⟨ha0, halo, hahi, ha_nn, ha_mac⟩ := isAlmostBalancedLPPrimalFeasible_iff.mp ha
  obtain ⟨hβ0, hβ_nn, hβ_le⟩ := isAlmostBalancedLPDualFeasible_iff.mp hβ
  have h1 :
      ∑ k : Fin (n + 1), a k ≤
        ∑ s : Fin (n + 1), β s * ∑ k : Fin (n + 1), a k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ) := by
    have h0 := Finset.single_le_sum
      (f := fun s : Fin (n + 1) ↦
        β s * ∑ k : Fin (n + 1), a k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ))
      (fun s _ ↦ mul_nonneg (hβ_nn s) (ha_mac s)) (Finset.mem_univ (0 : Fin (n + 1)))
    simpa [hβ0, krawtchouk_zero] using h0
  have hswap :
      (∑ s : Fin (n + 1), β s * ∑ k : Fin (n + 1), a k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ)) =
        ∑ k : Fin (n + 1), a k * ∑ s : Fin (n + 1), β s * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have h2 :
      (∑ k : Fin (n + 1), a k * ∑ s : Fin (n + 1), β s * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ)) ≤
        a 0 * ∑ s : Fin (n + 1), β s * (TauCeti.krawtchouk 2 n s.1 0 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    have hrest :
        ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
          a k * ∑ s : Fin (n + 1), β s * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ) ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hk_pos : 1 ≤ k.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
      by_cases hlo : k.1 ≤ d - 1
      · rw [halo k hk_pos hlo, zero_mul]
      · by_cases hhi : n - d < k.1
        · rw [hahi k hhi, zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos (ha_nn k) (hβ_le k (by omega) (by omega))
    simp only [Fin.val_zero]
    linarith
  have heval0 :
      a 0 * ∑ s : Fin (n + 1), β s * (TauCeti.krawtchouk 2 n s.1 0 : ℝ) =
        (dualPoly n β).eval 0 := by
    rw [ha0, one_mul, eval_dualPoly_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs0 := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_eval_zero n s.1)
    push_cast at hs0
    rw [hs0]
  linarith

/-- Any primal feasible vector for `(\mathcal{BP})` is also feasible for the standard min-distance
Hamming LP `TauCeti.IsHammingLPFeasible 2 n d`. -/
theorem IsAlmostBalancedLPPrimalFeasible.toIsHammingLPFeasible {n d : ℕ}
    {a : Fin (n + 1) → ℝ} (ha : IsAlmostBalancedLPPrimalFeasible n d a) :
    IsHammingLPFeasible 2 n d a := by
  obtain ⟨ha0, halo, _, ha_nn, ha_mac⟩ := isAlmostBalancedLPPrimalFeasible_iff.mp ha
  exact ⟨ha0, fun i hi1 hid ↦ halo i hi1 (by omega), ha_nn, ha_mac⟩

/-- The indicator vector `(1, 0, …, 0)` is always primal feasible for `(\mathcal{BP})`. -/
theorem isAlmostBalancedLPPrimalFeasible_single_zero (n d : ℕ) :
    IsAlmostBalancedLPPrimalFeasible n d (fun i : Fin (n + 1) ↦ if i = 0 then (1 : ℝ) else 0) := by
  refine ⟨by simp, fun i hi _ ↦ by simp [Fin.ext_iff, show i.1 ≠ 0 by omega],
    fun i hi ↦ by simp [Fin.ext_iff, show i.1 ≠ 0 by omega],
    fun i ↦ by dsimp; split_ifs <;> norm_num, fun s ↦ ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fin.val_zero]
  have hs0 := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_eval_zero n s.1)
  push_cast at hs0
  rw [hs0]
  positivity

/-- The optimal value $B_{LP}(n, d)$ of Delsarte's primal LP `(\mathcal{BP})` for almost-balanced
binary codes of block length `n` and distance `d`. -/
noncomputable def almostBalancedLPBound (n d : ℕ) : ℝ :=
  sSup ((fun a : Fin (n + 1) → ℝ ↦ ∑ k, a k) '' {a | IsAlmostBalancedLPPrimalFeasible n d a})

/-- Definitional expansion of `almostBalancedLPBound`. -/
theorem almostBalancedLPBound_def (n d : ℕ) :
    almostBalancedLPBound n d =
      sSup ((fun a : Fin (n + 1) → ℝ ↦ ∑ k, a k) ''
        {a | IsAlmostBalancedLPPrimalFeasible n d a}) :=
  rfl

/-- Every primal feasible vector `a` has objective value at most `almostBalancedLPBound n d`. -/
theorem le_almostBalancedLPBound_of_primalFeasible {n d : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : IsAlmostBalancedLPPrimalFeasible n d a) :
    ∑ k : Fin (n + 1), a k ≤ almostBalancedLPBound n d := by
  rw [almostBalancedLPBound_def]
  refine le_csSup ⟨(2 : ℝ) ^ n, ?_⟩ ⟨a, ha, rfl⟩
  rintro _ ⟨a', ha', rfl⟩
  exact sum_le_pow_of_isHammingLPFeasible ha'.toIsHammingLPFeasible

/-- Every dual feasible vector `β` provides an upper bound
`almostBalancedLPBound n d ≤ (dualPoly n β).eval 0`. -/
theorem almostBalancedLPBound_le_of_dualFeasible {n d : ℕ} {β : Fin (n + 1) → ℝ}
    (hβ : IsAlmostBalancedLPDualFeasible n d β) :
    almostBalancedLPBound n d ≤ (dualPoly n β).eval 0 := by
  rw [almostBalancedLPBound_def]
  refine csSup_le ⟨1, fun i : Fin (n + 1) ↦ if i = 0 then (1 : ℝ) else 0,
    isAlmostBalancedLPPrimalFeasible_single_zero n d, by simp⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact sum_le_eval_dualPoly_zero_of_feasible ha hβ

/-- Simultaneous primal-dual optimality certificate: if `a` is primal feasible, `β` is dual
feasible, and `∑ k, a k = (dualPoly n β).eval 0`, then `almostBalancedLPBound n d = ∑ k, a k`. -/
theorem almostBalancedLPBound_eq_of_primal_dual_eq {n d : ℕ}
    {a β : Fin (n + 1) → ℝ}
    (ha : IsAlmostBalancedLPPrimalFeasible n d a)
    (hβ : IsAlmostBalancedLPDualFeasible n d β)
    (heq : ∑ k : Fin (n + 1), a k = (dualPoly n β).eval 0) :
    almostBalancedLPBound n d = ∑ k : Fin (n + 1), a k :=
  le_antisymm (heq ▸ almostBalancedLPBound_le_of_dualFeasible hβ)
    (le_almostBalancedLPBound_of_primalFeasible ha)

/-- `almostBalancedLPBound n d ≥ 1` for all `n, d : ℕ`. -/
theorem one_le_almostBalancedLPBound (n d : ℕ) :
    1 ≤ almostBalancedLPBound n d := by
  have h := le_almostBalancedLPBound_of_primalFeasible
    (isAlmostBalancedLPPrimalFeasible_single_zero n d)
  simpa using h

/-- **Delsarte LP upper bound on almost-balanced codes (Section 2)**:
$B(n, d) \le B_{LP}(n, d)$. -/
theorem maxAlmostBalancedCodeCard_le_almostBalancedLPBound (n d : ℕ) :
    (maxAlmostBalancedCodeCard n d : ℝ) ≤ almostBalancedLPBound n d := by
  obtain ⟨C, hC, hcard⟩ := exists_isAlmostBalancedCode_card_eq n d
  have hC_pos : 0 < C.card := by
    rw [hcard]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_maxAlmostBalancedCodeCard n d)
  have hC_real : (0 : ℝ) < C.card := by exact_mod_cast hC_pos
  let a : Fin (n + 1) → ℝ := fun k ↦ (codeDistCount C k.1 : ℝ) / C.card
  have ha : IsAlmostBalancedLPPrimalFeasible n d a := by
    refine ⟨?_, fun i hi1 hid ↦ ?_, fun i hhi ↦ ?_, fun i ↦ by dsimp [a]; positivity, fun s ↦ ?_⟩
    · simp [a, codeDistCount_zero, hC_real.ne']
    · have h0 : codeDistCount C i.1 = 0 := by
        rw [codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨x, y⟩ hxy hdist
        dsimp only at hdist
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        have hne : x ≠ y := fun heq ↦ by rw [heq, hammingDist_self] at hdist; omega
        have hlo := (isAlmostBalancedCode_iff.mp hC x hx y hy hne).1
        omega
      simp [a, h0]
    · have h0 : codeDistCount C i.1 = 0 := by
        rw [codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨x, y⟩ hxy hdist
        dsimp only at hdist
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        have hne : x ≠ y := fun heq ↦ by rw [heq, hammingDist_self] at hdist; omega
        have hhi' := (isAlmostBalancedCode_iff.mp hC x hx y hy hne).2
        simp only [Fintype.card_fin] at hhi'
        omega
      simp [a, h0]
    · have hk := sum_codeDistCount_mul_krawtchouk_nonneg C s.1
      simp only [Fintype.card_fin] at hk
      have hkR : (0 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1),
          (codeDistCount C k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ) := by exact_mod_cast hk
      have heq : ∑ k : Fin (n + 1), a k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ) =
          (C.card : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
            (codeDistCount C k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [a, div_eq_inv_mul, mul_assoc]
      rw [heq]
      exact mul_nonneg (inv_nonneg.mpr hC_real.le) hkR
  have hsum : ∑ k : Fin (n + 1), a k = (C.card : ℝ) := by
    have hsq : ∑ k ∈ Finset.range (n + 1), (codeDistCount C k : ℝ) = (C.card : ℝ) ^ 2 := by
      have h := sum_codeDistCount_eq_sq C
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    calc
      ∑ k : Fin (n + 1), a k
        = (∑ k ∈ Finset.range (n + 1), (codeDistCount C k : ℝ)) / C.card := by
            rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
      _ = (C.card : ℝ) ^ 2 / C.card := by rw [hsq]
      _ = (C.card : ℝ) := by field_simp
  rw [← hcard, ← hsum]
  exact le_almostBalancedLPBound_of_primalFeasible ha

/-- Asymptotic LP upper bound
$R^{\mathrm{bal}}_{LP}(\delta) = \limsup_{n \to \infty}
\frac{\log_2 B_{LP}(n, \lfloor \delta n \rfloor)}{n}$
for almost-balanced binary codes of relative distance `δ`. -/
noncomputable def almostBalancedLPRate (δ : ℝ) : ℝ :=
  limsup (fun n : ℕ ↦ Real.logb 2 (almostBalancedLPBound n ⌊δ * n⌋₊) / n) atTop

/-- Definitional expansion of `almostBalancedLPRate`. -/
theorem almostBalancedLPRate_def (δ : ℝ) :
    almostBalancedLPRate δ =
      limsup (fun n : ℕ ↦ Real.logb 2 (almostBalancedLPBound n ⌊δ * n⌋₊) / n) atTop :=
  rfl

/-- **Asymptotic LP rate bound (Section 2)**:
$R^{\mathrm{bal}}(\delta) \le R^{\mathrm{bal}}_{LP}(\delta)$. -/
theorem almostBalancedCodeRate_le_almostBalancedLPRate (δ : ℝ) :
    almostBalancedCodeRate δ ≤ almostBalancedLPRate δ := by
  rw [almostBalancedCodeRate_def, almostBalancedLPRate_def]
  refine limsup_le_limsup ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hB_pos : (0 : ℝ) < maxAlmostBalancedCodeCard n ⌊δ * n⌋₊ := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_maxAlmostBalancedCodeCard n _)
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    exact Real.logb_le_logb_of_le (by norm_num) hB_pos
      (maxAlmostBalancedCodeCard_le_almostBalancedLPBound n ⌊δ * n⌋₊)
  · refine Filter.isCoboundedUnder_le_of_eventually_le atTop (f := fun n : ℕ ↦
      Real.logb 2 (maxAlmostBalancedCodeCard n ⌊δ * n⌋₊ : ℝ) / n) (x := 0) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hB_ge : (1 : ℝ) ≤ maxAlmostBalancedCodeCard n ⌊δ * n⌋₊ := by
      exact_mod_cast one_le_maxAlmostBalancedCodeCard n _
    exact div_nonneg (Real.logb_nonneg (by norm_num) hB_ge) hn_pos.le
  · refine Filter.isBoundedUnder_of_eventually_le (a := 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hLP_pos : (0 : ℝ) < almostBalancedLPBound n ⌊δ * n⌋₊ :=
      lt_of_lt_of_le zero_lt_one (one_le_almostBalancedLPBound n _)
    have hLP_le : almostBalancedLPBound n ⌊δ * n⌋₊ ≤ (2 : ℝ) ^ n := by
      rw [almostBalancedLPBound_def]
      refine csSup_le ⟨1, fun i : Fin (n + 1) ↦ if i = 0 then (1 : ℝ) else 0,
        isAlmostBalancedLPPrimalFeasible_single_zero n _, by simp⟩ ?_
      rintro _ ⟨a, ha, rfl⟩
      exact sum_le_pow_of_isHammingLPFeasible ha.toIsHammingLPFeasible
    have hlog : Real.logb 2 (almostBalancedLPBound n ⌊δ * n⌋₊) ≤ n := by
      calc
        Real.logb 2 (almostBalancedLPBound n ⌊δ * n⌋₊)
          ≤ Real.logb 2 ((2 : ℝ) ^ n) := Real.logb_le_logb_of_le (by norm_num) hLP_pos hLP_le
        _ = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact (div_le_one hn_pos).mpr hlog

end AlmostBalancedLP

end Papers.arxiv_2107_07672

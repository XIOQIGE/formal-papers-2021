module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Markova, C. Martínez, R. L.
   Rodrigues, "Algebras of length one", arXiv:2108.04109, https://arxiv.org/abs/2108.04109.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Algebra.Length.Basic
public import PaperLib.Algebra.Algebra.Length.Types
public import PaperLib.Algebra.Algebra.Length.Associative

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Preliminaries: Length of Nonassociative Algebras and General Results

Formalization of the Introduction and Sections 1–2 of O. V. Markova, C. Martínez, and R. L.
Rodrigues, *Algebras of length one* (`arXiv:2108.04109`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2108.04109».mem_span_one_pair_iff`,
  `Papers.«arxiv-2108.04109».mem_span_one_single_iff`: linear span decomposition helpers for
  `{1, a, b}` and `{1, a}`.
- `Papers.«arxiv-2108.04109».algLength_eq_zero_iff_span_one_eq_top`,
  `Papers.«arxiv-2108.04109».algLength_eq_zero_iff_finrank_le_one`,
  `Papers.«arxiv-2108.04109».wordSpan_iSup_eq_unitalAdjoin`,
  `Papers.«arxiv-2108.04109».wordSpan_one_eq_two_stabilizes`,
  `Papers.«arxiv-2108.04109».guterman_kudryavtsev_bound`: word-filtration exhaustivity,
  Guterman–Kudryavtsev stabilization, exponential dimension bound, and length-zero criteria.
- `Papers.«arxiv-2108.04109».markova_classification`,
  `Papers.«arxiv-2108.04109».markova_types_pairwise_disjoint`,
  `Papers.«arxiv-2108.04109».markova_type4_iso_iff_finrank_eq`,
  `Papers.«arxiv-2108.04109».markova_type5_iso_iff_finrank_eq`: Markova's classification of
  finite-dimensional unital associative algebras of length one.
- `Papers.«arxiv-2108.04109».proposition0`,
  `Papers.«arxiv-2108.04109».proposition0_le_one`,
  `Papers.«arxiv-2108.04109».corollary_lemma0`,
  `Papers.«arxiv-2108.04109».corollary_dim_two_algLength_eq_one`,
  `Papers.«arxiv-2108.04109».remark_dim_le_two_comm_assoc`,
  `Papers.«arxiv-2108.04109».corollary_isPowerAssociative`,
  `Papers.«arxiv-2108.04109».corollary_subalgebra_algLength`,
  `Papers.«arxiv-2108.04109».corollary_subalgebra_algLength_le_one`: span characterization of
  length one, consequences in dimension at most two, power-associativity, and unital subalgebra
  inheritance.

## Source correspondence

- `main.tex` (Introduction and Sections 1–2):
  - Introduction — `algLength_eq_zero_iff_span_one_eq_top`,
    `algLength_eq_zero_iff_finrank_le_one`, `guterman_kudryavtsev_bound`
  - Section 1 (`Preliminaries`) — `wordSpan_iSup_eq_unitalAdjoin`,
    `wordSpan_one_eq_two_stabilizes`, `markova_classification`,
    `markova_types_pairwise_disjoint`, `markova_type4_iso_iff_finrank_eq`,
    `markova_type5_iso_iff_finrank_eq`
  - Section 2 (`General results`) — `finiteDimensional_of_algLength_eq_one`, `proposition0`,
    `proposition0_le_one`, `corollary_lemma0`, `corollary_dim_two_algLength_eq_one`,
    `remark_dim_le_two_comm_assoc`, `corollary_isPowerAssociative`,
    `corollary_subalgebra_algLength`, `corollary_subalgebra_algLength_le_one`

## Formalization Notes

None for the Introduction and Sections 1–2.
-/

public section

namespace Papers.arxiv_2108_04109

/-! ### 1. Linear span decomposition helpers -/

section SpanHelpers

/-- An element `z : A` lies in $\mathrm{span}_F \{1, a, b\}$ if and only if it can be written
as a linear combination $\alpha \cdot 1 + \beta \cdot a + \gamma \cdot b$. -/
theorem mem_span_one_pair_iff {F A : Type*} [Semiring F] [AddCommMonoid A] [Module F A] [One A]
    {a b z : A} :
    z ∈ Submodule.span F ({1, a, b} : Set A) ↔
      ∃ α β γ : F, α • (1 : A) + β • a + γ • b = z :=
  Submodule.mem_span_triple

/-- An element `z : A` lies in $\mathrm{span}_F \{1, a\}$ if and only if it can be written as a
linear combination $\alpha \cdot 1 + \beta \cdot a$. -/
theorem mem_span_one_single_iff {F A : Type*} [Semiring F] [AddCommMonoid A] [Module F A] [One A]
    {a z : A} :
    z ∈ Submodule.span F ({1, a} : Set A) ↔
      ∃ α β : F, α • (1 : A) + β • a = z :=
  Submodule.mem_span_pair

end SpanHelpers

/-! ### 2. Introduction and Section 1: word filtration, stabilization, and bounds -/

section IntroAndPreliminaries

variable {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- A finitely generated unital nonassociative `F`-algebra `A` has length `0` if and only if
`A` is spanned by `1`. -/
theorem algLength_eq_zero_iff_span_one_eq_top
    (hfg : ∃ S : Finset A, NonAssocAlgebra.unitalAdjoin F (S : Set A) = ⊤) :
    NonAssocAlgebra.algLength F A = 0 ↔ Submodule.span F {(1 : A)} = ⊤ :=
  NonAssocAlgebra.algLength_eq_zero_iff hfg

/-- A finite-dimensional unital nonassociative `F`-algebra `A` has length `0` if and only if
`A` is spanned by `1`. -/
private lemma algLength_eq_zero_iff_span_one_eq_top_of_finiteDimensional [FiniteDimensional F A] :
    NonAssocAlgebra.algLength F A = 0 ↔ Submodule.span F {(1 : A)} = ⊤ :=
  NonAssocAlgebra.algLength_eq_zero_iff_of_finiteDimensional

/-- A finite-dimensional unital nonassociative `F`-algebra `A` has length `0` if and only if
`Module.finrank F A ≤ 1`. -/
theorem algLength_eq_zero_iff_finrank_le_one [FiniteDimensional F A] :
    NonAssocAlgebra.algLength F A = 0 ↔ Module.finrank F A ≤ 1 :=
  NonAssocAlgebra.algLength_eq_zero_iff_finrank_le_one

/-- Exhaustivity of the word-length filtration: the supremum of all word subspaces
$\mathcal{L}_i(S)$ equals the unital subalgebra generated by `S`. -/
theorem wordSpan_iSup_eq_unitalAdjoin (S : Set A) :
    (⨆ i : ℕ, NonAssocAlgebra.wordSpan F S i) =
      (NonAssocAlgebra.unitalAdjoin F S).toSubmodule :=
  NonAssocAlgebra.iSup_wordSpan_eq_unitalAdjoin S

/-- Stabilization of the word filtration at step `1`: if $\mathcal{L}_1(S) = \mathcal{L}_2(S)$,
then $\mathcal{L}_k(S) = \mathcal{L}_1(S)$ for all $k \ge 1$ and $\mathcal{L}_1(S)$ equals
the unital subalgebra generated by `S`. -/
theorem wordSpan_one_eq_two_stabilizes {S : Set A}
    (h12 : NonAssocAlgebra.wordSpan F S 1 = NonAssocAlgebra.wordSpan F S 2) :
    (∀ k ≥ 1, NonAssocAlgebra.wordSpan F S k = NonAssocAlgebra.wordSpan F S 1) ∧
      NonAssocAlgebra.wordSpan F S 1 = (NonAssocAlgebra.unitalAdjoin F S).toSubmodule :=
  NonAssocAlgebra.wordSpan_one_eq_two_implies_all h12

/-- General Guterman–Kudryavtsev stabilization: if $n \ge 1$ and
$\mathcal{L}_n(S) = \mathcal{L}_{2n}(S)$, then $\mathcal{L}_k(S) = \mathcal{L}_n(S)$ for all
$k \ge n$ and $\mathcal{L}_n(S)$ equals the unital subalgebra generated by `S`. -/
theorem wordSpan_stabilizes_of_two_mul {S : Set A} {n : ℕ} (hn : 1 ≤ n)
    (h2n : NonAssocAlgebra.wordSpan F S n = NonAssocAlgebra.wordSpan F S (2 * n)) :
    (∀ k ≥ n, NonAssocAlgebra.wordSpan F S k = NonAssocAlgebra.wordSpan F S n) ∧
      NonAssocAlgebra.wordSpan F S n = (NonAssocAlgebra.unitalAdjoin F S).toSubmodule :=
  ⟨fun _ hk ↦ NonAssocAlgebra.wordSpan_eq_of_two_mul hn h2n hk,
    NonAssocAlgebra.wordSpan_eq_unitalAdjoin_of_two_mul hn h2n⟩

/-- Guterman–Kudryavtsev exponential upper bound: for any unital nonassociative `F`-algebra `A`
with $\dim_F A > 2$, we have `algLength F A ≤ 2 ^ (Module.finrank F A - 2)`. -/
theorem guterman_kudryavtsev_bound (hdim : 2 < Module.finrank F A) :
    NonAssocAlgebra.algLength F A ≤ (2 ^ (Module.finrank F A - 2) : ℕ) :=
  NonAssocAlgebra.algLength_le_two_pow_finrank_sub_two hdim

/-- Every finite-dimensional unital nonassociative `F`-algebra has finite algebra length. -/
private lemma algLength_lt_top [FiniteDimensional F A] :
    NonAssocAlgebra.algLength F A < ⊤ :=
  NonAssocAlgebra.algLength_lt_top

end IntroAndPreliminaries

/-! ### 3. Markova's classification of associative algebras of length one -/

section MarkovaAssociative

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Classification of finite-dimensional unital associative algebras of length one over an
arbitrary field `F`: `algLength F A = 1` holds if and only if `A` belongs to one of the five
structural classes `IsLengthOneAssocType1` through `IsLengthOneAssocType5`. -/
theorem markova_classification [FiniteDimensional F A] :
    NonAssocAlgebra.algLength F A = 1 ↔
      Algebra.IsLengthOneAssocType1 F A ∨
      Algebra.IsLengthOneAssocType2 F A ∨
      Algebra.IsLengthOneAssocType3 F A ∨
      Algebra.IsLengthOneAssocType4 F A ∨
      Algebra.IsLengthOneAssocType5 F A :=
  Algebra.algLength_eq_one_iff_markova

/-- Pairwise disjointness of the five structural classes of associative length-one algebras: no
unital associative `F`-algebra simultaneously belongs to two distinct classes. -/
theorem markova_types_pairwise_disjoint :
    (¬ (Algebra.IsLengthOneAssocType1 F A ∧ Algebra.IsLengthOneAssocType2 F A)) ∧
    (¬ (Algebra.IsLengthOneAssocType1 F A ∧ Algebra.IsLengthOneAssocType3 F A)) ∧
    (¬ (Algebra.IsLengthOneAssocType1 F A ∧ Algebra.IsLengthOneAssocType4 F A)) ∧
    (¬ (Algebra.IsLengthOneAssocType1 F A ∧ Algebra.IsLengthOneAssocType5 F A)) ∧
    (¬ (Algebra.IsLengthOneAssocType2 F A ∧ Algebra.IsLengthOneAssocType3 F A)) ∧
    (¬ (Algebra.IsLengthOneAssocType2 F A ∧ Algebra.IsLengthOneAssocType4 F A)) ∧
    (¬ (Algebra.IsLengthOneAssocType2 F A ∧ Algebra.IsLengthOneAssocType5 F A)) ∧
    (¬ (Algebra.IsLengthOneAssocType3 F A ∧ Algebra.IsLengthOneAssocType4 F A)) ∧
    (¬ (Algebra.IsLengthOneAssocType3 F A ∧ Algebra.IsLengthOneAssocType5 F A)) ∧
    (¬ (Algebra.IsLengthOneAssocType4 F A ∧ Algebra.IsLengthOneAssocType5 F A)) :=
  Algebra.isLengthOneAssocTypes_pairwise_disjoint

/-- Algebras belonging to distinct structural classes in the associative length-one
classification are not isomorphic as `F`-algebras. -/
theorem markova_types_not_algEquiv {B C : Type*} [Ring B] [Ring C]
    [Algebra F B] [Algebra F C] :
    (Algebra.IsLengthOneAssocType1 F B → Algebra.IsLengthOneAssocType2 F C →
      IsEmpty (B ≃ₐ[F] C)) ∧
    (Algebra.IsLengthOneAssocType1 F B → Algebra.IsLengthOneAssocType3 F C →
      IsEmpty (B ≃ₐ[F] C)) ∧
    (Algebra.IsLengthOneAssocType1 F B → Algebra.IsLengthOneAssocType4 F C →
      IsEmpty (B ≃ₐ[F] C)) ∧
    (Algebra.IsLengthOneAssocType1 F B → Algebra.IsLengthOneAssocType5 F C →
      IsEmpty (B ≃ₐ[F] C)) ∧
    (Algebra.IsLengthOneAssocType2 F B → Algebra.IsLengthOneAssocType3 F C →
      IsEmpty (B ≃ₐ[F] C)) ∧
    (Algebra.IsLengthOneAssocType2 F B → Algebra.IsLengthOneAssocType4 F C →
      IsEmpty (B ≃ₐ[F] C)) ∧
    (Algebra.IsLengthOneAssocType2 F B → Algebra.IsLengthOneAssocType5 F C →
      IsEmpty (B ≃ₐ[F] C)) ∧
    (Algebra.IsLengthOneAssocType3 F B → Algebra.IsLengthOneAssocType4 F C →
      IsEmpty (B ≃ₐ[F] C)) ∧
    (Algebra.IsLengthOneAssocType3 F B → Algebra.IsLengthOneAssocType5 F C →
      IsEmpty (B ≃ₐ[F] C)) ∧
    (Algebra.IsLengthOneAssocType4 F B → Algebra.IsLengthOneAssocType5 F C →
      IsEmpty (B ≃ₐ[F] C)) := by
  rcases Algebra.isLengthOneAssocTypes_pairwise_disjoint (F := F) (A := C) with
    ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩
  exact ⟨
    fun h1 h2 ↦ ⟨fun e ↦ d12 ⟨(Algebra.isLengthOneAssocType1_congr e).mp h1, h2⟩⟩,
    fun h1 h3 ↦ ⟨fun e ↦ d13 ⟨(Algebra.isLengthOneAssocType1_congr e).mp h1, h3⟩⟩,
    fun h1 h4 ↦ ⟨fun e ↦ d14 ⟨(Algebra.isLengthOneAssocType1_congr e).mp h1, h4⟩⟩,
    fun h1 h5 ↦ ⟨fun e ↦ d15 ⟨(Algebra.isLengthOneAssocType1_congr e).mp h1, h5⟩⟩,
    fun h2 h3 ↦ ⟨fun e ↦ d23 ⟨(Algebra.isLengthOneAssocType2_congr e).mp h2, h3⟩⟩,
    fun h2 h4 ↦ ⟨fun e ↦ d24 ⟨(Algebra.isLengthOneAssocType2_congr e).mp h2, h4⟩⟩,
    fun h2 h5 ↦ ⟨fun e ↦ d25 ⟨(Algebra.isLengthOneAssocType2_congr e).mp h2, h5⟩⟩,
    fun h3 h4 ↦ ⟨fun e ↦ d34 ⟨(Algebra.isLengthOneAssocType3_congr e).mp h3, h4⟩⟩,
    fun h3 h5 ↦ ⟨fun e ↦ d35 ⟨(Algebra.isLengthOneAssocType3_congr e).mp h3, h5⟩⟩,
    fun h4 h5 ↦ ⟨fun e ↦ d45 ⟨(Algebra.isLengthOneAssocType4_congr e).mp h4, h5⟩⟩⟩

/-- Two finite-dimensional associative `F`-algebras of the fourth length-one class are isomorphic
as `F`-algebras if and only if they have the same `F`-dimension. -/
theorem markova_type4_iso_iff_finrank_eq {B C : Type*} [Ring B] [Ring C]
    [Algebra F B] [Algebra F C] [FiniteDimensional F B] [FiniteDimensional F C]
    (hB : Algebra.IsLengthOneAssocType4 F B) (hC : Algebra.IsLengthOneAssocType4 F C) :
    Nonempty (B ≃ₐ[F] C) ↔ Module.finrank F B = Module.finrank F C :=
  Algebra.nonempty_algEquiv_iff_finrank_eq_of_isLengthOneAssocType4 hB hC

/-- Two finite-dimensional associative `F`-algebras of the fifth length-one class are isomorphic
as `F`-algebras if and only if they have the same `F`-dimension. -/
theorem markova_type5_iso_iff_finrank_eq {B C : Type*} [Ring B] [Ring C]
    [Algebra F B] [Algebra F C] [FiniteDimensional F B] [FiniteDimensional F C]
    (hB : Algebra.IsLengthOneAssocType5 F B) (hC : Algebra.IsLengthOneAssocType5 F C) :
    Nonempty (B ≃ₐ[F] C) ↔ Module.finrank F B = Module.finrank F C :=
  Algebra.nonempty_algEquiv_iff_finrank_eq_of_isLengthOneAssocType5 hB hC

end MarkovaAssociative

/-! ### 4. Section 2: general results on nonassociative algebras of length one -/

section GeneralResults

variable {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Any unital nonassociative `F`-algebra `A` satisfying `algLength F A = 1` is
finite-dimensional over `F`. -/
theorem finiteDimensional_of_algLength_eq_one (h : NonAssocAlgebra.algLength F A = 1) :
    FiniteDimensional F A := by
  have hex : ∃ S : Finset A, NonAssocAlgebra.unitalAdjoin F (S : Set A) = ⊤ := by
    by_contra hnone
    have h0 : NonAssocAlgebra.algLength F A ≤ 0 :=
      NonAssocAlgebra.algLength_le_iff.mpr fun S hS ↦ False.elim (hnone ⟨S, hS⟩)
    rw [h] at h0
    exact one_ne_zero (nonpos_iff_eq_zero.mp h0)
  rcases hex with ⟨S, hS⟩
  have hle : NonAssocAlgebra.setLength F (S : Set A) ≤ 1 :=
    (NonAssocAlgebra.setLength_le_algLength_of_unitalAdjoin_eq_top hS).trans h.le
  rw [NonAssocAlgebra.setLength_le_one_iff, hS, NonUnitalAlgebra.top_toSubmodule,
    NonAssocAlgebra.wordSpan_one] at hle
  have hfg : (⊤ : Submodule F A).FG := by
    classical
    rw [← hle, ← Finset.coe_insert]
    exact ⟨insert (1 : A) S, rfl⟩
  exact Module.finite_def.mpr hfg

/-- Bilinear span characterization of length one: a finite-dimensional unital nonassociative
`F`-algebra `A` with `2 ≤ Module.finrank F A` has `algLength F A = 1` if and only if
$a b \in \mathrm{span}_F \{1, a, b\}$ for all $a, b \in A$. -/
theorem proposition0 [FiniteDimensional F A] (hdim : 2 ≤ Module.finrank F A) :
    NonAssocAlgebra.algLength F A = 1 ↔
      ∀ a b : A, a * b ∈ Submodule.span F ({1, a, b} : Set A) := by
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  exact and_iff_right (by omega)

/-- Bilinear span characterization of length at most one: a finite-dimensional unital
nonassociative `F`-algebra `A` satisfies `algLength F A ≤ 1` if and only if
$a b \in \mathrm{span}_F \{1, a, b\}$ for all $a, b \in A$. -/
theorem proposition0_le_one [FiniteDimensional F A] :
    NonAssocAlgebra.algLength F A ≤ 1 ↔
      ∀ a b : A, a * b ∈ Submodule.span F ({1, a, b} : Set A) :=
  NonAssocAlgebra.algLength_le_one_iff_forall_mul_mem_span

/-- In any finite-dimensional unital nonassociative `F`-algebra `A` of length `1`, every element
satisfies $a^2 \in \mathrm{span}_F \{1, a\}$. -/
theorem corollary_lemma0 [FiniteDimensional F A] (h : NonAssocAlgebra.algLength F A = 1) :
    ∀ a : A, a * a ∈ Submodule.span F ({1, a} : Set A) :=
  NonAssocAlgebra.sq_mem_span_of_algLength_le_one h.le

/-- Every two-dimensional unital nonassociative `F`-algebra has length `1`. -/
theorem corollary_dim_two_algLength_eq_one (hdim : Module.finrank F A = 2) :
    NonAssocAlgebra.algLength F A = 1 :=
  NonAssocAlgebra.algLength_eq_one_of_finrank_eq_two hdim

/-- Every finite-dimensional unital nonassociative `F`-algebra of dimension at most `2` is
commutative and associative. -/
theorem remark_dim_le_two_comm_assoc [FiniteDimensional F A] (hdim : Module.finrank F A ≤ 2) :
    (∀ x y : A, x * y = y * x) ∧ (∀ x y z : A, (x * y) * z = x * (y * z)) :=
  NonAssocAlgebra.isAssociative_comm_of_finrank_le_two hdim

/-- Every unital nonassociative `F`-algebra of length `1` over a field `F` is
power-associative. -/
theorem corollary_isPowerAssociative (h : NonAssocAlgebra.algLength F A = 1) :
    IsPowerAssociative A := by
  have hfd : FiniteDimensional F A := finiteDimensional_of_algLength_eq_one h
  exact NonAssocAlgebra.isPowerAssociative_of_algLength_eq_one h

/-- Every unital subalgebra `B` of dimension strictly greater than `1` in a finite-dimensional
unital nonassociative `F`-algebra `A` of length `1` has length `1`. -/
theorem corollary_subalgebra_algLength [FiniteDimensional F A]
    (B : NonUnitalSubalgebra F A) (h1 : (1 : A) ∈ B)
    (hA : NonAssocAlgebra.algLength F A = 1) (hdimB : 1 < Module.finrank F B) :
    NonAssocAlgebra.algLength F (NonAssocAlgebra.UnitalSubalgebra B h1) = 1 :=
  NonAssocAlgebra.algLength_unitalSubalgebra_eq_one B h1 hdimB hA

/-- Every unital subalgebra `B` of a finite-dimensional unital nonassociative `F`-algebra `A` of
length at most `1` has length at most `1`. -/
theorem corollary_subalgebra_algLength_le_one [FiniteDimensional F A]
    (B : NonUnitalSubalgebra F A) (h1 : (1 : A) ∈ B)
    (hA : NonAssocAlgebra.algLength F A ≤ 1) :
    NonAssocAlgebra.algLength F (NonAssocAlgebra.UnitalSubalgebra B h1) ≤ 1 :=
  NonAssocAlgebra.algLength_unitalSubalgebra_le_one B h1 hA

end GeneralResults

/-! ### 5. Concrete finite-dimensional witnesses -/

section Witnesses

/-- Concrete length-one witness: `ℂ` as a two-dimensional unital `ℝ`-algebra satisfies
`algLength ℝ ℂ = 1`. -/
private lemma witness_algLength_real_complex : NonAssocAlgebra.algLength ℝ ℂ = 1 :=
  NonAssocAlgebra.algLength_real_complex

/-- Concrete length-zero witness: `ℝ` as a one-dimensional unital `ℝ`-algebra satisfies
`algLength ℝ ℝ = 0`. -/
private lemma witness_algLength_real_self : NonAssocAlgebra.algLength ℝ ℝ = 0 :=
  NonAssocAlgebra.algLength_real_self

end Witnesses

end Papers.arxiv_2108_04109

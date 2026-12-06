module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolin Hannusch, Roland S. Major, "The
   search of Type I codes", arXiv:2110.09244 (v1), https://arxiv.org/abs/2110.09244. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SelfDualNeighbors
public import Papers.arxiv_2110_09244.GeneratorGraph
public import Papers.arxiv_2110_09244.Properties

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Neighbors of Binary Type I Codes, Code-Search Operators, and Benchmark Witnesses

Sections 3–5 of Carolin Hannusch & Roland S. Major, *"The search of Type I codes"*
(`arXiv:2110.09244v1`), reusing `PaperLib.InformationTheory.Coding.SelfDualNeighbors`.

## Main declarations

* **Sec 3 (`L172–212`)**: `AreNeighbors`, `neighborSubcode`, `exists_mem_not_mem_of_codim_one`,
  `le_euclideanDual_of_le_isSelfDual`, `finrank_euclideanDual_of_codim_one`,
  `exists_mem_euclideanDual_not_mem`, `dotProduct_eq_one_of_not_mem`,
  `even_hammingNorm_of_mem_euclideanDual_of_one_mem`,
  `not_one_mem_doublyEvenSubcode_of_mod_four_eq_two`,
  `exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd`,
  `exists_two_doublyEven_or_singlyEven_neighbors_of_four_le`,
  `not_forall_exists_two_neighbors_of_isTypeI`, `inf_eq_doublyEvenSubcode_of_areNeighbors`,
  `isDoublyEvenWord_of_mem_dual_inf_of_not_mem`, `mem_left_of_mem_dual_inf_of_isSinglyEvenWord`,
  `hammingNorm_bounds_of_mem_dual_inf_of_isSinglyEvenWord`,
  `hammingNorm_bounds_of_mem_dual_doublyEvenSubcode_of_isSinglyEvenWord`,
  `not_exists_isSinglyEvenWord_lt_of_mem_dual_doublyEvenSubcode`.
* **Sec 4–5 (`L221–270`)**: `extendMatrixRow`, `starterMatrices`, `childrenMatrices`,
  `descendantsMatrices` (`_zero`, `_succ`, membership, prefix, non-emptiness),
  `witnessCode8TypeI`, `witnessCode8TypeII`, `areNeighbors_witnessCode8`, `witnessMatrixA12`,
  `witnessCode12`, `not_exists_selfDual_28_12_6`.

## Source correspondence & Formalization Notes

* Def 2 (`L172–174`), Thm 3.1 (`L176–182`), Thm 3.2 (`L185–208`), Remark (`L210–212`),
  Sec 4 (`L221–234`), Sec 5 / Table 2 (`L243–270`).
* **Formalization Notes**: Thm 3.1 (`L176–182`) fails for $n \equiv 2 \pmod{4}$
  (`not_one_mem_doublyEvenSubcode_of_mod_four_eq_two`, `counterexampleCode10`,
  `counterexampleCode2`; `not_forall_exists_two_neighbors_of_isTypeI`, standard Lean axioms).
  Table 2 row 8 (`L264`) `(28, 12, 6)` violates $2k = n$ (`not_exists_selfDual_28_12_6`).
-/

public section

namespace Papers.arxiv_2110_09244

open Matrix TauCeti

/-! ### Section 3: Neighbors of Self-Dual Codes (Definition 2) -/

section Definition2

/-- Two binary self-dual codes $C_1, C_2$ are neighbors when $\dim(C_1 \cap C_2) = n/2 - 1$. -/
@[nolint defsWithUnderscore]
public abbrev AreNeighbors := @Coding.AreNeighbors

variable {ι : Type*} [Fintype ι]

/-- Definitional expansion of `AreNeighbors`. -/
theorem areNeighbors_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    AreNeighbors C₁ C₂ = (C₁.IsSelfDual ∧ C₂.IsSelfDual ∧
      Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Fintype.card ι / 2) :=
  Coding.areNeighbors_def C₁ C₂
/-- Characterization of `AreNeighbors`. -/
theorem areNeighbors_iff {C₁ C₂ : LinearCode (ZMod 2) ι} :
    AreNeighbors C₁ C₂ ↔ C₁.IsSelfDual ∧ C₂.IsSelfDual ∧
      Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Fintype.card ι / 2 := Coding.areNeighbors_iff
/-- The left code in a neighbor pair is Euclidean self-dual. -/
theorem AreNeighbors.isSelfDual_left {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) : C₁.IsSelfDual := Coding.AreNeighbors.isSelfDual_left h
/-- The right code in a neighbor pair is Euclidean self-dual. -/
theorem AreNeighbors.isSelfDual_right {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) : C₂.IsSelfDual := Coding.AreNeighbors.isSelfDual_right h
/-- For neighbor codes $C_1, C_2$, $\dim(C_1 \cap C_2) + 1 = n / 2$. -/
theorem AreNeighbors.finrank_inf_add_one {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) : Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Fintype.card ι / 2 :=
  Coding.AreNeighbors.finrank_inf_add_one h
/-- The neighbor relation is symmetric. -/
theorem AreNeighbors.symm {C₁ C₂ : LinearCode (ZMod 2) ι} (h : AreNeighbors C₁ C₂) :
    AreNeighbors C₂ C₁ := Coding.AreNeighbors.symm h
/-- Symmetry equivalence for `AreNeighbors`. -/
theorem areNeighbors_comm {C₁ C₂ : LinearCode (ZMod 2) ι} :
    AreNeighbors C₁ C₂ ↔ AreNeighbors C₂ C₁ := Coding.areNeighbors_comm
/-- For neighbor codes $C_1, C_2$, $C_1 \cap C_2$ has codimension $1$ in $C_1$. -/
theorem AreNeighbors.finrank_inf_add_one_eq_finrank_left {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) :
    Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Module.finrank (ZMod 2) C₁ :=
  Coding.AreNeighbors.finrank_inf_add_one_eq_finrank_left h
/-- For neighbor codes $C_1, C_2$, $C_1 \cap C_2$ has codimension $1$ in $C_2$. -/
theorem AreNeighbors.finrank_inf_add_one_eq_finrank_right {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) :
    Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Module.finrank (ZMod 2) C₂ :=
  Coding.AreNeighbors.finrank_inf_add_one_eq_finrank_right h
/-- Neighboring self-dual codes are distinct. -/
theorem AreNeighbors.ne {C₁ C₂ : LinearCode (ZMod 2) ι} (h : AreNeighbors C₁ C₂) :
    C₁ ≠ C₂ := Coding.AreNeighbors.ne h
/-- The intersection of two neighboring binary self-dual codes contains `1`. -/
theorem AreNeighbors.one_mem_inf {C₁ C₂ : LinearCode (ZMod 2) ι} (h : AreNeighbors C₁ C₂) :
    (1 : ι → ZMod 2) ∈ C₁ ⊓ C₂ := Coding.AreNeighbors.one_mem_inf h
/-- Any coordinate type supporting a pair of neighboring self-dual codes has size at least `2`. -/
theorem AreNeighbors.two_le_card {C₁ C₂ : LinearCode (ZMod 2) ι} (h : AreNeighbors C₁ C₂) :
    2 ≤ Fintype.card ι := Coding.AreNeighbors.two_le_card h

end Definition2

/-! ### Intermediate Subcodes and Four-Coset Decomposition of $C_0^\bot$ -/

section NeighborSubcode

/-- The subcode $\langle C_0, \gamma\rangle = C_0 \sqcup \mathrm{span}_{\mathbb{F}_2}\{\gamma\}$
obtained by adjoining a word $\gamma$ to a subcode $C_0$. -/
@[nolint defsWithUnderscore]
public abbrev neighborSubcode := @Coding.neighborSubcode

variable {ι : Type*}

/-- Definitional expansion of `neighborSubcode`. -/
theorem neighborSubcode_def (C₀ : LinearCode (ZMod 2) ι) (γ : ι → ZMod 2) :
    neighborSubcode C₀ γ = C₀ ⊔ Submodule.span (ZMod 2) {γ} := Coding.neighborSubcode_def C₀ γ
/-- `C₀` is contained in `neighborSubcode C₀ γ`. -/
theorem le_neighborSubcode (C₀ : LinearCode (ZMod 2) ι) (γ : ι → ZMod 2) :
    C₀ ≤ neighborSubcode C₀ γ := Coding.le_neighborSubcode C₀ γ
/-- The adjoined generator `γ` belongs to `neighborSubcode C₀ γ`. -/
theorem mem_neighborSubcode_self (C₀ : LinearCode (ZMod 2) ι) (γ : ι → ZMod 2) :
    γ ∈ neighborSubcode C₀ γ := Coding.mem_neighborSubcode_self C₀ γ
/-- A word `x` belongs to `neighborSubcode C₀ γ` iff `x ∈ C₀` or `x + γ ∈ C₀`. -/
theorem mem_neighborSubcode {C₀ : LinearCode (ZMod 2) ι} {γ x : ι → ZMod 2} :
    x ∈ neighborSubcode C₀ γ ↔ x ∈ C₀ ∨ x + γ ∈ C₀ := Coding.mem_neighborSubcode
/-- If `γ ∉ C₀`, adjoining `γ` increases the dimension of `C₀` by `1`. -/
theorem finrank_neighborSubcode_of_not_mem [Finite ι] {C₀ : LinearCode (ZMod 2) ι}
    {γ : ι → ZMod 2} (hγ : γ ∉ C₀) : Module.finrank (ZMod 2) (neighborSubcode C₀ γ) =
      Module.finrank (ZMod 2) C₀ + 1 := Coding.finrank_neighborSubcode_of_not_mem hγ
/-- If `C₀ ≤ C` has codimension `1` in `C` and `γ₁ ∈ C \ C₀`, then `neighborSubcode C₀ γ₁ = C`. -/
theorem neighborSubcode_eq_of_mem_of_not_mem [Finite ι] {C C₀ : LinearCode (ZMod 2) ι}
    (hC₀ : C₀ ≤ C) (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C)
    {γ₁ : ι → ZMod 2} (hγ₁C : γ₁ ∈ C) (hγ₁₀ : γ₁ ∉ C₀) :
    neighborSubcode C₀ γ₁ = C := Coding.neighborSubcode_eq_of_mem_of_not_mem hC₀ hdim hγ₁C hγ₁₀
/-- Any codimension-`1` subcode `C₀ ≤ C` admits a complement generator `γ₁ ∈ C \ C₀`. -/
theorem exists_mem_not_mem_of_codim_one [Finite ι] {C C₀ : LinearCode (ZMod 2) ι}
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C) :
    ∃ γ₁ ∈ C, γ₁ ∉ C₀ := Coding.exists_mem_not_mem_of_codim_one hdim
/-- If `C₀ ≤ C` and `γ ∉ C`, then `C ⊓ neighborSubcode C₀ γ = C₀`. -/
theorem inf_neighborSubcode_eq_of_not_mem {C C₀ : LinearCode (ZMod 2) ι} (hC₀ : C₀ ≤ C)
    {γ : ι → ZMod 2} (hγC : γ ∉ C) : C ⊓ neighborSubcode C₀ γ = C₀ :=
  Coding.inf_neighborSubcode_eq_of_not_mem hC₀ hγC
/-- For `γ₁ ∉ C₀`, `neighborSubcode C₀ γ₂` and `neighborSubcode C₀ (γ₁ + γ₂)` meet in `C₀`. -/
theorem neighborSubcode_inf_neighborSubcode_add_eq {C₀ : LinearCode (ZMod 2) ι}
    {γ₁ γ₂ : ι → ZMod 2} (hγ₁₀ : γ₁ ∉ C₀) :
    neighborSubcode C₀ γ₂ ⊓ neighborSubcode C₀ (γ₁ + γ₂) = C₀ :=
  add_comm γ₁ γ₂ ▸ Coding.neighborSubcode_inf_neighborSubcode_add_eq hγ₁₀
/-- For `γ₁ ∉ C₀`, `neighborSubcode C₀ γ₂` and `neighborSubcode C₀ (γ₁ + γ₂)` are distinct. -/
theorem neighborSubcode_ne_neighborSubcode_add {C₀ : LinearCode (ZMod 2) ι}
    {γ₁ γ₂ : ι → ZMod 2} (hγ₁₀ : γ₁ ∉ C₀) :
    neighborSubcode C₀ γ₂ ≠ neighborSubcode C₀ (γ₁ + γ₂) :=
  add_comm γ₁ γ₂ ▸ Coding.neighborSubcode_ne_neighborSubcode_add hγ₁₀

variable [Fintype ι]

/-- If `C` is self-dual and `C₀ ≤ C`, then `C ≤ C₀.euclideanDual`. -/
theorem le_euclideanDual_of_le_isSelfDual {C C₀ : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hC₀ : C₀ ≤ C) : C ≤ C₀.euclideanDual :=
  Coding.le_euclideanDual_of_le_isSelfDual hC hC₀
/-- If `C` is self-dual and `C₀ ≤ C` has codim `1`, `finrank C₀.euclideanDual = finrank C + 1`. -/
theorem finrank_euclideanDual_of_codim_one {C C₀ : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C) :
    Module.finrank (ZMod 2) C₀.euclideanDual = Module.finrank (ZMod 2) C + 1 :=
  Coding.finrank_euclideanDual_of_codim_one hC hdim
/-- If `C` is self-dual and `C₀ ≤ C` has codimension `1`, there is `γ₂ ∈ C₀.euclideanDual \ C`. -/
theorem exists_mem_euclideanDual_not_mem {C C₀ : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C) :
    ∃ γ₂ ∈ C₀.euclideanDual, γ₂ ∉ C := Coding.exists_mem_euclideanDual_not_mem hC hdim
/-- For self-dual `C`, codim-1 `C₀ ≤ C`, `γ₁ ∈ C \ C₀`, `γ₂ ∈ C₀.euclideanDual \ C`,
we have `γ₁ ⬝ᵥ γ₂ = 1`. -/
theorem dotProduct_eq_one_of_not_mem {C C₀ : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual)
    (hC₀ : C₀ ≤ C) (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C)
    {γ₁ γ₂ : ι → ZMod 2} (hγ₁C : γ₁ ∈ C) (hγ₁₀ : γ₁ ∉ C₀)
    (hγ₂ : γ₂ ∈ C₀.euclideanDual) (hγ₂C : γ₂ ∉ C) : γ₁ ⬝ᵥ γ₂ = 1 :=
  Coding.dotProduct_eq_one_of_not_mem hC hC₀ hdim hγ₁C hγ₁₀ hγ₂ hγ₂C
/-- Under the hypotheses of `dotProduct_eq_one_of_not_mem`, `overlapMu γ₁ γ₂` is odd. -/
theorem odd_overlapMu_of_not_mem {C C₀ : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual)
    (hC₀ : C₀ ≤ C) (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C)
    {γ₁ γ₂ : ι → ZMod 2} (hγ₁C : γ₁ ∈ C) (hγ₁₀ : γ₁ ∉ C₀)
    (hγ₂ : γ₂ ∈ C₀.euclideanDual) (hγ₂C : γ₂ ∉ C) : Odd (overlapMu γ₁ γ₂) := by
  rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even, ← dotProduct_eq_overlapMu,
    Coding.dotProduct_eq_one_of_not_mem hC hC₀ hdim hγ₁C hγ₁₀ hγ₂ hγ₂C]; decide

/-- Four-coset decomposition of `C₀.euclideanDual` into `C`, `⟨C₀, γ₂⟩`, and `⟨C₀, γ₁ + γ₂⟩`. -/
theorem mem_euclideanDual_cases {C C₀ : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual)
    (hC₀ : C₀ ≤ C) (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C)
    {γ₁ γ₂ : ι → ZMod 2} (hγ₁C : γ₁ ∈ C) (hγ₁₀ : γ₁ ∉ C₀)
    (hγ₂ : γ₂ ∈ C₀.euclideanDual) (hγ₂C : γ₂ ∉ C) {x : ι → ZMod 2}
    (hx : x ∈ C₀.euclideanDual) :
    x ∈ C ∨ x ∈ neighborSubcode C₀ γ₂ ∨ x ∈ neighborSubcode C₀ (γ₁ + γ₂) := by
  rcases (Coding.mem_euclideanDual_cases hC hC₀ hdim hγ₁C hγ₁₀ hγ₂ hγ₂C x).mp hx with
    hx₀ | hx₁ | hx₂ | hx₁₂
  · exact Or.inl (hC₀ hx₀)
  · exact Or.inl (Coding.neighborSubcode_eq_of_mem_of_not_mem hC₀ hdim hγ₁C hγ₁₀ ▸
      Coding.mem_neighborSubcode.mpr (Or.inr hx₁))
  · exact Or.inr (Or.inl (Coding.mem_neighborSubcode.mpr (Or.inr hx₂)))
  · exact Or.inr (Or.inr (Coding.mem_neighborSubcode.mpr (Or.inr hx₁₂)))

/-- If `(1 : ι → ZMod 2) ∈ C₀`, then every word `z ∈ C₀.euclideanDual` has even Hamming weight. -/
theorem even_hammingNorm_of_mem_euclideanDual_of_one_mem {C₀ : LinearCode (ZMod 2) ι}
    (hone : (1 : ι → ZMod 2) ∈ C₀) {z : ι → ZMod 2} (hz : z ∈ C₀.euclideanDual) :
    Even (hammingNorm z) := Coding.even_hammingNorm_of_mem_euclideanDual_of_one_mem hone hz
/-- If `C₀` is self-orthogonal, `1 ∈ C₀`, and `z ∈ C₀.euclideanDual`, `⟨C₀, z⟩` is self-orthog. -/
theorem isSelfOrthogonal_neighborSubcode_of_one_mem {C₀ : LinearCode (ZMod 2) ι}
    (hC₀ : C₀.IsSelfOrthogonal) (hone : (1 : ι → ZMod 2) ∈ C₀)
    {z : ι → ZMod 2} (hz : z ∈ C₀.euclideanDual) : (neighborSubcode C₀ z).IsSelfOrthogonal :=
  Coding.isSelfOrthogonal_neighborSubcode_of_one_mem hC₀ hone hz
/-- If `C` is self-dual, `C₀ ≤ C` has codim `1` with `1 ∈ C₀`, and `z ∈ C₀.euclideanDual \ C`,
then `neighborSubcode C₀ z` is a self-dual neighbor of `C`. -/
theorem areNeighbors_neighborSubcode_of_one_mem {C C₀ : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hC₀ : C₀ ≤ C)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C)
    (hone : (1 : ι → ZMod 2) ∈ C₀) {z : ι → ZMod 2} (hz : z ∈ C₀.euclideanDual) (hzC : z ∉ C) :
    (neighborSubcode C₀ z).IsSelfDual ∧ AreNeighbors C (neighborSubcode C₀ z) :=
  have hN := Coding.areNeighbors_neighborSubcode_of_one_mem hC hC₀ hdim hone hz hzC
  ⟨hN.isSelfDual_right, hN⟩
/-- If `C₀` is doubly-even, `a ∈ C₀`, and `z ∈ C₀.euclideanDual`, then
`hammingNorm (a + z) % 4 = hammingNorm z % 4`. -/
theorem hammingNorm_add_mod_four_eq_of_mem_doublyEven {C₀ : LinearCode (ZMod 2) ι}
    (hde : BinaryCode.IsDoublyEven C₀) {a z : ι → ZMod 2}
    (ha : a ∈ C₀) (hz : z ∈ C₀.euclideanDual) : hammingNorm (a + z) % 4 = hammingNorm z % 4 :=
  Coding.hammingNorm_add_mod_four_eq_of_mem_doublyEven hde ha hz
/-- If `C₀` is doubly-even and `z ∈ C₀.euclideanDual`, `⟨C₀, z⟩` is doubly-even iff `4 ∣ wt z`. -/
theorem isDoublyEven_neighborSubcode_iff {C₀ : LinearCode (ZMod 2) ι}
    (hde : BinaryCode.IsDoublyEven C₀) {z : ι → ZMod 2} (hz : z ∈ C₀.euclideanDual) :
    BinaryCode.IsDoublyEven (neighborSubcode C₀ z) ↔ 4 ∣ hammingNorm z :=
  Coding.isDoublyEven_neighborSubcode_iff hde hz

end NeighborSubcode

/-! ### Section 3: Theorem 3.1 and Formalization Notes Counterexamples -/

section Theorem3_1

variable {ι : Type*} [Fintype ι]

/-- If $C$ is a binary Type I code with $4 \mid n$, then $C$ has two distinct self-dual neighbors
$C_1, C_2$ sharing $C_{\max}$, either both doubly-even or both Type I. -/
theorem exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd
    {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) (hn : 4 ∣ Fintype.card ι) :
    ∃ C₁ C₂ : LinearCode (ZMod 2) ι,
      C₁ ≠ C₂ ∧ AreNeighbors C C₁ ∧ AreNeighbors C C₂ ∧
      C ⊓ C₁ = BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal ∧
      C ⊓ C₂ = BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal ∧
      ((BinaryCode.IsDoublyEven C₁ ∧ BinaryCode.IsDoublyEven C₂) ∨
        (IsTypeI C₁ ∧ IsTypeI C₂)) := by
  obtain ⟨C₁, C₂, hN₁, hN₂, hne, hinf₁, hinf₂, _, h8, hn8⟩ :=
    Coding.exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd hC hn
  exact ⟨C₁, C₂, hne, hN₁, hN₂, hinf₁, hinf₂, (Classical.em (8 ∣ Fintype.card ι)).elim
    (fun h ↦ Or.inl ⟨(h8 h).1.isDoublyEven, (h8 h).2.isDoublyEven⟩) (fun h ↦ Or.inr (hn8 h))⟩

/-- Every binary Type I code $C$ of length $n \ge 4$ has either two distinct doubly-even self-dual
neighbors or two distinct singly-even (Type I) self-dual neighbors. -/
theorem exists_two_doublyEven_or_singlyEven_neighbors_of_four_le
    {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) (hn4 : 4 ≤ Fintype.card ι) :
    ∃ C₁ C₂ : LinearCode (ZMod 2) ι, C₁ ≠ C₂ ∧ AreNeighbors C C₁ ∧ AreNeighbors C C₂ ∧
      ((BinaryCode.IsDoublyEven C₁ ∧ BinaryCode.IsDoublyEven C₂) ∨
        (IsTypeI C₁ ∧ IsTypeI C₂)) := by
  obtain ⟨C₁, C₂, hN₁, hN₂, hne, h⟩ :=
    Coding.exists_two_doublyEven_or_singlyEven_neighbors_of_four_le hC hn4
  exact ⟨C₁, C₂, hne, hN₁, hN₂, h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.isDoublyEven, h2.isDoublyEven⟩) id⟩

/-- When $n \equiv 2 \pmod{4}$, the all-ones word `1` does not belong to $C_{\max}$. -/
theorem not_one_mem_doublyEvenSubcode_of_mod_four_eq_two {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hn : Fintype.card ι % 4 = 2) :
    (1 : ι → ZMod 2) ∉ BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal :=
  Coding.not_one_mem_doublyEvenSubcode_of_mod_four_eq_two hC hn

/-- When $n \equiv 2 \pmod{4}$ and $C$ is Type I, every $\gamma_2 \in C_{\max}^\bot \setminus C$
has odd weight and $\langle C_{\max}, \gamma_2\rangle$ is not self-dual. -/
theorem odd_hammingNorm_and_not_isSelfDual_neighborSubcode_of_mod_four_eq_two
    {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) (hn : Fintype.card ι % 4 = 2) {γ₂ : ι → ZMod 2}
    (hγ₂ : γ₂ ∈ (BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal).euclideanDual)
    (hγ₂C : γ₂ ∉ C) : Odd (hammingNorm γ₂) ∧
      ¬ (neighborSubcode (BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal) γ₂).IsSelfDual :=
  Coding.odd_hammingNorm_and_not_isSelfDual_neighborSubcode_of_mod_four_eq_two hC hn hγ₂ hγ₂C

/-- Length-10 counterexample (`counterexampleCode10`): $\gamma_2 \in C_{\max}^\bot \setminus C$
has odd weight and $\langle C_{\max}, \gamma_2\rangle$ is not self-dual. -/
theorem not_isSelfDual_neighborSubcode_counterexampleCode10 {γ₂ : Fin 5 ⊕ Fin 5 → ZMod 2}
    (hγ₂ : γ₂ ∈ (BinaryCode.doublyEvenSubcode counterexampleCode10
      isTypeI_counterexampleCode10.isSelfOrthogonal).euclideanDual)
    (hγ₂C : γ₂ ∉ counterexampleCode10) : Odd (hammingNorm γ₂) ∧
      ¬ (neighborSubcode (BinaryCode.doublyEvenSubcode counterexampleCode10
        isTypeI_counterexampleCode10.isSelfOrthogonal) γ₂).IsSelfDual :=
  odd_hammingNorm_and_not_isSelfDual_neighborSubcode_of_mod_four_eq_two
    isTypeI_counterexampleCode10 (by decide) hγ₂ hγ₂C

/-- Concrete counterexample at length $n = 2$: `counterexampleCode2` has no neighbors. -/
theorem not_exists_areNeighbors_counterexampleCode2 :
    ¬ ∃ C' : LinearCode (ZMod 2) (Fin 1 ⊕ Fin 1), AreNeighbors counterexampleCode2 C' :=
  Coding.not_exists_areNeighbors_of_card_eq_two (by decide)

/-- Universal disproof of the unguarded neighbor-existence claim without $n \ge 4$. -/
theorem not_forall_exists_two_neighbors_of_isTypeI :
    ¬ ∀ (n : ℕ) (C : LinearCode (ZMod 2) (Fin n)), IsTypeI C →
        ∃ C₁ C₂ : LinearCode (ZMod 2) (Fin n), C₁ ≠ C₂ ∧ AreNeighbors C C₁ ∧ AreNeighbors C C₂ ∧
          ((BinaryCode.IsDoublyEven C₁ ∧ BinaryCode.IsDoublyEven C₂) ∨
            (IsTypeI C₁ ∧ IsTypeI C₂)) := by
  intro h; obtain ⟨C, hI, hno⟩ := Coding.exists_isTypeI_not_exists_areNeighbors
  obtain ⟨C₁, _, _, hN₁, _⟩ := h 2 C hI; exact hno ⟨C₁, hN₁⟩

end Theorem3_1

/-! ### Section 3: Theorem 3.2 and Search Remark -/

section Theorem3_2

variable {ι : Type*} [Fintype ι]

/-- For Type I $C_1$ and doubly-even neighbor $C_2$, $C_1 \cap C_2 = C_{\max}(C_1)$. -/
theorem inf_eq_doublyEvenSubcode_of_areNeighbors {C₁ C₂ : LinearCode (ZMod 2) ι}
    (hC₁ : IsTypeI C₁) (hC₂ : BinaryCode.IsDoublyEven C₂) (hN : AreNeighbors C₁ C₂) :
    C₁ ⊓ C₂ = BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal :=
  Coding.inf_eq_doublyEvenSubcode_of_areNeighbors hC₁ hC₂ hN

/-- For Type I $C_1$ and doubly-even neighbor $C_2$, any
$c \in (C_1 \cap C_2)^\bot \setminus C_1$ is doubly-even. -/
theorem isDoublyEvenWord_of_mem_dual_inf_of_not_mem {C₁ C₂ : LinearCode (ZMod 2) ι}
    (hC₁ : IsTypeI C₁) (hC₂ : BinaryCode.IsDoublyEven C₂) (hN : AreNeighbors C₁ C₂)
    {c : ι → ZMod 2} (hc : c ∈ (C₁ ⊓ C₂).euclideanDual) (hc₁ : c ∉ C₁) : IsDoublyEvenWord c :=
  Coding.isDoublyEvenWord_of_mem_dual_inf_of_not_mem hC₁ hC₂ hN hc hc₁

/-- For Type I $C_1$ and doubly-even neighbor $C_2$, $c \in (C_1 \cap C_2)^\bot$ is
singly-even iff $c \in C_1 \setminus (C_1 \cap C_2)$. -/
theorem mem_left_of_mem_dual_inf_of_isSinglyEvenWord {C₁ C₂ : LinearCode (ZMod 2) ι}
    (hC₁ : IsTypeI C₁) (hC₂ : BinaryCode.IsDoublyEven C₂) (hN : AreNeighbors C₁ C₂)
    {c : ι → ZMod 2} (hc : c ∈ (C₁ ⊓ C₂).euclideanDual) :
    IsSinglyEvenWord c ↔ c ∈ C₁ ∧ c ∉ C₁ ⊓ C₂ := by
  refine ⟨fun hse ↦ ⟨Coding.mem_left_of_mem_dual_inf_of_isSinglyEvenWord hC₁ hC₂ hN hc hse,
      fun hinf ↦ hse.not_four_dvd (BinaryCode.isDoublyEven_iff.mp hC₂ c hinf.2)⟩,
    fun ⟨hc₁, hnot⟩ ↦ Coding.isSinglyEvenWord_iff.mpr
      ⟨BinaryCode.isEven_iff.mp hC₁.isEven c hc₁, fun h4 ↦ hnot ?_⟩⟩
  rw [Coding.inf_eq_doublyEvenSubcode_of_areNeighbors hC₁ hC₂ hN]
  exact (BinaryCode.mem_doublyEvenSubcode _).mpr ⟨hc₁, h4⟩

/-- For Type I $(n, k, d)$-code $C_1$ and doubly-even neighbor $C_2$, every singly-even
$c \in (C_1 \cap C_2)^\bot$ satisfies $c \in C_1$ and $d \le w(c) \le n - d$. -/
theorem hammingNorm_bounds_of_mem_dual_inf_of_isSinglyEvenWord
    {C₁ C₂ : LinearCode (ZMod 2) ι} {n k d : ℕ} (hC₁ : IsTypeI C₁)
    (hNKD : IsBinaryNKDCode C₁ n k d) (hC₂ : BinaryCode.IsDoublyEven C₂)
    (hN : AreNeighbors C₁ C₂) {c : ι → ZMod 2} (hc : c ∈ (C₁ ⊓ C₂).euclideanDual)
    (hse : IsSinglyEvenWord c) : c ∈ C₁ ∧ d ≤ hammingNorm c ∧ hammingNorm c ≤ n - d := by
  have hb := Coding.hammingNorm_bounds_of_mem_dual_inf_of_isSinglyEvenWord hC₁ hC₂ hN hc hse
  rwa [hNKD.hammingMinDist_eq, hNKD.card_eq] at hb

/-- Equivalent form indexed by the dual of the maximal doubly-even subcode $C_{k-1}$. -/
theorem hammingNorm_bounds_of_mem_dual_doublyEvenSubcode_of_isSinglyEvenWord
    {C₁ C₂ : LinearCode (ZMod 2) ι} {n k d : ℕ} (hC₁ : IsTypeI C₁)
    (hNKD : IsBinaryNKDCode C₁ n k d) (hC₂ : BinaryCode.IsDoublyEven C₂)
    (hN : AreNeighbors C₁ C₂) {c : ι → ZMod 2}
    (hc : c ∈ (BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal).euclideanDual)
    (hse : IsSinglyEvenWord c) : c ∈ C₁ ∧ d ≤ hammingNorm c ∧ hammingNorm c ≤ n - d := by
  rw [← Coding.inf_eq_doublyEvenSubcode_of_areNeighbors hC₁ hC₂ hN] at hc
  exact hammingNorm_bounds_of_mem_dual_inf_of_isSinglyEvenWord hC₁ hNKD hC₂ hN hc hse

/-- Remark: no singly-even word in $C_{k-1}^\bot$ has Hamming weight strictly less than $d$. -/
theorem not_exists_isSinglyEvenWord_lt_of_mem_dual_doublyEvenSubcode
    {C₁ C₂ : LinearCode (ZMod 2) ι} {n k d : ℕ} (hC₁ : IsTypeI C₁)
    (hNKD : IsBinaryNKDCode C₁ n k d) (hC₂ : BinaryCode.IsDoublyEven C₂)
    (hN : AreNeighbors C₁ C₂) :
    ¬ ∃ c ∈ (BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal).euclideanDual,
        IsSinglyEvenWord c ∧ hammingNorm c < d := by
  rintro ⟨c, hc, hse, hlt⟩
  have := hammingNorm_bounds_of_mem_dual_doublyEvenSubcode_of_isSinglyEvenWord
    hC₁ hNKD hC₂ hN hc hse; omega

end Theorem3_2

/-! ### Section 4: Row-by-Row Generator Matrix Search Operators -/

section SearchOperators

/-- Appends a new bottom row `v` to a $k' \times n$ binary matrix `G`. -/
@[nolint defsWithUnderscore]
def extendMatrixRow {k' n : ℕ} (G : Matrix (Fin k') (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) : Matrix (Fin (k' + 1)) (Fin n) (ZMod 2) := Fin.snoc G v
/-- Definitional expansion of `extendMatrixRow`. -/
theorem extendMatrixRow_def {k' n : ℕ} (G : Matrix (Fin k') (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) : extendMatrixRow G v = Fin.snoc G v := (rfl)
/-- The first $k'$ rows of `extendMatrixRow G v` coincide with the rows of `G`. -/
@[simp, grind =]
theorem extendMatrixRow_castSucc {k' n : ℕ} (G : Matrix (Fin k') (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) (i : Fin k') : extendMatrixRow G v (Fin.castSucc i) = G i :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin n → ZMod 2) v G i
/-- The last row of `extendMatrixRow G v` is the newly adjoined row `v`. -/
@[simp, grind =]
theorem extendMatrixRow_last {k' n : ℕ} (G : Matrix (Fin k') (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) : extendMatrixRow G v (Fin.last k') = v :=
  Fin.snoc_last (α := fun _ ↦ Fin n → ZMod 2) v G

/-- The set of $1 \times n$ starter matrices whose unique row has Hamming weight `d`. -/
@[nolint defsWithUnderscore]
def starterMatrices (n d : ℕ) : Finset (Matrix (Fin 1) (Fin n) (ZMod 2)) :=
  Finset.univ.filter fun G ↦ hammingNorm (G.row 0) = d
/-- Definitional expansion of `starterMatrices`. -/
theorem starterMatrices_def (n d : ℕ) :
    starterMatrices n d = Finset.univ.filter fun G ↦ hammingNorm (G.row 0) = d := (rfl)
/-- Membership in `starterMatrices`. -/
@[simp, grind =]
theorem mem_starterMatrices {n d : ℕ} {G : Matrix (Fin 1) (Fin n) (ZMod 2)} :
    G ∈ starterMatrices n d ↔ hammingNorm (G.row 0) = d := by simp [starterMatrices]

/-- The `children` operator returning all $(k' + 1) \times n$ extensions of `G` passing `P`. -/
@[nolint defsWithUnderscore]
def childrenMatrices {k' n : ℕ} (P : Matrix (Fin (k' + 1)) (Fin n) (ZMod 2) → Prop)
    [DecidablePred P] (G : Matrix (Fin k') (Fin n) (ZMod 2)) :
    Finset (Matrix (Fin (k' + 1)) (Fin n) (ZMod 2)) :=
  (Finset.univ.image (extendMatrixRow G)).filter P
/-- Definitional expansion of `childrenMatrices`. -/
theorem childrenMatrices_def {k' n : ℕ} (P : Matrix (Fin (k' + 1)) (Fin n) (ZMod 2) → Prop)
    [DecidablePred P] (G : Matrix (Fin k') (Fin n) (ZMod 2)) :
    childrenMatrices P G = (Finset.univ.image (extendMatrixRow G)).filter P := (rfl)
/-- Membership in `childrenMatrices`. -/
@[simp, grind =]
theorem mem_childrenMatrices {k' n : ℕ} {P : Matrix (Fin (k' + 1)) (Fin n) (ZMod 2) → Prop}
    [DecidablePred P] {G : Matrix (Fin k') (Fin n) (ZMod 2)}
    {G' : Matrix (Fin (k' + 1)) (Fin n) (ZMod 2)} :
    G' ∈ childrenMatrices P G ↔ (∃ v : Fin n → ZMod 2, extendMatrixRow G v = G') ∧ P G' := by
  simp [childrenMatrices]

/-- Recursive `descendants` operator iterating `childrenMatrices` for `r` row extensions from
a $k' \times n$ matrix `G`. -/
@[nolint defsWithUnderscore]
def descendantsMatrices {n : ℕ} (P : ∀ m, Matrix (Fin m) (Fin n) (ZMod 2) → Prop)
    [∀ m, DecidablePred (P m)] {k' : ℕ} :
    ∀ r : ℕ, Matrix (Fin k') (Fin n) (ZMod 2) → Finset (Matrix (Fin (k' + r)) (Fin n) (ZMod 2))
  | 0, G => {G}
  | r + 1, G => (descendantsMatrices P r G).biUnion fun H ↦ childrenMatrices (P (k' + r + 1)) H
/-- Base case (`0` extensions) of `descendantsMatrices`. -/
theorem descendantsMatrices_zero {n k' : ℕ} (P : ∀ m, Matrix (Fin m) (Fin n) (ZMod 2) → Prop)
    [∀ m, DecidablePred (P m)] (G : Matrix (Fin k') (Fin n) (ZMod 2)) :
    descendantsMatrices P 0 G = {G} := (rfl)
/-- Recursive step (`r + 1` extensions) of `descendantsMatrices`. -/
theorem descendantsMatrices_succ {n k' r : ℕ} (P : ∀ m, Matrix (Fin m) (Fin n) (ZMod 2) → Prop)
    [∀ m, DecidablePred (P m)] (G : Matrix (Fin k') (Fin n) (ZMod 2)) :
    descendantsMatrices P (r + 1) G =
      (descendantsMatrices P r G).biUnion fun H ↦ childrenMatrices (P (k' + r + 1)) H := (rfl)
/-- Membership in `descendantsMatrices` at `0` extensions. -/
@[simp, grind =]
theorem mem_descendantsMatrices_zero {n k' : ℕ} {P : ∀ m, Matrix (Fin m) (Fin n) (ZMod 2) → Prop}
    [∀ m, DecidablePred (P m)] {G G' : Matrix (Fin k') (Fin n) (ZMod 2)} :
    G' ∈ descendantsMatrices P 0 G ↔ G' = G := by
  rw [descendantsMatrices_zero, Finset.mem_singleton]
/-- Membership in `descendantsMatrices` at `r + 1` extensions. -/
@[simp, grind =]
theorem mem_descendantsMatrices_succ {n k' r : ℕ}
    {P : ∀ m, Matrix (Fin m) (Fin n) (ZMod 2) → Prop} [∀ m, DecidablePred (P m)]
    {G : Matrix (Fin k') (Fin n) (ZMod 2)} {G' : Matrix (Fin (k' + (r + 1))) (Fin n) (ZMod 2)} :
    G' ∈ descendantsMatrices P (r + 1) G ↔
      ∃ H ∈ descendantsMatrices P r G, G' ∈ childrenMatrices (P (k' + r + 1)) H := by
  rw [descendantsMatrices_succ, Finset.mem_biUnion]

/-- Every matrix in `descendantsMatrices P r G` preserves `G` on its first `k'` rows. -/
theorem row_castAdd_eq_of_mem_descendantsMatrices {n k' : ℕ}
    {P : ∀ m, Matrix (Fin m) (Fin n) (ZMod 2) → Prop} [∀ m, DecidablePred (P m)] :
    ∀ (r : ℕ) {G : Matrix (Fin k') (Fin n) (ZMod 2)}
      {G' : Matrix (Fin (k' + r)) (Fin n) (ZMod 2)},
      G' ∈ descendantsMatrices P r G → ∀ i : Fin k', G' (Fin.castAdd r i) = G i
  | 0, _, _, hG', i => by rw [mem_descendantsMatrices_zero.mp hG']; rfl
  | r + 1, _, _, hG', i => by
    obtain ⟨_, hH, hchild⟩ := mem_descendantsMatrices_succ.mp hG'
    obtain ⟨⟨_, rfl⟩, _⟩ := mem_childrenMatrices.mp hchild
    rw [show (Fin.castAdd (r + 1) i : Fin (k' + (r + 1))) = Fin.castSucc (Fin.castAdd r i) from
      Fin.ext rfl, extendMatrixRow_castSucc]
    exact row_castAdd_eq_of_mem_descendantsMatrices r hH i

/-- Every matrix in `descendantsMatrices P (r + 1) G` satisfies `P (k' + r + 1)`. -/
theorem pred_of_mem_descendantsMatrices_succ {n k' r : ℕ}
    {P : ∀ m, Matrix (Fin m) (Fin n) (ZMod 2) → Prop} [∀ m, DecidablePred (P m)]
    {G : Matrix (Fin k') (Fin n) (ZMod 2)} {G' : Matrix (Fin (k' + (r + 1))) (Fin n) (ZMod 2)}
    (hG' : G' ∈ descendantsMatrices P (r + 1) G) : P (k' + r + 1) G' :=
  (mem_childrenMatrices.mp (mem_descendantsMatrices_succ.mp hG').choose_spec.2).2

/-- Non-emptiness of `descendantsMatrices` under valid one-row extensions. -/
theorem nonempty_descendantsMatrices {n k' : ℕ} {P : ∀ m, Matrix (Fin m) (Fin n) (ZMod 2) → Prop}
    [∀ m, DecidablePred (P m)] {G : Matrix (Fin k') (Fin n) (ZMod 2)} (hG : P k' G)
    (hstep : ∀ m, k' ≤ m → ∀ H : Matrix (Fin m) (Fin n) (ZMod 2),
      P m H → ∃ v : Fin n → ZMod 2, P (m + 1) (extendMatrixRow H v))
    (r : ℕ) : (descendantsMatrices P r G).Nonempty := by
  suffices h : ∀ r, ∃ H ∈ descendantsMatrices P r G, P (k' + r) H from (h r).imp fun _ h ↦ h.1
  intro r; induction r with
  | zero => exact ⟨G, mem_descendantsMatrices_zero.mpr rfl, hG⟩
  | succ r ih =>
    obtain ⟨H, hH, hPH⟩ := ih; obtain ⟨v, hv⟩ := hstep (k' + r) (Nat.le_add_right k' r) H hPH
    exact ⟨extendMatrixRow H v, mem_descendantsMatrices_succ.mpr
      ⟨H, hH, mem_childrenMatrices.mpr ⟨⟨v, rfl⟩, hv⟩⟩, hv⟩

end SearchOperators

/-! ### Section 5: Intended-Domain Benchmark Witnesses and Table 2 -/

section Witnesses

private lemma hammingMinDist_eq_of_dvd {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}
    {d : ℕ} (hd : 0 < d) (hdvd : ∀ x ∈ C, d ∣ hammingNorm x) {c : ι → ZMod 2} (hc : c ∈ C)
    (hcw : hammingNorm c = d) : (C : Set (ι → ZMod 2)).hammingMinDist = d := by
  have hc0 : c ≠ 0 := by rintro rfl; rw [hammingNorm_zero] at hcw; omega
  have hadd : C.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    rw [← Submodule.mem_toAddSubgroup, hbot, AddSubgroup.mem_bot] at hc; exact hc0 hc
  refine le_antisymm (le_trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0) hcw.le) ?_
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hadd]
  exact fun x hx hx0 ↦ Nat.le_of_dvd (hammingNorm_pos_iff.mpr hx0) (hdvd x hx)

/-- The $4 \times 4$ right block $A_8^{\mathrm{I}} = I_4$ for the $(8, 4, 2)$ code $C_2^4$. -/
@[nolint defsWithUnderscore]
def witnessMatrixA8TypeI : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1
/-- The $(8, 4, 2)$ binary Type I code generated by $(I_4 \mid I_4)$. -/
@[nolint defsWithUnderscore]
def witnessCode8TypeI : LinearCode (ZMod 2) (Fin 4 ⊕ Fin 4) :=
  (standardGeneratorMatrix witnessMatrixA8TypeI).generatedBy

/-- `witnessCode8TypeI` is a Type I code. -/
theorem isTypeI_witnessCode8TypeI : IsTypeI witnessCode8TypeI := by
  rw [isTypeI_iff_exists_isSinglyEvenWord]
  refine ⟨by rw [witnessCode8TypeI, isSelfDual_generatedBy_standardGeneratorMatrix_iff]; decide,
    (standardGeneratorMatrix witnessMatrixA8TypeI).row 0, Matrix.row_mem_generatedBy _ 0, ?_⟩
  rw [isSinglyEvenWord_iff, hammingNorm_row_standardGeneratorMatrix]; decide

/-- `witnessCode8TypeI` is a binary $(8, 4, 2)$-code. -/
theorem isBinaryNKDCode_witnessCode8TypeI : IsBinaryNKDCode witnessCode8TypeI 8 4 2 :=
  isBinaryNKDCode_iff.mpr ⟨by decide, finrank_generatedBy_standardGeneratorMatrix _,
    hammingMinDist_eq_of_dvd (by decide)
      (fun x hx ↦ even_iff_two_dvd.mp
        (BinaryCode.isEven_iff.mp isTypeI_witnessCode8TypeI.isEven x hx))
      (Matrix.row_mem_generatedBy _ 0) (by rw [hammingNorm_row_standardGeneratorMatrix]; decide)⟩

/-- The $4 \times 4$ right block $A_8^{\mathrm{II}} = J_4 - I_4$ of $(8, 4, 4)$ code $E_8$. -/
@[nolint defsWithUnderscore]
def witnessMatrixA8TypeII : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]
/-- The $(8, 4, 4)$ binary Type II extended Hamming code $E_8$. -/
@[nolint defsWithUnderscore]
def witnessCode8TypeII : LinearCode (ZMod 2) (Fin 4 ⊕ Fin 4) :=
  (standardGeneratorMatrix witnessMatrixA8TypeII).generatedBy

/-- `witnessCode8TypeII` is doubly-even. -/
theorem isDoublyEven_witnessCode8TypeII : BinaryCode.IsDoublyEven witnessCode8TypeII := by
  rw [witnessCode8TypeII, BinaryCode.isDoublyEven_generatedBy_iff]
  exact ⟨fun r ↦ by rw [hammingNorm_row_standardGeneratorMatrix]; revert r; decide,
    by rw [mul_transpose_standardGeneratorMatrix]; decide⟩

/-- `witnessCode8TypeII` is a Type II code. -/
theorem isTypeII_witnessCode8TypeII : BinaryCode.IsTypeII witnessCode8TypeII :=
  isDoublyEven_witnessCode8TypeII.isTypeII <| by
    rw [witnessCode8TypeII, isSelfDual_generatedBy_standardGeneratorMatrix_iff]; decide

/-- `witnessCode8TypeII` is a binary $(8, 4, 4)$-code. -/
theorem isBinaryNKDCode_witnessCode8TypeII : IsBinaryNKDCode witnessCode8TypeII 8 4 4 :=
  isBinaryNKDCode_iff.mpr ⟨by decide, finrank_generatedBy_standardGeneratorMatrix _,
    hammingMinDist_eq_of_dvd (by decide)
      (BinaryCode.isDoublyEven_iff.mp isDoublyEven_witnessCode8TypeII)
      (Matrix.row_mem_generatedBy _ 0) (by rw [hammingNorm_row_standardGeneratorMatrix]; decide)⟩

/-- `witnessCode8TypeI` and `witnessCode8TypeII` are self-dual neighbors of length $8$. -/
theorem areNeighbors_witnessCode8 : AreNeighbors witnessCode8TypeI witnessCode8TypeII := by
  rw [areNeighbors_iff]
  refine ⟨isTypeI_witnessCode8TypeI.isSelfDual, isTypeII_witnessCode8TypeII.isSelfDual, ?_⟩
  have hle : witnessCode8TypeI ⊓ witnessCode8TypeII ≤ BinaryCode.doublyEvenSubcode
      witnessCode8TypeI isTypeI_witnessCode8TypeI.isSelfOrthogonal := fun x ⟨hx₁, hx₂⟩ ↦
    (BinaryCode.mem_doublyEvenSubcode _).mpr
      ⟨hx₁, BinaryCode.isDoublyEven_iff.mp isDoublyEven_witnessCode8TypeII x hx₂⟩
  have hupper : Module.finrank (ZMod 2) ↥(witnessCode8TypeI ⊓ witnessCode8TypeII) ≤ 3 := by
    have := Submodule.finrank_mono hle
    have := finrank_doublyEvenSubcode_add_one_of_isTypeI isTypeI_witnessCode8TypeI
    have : Module.finrank (ZMod 2) witnessCode8TypeI = 4 :=
      finrank_generatedBy_standardGeneratorMatrix _
    omega
  let G₁ := standardGeneratorMatrix witnessMatrixA8TypeI
  let G₂ := standardGeneratorMatrix witnessMatrixA8TypeII
  let H : Matrix (Fin 3) (Fin 4 ⊕ Fin 4) (ZMod 2) :=
    Matrix.of fun i : Fin 3 ↦ G₁.row 0 + G₁.row i.succ
  have hH_le : H.generatedBy ≤ witnessCode8TypeI ⊓ witnessCode8TypeII := by
    rw [Matrix.generatedBy_le_iff]; intro i
    have hrow : H.row i = G₂.row 0 + G₂.row i.succ := by
      dsimp [H, G₁, G₂]; simp only [standardGeneratorMatrix_def]; revert i; decide
    exact ⟨witnessCode8TypeI.add_mem (G₁.row_mem_generatedBy 0) (G₁.row_mem_generatedBy i.succ),
      hrow ▸ witnessCode8TypeII.add_mem (G₂.row_mem_generatedBy 0)
        (G₂.row_mem_generatedBy i.succ)⟩
  have hH_li : LinearIndependent (ZMod 2) H.row := by
    rw [Fintype.linearIndependent_iff]; dsimp [H, G₁]; rw [standardGeneratorMatrix_def]; decide
  have hlower := Submodule.finrank_mono hH_le
  rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hH_li, Fintype.card_fin] at hlower
  have : Fintype.card (Fin 4 ⊕ Fin 4) / 2 = 4 := by decide
  omega

/-- The $6 \times 6$ right block $A_{12}$ of $G = (I_6 \mid A_{12})$ for `witnessCode12`. -/
@[nolint defsWithUnderscore]
def witnessMatrixA12 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 0; 1, 1, 1, 1, 0, 1; 1, 0, 0, 0, 1, 1;
     0, 1, 0, 0, 1, 1; 0, 0, 1, 0, 1, 1; 0, 0, 0, 1, 1, 1]
/-- The binary Type I $(12, 6, 4)$-code generated by $G = (I_6 \mid A_{12})$. -/
@[nolint defsWithUnderscore]
def witnessCode12 : LinearCode (ZMod 2) (Fin 6 ⊕ Fin 6) :=
  (standardGeneratorMatrix witnessMatrixA12).generatedBy

/-- `witnessMatrixA12` satisfies `IsOrderedPrefixMatrix` with $t = 5$ leading ones in row $0$. -/
theorem isOrderedPrefixMatrix_witnessMatrixA12 : IsOrderedPrefixMatrix witnessMatrixA12 := by
  rw [isOrderedPrefixMatrix_iff, hasDecreasingRowWeights_iff, hasLeadingOnesFirstRow_iff]
  refine ⟨by decide, 5, by decide, by decide, fun i hi j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> revert hi <;> decide

/-- `witnessCode12` is Euclidean self-dual. -/
theorem isSelfDual_witnessCode12_6_4 : witnessCode12.IsSelfDual := by
  rw [witnessCode12, isSelfDual_generatedBy_standardGeneratorMatrix_iff]; decide

/-- `standardGeneratorMatrix witnessMatrixA12` has `2` singly-even rows. -/
@[simp]
theorem card_singlyEvenRows_witnessMatrixA12 :
    (singlyEvenRows (standardGeneratorMatrix witnessMatrixA12)).card = 2 := by
  rw [singlyEvenRows_def, standardGeneratorMatrix_def]; simp only [isSinglyEvenWord_iff]; decide

/-- `witnessCode12` is a binary Type I code. -/
theorem isTypeI_witnessCode12_6_4 : IsTypeI witnessCode12 := by
  rw [isTypeI_iff_exists_isSinglyEvenWord]
  refine ⟨isSelfDual_witnessCode12_6_4, (standardGeneratorMatrix witnessMatrixA12).row 0,
    Matrix.row_mem_generatedBy _ 0, ?_⟩
  rw [isSinglyEvenWord_iff, hammingNorm_row_standardGeneratorMatrix]; decide

/-- `witnessCode12` is a binary $(12, 6, 4)$-code. -/
theorem isBinaryNKDCode_witnessCode12_6_4 : IsBinaryNKDCode witnessCode12 12 6 4 := by
  rw [isBinaryNKDCode_iff]
  refine ⟨by decide, finrank_generatedBy_standardGeneratorMatrix _, ?_⟩
  let G := standardGeneratorMatrix witnessMatrixA12
  have hr2_mem : G.row 2 ∈ witnessCode12 := G.row_mem_generatedBy 2
  have hr2_wt : hammingNorm ((standardGeneratorMatrix witnessMatrixA12).row 2) = 4 := by
    rw [hammingNorm_row_standardGeneratorMatrix]; decide
  have hr2_ne : G.row 2 ≠ 0 := fun h0 ↦ by rw [h0] at hr2_wt; simp at hr2_wt
  have hadd : witnessCode12.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    rw [← Submodule.mem_toAddSubgroup, hbot, AddSubgroup.mem_bot] at hr2_mem; exact hr2_ne hr2_mem
  refine le_antisymm (le_trans (Set.hammingMinDist_le_hammingNorm witnessCode12.zero_mem
    hr2_mem hr2_ne) hr2_wt.le) ?_
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hadd]
  rintro x hx hx0; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  have ha0 : a ≠ 0 := fun h0 ↦ hx0 (h0 ▸ Matrix.zero_vecMul G)
  change 4 ≤ hammingNorm (a ᵥ* standardGeneratorMatrix witnessMatrixA12)
  rw [standardGeneratorMatrix_def]
  exact (by decide : ∀ a : Fin 6 → ZMod 2, a ≠ 0 → 4 ≤ hammingNorm
    (a ᵥ* Matrix.fromCols (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) witnessMatrixA12)) a ha0

/-- No binary self-dual `(28, 12, 6)`-code exists (`2 * 12 ≠ 28`). -/
theorem not_exists_selfDual_28_12_6 {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι) :
    ¬ (C.IsSelfDual ∧ IsBinaryNKDCode C 28 12 6) := by
  rintro ⟨hSD, hNKD⟩; have := two_mul_eq_of_isSelfDual hSD hNKD; omega

end Witnesses

end Papers.arxiv_2110_09244

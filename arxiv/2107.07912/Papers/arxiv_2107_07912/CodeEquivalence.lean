module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, James Dixon, "The equivalence
   of linear codes implies semi-linear equivalence", arXiv:2107.07912 (v1),
   https://arxiv.org/abs/2107.07912. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PrescribedDistance
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Semilinear.Basic

import TauCeti.InformationTheory.Coding.Systematic.RowReduction

/-!
# Code Equivalence, Standard-Form Generator Identities, and Coordinate Shift Additivity

This module formalizes Section 1 and the first part of Section 2 of Simeon Ball and James Dixon,
*The equivalence of linear codes implies semi-linear equivalence* (`arXiv:2107.07912v1`):

1. **General equivalence of codes (`coordPermMap`, `codeEquivMap`, `IsCodeEquivalent`)**:
   coordinate relabelling combined with arbitrary coordinatewise symbol permutations
   $\sigma_i \in \mathrm{Sym}(F)$, Hamming distance invariance $d(u, v) = d(\psi(u), \psi(v))$,
   equivalence-relation laws, cardinality and minimum-distance preservation, and bridges from
   monomial (`TauCeti.IsMonomialEquivalent`) and semilinear (`TauCeti.IsSemilinearEquivalent`)
   equivalence to general code equivalence.
2. **Standard-form generator matrices (`standardGenMatrix`) and joint systematic reduction**:
   representation of $k$-dimensional linear codes via $[I_k \mid M]$, proof that coordinatewise
   equivalence between a standard-form code and another $k$-dimensional code over a finite field
   automatically makes the first $k$ coordinates an information set of the target code, and
   formalization of Equations (1)–(5).
3. **Additivity of shifted coordinate permutations and zero-centering**:
   additivity of $\tau_r(x) = \sigma_r(x) - \sigma_r(0)$ on every non-identity column of weight at
   least $2$, bidirectional additivity transfer between row $j$ and column $r$ whenever
   $\alpha_{jr} \neq 0$, the sharp repaired additivity lemma across all coordinates, a concrete
   counterexample over $\mathbb{F}_5$ when an information row is decoupled from all columns of
   weight at least $2$, and the unconditional zero-centering theorem showing that
   $(\tau_1(u_1), \ldots, \tau_n(u_n)) \in \mathcal{B}$ for all $u \in \mathcal{A}$.

## Main declarations

* `Papers.arxiv_2107_07912.coordPermMap`, `Papers.arxiv_2107_07912.codeEquivMap`:
  coordinatewise symbol permutation and combined coordinate/symbol permutation on `ι → F`.
* `Papers.arxiv_2107_07912.hammingDist_coordPermMap`,
  `Papers.arxiv_2107_07912.hammingDist_codeEquivMap`: preservation of Hamming distance.
* `Papers.arxiv_2107_07912.IsCodeEquivalent`: equivalence of codes under coordinate permutation
  and coordinatewise symbol permutations.
* `Papers.arxiv_2107_07912.isCodeEquivalent_of_isMonomialEquivalent`,
  `Papers.arxiv_2107_07912.isCodeEquivalent_of_isSemilinearEquivalent`: linear and semilinear
  equivalence imply general code equivalence.
* `Papers.arxiv_2107_07912.standardGenMatrix`: standard-form generator matrix `[1 | M]`.
* `Papers.arxiv_2107_07912.shiftPerm`, `Papers.arxiv_2107_07912.coordShiftMap`:
  zero-centered coordinate permutation $\tau_j(x) = \sigma_j(x) - \sigma_j(0)$.
* `Papers.arxiv_2107_07912.sum_mul_perm_inl_eq_perm_inr_sum`,
  `Papers.arxiv_2107_07912.mul_perm_inl_add_sum_erase_eq_perm_inr`,
  `Papers.arxiv_2107_07912.sum_mul_perm_inl_zero_eq_perm_inr_zero`,
  `Papers.arxiv_2107_07912.sum_perm_inr_sub_card_pred_mul_zero_eq`,
  `Papers.arxiv_2107_07912.sum_shiftPerm_inr_eq_shiftPerm_inr_sum`,
  `Papers.arxiv_2107_07912.mul_shiftPerm_inl_eq_shiftPerm_inr_mul`: Equations (1)–(5) and the
  single-entry shift relation $\beta_{jr} \tau_j(x) = \tau_r(\alpha_{jr} x)$.
* `Papers.arxiv_2107_07912.shiftPerm_inr_add_of_two_nonzeros`,
  `Papers.arxiv_2107_07912.shiftPerm_inl_add_iff_shiftPerm_inr_add_of_ne_zero`,
  `Papers.arxiv_2107_07912.shiftPerm_add_of_row_incident_heavy_col`,
  `Papers.arxiv_2107_07912.exists_counterexample_additivelemma`,
  `Papers.arxiv_2107_07912.not_additivelemma`,
  `Papers.arxiv_2107_07912.not_additivelemma_of_two_le_minDist`,
  `Papers.arxiv_2107_07912.nonvacuity_additivelemma`: local and global repaired forms of Lemma 2
  together with a concrete counterexample over `ZMod 5`, formal refutations (`¬ ∀ ...`), and
  a standing-hypothesis non-vacuity witness.
* `Papers.arxiv_2107_07912.coordShiftMap_mem_of_coordPermMap_mem`,
  `Papers.arxiv_2107_07912.coordShiftMap_image_eq`: Lemma 3.

## Source correspondence

* `main.tex` (`arXiv:2107.07912v1`):
  * Section 1, lines 71–93 (code equivalence, Hamming distance preservation, linear and semilinear
    equivalence) and line 101 (reverse implication of `\label{mainthm}`).
  * Section 2, lines 109–206 (`\label{eq0}`, and Lemma 2 `\label{additivelemma}`).
  * Section 2, lines 210–238 (Lemma 3 `\label{itsadditive}`).

## Formalization notes

* In Lemma 2 (`\label{additivelemma}`, lines 116–206 of `arXiv:2107.07912v1`), the hypothesis that
  not all columns of $A$ and $B$ have weight one guarantees additivity of $\tau_r$ for every
  column $r$ of weight at least $2$ and transfers additivity via
  $\beta_{jr}\tau_j(a_j) = \tau_r(\alpha_{jr} a_j)$ to every information coordinate $j$ with
  $\alpha_{jr} \neq 0$ (and hence to every weight-one column supported on row $j$). However, if an
  information row $j$ has $\alpha_{jr} = 0$ for all columns $r$ of weight at least $2$ (or if a
  column of $A$ has weight $0$), $\sigma_j$ is unconstrained by any weight-$\ge 2$ parity check and
  $\tau_j$ need not be additive. We formalize the exact local additivity theorems, the sharp
  repaired global lemma (`shiftPerm_add_of_row_incident_heavy_col`), the formal refutations
  (`not_additivelemma`, `not_additivelemma_of_two_le_minDist`), and a compiling counterexample
  over `ZMod 5` (`exists_counterexample_additivelemma`) with minimum distance $2$ and dual minimum
  distance $2$. See `Papers/arxiv_2107_07912/README.md` (`## Formalization Notes` and
  `## Refuted Key Results`).
-/

public section

open Function Matrix TauCeti

namespace Papers.arxiv_2107_07912

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### Section 1: Code equivalence and Hamming distance invariance -/

section CodeEquivalence

variable {ι F : Type*}

/-- Coordinatewise symbol permutation on the word space `ι → F` applying `σ i` at coordinate `i`. -/
def coordPermMap (σ : ι → Equiv.Perm F) : (ι → F) ≃ (ι → F) :=
  Equiv.piCongrRight σ

/-- Explicit equivalence constructor equation for `coordPermMap`. -/
theorem coordPermMap_def (σ : ι → Equiv.Perm F) :
    coordPermMap σ = Equiv.piCongrRight σ := by rfl

/-- Pointwise evaluation of `coordPermMap σ` at coordinate `i`. -/
@[simp, grind =]
theorem coordPermMap_apply (σ : ι → Equiv.Perm F) (u : ι → F) (i : ι) :
    coordPermMap σ u i = σ i (u i) := by rfl

/-- Pointwise evaluation of `(coordPermMap σ).symm` at coordinate `i`. -/
@[grind =]
theorem coordPermMap_symm_apply (σ : ι → Equiv.Perm F) (u : ι → F) (i : ι) :
    (coordPermMap σ).symm u i = (σ i).symm (u i) := by rfl

/-- The inverse of `coordPermMap σ` is `coordPermMap (fun i ↦ (σ i).symm)`. -/
@[simp]
theorem coordPermMap_symm (σ : ι → Equiv.Perm F) :
    (coordPermMap σ).symm = coordPermMap (fun i ↦ (σ i).symm) := by rfl

/-- Applying identity symbol permutations leaves every word unchanged. -/
@[simp]
theorem coordPermMap_refl :
    coordPermMap (fun _ : ι ↦ Equiv.refl F) = Equiv.refl (ι → F) := by
  ext u i
  rfl

/-- Composition of coordinatewise symbol permutations composes the permutations at each
coordinate. -/
@[simp]
theorem coordPermMap_trans (σ τ : ι → Equiv.Perm F) :
    (coordPermMap σ).trans (coordPermMap τ) = coordPermMap (fun i ↦ (σ i).trans (τ i)) := by
  ext u i
  rfl

/-- Combined coordinate relabelling `α : Equiv.Perm ι` and coordinatewise symbol permutations
`σ : ι → Equiv.Perm F`, sending `u : ι → F` to `fun i ↦ σ i (u (α i))`. -/
abbrev codeEquivMap (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F) : (ι → F) ≃ (ι → F) :=
  TauCeti.hammingIsometry α σ

/-- Explicit equivalence decomposition for `codeEquivMap`. -/
theorem codeEquivMap_def (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F) :
    codeEquivMap α σ = (Equiv.arrowCongr α.symm (Equiv.refl F)).trans (coordPermMap σ) := by
  ext u i
  rfl

/-- Pointwise evaluation of `codeEquivMap α σ` at coordinate `i`. -/
@[grind =]
theorem codeEquivMap_apply (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F) (u : ι → F) (i : ι) :
    codeEquivMap α σ u i = σ i (u (α i)) :=
  TauCeti.hammingIsometry_apply α σ u i

/-- Pointwise evaluation of `(codeEquivMap α σ).symm` at coordinate `i`. -/
@[grind =]
theorem codeEquivMap_symm_apply (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F) (u : ι → F) (i : ι) :
    (codeEquivMap α σ).symm u i = (σ (α.symm i)).symm (u (α.symm i)) :=
  TauCeti.hammingIsometry_symm_apply α σ u i

/-- The inverse of `codeEquivMap α σ` is a `codeEquivMap` with `α.symm` and reindexed inverse
symbol permutations. -/
theorem codeEquivMap_symm (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F) :
    (codeEquivMap α σ).symm =
      codeEquivMap α.symm (fun i ↦ (σ (α.symm i)).symm) := by
  ext u i
  rfl

/-- With trivial coordinate permutation `1`, `codeEquivMap` reduces to `coordPermMap`. -/
@[simp]
theorem codeEquivMap_one_left (σ : ι → Equiv.Perm F) :
    codeEquivMap (1 : Equiv.Perm ι) σ = coordPermMap σ := by
  ext u i
  rfl

/-- With trivial symbol permutations and trivial coordinate permutation, `codeEquivMap` is the
identity equivalence. -/
theorem codeEquivMap_one_refl :
    codeEquivMap (1 : Equiv.Perm ι) (fun _ ↦ Equiv.refl F) = Equiv.refl (ι → F) :=
  TauCeti.hammingIsometry_refl

/-- Composition of two `codeEquivMap` transformations is again a `codeEquivMap`. -/
theorem codeEquivMap_trans (α β : Equiv.Perm ι) (σ τ : ι → Equiv.Perm F) :
    (codeEquivMap α σ).trans (codeEquivMap β τ) =
      codeEquivMap (β.trans α) (fun i ↦ (σ (β i)).trans (τ i)) :=
  TauCeti.hammingIsometry_trans α σ β τ

/-- Coordinatewise symbol permutations preserve Hamming distance between any two words. -/
@[simp]
theorem hammingDist_coordPermMap [Fintype ι] [DecidableEq F]
    (σ : ι → Equiv.Perm F) (u v : ι → F) :
    hammingDist (coordPermMap σ u) (coordPermMap σ v) = hammingDist u v :=
  hammingDist_comp (fun i x ↦ σ i x) (fun i ↦ (σ i).injective)

/-- Every combined coordinate and symbol permutation `codeEquivMap α σ` preserves Hamming distance:
$d(\psi(u), \psi(v)) = d(u, v)$. -/
theorem hammingDist_codeEquivMap [Fintype ι] [DecidableEq F]
    (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F) (u v : ι → F) :
    hammingDist (codeEquivMap α σ u) (codeEquivMap α σ v) = hammingDist u v :=
  TauCeti.hammingDist_hammingIsometry α σ u v

/-- Two codes `A, B ⊆ (ι → F)` are **equivalent** (`IsCodeEquivalent A B`) if there exist a
coordinate permutation `α : Equiv.Perm ι` and symbol permutations `σ : ι → Equiv.Perm F` such that
`codeEquivMap α σ` maps `A` bijectively onto `B`. -/
def IsCodeEquivalent (A B : Set (ι → F)) : Prop :=
  ∃ (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F), codeEquivMap α σ '' A = B

/-- Defining existential characterization of `IsCodeEquivalent`. -/
theorem isCodeEquivalent_def (A B : Set (ι → F)) :
    IsCodeEquivalent A B ↔
      ∃ (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F), codeEquivMap α σ '' A = B := Iff.rfl

/-- Unfolding equivalence for `IsCodeEquivalent`. -/
@[simp, grind =]
theorem isCodeEquivalent_iff {A B : Set (ι → F)} :
    IsCodeEquivalent A B ↔
      ∃ (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F), codeEquivMap α σ '' A = B := Iff.rfl

/-- Code equivalence is reflexive. -/
@[refl]
theorem IsCodeEquivalent.refl (A : Set (ι → F)) : IsCodeEquivalent A A :=
  ⟨1, fun _ ↦ Equiv.refl F, by simp⟩

/-- Code equivalence is symmetric. -/
@[symm]
theorem IsCodeEquivalent.symm {A B : Set (ι → F)} (h : IsCodeEquivalent A B) :
    IsCodeEquivalent B A := by
  rcases h with ⟨α, σ, rfl⟩
  refine ⟨α.symm, fun i ↦ (σ (α.symm i)).symm, ?_⟩
  rw [← codeEquivMap_symm, ← Set.image_comp]
  ext x
  simp

/-- Code equivalence is transitive. -/
@[trans]
theorem IsCodeEquivalent.trans {A B C : Set (ι → F)}
    (hAB : IsCodeEquivalent A B) (hBC : IsCodeEquivalent B C) :
    IsCodeEquivalent A C := by
  rcases hAB with ⟨α, σ, rfl⟩
  rcases hBC with ⟨β, τ, rfl⟩
  refine ⟨β.trans α, fun i ↦ (σ (β i)).trans (τ i), ?_⟩
  rw [← Set.image_comp]
  rfl

/-- Equivalent codes have the same cardinality. -/
theorem IsCodeEquivalent.card_eq {A B : Set (ι → F)} (h : IsCodeEquivalent A B) :
    Nat.card A = Nat.card B := by
  rcases h with ⟨α, σ, rfl⟩
  exact (Nat.card_image_of_injective (codeEquivMap α σ).injective A).symm

/-- Equivalent codes have the same minimum Hamming distance. -/
theorem IsCodeEquivalent.hammingMinDist_eq [Fintype ι] [DecidableEq F]
    {A B : Set (ι → F)} (h : IsCodeEquivalent A B) :
    A.hammingMinDist = B.hammingMinDist := by
  rcases h with ⟨α, σ, rfl⟩
  exact (Set.hammingMinDist_image (codeEquivMap α σ)
    (fun x _ y _ _ ↦ hammingDist_codeEquivMap α σ x y)).symm

/-- For finite codes `A` and `B` of equal cardinality, `codeEquivMap α σ` maps `A` onto `B` if and
only if `(σ_1(u_{α(1)}), …, σ_n(u_{α(n)})) ∈ B` for all `u ∈ A`. -/
theorem codeEquivMap_image_eq_iff_forall_mem_of_card_eq
    {A B : Set (ι → F)} (hB : B.Finite) (hcard : Nat.card A = Nat.card B)
    (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F) :
    codeEquivMap α σ '' A = B ↔ ∀ u ∈ A, codeEquivMap α σ u ∈ B := by
  constructor
  · intro h u hu
    rw [← h]
    exact Set.mem_image_of_mem _ hu
  · intro h
    have hsub : codeEquivMap α σ '' A ⊆ B := Set.image_subset_iff.mpr h
    apply Set.eq_of_subset_of_ncard_le hsub _ hB
    rw [Set.ncard_image_of_injective A (codeEquivMap α σ).injective, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, hcard]

/-- Characterization of `IsCodeEquivalent` for finite codes of equal cardinality via pointwise
membership `∀ u ∈ A, codeEquivMap α σ u ∈ B`. -/
theorem isCodeEquivalent_iff_forall_mem_of_card_eq
    {A B : Set (ι → F)} (hB : B.Finite) (hcard : Nat.card A = Nat.card B) :
    IsCodeEquivalent A B ↔
      ∃ (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F), ∀ u ∈ A, codeEquivMap α σ u ∈ B := by
  rw [isCodeEquivalent_iff]
  refine exists_congr fun α ↦ exists_congr fun σ ↦ ?_
  exact codeEquivMap_image_eq_iff_forall_mem_of_card_eq hB hcard α σ

end CodeEquivalence

/-! ### Bridges between linear, semilinear, and general code equivalence -/

section LinearAndSemilinearBridges

variable {ι F : Type*} [Field F]

/-- Every semilinear monomial equivalence `semilinearMonomialEquiv u e β` is a `codeEquivMap` with
coordinate permutation `e.symm` and symbol permutations `x ↦ u (e.symm i) * β x`. -/
theorem semilinearMonomialEquiv_eq_codeEquivMap
    (u : ι → Fˣ) (e : Equiv.Perm ι) (β : F ≃+* F) (x : ι → F) :
    semilinearMonomialEquiv u e β x =
      codeEquivMap e.symm
        (fun i ↦ β.toEquiv.trans (Units.mulLeft (u (e.symm i)))) x := by
  ext i
  simp [semilinearMonomialEquiv_apply]

/-- If two linear codes `A` and `B` are semilinearly equivalent (`TauCeti.IsSemilinearEquivalent`),
then they are equivalent as codes (`IsCodeEquivalent`). -/
theorem isCodeEquivalent_of_isSemilinearEquivalent
    {A B : LinearCode F ι} (h : IsSemilinearEquivalent A B) :
    IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) := by
  rcases isSemilinearEquivalent_iff.mp h with ⟨β, u, e, he⟩
  refine ⟨e.symm,
    fun i ↦ β.toEquiv.trans (Units.mulLeft (u (e.symm i))), ?_⟩
  rw [← he, Submodule.map_coe]
  ext y
  simp only [Set.mem_image, LinearEquiv.coe_coe, semilinearMonomialEquiv_eq_codeEquivMap]

/-- If two linear codes `A` and `B` are linearly (monomially) equivalent
(`TauCeti.IsMonomialEquivalent`), then they are equivalent as codes (`IsCodeEquivalent`). -/
theorem isCodeEquivalent_of_isMonomialEquivalent
    {A B : LinearCode F ι} (h : IsMonomialEquivalent A B) :
    IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) :=
  isCodeEquivalent_of_isSemilinearEquivalent h.isSemilinearEquivalent

/-- If two linear codes `A` and `B` are permutation-equivalent (`TauCeti.IsPermutationEquivalent`),
then they are equivalent as codes (`IsCodeEquivalent`). -/
theorem isCodeEquivalent_of_isPermutationEquivalent
    {A B : LinearCode F ι} (h : IsPermutationEquivalent A B) :
    IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) :=
  isCodeEquivalent_of_isMonomialEquivalent h.isMonomialEquivalent

private lemma natCard_linearCode [Finite F] [Finite ι] (C : LinearCode F ι) :
    Nat.card C = Nat.card F ^ Module.finrank F C := by
  cases nonempty_fintype F
  calc Nat.card C = Nat.card (Fin (Module.finrank F C) → F) :=
        Nat.card_congr (Module.finBasis F C).equivFun.toEquiv
    _ = Nat.card F ^ Module.finrank F C := by
        simp [Nat.card_eq_fintype_card]

/-- Two equivalent linear codes over a finite field have the same dimension. -/
theorem IsCodeEquivalent.finrank_eq [Finite F] [Finite ι]
    {A B : LinearCode F ι} (h : IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F))) :
    Module.finrank F A = Module.finrank F B := by
  cases nonempty_fintype F
  have hcard : Nat.card A = Nat.card B := h.card_eq
  rw [natCard_linearCode A, natCard_linearCode B, Nat.card_eq_fintype_card] at hcard
  exact Nat.pow_right_injective Fintype.one_lt_card hcard

/-- For two $k$-dimensional linear codes `A` and `B` over a finite field `F`, `A` and `B` are
equivalent if and only if there exist a coordinate permutation `α` and symbol permutations `σ_i`
mapping every codeword of `A` into `B`. -/
theorem isCodeEquivalent_linear_iff_forall_mem_of_finrank_eq [Finite F] [Finite ι]
    {A B : LinearCode F ι} (hdim : Module.finrank F A = Module.finrank F B) :
    IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) ↔
      ∃ (α : Equiv.Perm ι) (σ : ι → Equiv.Perm F),
        ∀ u ∈ A, codeEquivMap α σ u ∈ B := by
  have hcard : Nat.card (A : Set (ι → F)) = Nat.card (B : Set (ι → F)) := by
    change Nat.card A = Nat.card B
    rw [natCard_linearCode A, natCard_linearCode B, hdim]
  exact isCodeEquivalent_iff_forall_mem_of_card_eq (Set.toFinite (B : Set (ι → F))) hcard

end LinearAndSemilinearBridges

/-! ### Section 2: Standard-form generator matrices and joint systematic reduction -/

section StandardForm

variable {F : Type*} [Field F] {k m : ℕ}

/-- A $k \times (k + m)$ generator matrix in **standard form** $[I_k \mid M]$ on coordinates
`Fin k ⊕ Fin m`, whose initial $k \times k$ submatrix on `Sum.inl` is the identity matrix and whose
complementary $k \times m$ block on `Sum.inr` is `M`. -/
def standardGenMatrix (M : Matrix (Fin k) (Fin m) F) :
    Matrix (Fin k) (Fin k ⊕ Fin m) F :=
  Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M

/-- Explicit constructor equation for `standardGenMatrix`. -/
theorem standardGenMatrix_def (M : Matrix (Fin k) (Fin m) F) :
    standardGenMatrix M = Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M := by rfl

/-- On the first $k$ coordinates (`Sum.inl j`), `standardGenMatrix M` is the identity matrix. -/
@[simp, grind =]
theorem standardGenMatrix_apply_inl (M : Matrix (Fin k) (Fin m) F) (i j : Fin k) :
    standardGenMatrix M i (Sum.inl j) = (1 : Matrix (Fin k) (Fin k) F) i j := by rfl

/-- On the parity coordinates (`Sum.inr r`), `standardGenMatrix M` has entry `M i r`. -/
@[simp, grind =]
theorem standardGenMatrix_apply_inr (M : Matrix (Fin k) (Fin m) F) (i : Fin k) (r : Fin m) :
    standardGenMatrix M i (Sum.inr r) = M i r := by rfl

/-- Encoding a message `a : Fin k → F` by `standardGenMatrix M` reproduces `a j` at information
coordinate `Sum.inl j`. -/
@[simp]
theorem vecMul_standardGenMatrix_inl (M : Matrix (Fin k) (Fin m) F) (a : Fin k → F) (j : Fin k) :
    (a ᵥ* standardGenMatrix M) (Sum.inl j) = a j := by
  simp [standardGenMatrix_def]

/-- Encoding a message `a : Fin k → F` by `standardGenMatrix M` gives `∑ j, M j r * a j` at parity
coordinate `Sum.inr r`. -/
@[simp]
theorem vecMul_standardGenMatrix_inr (M : Matrix (Fin k) (Fin m) F) (a : Fin k → F) (r : Fin m) :
    (a ᵥ* standardGenMatrix M) (Sum.inr r) = ∑ j : Fin k, M j r * a j := by
  simp [standardGenMatrix_def, Matrix.vecMul_apply, dotProduct, mul_comm]

/-- A word `u : Fin k ⊕ Fin m → F` belongs to `(standardGenMatrix M).generatedBy` if and only if
every parity coordinate `u (Sum.inr r)` equals `∑ j : Fin k, M j r * u (Sum.inl j)`. -/
theorem mem_generatedBy_standardGenMatrix_iff {M : Matrix (Fin k) (Fin m) F}
    {u : Fin k ⊕ Fin m → F} :
    u ∈ (standardGenMatrix M).generatedBy ↔
      ∀ r : Fin m, u (Sum.inr r) = ∑ j : Fin k, M j r * u (Sum.inl j) := by
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩ r
    simp
  · intro h
    refine ⟨fun j ↦ u (Sum.inl j), ?_⟩
    ext (j | r)
    · simp
    · simp [h r]

/-- The rows of `standardGenMatrix M` are linearly independent over `F`. -/
theorem linearIndependent_row_standardGenMatrix (M : Matrix (Fin k) (Fin m) F) :
    LinearIndependent F (standardGenMatrix M).row :=
  Matrix.linearIndependent_row_one_fromCols M

/-- The linear code generated by `standardGenMatrix M` has exact dimension `k`. -/
theorem finrank_generatedBy_standardGenMatrix (M : Matrix (Fin k) (Fin m) F) :
    Module.finrank F (standardGenMatrix M).generatedBy = k := by
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (standardGenMatrix M))
    (linearIndependent_row_standardGenMatrix M)
  simpa using h.symm

/-- If two standard-form generator matrices `standardGenMatrix M₁` and `standardGenMatrix M₂`
generate the same code, then `M₁ = M₂`. -/
theorem standardGenMatrix_inj {M₁ M₂ : Matrix (Fin k) (Fin m) F}
    (h : (standardGenMatrix M₁).generatedBy = (standardGenMatrix M₂).generatedBy) :
    M₁ = M₂ := by
  ext j r
  let e1 : Fin k → F := Pi.single j 1
  have hmem : e1 ᵥ* standardGenMatrix M₁ ∈ (standardGenMatrix M₂).generatedBy := by
    rw [← h]
    exact Matrix.mem_generatedBy_iff.mpr ⟨e1, rfl⟩
  have hr := (mem_generatedBy_standardGenMatrix_iff.mp hmem) r
  rw [vecMul_standardGenMatrix_inr] at hr
  simp_rw [vecMul_standardGenMatrix_inl] at hr
  have hL : ∑ i : Fin k, M₁ i r * e1 i = M₁ j r := by
    rw [Fintype.sum_eq_single j (fun i hij ↦ by simp [e1, Pi.single_eq_of_ne hij])]
    simp [e1]
  have hR : ∑ i : Fin k, M₂ i r * e1 i = M₂ j r := by
    rw [Fintype.sum_eq_single j (fun i hij ↦ by simp [e1, Pi.single_eq_of_ne hij])]
    simp [e1]
  rw [hL, hR] at hr
  exact hr

/-- If `coordPermMap σ` maps `(standardGenMatrix M_A).generatedBy` into a $k$-dimensional linear
code `B ≤ (Fin k ⊕ Fin m → F)` over a finite field `F`, then `B` is generated by a unique
standard-form generator matrix `standardGenMatrix M_B` on the same initial $k$ coordinates. -/
theorem exists_standardGenMatrix_of_coordPermMap_mem
    (M_A : Matrix (Fin k) (Fin m) F) (B : LinearCode F (Fin k ⊕ Fin m))
    (hdim : Module.finrank F B = k) (σ : (Fin k ⊕ Fin m) → Equiv.Perm F)
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy, coordPermMap σ u ∈ B) :
    ∃ M_B : Matrix (Fin k) (Fin m) F, (standardGenMatrix M_B).generatedBy = B := by
  let proj : B →ₗ[F] (Fin k → F) :=
    (LinearMap.funLeft F F (Sum.inl : Fin k → Fin k ⊕ Fin m)).domRestrict B
  have hsurj : Function.Surjective proj := by
    intro b
    let a : Fin k → F := fun j ↦ (σ (Sum.inl j)).symm (b j)
    have hu : a ᵥ* standardGenMatrix M_A ∈ (standardGenMatrix M_A).generatedBy :=
      Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    refine ⟨⟨coordPermMap σ (a ᵥ* standardGenMatrix M_A), hσ _ hu⟩, ?_⟩
    ext j
    simp [proj, a]
  have hfin : Module.finrank F B = Module.finrank F (Fin k → F) := by
    rw [hdim, Module.finrank_fin_fun]
  have hinj : Function.Injective proj :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  let eB : B ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective proj ⟨hinj, hsurj⟩
  let M_B : Matrix (Fin k) (Fin m) F :=
    Matrix.of fun j r ↦ (eB.symm (Pi.single j 1) : Fin k ⊕ Fin m → F) (Sum.inr r)
  refine ⟨M_B, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.generatedBy_le_iff]
    intro j
    have hrow : (standardGenMatrix M_B).row j =
        (eB.symm (Pi.single j 1) : Fin k ⊕ Fin m → F) := by
      ext (i | r)
      · have hi : proj (eB.symm (Pi.single j 1)) i = (Pi.single j (1 : F) : Fin k → F) i :=
          congrFun (eB.apply_symm_apply (Pi.single j 1)) i
        simpa [proj, Matrix.one_apply, Pi.single_apply, eq_comm] using hi.symm
      · rfl
    rw [hrow]
    exact (eB.symm (Pi.single j 1)).2
  · rw [finrank_generatedBy_standardGenMatrix, hdim]

end StandardForm

/-! ### Shifted coordinate permutations, Equations (1)–(5), Lemma 2, and Lemma 3 -/

section ShiftIdentitiesAndLemmas

variable {ι F : Type*} [AddGroup F]

/-- The zero-centered coordinate permutation $\tau(x) = \sigma(x) - \sigma(0)$ associated to a
symbol permutation $\sigma \in \mathrm{Sym}(F)$. -/
def shiftPerm (σ : Equiv.Perm F) (x : F) : F :=
  σ x - σ 0

/-- Defining formula for `shiftPerm`. -/
@[simp, grind =]
theorem shiftPerm_apply (σ : Equiv.Perm F) (x : F) :
    shiftPerm σ x = σ x - σ 0 := by rfl

/-- Every zero-centered permutation `shiftPerm σ` maps `0` to `0`. -/
theorem shiftPerm_zero (σ : Equiv.Perm F) :
    shiftPerm σ 0 = 0 :=
  sub_self (σ 0)

/-- Bundled equivalence on `F` given by `shiftPerm σ`. -/
def shiftPermEquiv (σ : Equiv.Perm F) : Equiv.Perm F :=
  σ.trans (Equiv.subRight (σ 0))

/-- Evaluation of `shiftPermEquiv σ` agrees with `shiftPerm σ`. -/
@[simp]
theorem shiftPermEquiv_apply (σ : Equiv.Perm F) (x : F) :
    shiftPermEquiv σ x = shiftPerm σ x := by rfl

/-- `shiftPerm σ` is a bijection on `F`. -/
theorem bijective_shiftPerm (σ : Equiv.Perm F) :
    Function.Bijective (shiftPerm σ) :=
  (shiftPermEquiv σ).bijective

/-- `shiftPerm σ` is injective on `F`. -/
theorem injective_shiftPerm (σ : Equiv.Perm F) :
    Function.Injective (shiftPerm σ) :=
  (shiftPermEquiv σ).injective

/-- `shiftPerm σ` is surjective on `F`. -/
theorem surjective_shiftPerm (σ : Equiv.Perm F) :
    Function.Surjective (shiftPerm σ) :=
  (shiftPermEquiv σ).surjective

/-- `shiftPerm σ x = 0` holds if and only if `x = 0`. -/
theorem shiftPerm_eq_zero_iff (σ : Equiv.Perm F) {x : F} :
    shiftPerm σ x = 0 ↔ x = 0 := by
  rw [shiftPerm_apply, sub_eq_zero, σ.injective.eq_iff]

/-- Coordinatewise zero-centered transformation $u \mapsto (\tau_1(u_1), \ldots, \tau_n(u_n))$ where
$\tau_i(x) = \sigma_i(x) - \sigma_i(0)$. -/
def coordShiftMap (σ : ι → Equiv.Perm F) (u : ι → F) (i : ι) : F :=
  shiftPerm (σ i) (u i)

/-- Pointwise evaluation of `coordShiftMap σ u` at coordinate `i`. -/
@[simp, grind =]
theorem coordShiftMap_apply (σ : ι → Equiv.Perm F) (u : ι → F) (i : ι) :
    coordShiftMap σ u i = σ i (u i) - σ i 0 := by rfl

/-- `coordShiftMap σ u` is the difference `coordPermMap σ u - coordPermMap σ 0`. -/
theorem coordShiftMap_eq_sub (σ : ι → Equiv.Perm F) (u : ι → F) :
    coordShiftMap σ u = coordPermMap σ u - coordPermMap σ 0 := by rfl

/-- `coordShiftMap σ` maps the zero word `0` to `0`. -/
@[simp]
theorem coordShiftMap_zero (σ : ι → Equiv.Perm F) :
    coordShiftMap σ 0 = 0 := by
  ext i
  simp

/-- `coordShiftMap σ` is bijective on the word space `ι → F`. -/
theorem bijective_coordShiftMap (σ : ι → Equiv.Perm F) :
    Function.Bijective (coordShiftMap σ) :=
  ((coordPermMap σ).trans (Equiv.subRight (coordPermMap σ 0))).bijective

/-- **Zero-centering invariance**: if `A` contains `0`, `B` is an additive code
(`AddSubgroup (ι → F)`), and `coordPermMap σ` maps every codeword `u ∈ A` into `B`, then
`coordShiftMap σ` also maps every codeword `u ∈ A` into `B`:
$(\tau_1(u_1), \ldots, \tau_n(u_n)) \in B$. -/
theorem coordShiftMap_mem_of_coordPermMap_mem
    {A : Set (ι → F)} {B : AddSubgroup (ι → F)} {σ : ι → Equiv.Perm F}
    (h0 : (0 : ι → F) ∈ A) (hσ : ∀ u ∈ A, coordPermMap σ u ∈ B)
    {u : ι → F} (hu : u ∈ A) :
    coordShiftMap σ u ∈ B := by
  rw [coordShiftMap_eq_sub]
  exact B.sub_mem (hσ u hu) (hσ 0 h0)

/-- If `coordPermMap σ` maps an additive (or linear) code `A` bijectively onto `B`, then
`coordShiftMap σ` also maps `A` bijectively onto `B`. -/
theorem coordShiftMap_image_eq
    {A B : AddSubgroup (ι → F)} {σ : ι → Equiv.Perm F}
    (hσ : coordPermMap σ '' (A : Set (ι → F)) = (B : Set (ι → F))) :
    coordShiftMap σ '' (A : Set (ι → F)) = (B : Set (ι → F)) := by
  have h0B : coordPermMap σ 0 ∈ B := by
    have : coordPermMap σ 0 ∈ (B : Set (ι → F)) := by
      rw [← hσ]
      exact Set.mem_image_of_mem _ A.zero_mem
    exact this
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine coordShiftMap_mem_of_coordPermMap_mem A.zero_mem (fun w hw ↦ ?_) hu
    have : coordPermMap σ w ∈ (B : Set (ι → F)) := by
      rw [← hσ]
      exact Set.mem_image_of_mem _ hw
    exact this
  · intro hv
    have hv' : v + coordPermMap σ 0 ∈ (B : Set (ι → F)) := B.add_mem hv h0B
    rw [← hσ] at hv'
    rcases hv' with ⟨u, hu, hu_eq⟩
    refine ⟨u, hu, ?_⟩
    rw [coordShiftMap_eq_sub, hu_eq, add_sub_cancel_right]

end ShiftIdentitiesAndLemmas

section StandardFormEquations

variable {F : Type*} [Field F] {k m : ℕ}
variable {M_A M_B : Matrix (Fin k) (Fin m) F} {σ : (Fin k ⊕ Fin m) → Equiv.Perm F}

/-- If `coordPermMap σ` maps `(standardGenMatrix M_A).generatedBy` into
`(standardGenMatrix M_B).generatedBy`, then for every message `a : Fin k → F`, the transformed word
equals `(fun j ↦ σ (Sum.inl j) (a j)) ᵥ* standardGenMatrix M_B`. -/
theorem coordPermMap_vecMul_standardGenMatrix_eq
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (a : Fin k → F) :
    coordPermMap σ (a ᵥ* standardGenMatrix M_A) =
      (fun j ↦ σ (Sum.inl j) (a j)) ᵥ* standardGenMatrix M_B := by
  have hmem := hσ (a ᵥ* standardGenMatrix M_A) (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩)
  rw [mem_generatedBy_standardGenMatrix_iff] at hmem
  ext (j | r)
  · simp
  · simpa using hmem r

/-- Parity-column relation for standard-form codes under `coordPermMap σ`: for every
`a : Fin k → F` and parity column `r : Fin m`,
`∑ j : Fin k, M_B j r * σ (Sum.inl j) (a j) = σ (Sum.inr r) (∑ j : Fin k, M_A j r * a j)`. -/
theorem sum_mul_perm_inl_eq_perm_inr_sum
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (a : Fin k → F) (r : Fin m) :
    ∑ j : Fin k, M_B j r * σ (Sum.inl j) (a j) =
      σ (Sum.inr r) (∑ j : Fin k, M_A j r * a j) := by
  have h := congrFun (coordPermMap_vecMul_standardGenMatrix_eq hσ a) (Sum.inr r)
  simpa using h.symm

/-- Single-message specialization of `sum_mul_perm_inl_eq_perm_inr_sum`: setting `a_i = 0` for
`i ≠ j` yields
`M_B j r * σ (Sum.inl j) x + ∑ i ∈ Finset.univ.erase j, M_B i r * σ (Sum.inl i) 0 =
  σ (Sum.inr r) (M_A j r * x)`. -/
theorem mul_perm_inl_add_sum_erase_eq_perm_inr
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (j : Fin k) (r : Fin m) (x : F) :
    M_B j r * σ (Sum.inl j) x +
        ∑ i ∈ Finset.univ.erase j, M_B i r * σ (Sum.inl i) 0 =
      σ (Sum.inr r) (M_A j r * x) := by
  let a : Fin k → F := Pi.single j x
  have h := sum_mul_perm_inl_eq_perm_inr_sum hσ a r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
  have h1 : M_B j r * σ (Sum.inl j) (a j) = M_B j r * σ (Sum.inl j) x := by
    simp [a]
  have h2 : ∑ i ∈ Finset.univ.erase j, M_B i r * σ (Sum.inl i) (a i) =
      ∑ i ∈ Finset.univ.erase j, M_B i r * σ (Sum.inl i) 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [a, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  have h3 : ∑ i : Fin k, M_A i r * a i = M_A j r * x := by
    rw [Fintype.sum_eq_single j]
    · simp [a]
    · intro i hij
      simp [a, Pi.single_eq_of_ne hij]
  rw [h1, h2, h3] at h
  exact h

/-- Zero-message specialization of `sum_mul_perm_inl_eq_perm_inr_sum`: setting `a = 0` yields
`∑ i : Fin k, M_B i r * σ (Sum.inl i) 0 = σ (Sum.inr r) 0`. -/
theorem sum_mul_perm_inl_zero_eq_perm_inr_zero
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (r : Fin m) :
    ∑ i : Fin k, M_B i r * σ (Sum.inl i) 0 = σ (Sum.inr r) 0 := by
  simpa using sum_mul_perm_inl_eq_perm_inr_sum hσ 0 r

/-- **Single-entry shift identity**: subtracting `sum_mul_perm_inl_zero_eq_perm_inr_zero` from
`mul_perm_inl_add_sum_erase_eq_perm_inr` gives, for all `j : Fin k`, `r : Fin m`, and `x : F`,
`M_B j r * shiftPerm (σ (Sum.inl j)) x = shiftPerm (σ (Sum.inr r)) (M_A j r * x)`. -/
theorem mul_shiftPerm_inl_eq_shiftPerm_inr_mul
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (j : Fin k) (r : Fin m) (x : F) :
    M_B j r * shiftPerm (σ (Sum.inl j)) x =
      shiftPerm (σ (Sum.inr r)) (M_A j r * x) := by
  have h15 := mul_perm_inl_add_sum_erase_eq_perm_inr hσ j r x
  have h3 := sum_mul_perm_inl_zero_eq_perm_inr_zero hσ r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h3
  simp only [shiftPerm_apply]
  calc M_B j r * (σ (Sum.inl j) x - σ (Sum.inl j) 0)
      = (M_B j r * σ (Sum.inl j) x +
          ∑ i ∈ Finset.univ.erase j, M_B i r * σ (Sum.inl i) 0) -
        (M_B j r * σ (Sum.inl j) 0 +
          ∑ i ∈ Finset.univ.erase j, M_B i r * σ (Sum.inl i) 0) := by ring
    _ = σ (Sum.inr r) (M_A j r * x) - σ (Sum.inr r) 0 := by rw [h15, h3]

/-- Summing `mul_shiftPerm_inl_eq_shiftPerm_inr_mul` over `j : Fin k` yields
`∑ j : Fin k, shiftPerm (σ (Sum.inr r)) (M_A j r * a j) =
  shiftPerm (σ (Sum.inr r)) (∑ j : Fin k, M_A j r * a j)`. -/
theorem sum_shiftPerm_inr_eq_shiftPerm_inr_sum
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (a : Fin k → F) (r : Fin m) :
    ∑ j : Fin k, shiftPerm (σ (Sum.inr r)) (M_A j r * a j) =
      shiftPerm (σ (Sum.inr r)) (∑ j : Fin k, M_A j r * a j) := by
  calc ∑ j : Fin k, shiftPerm (σ (Sum.inr r)) (M_A j r * a j)
      = ∑ j : Fin k, M_B j r * shiftPerm (σ (Sum.inl j)) (a j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact (mul_shiftPerm_inl_eq_shiftPerm_inr_mul hσ j r (a j)).symm
    _ = (∑ j : Fin k, M_B j r * σ (Sum.inl j) (a j)) -
          (∑ j : Fin k, M_B j r * σ (Sum.inl j) 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [shiftPerm_apply, mul_sub]
    _ = σ (Sum.inr r) (∑ j : Fin k, M_A j r * a j) - σ (Sum.inr r) 0 := by
          rw [sum_mul_perm_inl_eq_perm_inr_sum hσ a r,
            sum_mul_perm_inl_zero_eq_perm_inr_zero hσ r]
    _ = shiftPerm (σ (Sum.inr r)) (∑ j : Fin k, M_A j r * a j) := rfl

/-- Expanding `shiftPerm` in `sum_shiftPerm_inr_eq_shiftPerm_inr_sum` gives
`∑ j : Fin k, σ (Sum.inr r) (M_A j r * a j) - ((k : F) - 1) * σ (Sum.inr r) 0 =
  σ (Sum.inr r) (∑ j : Fin k, M_A j r * a j)`. -/
theorem sum_perm_inr_sub_card_pred_mul_zero_eq
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (a : Fin k → F) (r : Fin m) :
    (∑ j : Fin k, σ (Sum.inr r) (M_A j r * a j)) - ((k : F) - 1) * σ (Sum.inr r) 0 =
      σ (Sum.inr r) (∑ j : Fin k, M_A j r * a j) := by
  have h := sum_shiftPerm_inr_eq_shiftPerm_inr_sum hσ a r
  simp only [shiftPerm_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  calc (∑ j : Fin k, σ (Sum.inr r) (M_A j r * a j)) - ((k : F) - 1) * σ (Sum.inr r) 0
      = ((∑ j : Fin k, σ (Sum.inr r) (M_A j r * a j)) - (k : F) * σ (Sum.inr r) 0) +
          σ (Sum.inr r) 0 := by ring
    _ = (σ (Sum.inr r) (∑ j : Fin k, M_A j r * a j) - σ (Sum.inr r) 0) +
          σ (Sum.inr r) 0 := by rw [h]
    _ = σ (Sum.inr r) (∑ j : Fin k, M_A j r * a j) := sub_add_cancel _ _

/-- **Support agreement between standard-form generator blocks**: for every `j : Fin k` and
`r : Fin m`, `M_A j r = 0` holds if and only if `M_B j r = 0`. -/
theorem entry_eq_zero_iff_entry_eq_zero
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (j : Fin k) (r : Fin m) :
    M_A j r = 0 ↔ M_B j r = 0 := by
  have h := mul_shiftPerm_inl_eq_shiftPerm_inr_mul hσ j r 1
  rw [mul_one] at h
  have h1 : shiftPerm (σ (Sum.inl j)) 1 ≠ 0 :=
    (shiftPerm_eq_zero_iff (σ (Sum.inl j))).not.mpr one_ne_zero
  constructor
  · intro hA
    rw [hA, shiftPerm_zero] at h
    exact (mul_eq_zero.mp h).resolve_right h1
  · intro hB
    rw [hB, zero_mul] at h
    exact (shiftPerm_eq_zero_iff (σ (Sum.inr r))).mp h.symm

/-- **Nonzero support agreement**: `M_A j r ≠ 0 ↔ M_B j r ≠ 0`. -/
theorem entry_ne_zero_iff_entry_ne_zero
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (j : Fin k) (r : Fin m) :
    M_A j r ≠ 0 ↔ M_B j r ≠ 0 :=
  (entry_eq_zero_iff_entry_eq_zero hσ j r).not

/-- **Local additivity of $\tau_r$ on columns of weight at least $2$**: if parity column `r : Fin m`
of `M_A` has two distinct nonzero entries `M_A j₁ r ≠ 0` and `M_A j₂ r ≠ 0` (`j₁ ≠ j₂`), then
`shiftPerm (σ (Sum.inr r))` is additive. -/
theorem shiftPerm_inr_add_of_two_nonzeros
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    {r : Fin m} {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂)
    (hj₁ : M_A j₁ r ≠ 0) (hj₂ : M_A j₂ r ≠ 0) (x y : F) :
    shiftPerm (σ (Sum.inr r)) (x + y) =
      shiftPerm (σ (Sum.inr r)) x + shiftPerm (σ (Sum.inr r)) y := by
  let a : Fin k → F := fun j ↦
    if j = j₁ then (M_A j₁ r)⁻¹ * x else if j = j₂ then (M_A j₂ r)⁻¹ * y else 0
  have h4 := sum_shiftPerm_inr_eq_shiftPerm_inr_sum hσ a r
  have hmul : ∀ j : Fin k, M_A j r * a j =
      if j = j₁ then x else if j = j₂ then y else 0 := by
    intro j
    by_cases h1 : j = j₁
    · subst h1
      simp [a, mul_inv_cancel_left₀ hj₁]
    · by_cases h2 : j = j₂
      · subst h2
        simp [a, h1, mul_inv_cancel_left₀ hj₂]
      · simp [a, h1, h2]
  have hsum_in : ∑ j : Fin k, M_A j r * a j = x + y := by
    simp_rw [hmul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂,
        (if j = j₁ then x else if j = j₂ then y else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hj1, hj2]
    simp only [↓reduceIte, hne.symm, hrest, add_zero]
  have hsum_out : ∑ j : Fin k, shiftPerm (σ (Sum.inr r)) (M_A j r * a j) =
      shiftPerm (σ (Sum.inr r)) x + shiftPerm (σ (Sum.inr r)) y := by
    simp_rw [hmul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂,
        shiftPerm (σ (Sum.inr r)) (if j = j₁ then x else if j = j₂ then y else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hj1, hj2]
    simp only [↓reduceIte, hne.symm, hrest, add_zero]
  rw [hsum_in, hsum_out] at h4
  exact h4.symm

/-- **Bidirectional additivity transfer between row $j$ and column $r$**: whenever `M_A j r ≠ 0`,
`shiftPerm (σ (Sum.inl j))` is additive if and only if `shiftPerm (σ (Sum.inr r))` is additive. -/
theorem shiftPerm_inl_add_iff_shiftPerm_inr_add_of_ne_zero
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    {j : Fin k} {r : Fin m} (hjr : M_A j r ≠ 0) :
    (∀ x y : F, shiftPerm (σ (Sum.inl j)) (x + y) =
      shiftPerm (σ (Sum.inl j)) x + shiftPerm (σ (Sum.inl j)) y) ↔
    (∀ x y : F, shiftPerm (σ (Sum.inr r)) (x + y) =
      shiftPerm (σ (Sum.inr r)) x + shiftPerm (σ (Sum.inr r)) y) := by
  have hB : M_B j r ≠ 0 := (entry_ne_zero_iff_entry_ne_zero hσ j r).mp hjr
  have hrel := mul_shiftPerm_inl_eq_shiftPerm_inr_mul hσ j r
  constructor
  · intro hinl x y
    have hx := hrel ((M_A j r)⁻¹ * x)
    have hy := hrel ((M_A j r)⁻¹ * y)
    have hxy := hrel ((M_A j r)⁻¹ * x + (M_A j r)⁻¹ * y)
    rw [mul_inv_cancel_left₀ hjr] at hx hy
    rw [← mul_add, mul_inv_cancel_left₀ hjr, mul_add] at hxy
    rw [← hx, ← hy, ← hxy, hinl, mul_add]
  · intro hinr x y
    apply mul_left_cancel₀ hB
    rw [mul_add, hrel (x + y), hrel x, hrel y, mul_add, hinr]

/-- **Global coordinate shift additivity**: if every parity column `r : Fin m` of `M_A` is nonzero
and every information row `j : Fin k` has a nonzero entry `M_A j r ≠ 0` in some parity column `r`
of weight at least $2$, then `shiftPerm (σ i)` is additive for every coordinate
`i : Fin k ⊕ Fin m`. -/
theorem shiftPerm_add_of_row_incident_heavy_col
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (hcol_ne : ∀ r : Fin m, ∃ j : Fin k, M_A j r ≠ 0)
    (hrow_heavy : ∀ j : Fin k, ∃ (r : Fin m) (j' : Fin k),
      j' ≠ j ∧ M_A j r ≠ 0 ∧ M_A j' r ≠ 0)
    (i : Fin k ⊕ Fin m) (x y : F) :
    shiftPerm (σ i) (x + y) = shiftPerm (σ i) x + shiftPerm (σ i) y := by
  have hinl : ∀ j : Fin k, ∀ a b : F,
      shiftPerm (σ (Sum.inl j)) (a + b) =
        shiftPerm (σ (Sum.inl j)) a + shiftPerm (σ (Sum.inl j)) b := by
    intro j
    rcases hrow_heavy j with ⟨r, j', hne, hjr, hj'r⟩
    exact (shiftPerm_inl_add_iff_shiftPerm_inr_add_of_ne_zero hσ hjr).mpr
      (shiftPerm_inr_add_of_two_nonzeros hσ hne.symm hjr hj'r)
  rcases i with j | r
  · exact hinl j x y
  · rcases hcol_ne r with ⟨j, hjr⟩
    exact (shiftPerm_inl_add_iff_shiftPerm_inr_add_of_ne_zero hσ hjr).mp (hinl j) x y

/-- Bundled `AddEquiv` version of `shiftPerm (σ i)` under the hypotheses of
`shiftPerm_add_of_row_incident_heavy_col`. -/
def shiftAddEquivOfRowIncidentHeavyCol
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (hcol_ne : ∀ r : Fin m, ∃ j : Fin k, M_A j r ≠ 0)
    (hrow_heavy : ∀ j : Fin k, ∃ (r : Fin m) (j' : Fin k),
      j' ≠ j ∧ M_A j r ≠ 0 ∧ M_A j' r ≠ 0)
    (i : Fin k ⊕ Fin m) : F ≃+ F :=
  { shiftPermEquiv (σ i) with
    map_add' := shiftPerm_add_of_row_incident_heavy_col hσ hcol_ne hrow_heavy i }

/-- Pointwise evaluation of `shiftAddEquivOfRowIncidentHeavyCol`. -/
@[simp]
theorem shiftAddEquivOfRowIncidentHeavyCol_apply
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (hcol_ne : ∀ r : Fin m, ∃ j : Fin k, M_A j r ≠ 0)
    (hrow_heavy : ∀ j : Fin k, ∃ (r : Fin m) (j' : Fin k),
      j' ≠ j ∧ M_A j r ≠ 0 ∧ M_A j' r ≠ 0)
    (i : Fin k ⊕ Fin m) (x : F) :
    shiftAddEquivOfRowIncidentHeavyCol hσ hcol_ne hrow_heavy i x = shiftPerm (σ i) x := by rfl

/-- Corollary of `shiftPerm_add_of_row_incident_heavy_col` when `1 ≤ m`, `2 ≤ k`, and all entries
of the parity block `M_A` are nonzero. -/
theorem shiftPerm_add_of_forall_entry_ne_zero
    (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hσ : ∀ u ∈ (standardGenMatrix M_A).generatedBy,
      coordPermMap σ u ∈ (standardGenMatrix M_B).generatedBy)
    (hA : ∀ (j : Fin k) (r : Fin m), M_A j r ≠ 0)
    (i : Fin k ⊕ Fin m) (x y : F) :
    shiftPerm (σ i) (x + y) = shiftPerm (σ i) x + shiftPerm (σ i) y := by
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := fun h ↦ by
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let r0 : Fin m := ⟨0, by omega⟩
  refine shiftPerm_add_of_row_incident_heavy_col hσ
    (fun r ↦ ⟨j0, hA j0 r⟩) (fun j ↦ ?_) i x y
  by_cases hj : j = j0
  · exact ⟨r0, j1, fun h ↦ h01 (hj ▸ h.symm), hA j r0, hA j1 r0⟩
  · exact ⟨r0, j0, Ne.symm hj, hA j r0, hA j0 r0⟩

end StandardFormEquations

/-! ### Counterexample to the literal statement of Lemma 2 -/

section CounterexampleLemma2

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-identity $3 \times 2$ block over `ZMod 5` for the shift-additivity counterexample: column
`0` has entries `(1, 1, 0)` (so column `Sum.inr 0` of
`standardGenMatrix counterexampleBlockLemma2` has weight $2 \neq 1$), and column `1` has entries
`(0, 0, 1)` (giving row `2` weight $2$ so the code has minimum distance $2$ and no zero columns). -/
def counterexampleBlockLemma2 : Matrix (Fin 3) (Fin 2) (ZMod 5) :=
  Matrix.of fun j r ↦
    if r = 0 then (if j = 0 ∨ j = 1 then 1 else 0)
    else (if j = 2 then 1 else 0)

/-- Coordinatewise symbol permutations on `Fin 3 ⊕ Fin 2` over `ZMod 5`: the identity on
`Sum.inl 0`, `Sum.inl 1`, and `Sum.inr 0`, and the transposition `Equiv.swap 1 2` on the decoupled
coordinates `Sum.inl 2` and `Sum.inr 1`. -/
def counterexamplePermsLemma2 : (Fin 3 ⊕ Fin 2) → Equiv.Perm (ZMod 5)
  | Sum.inl 0 => Equiv.refl (ZMod 5)
  | Sum.inl 1 => Equiv.refl (ZMod 5)
  | Sum.inl 2 => Equiv.swap (1 : ZMod 5) 2
  | Sum.inr 0 => Equiv.refl (ZMod 5)
  | Sum.inr 1 => Equiv.swap (1 : ZMod 5) 2

/-- **Counterexample to global coordinate shift additivity without row-incidence to heavy
columns**: over `ZMod 5`, with `A = B = standardGenMatrix counterexampleBlockLemma2`,
1. $A = B$ is in standard form $[I_3 \mid M]$;
2. every column of $A$ and $B$ is nonzero (so no column has weight $0$);
3. column `Sum.inr 0` has two nonzero entries $A_{0, \mathrm{inr}\ 0} = 1$ and
   $A_{1, \mathrm{inr}\ 0} = 1$ (so not all columns of $A$ and $B$ have weight one);
4. `coordPermMap counterexamplePermsLemma2` maps $A.\mathrm{generatedBy}$ bijectively onto
   $B.\mathrm{generatedBy}$;
5. yet for coordinate $j = \mathrm{Sum.inl}\ 2$, $\tau_j(x) = \sigma_j(x) - \sigma_j(0)$ is **not**
   additive ($\tau_j(1 + 1) = 1 \neq 4 = \tau_j(1) + \tau_j(1)$ in `ZMod 5`). -/
theorem exists_counterexample_additivelemma :
    let A := standardGenMatrix counterexampleBlockLemma2
    let σ := counterexamplePermsLemma2
    (∀ c : Fin 3 ⊕ Fin 2, A.col c ≠ 0) ∧
    A 0 (Sum.inr 0) ≠ 0 ∧ A 1 (Sum.inr 0) ≠ 0 ∧
    coordPermMap σ '' (A.generatedBy : Set (Fin 3 ⊕ Fin 2 → ZMod 5)) =
      (A.generatedBy : Set (Fin 3 ⊕ Fin 2 → ZMod 5)) ∧
    shiftPerm (σ (Sum.inl 2)) ((1 : ZMod 5) + 1) ≠
      shiftPerm (σ (Sum.inl 2)) 1 + shiftPerm (σ (Sum.inl 2)) 1 := by
  have hsum0 : ∀ w : Fin 3 ⊕ Fin 2 → ZMod 5,
      ∑ j : Fin 3, counterexampleBlockLemma2 j 0 * w (Sum.inl j) =
        w (Sum.inl 0) + w (Sum.inl 1) := by
    intro w
    rw [Fin.sum_univ_three]
    change 1 * w (Sum.inl 0) + 1 * w (Sum.inl 1) + 0 * w (Sum.inl 2) =
      w (Sum.inl 0) + w (Sum.inl 1)
    ring
  have hsum1 : ∀ w : Fin 3 ⊕ Fin 2 → ZMod 5,
      ∑ j : Fin 3, counterexampleBlockLemma2 j 1 * w (Sum.inl j) =
        w (Sum.inl 2) := by
    intro w
    rw [Fin.sum_univ_three]
    change 0 * w (Sum.inl 0) + 0 * w (Sum.inl 1) + 1 * w (Sum.inl 2) =
      w (Sum.inl 2)
    ring
  refine ⟨?_, by decide, by decide, ?_, by decide⟩
  · intro c hc
    rcases c with j | r
    · have hj : (standardGenMatrix counterexampleBlockLemma2).col (Sum.inl j) j = 0 :=
        congrFun hc j
      have hj1 : (standardGenMatrix counterexampleBlockLemma2).col (Sum.inl j) j = 1 := by
        simp [standardGenMatrix_def]
      exact one_ne_zero (hj1.symm.trans hj)
    · fin_cases r
      · have h0 := congrFun hc 0
        revert h0
        decide
      · have h2 := congrFun hc 2
        revert h2
        decide
  · change codeEquivMap 1 counterexamplePermsLemma2 ''
        ((standardGenMatrix counterexampleBlockLemma2).generatedBy :
          Set (Fin 3 ⊕ Fin 2 → ZMod 5)) =
      ((standardGenMatrix counterexampleBlockLemma2).generatedBy :
        Set (Fin 3 ⊕ Fin 2 → ZMod 5))
    rw [codeEquivMap_image_eq_iff_forall_mem_of_card_eq
      (Set.toFinite _) rfl 1 counterexamplePermsLemma2]
    intro u hu
    rw [SetLike.mem_coe, mem_generatedBy_standardGenMatrix_iff] at hu ⊢
    intro r
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
    · have hu0 := hu 0
      rw [hsum0] at hu0 ⊢
      simpa [counterexamplePermsLemma2] using hu0
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hu1 := hu 1
      change (codeEquivMap 1 counterexamplePermsLemma2) u (Sum.inr 1) =
        ∑ j : Fin 3, counterexampleBlockLemma2 j 1 *
          (codeEquivMap 1 counterexamplePermsLemma2) u (Sum.inl j)
      rw [hsum1] at hu1 ⊢
      simp [counterexamplePermsLemma2, hu1]

/-- Formal refutation (`¬ ∀ ...`) of the literal universal statement of Lemma 2
(`\label{additivelemma}`, `main.tex:116–122`) under all stated hypotheses (`coordPermMap σ '' A = B`
and not all columns of `A` and `B` have weight one, yet `shiftPerm (σ i)` fails additivity). -/
theorem not_additivelemma :
    ¬ ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
      (M_A M_B : Matrix (Fin k) (Fin m) F) (σ : (Fin k ⊕ Fin m) → Equiv.Perm F),
      coordPermMap σ ''
          ((standardGenMatrix M_A).generatedBy : Set (Fin k ⊕ Fin m → F)) =
        ((standardGenMatrix M_B).generatedBy : Set (Fin k ⊕ Fin m → F)) →
      ¬ ((∀ c : Fin k ⊕ Fin m, hammingNorm ((standardGenMatrix M_A).col c) = 1) ∧
         (∀ c : Fin k ⊕ Fin m, hammingNorm ((standardGenMatrix M_B).col c) = 1)) →
      ∀ (i : Fin k ⊕ Fin m) (x y : F),
        shiftPerm (σ i) (x + y) = shiftPerm (σ i) x + shiftPerm (σ i) y := by
  intro h
  obtain ⟨_, _, _, himg, hnotadd⟩ := exists_counterexample_additivelemma
  have hnot_wt1 :
      ¬ ((∀ c : Fin 3 ⊕ Fin 2,
            hammingNorm ((standardGenMatrix counterexampleBlockLemma2).col c) = 1) ∧
         (∀ c : Fin 3 ⊕ Fin 2,
            hammingNorm ((standardGenMatrix counterexampleBlockLemma2).col c) = 1)) := by
    rintro ⟨hwt, _⟩
    have hwt0 :
        hammingNorm ((standardGenMatrix counterexampleBlockLemma2).col (Sum.inr 0)) = 1 :=
      hwt (Sum.inr 0)
    revert hwt0
    decide
  exact hnotadd (h counterexampleBlockLemma2 counterexampleBlockLemma2
    counterexamplePermsLemma2 himg hnot_wt1 (Sum.inl 2) 1 1)

/-- Formal refutation (`¬ ∀ ...`) of the literal universal statement of Lemma 2
(`\label{additivelemma}`, `main.tex:116–122`) even under the additional assumptions that every
column of `A` and `B` is nonzero and `2 ≤ (A.generatedBy : Set (Fin k ⊕ Fin m → F)).hammingMinDist`,
proved via `Set.le_hammingMinDist_iff_hammingNorm` and direct case analysis over `Fin 3 →
  ZMod 5`. -/
theorem not_additivelemma_of_two_le_minDist :
    ¬ ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
      (M_A M_B : Matrix (Fin k) (Fin m) F) (σ : (Fin k ⊕ Fin m) → Equiv.Perm F),
      coordPermMap σ ''
          ((standardGenMatrix M_A).generatedBy : Set (Fin k ⊕ Fin m → F)) =
        ((standardGenMatrix M_B).generatedBy : Set (Fin k ⊕ Fin m → F)) →
      ¬ ((∀ c : Fin k ⊕ Fin m, hammingNorm ((standardGenMatrix M_A).col c) = 1) ∧
         (∀ c : Fin k ⊕ Fin m, hammingNorm ((standardGenMatrix M_B).col c) = 1)) →
      (∀ c : Fin k ⊕ Fin m, (standardGenMatrix M_A).col c ≠ 0) →
      (∀ c : Fin k ⊕ Fin m, (standardGenMatrix M_B).col c ≠ 0) →
      2 ≤ ((standardGenMatrix M_A).generatedBy : Set (Fin k ⊕ Fin m → F)).hammingMinDist →
      ∀ (i : Fin k ⊕ Fin m) (x y : F),
        shiftPerm (σ i) (x + y) = shiftPerm (σ i) x + shiftPerm (σ i) y := by
  intro h
  obtain ⟨hcol, _, _, himg, hnotadd⟩ := exists_counterexample_additivelemma
  have hnot_wt1 :
      ¬ ((∀ c : Fin 3 ⊕ Fin 2,
            hammingNorm ((standardGenMatrix counterexampleBlockLemma2).col c) = 1) ∧
         (∀ c : Fin 3 ⊕ Fin 2,
            hammingNorm ((standardGenMatrix counterexampleBlockLemma2).col c) = 1)) := by
    rintro ⟨hwt, _⟩
    have hwt0 :
        hammingNorm ((standardGenMatrix counterexampleBlockLemma2).col (Sum.inr 0)) = 1 :=
      hwt (Sum.inr 0)
    revert hwt0
    decide
  have hminDist :
      2 ≤ ((standardGenMatrix counterexampleBlockLemma2).generatedBy :
        Set (Fin 3 ⊕ Fin 2 → ZMod 5)).hammingMinDist := by
    let C := (standardGenMatrix counterexampleBlockLemma2).generatedBy
    have hne : C.toAddSubgroup ≠ ⊥ := by
      intro hbot
      let u0 : Fin 3 ⊕ Fin 2 → ZMod 5 :=
        (fun _ : Fin 3 ↦ (1 : ZMod 5)) ᵥ* standardGenMatrix counterexampleBlockLemma2
      have hu0_mem : u0 ∈ C.toAddSubgroup :=
        Matrix.mem_generatedBy_iff.mpr ⟨fun _ ↦ 1, rfl⟩
      rw [hbot, AddSubgroup.mem_bot] at hu0_mem
      have hu0_inl0 : u0 (Sum.inl 0) = 0 := congrFun hu0_mem (Sum.inl 0)
      have hu0_one : u0 (Sum.inl 0) = 1 := by simp [u0]
      exact one_ne_zero (hu0_one.symm.trans hu0_inl0)
    change 2 ≤ (C.toAddSubgroup : Set (Fin 3 ⊕ Fin 2 → ZMod 5)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hne]
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup, Matrix.mem_generatedBy_iff] at hx
    rcases hx with ⟨a, rfl⟩
    let u : Fin 3 ⊕ Fin 2 → ZMod 5 := a ᵥ* standardGenMatrix counterexampleBlockLemma2
    have hu_inl : ∀ j : Fin 3, u (Sum.inl j) = a j := fun j ↦ by
      simp [u]
    have hu_inr0 : u (Sum.inr 0) = a 0 + a 1 := by
      simp only [u, vecMul_standardGenMatrix_inr, Fin.sum_univ_three]
      change counterexampleBlockLemma2 0 0 * a 0 + counterexampleBlockLemma2 1 0 * a 1 +
        counterexampleBlockLemma2 2 0 * a 2 = a 0 + a 1
      simp [counterexampleBlockLemma2]
    have hu_inr1 : u (Sum.inr 1) = a 2 := by
      simp only [u, vecMul_standardGenMatrix_inr, Fin.sum_univ_three]
      change counterexampleBlockLemma2 0 1 * a 0 + counterexampleBlockLemma2 1 1 * a 1 +
        counterexampleBlockLemma2 2 1 * a 2 = a 2
      simp [counterexampleBlockLemma2]
    have hpair : ∀ (i j : Fin 3 ⊕ Fin 2), i ≠ j → u i ≠ 0 → u j ≠ 0 → 2 ≤ hammingNorm u := by
      intro i j hij hi hj
      have hcard : ({i, j} : Finset (Fin 3 ⊕ Fin 2)).card = 2 := Finset.card_pair hij
      have hsub : {i, j} ⊆ Finset.univ.filter fun c ↦ u c ≠ 0 := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hc with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      simpa [hammingNorm] using hle
    by_cases ha2 : a 2 ≠ 0
    · exact hpair (Sum.inl 2) (Sum.inr 1) (by decide) (by rwa [hu_inl 2]) (by rwa [hu_inr1])
    · push Not at ha2
      by_cases ha0 : a 0 ≠ 0
      · by_cases ha1 : a 1 ≠ 0
        · exact hpair (Sum.inl 0) (Sum.inl 1) (by decide) (by rwa [hu_inl 0]) (by rwa [hu_inl 1])
        · push Not at ha1
          exact hpair (Sum.inl 0) (Sum.inr 0) (by decide) (by rwa [hu_inl 0])
            (by rwa [hu_inr0, ha1, add_zero])
      · push Not at ha0
        have ha1 : a 1 ≠ 0 := by
          intro ha1
          apply hx0
          ext c
          change u c = 0
          rcases c with j | r
          · fin_cases j <;> simp [hu_inl, ha0, ha1, ha2]
          · fin_cases r
            · simp [hu_inr0, ha0, ha1]
            · simp [hu_inr1, ha2]
        exact hpair (Sum.inl 1) (Sum.inr 0) (by decide) (by rwa [hu_inl 1])
          (by rwa [hu_inr0, ha0, zero_add])
  exact hnotadd (h counterexampleBlockLemma2 counterexampleBlockLemma2
    counterexamplePermsLemma2 himg hnot_wt1 hcol hcol hminDist (Sum.inl 2) 1 1)

/-- Standing-hypothesis non-vacuity witness for Lemma 2 (`\label{additivelemma}`,
`main.tex:116–122`): over `ZMod 2` with `k = 2` and `m = 1`, taking `M_A = M_B` to be the all-ones
$2 \times 1$ parity block and `σ` to be the identity permutation at every coordinate satisfies all
hypotheses of Lemma 2 while `shiftPerm (σ i)` is additive for all `i`. -/
theorem nonvacuity_additivelemma :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (k m : ℕ)
      (M_A M_B : Matrix (Fin k) (Fin m) F) (σ : (Fin k ⊕ Fin m) → Equiv.Perm F),
      coordPermMap σ ''
          ((standardGenMatrix M_A).generatedBy : Set (Fin k ⊕ Fin m → F)) =
        ((standardGenMatrix M_B).generatedBy : Set (Fin k ⊕ Fin m → F)) ∧
      ¬ ((∀ c : Fin k ⊕ Fin m, hammingNorm ((standardGenMatrix M_A).col c) = 1) ∧
         (∀ c : Fin k ⊕ Fin m, hammingNorm ((standardGenMatrix M_B).col c) = 1)) ∧
      (∀ (i : Fin k ⊕ Fin m) (x y : F),
        shiftPerm (σ i) (x + y) = shiftPerm (σ i) x + shiftPerm (σ i) y) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  let σ : (Fin 2 ⊕ Fin 1) → Equiv.Perm (ZMod 2) := fun _ ↦ Equiv.refl (ZMod 2)
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 2, 1, M, M, σ, ?_, ?_, ?_⟩
  · simp [σ]
  · rintro ⟨hwt, _⟩
    have hwt0 : hammingNorm ((standardGenMatrix M).col (Sum.inr 0)) = 1 := hwt (Sum.inr 0)
    revert hwt0
    decide +revert
  · intro i x y
    simp [σ]

end CounterexampleLemma2

end Papers.arxiv_2107_07912

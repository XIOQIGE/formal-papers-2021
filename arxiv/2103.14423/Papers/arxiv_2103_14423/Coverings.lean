module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Nur Cakir, Mehwish Saleemi,
   Karl-Heinz Zimmermann, "On the Theory of Stochastic Automata", arXiv:2103.14423 (v1),
   https://arxiv.org/abs/2103.14423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14423.BasisMatrix

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coverings, Stochastic Images, and S-Homomorphisms of Stochastic Automata

This module formalizes Chapter 6 ("Coverings") of Cakir, Saleemi, and Zimmermann,
*On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, lines 2505–2733): stochastic images
and their equivalence with automaton covering (`covers_iff_isStochasticImage`), greedy column
deletion on `H_A` and `H_B` (`hMatrix_eq_submatrix_of_isStochasticImageBy`,
`hMatrix_eq_mul_of_linearIndependent`), the matrix intertwining criterion
(`isStochasticImageBy_iff_mul_hMatrix`), S-homomorphisms and S-epimorphisms (`IsSHom`, `IsSEpi`),
word-level fiber conservation (`IsSHom.wordProb_eq_sum_fiber`), induced state/`S`-equivalence
(`IsSHom.stateEquiv`, `IsSEpi.sEquiv`), and both Chapter 6 worked examples.

## Main declarations

- `StochasticAutomaton.IsStochasticImageBy`, `StochasticAutomaton.IsStochasticImage`,
  `StochasticAutomaton.IsStochasticImage.refl`, `StochasticAutomaton.IsStochasticImage.trans`,
  `StochasticAutomaton.covers_iff_isStochasticImage`.
- `StochasticAutomaton.greedyBasisSet_subset_of_isStochasticImageBy`,
  `StochasticAutomaton.mem_greedyBasisSet_iff_of_isStochasticImageBy`,
  `StochasticAutomaton.hMatrix_eq_submatrix_of_isStochasticImageBy`,
  `StochasticAutomaton.greedyBasisSet_eq_of_linearIndependent`,
  `StochasticAutomaton.hMatrix_eq_mul_of_linearIndependent`, `StochasticAutomaton.exampleRedQ`,
  `StochasticAutomaton.exampleRedA_isStochasticImageBy_B'`,
  `StochasticAutomaton.exampleRedB'_hMatrix_eq_mul`.
- `StochasticAutomaton.isStochasticImageBy_iff_mul_hMatrix`,
  `StochasticAutomaton.isStochasticImage_iff_exists_mul_hMatrix`.
- `StochasticAutomaton.IsSHom`, `StochasticAutomaton.isSHom_iff`, `StochasticAutomaton.IsSEpi`,
  `StochasticAutomaton.trivialAutomaton`, `StochasticAutomaton.isSEpi_to_trivialAutomaton`,
  `StochasticAutomaton.IsSHom.p_eq_zero_of_notMem_range`,
  `StochasticAutomaton.IsSHom.wordProb_eq_zero_of_notMem_range`,
  `StochasticAutomaton.IsSHom.wordProb_eq_sum_fiber`, `StochasticAutomaton.IsSHom.stateEquiv`,
  `StochasticAutomaton.IsSEpi.sEquiv`, `StochasticAutomaton.exampleCovA`,
  `StochasticAutomaton.exampleCovB`, `StochasticAutomaton.exampleCovPhi`,
  `StochasticAutomaton.exampleCovPhi_isSEpi`, `StochasticAutomaton.exampleCovA_sEquiv_B`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 6, lines 2505–2733):
  - Stochastic image (L2517–2524): `IsStochasticImageBy`, `IsStochasticImage`.
  - Prop. `` (L2526–2546): `covers_iff_isStochasticImage`.
  - Prop. on `H_A`, `H_B` (L2549–2567): `greedyBasisSet_subset_of_isStochasticImageBy`,
    `mem_greedyBasisSet_iff_of_isStochasticImageBy`,
    `hMatrix_eq_submatrix_of_isStochasticImageBy`, `hMatrix_eq_mul_of_linearIndependent`.
  - Example (L2569–2589): `exampleRedQ`, `exampleRedA_isStochasticImageBy_B'`,
    `exampleRedB'_hMatrix_eq_mul`.
  - Intertwining Prop. (L2591–2622): `isStochasticImageBy_iff_mul_hMatrix`,
    `isStochasticImage_iff_exists_mul_hMatrix`.
  - S-homomorphism / S-epimorphism / trivial automaton (L2624–2640): `IsSHom`, `IsSEpi`,
    `trivialAutomaton`, `isSEpi_to_trivialAutomaton`.
  - Prop. `` (L2642–2650): `IsSHom.wordProb_eq_sum_fiber`.
  - Prop. `` (L2652–2661): `IsSHom.stateEquiv`, `IsSEpi.sEquiv`.
  - Example (L2663–2705): `exampleCovA`, `exampleCovB`, `exampleCovPhi`,
    `exampleCovPhi_isSEpi`, `exampleCovA_sEquiv_B`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2103_14423

namespace StochasticAutomaton

section StochasticImage

variable {S₁ S₂ S₃ α Ω : Type*} [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype Ω]

/-- Automaton `B` is a stochastic image of `A` via a row-stochastic matrix `Q : Matrix S₂ S₁ ℝ`
if `\eta_B(y \mid x) = Q \cdot \eta_A(y \mid x)` for all `x \in \alpha^*` and `y \in \Omega^*`. -/
def IsStochasticImageBy (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (Q : Matrix S₂ S₁ ℝ) : Prop :=
  IsStochasticMatrix Q ∧ ∀ (y : List Ω) (x : List α), B.resultVector y x = Q *ᵥ A.resultVector y x

theorem isStochasticImageBy_def (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (Q : Matrix S₂ S₁ ℝ) :
    A.IsStochasticImageBy B Q ↔
      IsStochasticMatrix Q ∧
        ∀ (y : List Ω) (x : List α), B.resultVector y x = Q *ᵥ A.resultVector y x := Iff.rfl

/-- Automaton `B` is a stochastic image of `A` (`A \to_s B`) if there exists a row-stochastic
matrix `Q` with `\eta_B(y \mid x) = Q \cdot \eta_A(y \mid x)` for all words `x, y`. -/
def IsStochasticImage (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) : Prop :=
  ∃ Q : Matrix S₂ S₁ ℝ, A.IsStochasticImageBy B Q

theorem isStochasticImage_def (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) :
    A.IsStochasticImage B ↔ ∃ Q : Matrix S₂ S₁ ℝ, A.IsStochasticImageBy B Q := Iff.rfl

theorem IsStochasticImageBy.isStochasticImage {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {Q : Matrix S₂ S₁ ℝ} (h : A.IsStochasticImageBy B Q) :
    A.IsStochasticImage B := ⟨Q, h⟩

/-- Every stochastic automaton is a stochastic image of itself via the identity matrix. -/
theorem IsStochasticImage.refl (A : StochasticAutomaton S₁ α Ω) : A.IsStochasticImage A := by
  classical
  exact ⟨1, isStochasticMatrix_one, fun y x ↦ by simp⟩

/-- Composition of stochastic images corresponds to multiplication of their stochastic matrices. -/
theorem IsStochasticImageBy.trans {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {C : StochasticAutomaton S₃ α Ω}
    {Q₁ : Matrix S₂ S₁ ℝ} {Q₂ : Matrix S₃ S₂ ℝ}
    (h₁ : A.IsStochasticImageBy B Q₁) (h₂ : B.IsStochasticImageBy C Q₂) :
    A.IsStochasticImageBy C (Q₂ * Q₁) := by
  refine ⟨⟨fun i k ↦ ?_, fun i ↦ ?_⟩, fun y x ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (h₂.1.1 i j) (h₁.1.1 j k)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ j : S₂, ∑ k : S₁, Q₂ i j * Q₁ j k
        = ∑ j : S₂, Q₂ i j * ∑ k : S₁, Q₁ j k :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ j : S₂, Q₂ i j := by simp_rw [h₁.1.2, mul_one]
      _ = 1 := h₂.1.2 i
  · rw [h₂.2 y x, h₁.2 y x, Matrix.mulVec_mulVec]

/-- The stochastic-image relation is transitive. -/
theorem IsStochasticImage.trans {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {C : StochasticAutomaton S₃ α Ω}
    (h₁ : A.IsStochasticImage B) (h₂ : B.IsStochasticImage C) :
    A.IsStochasticImage C := by
  obtain ⟨Q₁, hQ₁⟩ := h₁
  obtain ⟨Q₂, hQ₂⟩ := h₂
  exact (hQ₁.trans hQ₂).isStochasticImage

/-- Proposition ``: `A` covers `B` if and only if `B` is a stochastic image
of `A`. -/
theorem covers_iff_isStochasticImage (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) :
    A.Covers B ↔ A.IsStochasticImage B := by
  rw [covers_iff_forall_state, isStochasticImage_def]
  refine ⟨fun h ↦ ?_, fun ⟨Q, hQ, hres⟩ t ↦ ?_⟩
  · choose q hq using h
    refine ⟨Matrix.of fun t s ↦ q t s,
      ⟨fun t s ↦ (q t).coe_nonneg s, fun t ↦ (q t).coe_sum_eq_one⟩, fun y x ↦ ?_⟩
    ext t
    have ht := (hq t y x).symm
    rw [distResult_single, distResult_def] at ht
    simpa [Matrix.mulVec, dotProduct] using ht
  · refine ⟨StateDistribution.ofMatrixRow Q hQ t, fun y x ↦ ?_⟩
    have ht := congrFun (hres y x) t
    rw [distResult_single, distResult_def]
    simpa [Matrix.mulVec, dotProduct] using ht.symm

end StochasticImage

section HankelStochasticImage

variable {S₁ S₂ α Ω : Type*} [Fintype S₁] [Fintype S₂] [Fintype Ω]

private theorem pairResultVector_eq (A : StochasticAutomaton S₁ α Ω) (w : MatchedWord Ω α) :
    A.pairResultVector w = A.resultVector (matchedOut w) (matchedIn w) := rfl

variable [LinearOrder α] [LinearOrder Ω]

private theorem image_mulVecLin_pairResultVector_lt {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {Q : Matrix S₂ S₁ ℝ}
    (h : A.IsStochasticImageBy B Q) (w : MatchedWord Ω α) :
    Matrix.mulVecLin Q '' { v : S₁ → ℝ | ∃ u < w, v = A.pairResultVector u } =
      { v : S₂ → ℝ | ∃ u < w, v = B.pairResultVector u } := by
  have hL : ∀ u, Matrix.mulVecLin Q (A.pairResultVector u) = B.pairResultVector u :=
    fun u ↦ (h.2 (matchedOut u) (matchedIn u)).symm
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, hL u⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨A.pairResultVector u, ⟨u, hu, rfl⟩, hL u⟩

/-- If `B` is a stochastic image of `A`, then every greedy ShortLex basis word of `B` is also a
greedy ShortLex basis word of `A`. -/
theorem greedyBasisSet_subset_of_isStochasticImageBy {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {Q : Matrix S₂ S₁ ℝ}
    (h : A.IsStochasticImageBy B Q) :
    B.greedyBasisSet ⊆ A.greedyBasisSet := by
  intro w hw
  rw [mem_greedyBasisSet_iff] at hw ⊢
  intro hA
  apply hw
  have hmem := Submodule.mem_map_of_mem (f := Matrix.mulVecLin Q) hA
  rw [Submodule.map_span, image_mulVecLin_pairResultVector_lt h w] at hmem
  have hLw : Matrix.mulVecLin Q (A.pairResultVector w) = B.pairResultVector w :=
    (h.2 (matchedOut w) (matchedIn w)).symm
  rwa [hLw] at hmem

variable [WellFoundedLT α]

private theorem span_pairResultVector_lt_eq_greedy (A : StochasticAutomaton S₁ α Ω)
    (w : MatchedWord Ω α) :
    Submodule.span ℝ { v : S₁ → ℝ | ∃ u < w, v = A.pairResultVector u } =
      Submodule.span ℝ
        { v : S₁ → ℝ | ∃ u ∈ A.greedyBasisSet, u < w ∧ v = A.pairResultVector u } := by
  let _ : WellFoundedLT Ω := Finite.to_wellFoundedLT
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro v ⟨u, hu, rfl⟩
    induction u using WellFoundedLT.induction with
    | ind u ih =>
      by_cases hmem : u ∈ A.greedyBasisSet
      · exact Submodule.subset_span ⟨u, hmem, hu, rfl⟩
      · rw [mem_greedyBasisSet_iff, not_not] at hmem
        refine (Submodule.span_le.2 ?_) hmem
        rintro v' ⟨u', hu', rfl⟩
        exact ih u' hu' (hu'.trans hu)
  · rintro v ⟨u, _, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

private theorem mul_hMatrix_col_eq {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {Q : Matrix S₂ S₁ ℝ}
    (h : A.IsStochasticImageBy B Q) (j : Fin A.resultDim) :
    Matrix.col (Q * A.hMatrix) j = B.pairResultVector (A.greedyBasisWord j).1 := by
  ext t
  have hj := congrFun (h.2 (matchedOut (A.greedyBasisWord j).1)
    (matchedIn (A.greedyBasisWord j).1)) t
  simpa [Matrix.col, Matrix.mul_apply, Matrix.mulVec, dotProduct, pairResultVector_eq] using
    hj.symm

/-- Greedy column-deletion criterion: when `B` is a stochastic image of `A` via `Q`, the `j`-th
greedy basis word of `A` survives into `B.greedyBasisSet` if and only if the `j`-th column of
`Q \cdot H_A` is not a linear combination of the preceding columns of `Q \cdot H_A`. -/
theorem mem_greedyBasisSet_iff_of_isStochasticImageBy {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {Q : Matrix S₂ S₁ ℝ}
    (h : A.IsStochasticImageBy B Q) (j : Fin A.resultDim) :
    (A.greedyBasisWord j).1 ∈ B.greedyBasisSet ↔
      Matrix.col (Q * A.hMatrix) j ∉
        Submodule.span ℝ { v : S₂ → ℝ | ∃ k < j, v = Matrix.col (Q * A.hMatrix) k } := by
  rw [mem_greedyBasisSet_iff, mul_hMatrix_col_eq h j]
  have hL : ∀ u, Matrix.mulVecLin Q (A.pairResultVector u) = B.pairResultVector u :=
    fun u ↦ (h.2 (matchedOut u) (matchedIn u)).symm
  have h2 :
      Matrix.mulVecLin Q '' { v : S₁ → ℝ |
          ∃ u ∈ A.greedyBasisSet, u < (A.greedyBasisWord j).1 ∧ v = A.pairResultVector u } =
        { v : S₂ → ℝ | ∃ k < j, v = Matrix.col (Q * A.hMatrix) k } := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨u, huG, hult, rfl⟩, rfl⟩
      let k := A.greedyBasisWord.symm ⟨u, huG⟩
      have hku : (A.greedyBasisWord k).1 = u :=
        congrArg Subtype.val (A.greedyBasisWord.apply_symm_apply ⟨u, huG⟩)
      have hkj : k < j := by
        rw [← A.greedyBasisWord.lt_iff_lt]
        change (A.greedyBasisWord k).1 < (A.greedyBasisWord j).1
        rwa [hku]
      exact ⟨k, hkj, by rw [mul_hMatrix_col_eq h k, hku, hL u]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨A.pairResultVector (A.greedyBasisWord k).1,
        ⟨(A.greedyBasisWord k).1, (A.greedyBasisWord k).2,
          A.greedyBasisWord.strictMono hk, rfl⟩,
        by rw [hL, mul_hMatrix_col_eq h k]⟩
  rw [← image_mulVecLin_pairResultVector_lt h (A.greedyBasisWord j).1, ← Submodule.map_span,
    A.span_pairResultVector_lt_eq_greedy (A.greedyBasisWord j).1, Submodule.map_span, h2]

/-- Proposition (Chapter 6, lines 2549–2567, part 1): if `B` is a stochastic image of `A` via `Q`,
then `H_B` is obtained from `Q \cdot H_A` by retaining exactly the columns that are not linear
combinations of preceding columns. -/
theorem hMatrix_eq_submatrix_of_isStochasticImageBy {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {Q : Matrix S₂ S₁ ℝ}
    (h : A.IsStochasticImageBy B Q) :
    ∃ ι : Fin B.resultDim ↪o Fin A.resultDim,
      Set.range ι =
        { j : Fin A.resultDim |
          Matrix.col (Q * A.hMatrix) j ∉
            Submodule.span ℝ { v : S₂ → ℝ | ∃ k < j, v = Matrix.col (Q * A.hMatrix) k } } ∧
      ∀ (t : S₂) (j : Fin B.resultDim), B.hMatrix t j = (Q * A.hMatrix) t (ι j) := by
  have hsub := greedyBasisSet_subset_of_isStochasticImageBy h
  let embSet : B.greedyBasisSet ↪o A.greedyBasisSet :=
    { toFun := fun w ↦ ⟨w.1, hsub w.2⟩
      inj' := fun _ _ hw ↦ Subtype.ext (by simpa using congrArg Subtype.val hw)
      map_rel_iff' := Iff.rfl }
  let ι : Fin B.resultDim ↪o Fin A.resultDim :=
    (B.greedyBasisWord.toOrderEmbedding.trans embSet).trans
      A.greedyBasisWord.symm.toOrderEmbedding
  have hι_word : ∀ j : Fin B.resultDim, (A.greedyBasisWord (ι j)).1 = (B.greedyBasisWord j).1 :=
    fun j ↦ congrArg Subtype.val
      (A.greedyBasisWord.apply_symm_apply ⟨(B.greedyBasisWord j).1, hsub (B.greedyBasisWord j).2⟩)
  refine ⟨ι, ?_, fun t j ↦ ?_⟩
  · ext k
    rw [Set.mem_range, Set.mem_ofPred_eq, ← mem_greedyBasisSet_iff_of_isStochasticImageBy h k]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ hι_word j ▸ (B.greedyBasisWord j).2, fun hk ↦ ?_⟩
    refine ⟨B.greedyBasisWord.symm ⟨(A.greedyBasisWord k).1, hk⟩, A.greedyBasisWord.injective ?_⟩
    apply Subtype.ext
    rw [hι_word]
    exact congrArg Subtype.val (B.greedyBasisWord.apply_symm_apply ⟨(A.greedyBasisWord k).1, hk⟩)
  · simpa [Matrix.col, hι_word j] using (congrFun (mul_hMatrix_col_eq h (ι j)) t).symm

/-- If `B` is a stochastic image of `A` via `Q` and the columns of `Q \cdot H_A` are linearly
independent, then `B` and `A` have the same greedy ShortLex basis word set. -/
theorem greedyBasisSet_eq_of_linearIndependent {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {Q : Matrix S₂ S₁ ℝ}
    (h : A.IsStochasticImageBy B Q)
    (hli : LinearIndependent ℝ (Matrix.col (Q * A.hMatrix))) :
    B.greedyBasisSet = A.greedyBasisSet := by
  refine Set.Subset.antisymm (greedyBasisSet_subset_of_isStochasticImageBy h) fun w hw ↦ ?_
  let j := A.greedyBasisWord.symm ⟨w, hw⟩
  have hjw : (A.greedyBasisWord j).1 = w :=
    congrArg Subtype.val (A.greedyBasisWord.apply_symm_apply ⟨w, hw⟩)
  rw [← hjw, mem_greedyBasisSet_iff_of_isStochasticImageBy h j]
  intro hmem
  have hsub : { v : S₂ → ℝ | ∃ k < j, v = Matrix.col (Q * A.hMatrix) k } ⊆
      Matrix.col (Q * A.hMatrix) '' (Set.univ \ {j} : Set (Fin A.resultDim)) := by
    rintro v ⟨k, hk, rfl⟩
    exact ⟨k, ⟨Set.mem_univ k, ne_of_lt hk⟩, rfl⟩
  exact linearIndependent_iff_notMem_span.1 hli j (Submodule.span_mono hsub hmem)

/-- Proposition (Chapter 6, lines 2549–2567, part 2): if `B` is a stochastic image of `A` via `Q`
and the columns of `Q \cdot H_A` are linearly independent, then `H_B = Q \cdot H_A` (up to the
canonical cast of equal column counts). -/
theorem hMatrix_eq_mul_of_linearIndependent {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {Q : Matrix S₂ S₁ ℝ}
    (h : A.IsStochasticImageBy B Q)
    (hli : LinearIndependent ℝ (Matrix.col (Q * A.hMatrix))) :
    ∃ hdim : B.resultDim = A.resultDim,
      ∀ (t : S₂) (j : Fin B.resultDim),
        B.hMatrix t j = (Q * A.hMatrix) t (Fin.cast hdim j) := by
  obtain ⟨ι, hrange, hmat⟩ := hMatrix_eq_submatrix_of_isStochasticImageBy h
  have hsurj : Function.Surjective ι := fun k ↦ by
    change k ∈ Set.range ι
    rw [hrange, Set.mem_ofPred_eq, ← mem_greedyBasisSet_iff_of_isStochasticImageBy h k,
      greedyBasisSet_eq_of_linearIndependent h hli]
    exact (A.greedyBasisWord k).2
  let e : Fin B.resultDim ≃o Fin A.resultDim := OrderIso.ofSurjective ι hsurj
  have hdim : B.resultDim = A.resultDim := by simpa using Fintype.card_congr e.toEquiv
  have heq : e = Fin.castOrderIso hdim := Subsingleton.elim _ _
  refine ⟨hdim, fun t j ↦ ?_⟩
  have hij : ι j = Fin.cast hdim j := by
    simpa [e] using congrArg (fun iso : Fin B.resultDim ≃o Fin A.resultDim ↦ iso j) heq
  rw [← hij]
  exact hmat t j

/-- Proposition (Chapter 6, lines 2591–2622, fixed-matrix form): for a row-stochastic matrix `Q`,
`B` is a stochastic image of `A` via `Q` if and only if
`Q \cdot P_A(b \mid a) \cdot H_A = P_B(b \mid a) \cdot Q \cdot H_A` for all `a, b`. -/
theorem isStochasticImageBy_iff_mul_hMatrix (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (Q : Matrix S₂ S₁ ℝ) (hQ : IsStochasticMatrix Q) :
    A.IsStochasticImageBy B Q ↔
      ∀ (a : α) (b : Ω), Q * A.stepMatrix b a * A.hMatrix = B.stepMatrix b a * Q * A.hMatrix := by
  refine ⟨fun h a b ↦ ?_, fun hEq ↦ ⟨hQ, fun y x ↦ ?_⟩⟩
  · ext t j
    let w := (A.greedyBasisWord j).1
    have h1 : (Q * A.stepMatrix b a * A.hMatrix) t j =
        (Q *ᵥ ((A.stepMatrix b a) *ᵥ A.resultVector (matchedOut w) (matchedIn w))) t := by
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, pairResultVector_eq]
    have h2 : (B.stepMatrix b a * Q * A.hMatrix) t j =
        ((B.stepMatrix b a) *ᵥ (Q *ᵥ A.resultVector (matchedOut w) (matchedIn w))) t := by
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, pairResultVector_eq]
    rw [h1, h2, ← A.resultVector_cons_cons, ← h.2, ← h.2, ← B.resultVector_cons_cons]
  · have hstep : ∀ (a : α) (b : Ω) (y' : List Ω) (x' : List α),
        (Q * A.stepMatrix b a) *ᵥ A.resultVector y' x' =
          (B.stepMatrix b a * Q) *ᵥ A.resultVector y' x' := by
      intro a b y' x'
      have hEqOn : Set.EqOn (Matrix.mulVecLin (Q * A.stepMatrix b a))
          (Matrix.mulVecLin (B.stepMatrix b a * Q))
          (Submodule.span ℝ (Set.range (Matrix.col A.hMatrix))) := by
        refine LinearMap.eqOn_span' ?_
        rintro v ⟨j, rfl⟩
        ext t
        have ht := congrFun (congrFun (hEq a b) t) j
        rw [Matrix.mul_apply, Matrix.mul_apply] at ht
        exact ht
      exact hEqOn (A.span_cols_hMatrix_eq_fullResultSubspace.symm ▸
        A.resultVector_mem_fullResultSubspace y' x')
    induction y generalizing x with
    | nil =>
      cases x with
      | nil => ext t; simp [Matrix.mulVec, dotProduct, hQ.2 t]
      | cons _ _ => simp
    | cons b y' ih =>
      cases x with
      | nil => simp
      | cons a x' =>
        rw [B.resultVector_cons_cons, ih x', Matrix.mulVec_mulVec, ← hstep a b y' x',
          ← Matrix.mulVec_mulVec, ← A.resultVector_cons_cons]

/-- Proposition (Chapter 6, lines 2591–2622): `B` is a stochastic image of `A` if and only if
there exists a row-stochastic matrix `Q` satisfying
`Q \cdot P_A(b \mid a) \cdot H_A = P_B(b \mid a) \cdot Q \cdot H_A` for all `a, b`. -/
theorem isStochasticImage_iff_exists_mul_hMatrix (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) :
    A.IsStochasticImage B ↔
      ∃ Q : Matrix S₂ S₁ ℝ, IsStochasticMatrix Q ∧
        ∀ (a : α) (b : Ω), Q * A.stepMatrix b a * A.hMatrix = B.stepMatrix b a * Q * A.hMatrix := by
  rw [isStochasticImage_def]
  exact exists_congr fun Q ↦
    ⟨fun h ↦ ⟨h.1, (isStochasticImageBy_iff_mul_hMatrix A B Q h.1).1 h⟩,
      fun ⟨hQ, hEq⟩ ↦ (isStochasticImageBy_iff_mul_hMatrix A B Q hQ).2 hEq⟩

/-- The `3 × 4` row-stochastic projection matrix `Q = (I_3 \mid 0)` from the Chapter 6 example
relating `exampleRedA` and `exampleRedB'`. -/
def exampleRedQ : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun t s ↦ if t.1 = s.1 then 1 else 0

@[simp]
theorem exampleRedQ_apply (t : Fin 3) (s : Fin 4) :
    exampleRedQ t s = if t.1 = s.1 then 1 else 0 := rfl

private theorem exampleRedA_resultVector_rel (y : List Bool) (x : List Unit) :
    (∀ t : Fin 3, exampleRedB'.resultVector y x t =
        exampleRedA.resultVector y x ⟨t.1, by omega⟩) ∧
      exampleRedA.resultVector y x 2 = exampleRedA.resultVector y x 3 ∧
      exampleRedA.resultVector y x 0 + exampleRedA.resultVector y x 1 =
        2 * exampleRedA.resultVector y x 3 := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => refine ⟨fun t ↦ by simp, by simp, by simp; norm_num⟩
    | cons _ _ => exact ⟨fun t ↦ by simp, by simp, by simp⟩
  | cons b y' ih =>
    cases x with
    | nil => exact ⟨fun t ↦ by simp, by simp, by simp⟩
    | cons a x' =>
      obtain ⟨hB, h23, h01⟩ := ih x'
      have hB2 : exampleRedB'.resultVector y' x' 2 = exampleRedA.resultVector y' x' 3 := by
        simpa [h23] using hB 2
      have hA : ∀ s : Fin 4,
          exampleRedA.resultVector (b :: y') (a :: x') s =
            exampleRedA.resultVector y' x' 3 *
              (match b, s with
               | false, 0 => 1 / 3 | false, 1 => 2 / 3 | true, 0 => 2 / 3 | true, 1 => 1 / 3
               | _, _ => 1 / 2) := by
        intro s
        rw [resultVector_cons_cons_apply]
        cases b <;> fin_cases s <;> simp [Fin.sum_univ_four] <;> linarith
      refine ⟨fun t ↦ ?_, by rw [hA 2, hA 3]; cases b <;> rfl, ?_⟩
      · rw [resultVector_cons_cons_apply, hA]
        cases b <;> fin_cases t <;> simp [Fin.sum_univ_three, hB2] <;> ring
      · rw [hA 0, hA 1, hA 3]
        cases b
        · change _ * (1 / 3) + _ * (2 / 3) = 2 * (_ * (1 / 2)); ring
        · change _ * (2 / 3) + _ * (1 / 3) = 2 * (_ * (1 / 2)); ring

/-- Worked Example (Chapter 6, lines 2569–2589): `exampleRedB'` is a stochastic image of
`exampleRedA` via the `3 × 4` matrix `Q = (I_3 \mid 0)`. -/
theorem exampleRedA_isStochasticImageBy_B' :
    exampleRedA.IsStochasticImageBy exampleRedB' exampleRedQ := by
  refine ⟨⟨fun t s ↦ ?_, fun t ↦ ?_⟩, fun y x ↦ ?_⟩
  · simp only [exampleRedQ_apply]
    split_ifs <;> norm_num
  · fin_cases t <;> rw [Fin.sum_univ_four] <;> simp
  · ext t
    have ht := (exampleRedA_resultVector_rel y x).1 t
    fin_cases t <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using ht

/-- Worked Example (Chapter 6, lines 2569–2589): the columns of `Q \cdot H_{exampleRedA}` are
linearly independent, so `H_{exampleRedB'} = Q \cdot H_{exampleRedA}` (up to the canonical cast
of equal column counts). -/
theorem exampleRedB'_hMatrix_eq_mul :
    ∃ hdim : exampleRedB'.resultDim = exampleRedA.resultDim,
      ∀ (t : Fin 3) (j : Fin exampleRedB'.resultDim),
        exampleRedB'.hMatrix t j =
          (exampleRedQ * exampleRedA.hMatrix) t (Fin.cast hdim j) := by
  have hli : LinearIndependent ℝ (Matrix.col (exampleRedQ * exampleRedA.hMatrix)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let u : Fin 4 → ℝ := ∑ j : Fin exampleRedA.resultDim, g j • Matrix.col exampleRedA.hMatrix j
    have hu_mem : u ∈ exampleRedA.fullResultSubspace := by
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      rw [← exampleRedA.span_cols_hMatrix_eq_fullResultSubspace]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hv23 : ∀ v ∈ exampleRedA.fullResultSubspace, v 2 = v 3 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem w hw => obtain ⟨y, x, rfl⟩ := hw; exact (exampleRedA_resultVector_rel y x).2.1
      | zero => rfl
      | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | smul _ _ _ ih => simp [ih]
    have hQu : exampleRedQ *ᵥ u = 0 := by
      change Matrix.mulVecLin exampleRedQ u = 0
      rw [map_sum]
      simp_rw [map_smul]
      convert hg using 2 with j
      ext t
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col]
    have hQu' : ∀ t : Fin 3, u ⟨t.1, by omega⟩ = 0 := fun t ↦ by
      have ht := congrFun hQu t
      fin_cases t <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using ht
    have hu0 : u = 0 := by
      ext s
      fin_cases s <;>
        first | exact hQu' 0 | exact hQu' 1 | exact hQu' 2
              | exact (hv23 u hu_mem).symm.trans (hQu' 2)
    exact Fintype.linearIndependent_iff.1 exampleRedA.linearIndependent_cols_hMatrix g hu0
  exact hMatrix_eq_mul_of_linearIndependent exampleRedA_isStochasticImageBy_B' hli

end HankelStochasticImage

section SHomomorphism

variable {S S₁ S₂ α Ω : Type*} [Fintype S] [Fintype S₁] [Fintype S₂] [Fintype Ω]

/-- An S-homomorphism `\phi : A \to B` between stochastic automata with the same input and output
alphabets is a state map `\phi : S_1 \to S_2` such that for all `a, b, s, s'`,
`p_B(b, \phi(s') \mid a, \phi(s)) = \sum_{\phi(s'') = \phi(s')} p_A(b, s'' \mid a, s)`. -/
def IsSHom (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (φ : S₁ → S₂) : Prop := by
  classical
  exact ∀ (a : α) (b : Ω) (s s' : S₁),
    B.p b (φ s') a (φ s) =
      ∑ s'' ∈ Finset.univ.filter (fun u : S₁ ↦ φ u = φ s'), A.p b s'' a s

theorem isSHom_iff [DecidableEq S₂] (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (φ : S₁ → S₂) :
    A.IsSHom B φ ↔
      ∀ (a : α) (b : Ω) (s s' : S₁),
        B.p b (φ s') a (φ s) =
          ∑ s'' ∈ Finset.univ.filter (fun u : S₁ ↦ φ u = φ s'), A.p b s'' a s := by
  refine forall₄_congr fun a b s s' ↦ Iff.of_eq ?_
  congr 1
  exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl

/-- An S-epimorphism `\phi : A \to B` is a surjective S-homomorphism. -/
def IsSEpi (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (φ : S₁ → S₂) : Prop :=
  A.IsSHom B φ ∧ Function.Surjective φ

theorem isSEpi_def (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (φ : S₁ → S₂) :
    A.IsSEpi B φ ↔ A.IsSHom B φ ∧ Function.Surjective φ := Iff.rfl

/-- The trivial single-state, single-output stochastic automaton `B = (\alpha, \{b\}, \{s_0\}, p)`
with `p(b, s_0 \mid a, s_0) = 1`. -/
def trivialAutomaton (α : Type*) : StochasticAutomaton Unit α Unit where
  nonempty := ⟨()⟩
  p _ _ _ _ := 1
  nonneg _ _ _ _ := zero_le_one
  sum_prob _ _ := by simp

@[simp]
theorem trivialAutomaton_p (α : Type*) (b s' : Unit) (a : α) (s : Unit) :
    (trivialAutomaton α).p b s' a s = 1 := rfl

/-- Remark (Chapter 6, lines 2638–2640): every stochastic automaton with singleton output alphabet
maps onto `trivialAutomaton` by an S-epimorphism. -/
theorem isSEpi_to_trivialAutomaton (A : StochasticAutomaton S α Unit) :
    A.IsSEpi (trivialAutomaton α) (fun _ ↦ ()) := by
  refine ⟨?_, fun t ↦ ⟨A.nonempty.some, Subsingleton.elim _ t⟩⟩
  rw [isSHom_iff]
  intro a b s s'
  have hsum : ∑ s'' : S, A.p b s'' a s = 1 := by
    simpa [Subsingleton.elim b ()] using A.sum_prob a s
  simpa using hsum.symm

omit [Fintype S₂] in
private theorem filter_eq_empty_of_notMem_range [DecidableEq S₂] {φ : S₁ → S₂} {t : S₂}
    (ht : t ∉ Set.range φ) :
    Finset.univ.filter (fun u : S₁ ↦ φ u = t) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun u _ hu ↦ ht ⟨u, hu⟩

/-- Along an S-homomorphism `\phi : A \to B`, transitions starting from `\phi(s)` place zero
probability mass on states outside `Set.range \phi`. -/
theorem IsSHom.p_eq_zero_of_notMem_range {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {φ : S₁ → S₂}
    (hφ : A.IsSHom B φ) {t : S₂} (ht : t ∉ Set.range φ) (b : Ω) (a : α) (s : S₁) :
    B.p b t a (φ s) = 0 := by
  classical
  have hφ' := (isSHom_iff A B φ).1 hφ
  let R : Finset S₂ := Finset.univ.image φ
  have hR_sum : ∑ b' : Ω, ∑ t' ∈ R, B.p b' t' a (φ s) = 1 := by
    calc ∑ b' : Ω, ∑ t' ∈ R, B.p b' t' a (φ s)
        = ∑ b' : Ω, ∑ t' ∈ R,
            ∑ s'' ∈ Finset.univ.filter (fun u : S₁ ↦ φ u = t'), A.p b' s'' a s := by
          refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun t' ht' ↦ ?_
          obtain ⟨s', _, rfl⟩ := Finset.mem_image.1 ht'
          exact hφ' a b' s s'
      _ = ∑ b' : Ω, ∑ s'' : S₁, A.p b' s'' a s :=
          Finset.sum_congr rfl fun b' _ ↦ Finset.sum_fiberwise_of_maps_to
            (fun u _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ u)) _
      _ = 1 := A.sum_prob a s
  have htot : ∑ b' : Ω, (∑ t' ∈ R, B.p b' t' a (φ s) + ∑ t' ∈ Rᶜ, B.p b' t' a (φ s)) = 1 := by
    simp_rw [Finset.sum_add_sum_compl]
    exact B.sum_prob a (φ s)
  rw [Finset.sum_add_distrib, hR_sum] at htot
  have hb0 : ∑ t' ∈ Rᶜ, B.p b t' a (φ s) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
      Finset.sum_nonneg fun t' _ ↦ B.nonneg b' t' a (φ s)).1 (by linarith) b (Finset.mem_univ b)
  have htR : t ∈ Rᶜ := by
    rw [Finset.mem_compl, Finset.mem_image]
    exact fun ⟨s', _, hs'⟩ ↦ ht ⟨s', hs'⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦ B.nonneg b t' a (φ s)).1 hb0 t htR

/-- Multi-step transitions of `B` starting from `\phi(s)` place zero probability mass on states
outside `Set.range \phi`. -/
theorem IsSHom.wordProb_eq_zero_of_notMem_range {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {φ : S₁ → S₂}
    (hφ : A.IsSHom B φ) {t : S₂} (ht : t ∉ Set.range φ) (y : List Ω) (x : List α) (s : S₁) :
    B.wordProb y t x (φ s) = 0 := by
  classical
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil =>
      have hne : φ s ≠ t := fun h ↦ ht ⟨s, h⟩
      simp [hne]
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      rw [wordProb_cons_cons]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∈ Set.range φ
      · obtain ⟨s₁, rfl⟩ := hu
        rw [ih x' s₁, mul_zero]
      · rw [hφ.p_eq_zero_of_notMem_range hu b a s, zero_mul]

/-- Proposition `` (Chapter 6, lines 2642–2650): every S-homomorphism
`\phi : A \to B` preserves fiber transition probabilities for all input and output words. -/
theorem IsSHom.wordProb_eq_sum_fiber [DecidableEq S₂] {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {φ : S₁ → S₂}
    (hφ : A.IsSHom B φ) (y : List Ω) (x : List α) (s s' : S₁) :
    B.wordProb y (φ s') x (φ s) =
      ∑ s'' ∈ Finset.univ.filter (fun u : S₁ ↦ φ u = φ s'), A.wordProb y s'' x s := by
  classical
  have hφ' := (isSHom_iff A B φ).1 hφ
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil =>
      simp only [wordProb_nil_nil]
      rw [Finset.sum_filter]
      have hite : ∀ s'' : S₁,
          (if φ s'' = φ s' then (if s = s'' then (1 : ℝ) else 0) else 0) =
            if s'' = s then (if φ s = φ s' then 1 else 0) else 0 := fun s'' ↦ by
        by_cases hss : s'' = s
        · subst hss; simp
        · simp [hss, Ne.symm hss]
      simp_rw [hite]
      simp
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      simp only [wordProb_cons_cons]
      let F := Finset.univ.filter (fun v : S₁ ↦ φ v = φ s')
      have hterm : ∀ t : S₂, B.p b t a (φ s) * B.wordProb y' (φ s') x' t =
          ∑ u ∈ Finset.univ.filter (fun u : S₁ ↦ φ u = t),
            A.p b u a s * ∑ s'' ∈ F, A.wordProb y' s'' x' u := by
        intro t
        by_cases ht : t ∈ Set.range φ
        · obtain ⟨r, rfl⟩ := ht
          rw [hφ' a b s r, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [← (Finset.mem_filter.1 hu).2, ih x' u]
        · rw [hφ.p_eq_zero_of_notMem_range ht b a s, zero_mul,
            filter_eq_empty_of_notMem_range ht, Finset.sum_empty]
      calc ∑ t : S₂, B.p b t a (φ s) * B.wordProb y' (φ s') x' t
          = ∑ t : S₂, ∑ u ∈ Finset.univ.filter (fun u : S₁ ↦ φ u = t),
              A.p b u a s * ∑ s'' ∈ F, A.wordProb y' s'' x' u :=
            Finset.sum_congr rfl fun t _ ↦ hterm t
        _ = ∑ u : S₁, A.p b u a s * ∑ s'' ∈ F, A.wordProb y' s'' x' u :=
            Finset.sum_fiberwise Finset.univ φ _
        _ = ∑ u : S₁, ∑ s'' ∈ F, A.p b u a s * A.wordProb y' s'' x' u :=
            Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
        _ = ∑ s'' ∈ F, ∑ u : S₁, A.p b u a s * A.wordProb y' s'' x' u := Finset.sum_comm

/-- Proposition `` (part 1): along an S-homomorphism `\phi : A \to B`, every state
`s` of `A` is equivalent to `\phi(s)` in `B`. -/
theorem IsSHom.stateEquiv {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {φ : S₁ → S₂} (hφ : A.IsSHom B φ) (s : S₁) :
    A.StateEquiv B s (φ s) := by
  classical
  intro y x
  rw [resultVector_apply, resultVector_apply]
  have hterm : ∀ t : S₂, B.wordProb y t x (φ s) =
      ∑ s'' ∈ Finset.univ.filter (fun u : S₁ ↦ φ u = t), A.wordProb y s'' x s := by
    intro t
    by_cases ht : t ∈ Set.range φ
    · obtain ⟨s', rfl⟩ := ht
      exact hφ.wordProb_eq_sum_fiber y x s s'
    · rw [hφ.wordProb_eq_zero_of_notMem_range ht y x s,
        filter_eq_empty_of_notMem_range ht, Finset.sum_empty]
  symm
  calc ∑ t : S₂, B.wordProb y t x (φ s)
      = ∑ t : S₂, ∑ s'' ∈ Finset.univ.filter (fun u : S₁ ↦ φ u = t), A.wordProb y s'' x s :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = ∑ s'' : S₁, A.wordProb y s'' x s := Finset.sum_fiberwise Finset.univ φ _

/-- Proposition `` (part 2): if `\phi : A \to B` is an S-epimorphism, then `A` and
`B` are `S`-equivalent. -/
theorem IsSEpi.sEquiv {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {φ : S₁ → S₂} (hφ : A.IsSEpi B φ) :
    A.SEquiv B := by
  rw [sEquiv_iff]
  refine ⟨fun s₁ ↦ ⟨φ s₁, hφ.1.stateEquiv s₁⟩, fun s₂ ↦ ?_⟩
  obtain ⟨s₁, rfl⟩ := hφ.2 s₂
  exact ⟨s₁, hφ.1.stateEquiv s₁⟩

/-- Four-state stochastic automaton `A` from the Chapter 6 S-epimorphism example
(lines 2663–2705). -/
noncomputable def exampleCovA : StochasticAutomaton (Fin 4) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 2 | false, 0, 3 => 1 / 6
    | false, 1, 2 => 2 / 3
    | false, 2, 3 | false, 3, 3 => 1 / 2
    | true, 0, 2 | true, 0, 3 | true, 1, 2 => 1 / 3
    | true, 2, 2 | true, 3, 3 => 1 / 2
    | _, _, _ => 0
  nonneg b s' _ s := by cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by fin_cases s <;> simp [Fin.sum_univ_four] <;> norm_num

@[simp]
theorem exampleCovA_p (b : Bool) (s' : Fin 4) (a : Unit) (s : Fin 4) :
    exampleCovA.p b s' a s =
      match b, s, s' with
      | false, 0, 2 | false, 0, 3 => 1 / 6
      | false, 1, 2 => 2 / 3
      | false, 2, 3 | false, 3, 3 => 1 / 2
      | true, 0, 2 | true, 0, 3 | true, 1, 2 => 1 / 3
      | true, 2, 2 | true, 3, 3 => 1 / 2
      | _, _, _ => 0 := rfl

/-- Three-state stochastic automaton `B` from the Chapter 6 S-epimorphism example
(lines 2663–2705). -/
noncomputable def exampleCovB : StochasticAutomaton (Fin 3) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 2 | true, 1, 2 => 1 / 3
    | false, 1, 2 | true, 0, 2 => 2 / 3
    | false, 2, 2 | true, 2, 2 => 1 / 2
    | _, _, _ => 0
  nonneg b s' _ s := by cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by fin_cases s <;> simp [Fin.sum_univ_three] <;> norm_num

@[simp]
theorem exampleCovB_p (b : Bool) (s' : Fin 3) (a : Unit) (s : Fin 3) :
    exampleCovB.p b s' a s =
      match b, s, s' with
      | false, 0, 2 | true, 1, 2 => 1 / 3
      | false, 1, 2 | true, 0, 2 => 2 / 3
      | false, 2, 2 | true, 2, 2 => 1 / 2
      | _, _, _ => 0 := rfl

/-- State surjection `\phi : \{s_1, s_2, s_3, s_4\} \to \{t_1, t_2, t_3\}` mapping `0 \mapsto 0`,
`1 \mapsto 1`, and `2, 3 \mapsto 2`. -/
def exampleCovPhi : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2

@[simp] theorem exampleCovPhi_zero : exampleCovPhi 0 = 0 := rfl
@[simp] theorem exampleCovPhi_one : exampleCovPhi 1 = 1 := rfl
@[simp] theorem exampleCovPhi_two : exampleCovPhi 2 = 2 := rfl
@[simp] theorem exampleCovPhi_three : exampleCovPhi 3 = 2 := rfl

/-- Worked Example (Chapter 6, lines 2663–2705): `exampleCovPhi` is an S-epimorphism from
`exampleCovA` onto `exampleCovB`. -/
theorem exampleCovPhi_isSEpi : exampleCovA.IsSEpi exampleCovB exampleCovPhi := by
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [isSHom_iff]
    intro a b s s'
    rw [Finset.sum_filter]
    cases b <;> fin_cases s <;> fin_cases s' <;> simp [Fin.sum_univ_four] <;> norm_num
  · fin_cases t <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- By Proposition ``, `exampleCovA` and `exampleCovB` are `S`-equivalent. -/
theorem exampleCovA_sEquiv_B : exampleCovA.SEquiv exampleCovB :=
  exampleCovPhi_isSEpi.sEquiv

end SHomomorphism

end StochasticAutomaton

end Papers.arxiv_2103_14423

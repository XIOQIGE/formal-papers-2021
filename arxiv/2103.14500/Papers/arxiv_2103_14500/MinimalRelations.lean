module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanne ter Horst and Alma Naudé, "Hill representations for *-linear matrix maps", arXiv:2103.14500
(v1), https://arxiv.org/abs/2103.14500. Original paper copyright (c) 2021 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2103_14500.HillRepresentation

/-!
# Minimal Hill Representations, Transition Relations, and Kernel Characterization

This module completes the theory of minimal Hill representations of `*`-linear matrix maps from
ter Horst and Naudé, *Hill representations for `*`-linear matrix maps* (`arXiv:2103.14500v1`,
lines 344–393 and 980–1145), under standard Lean axioms.

For a `*`-linear map `cL : Matrix q q K →ₗ[K] Matrix n n K` over a field `K` with compatible star
ring structure and `m = (choiMatrix cL).rank`:
* a `Fin m`-indexed family `A : Fin m → Matrix n q K` appears in a minimal Hill representation of
  `cL` if and only if `A` spans `matricizationBlockSpan cL`; the canonical dual operation
  `dualBlockMatrix cL` is an involution on bases of `matricizationBlockSpan cL`, every minimal Hill
  representation arises as `(dualBlockMatrix cL L_fam, hillMatrix cL L_fam)`, and any finite
  spanning family `A : ι → Matrix n q K` appears in some Hermitian Hill representation of `cL`;
* any two bases `L_fam, L_fam'` of `matricizationBlockSpan cL` are intertwined by the invertible
  transition matrix `hillTransitionMatrix cL L_fam L_fam'` (`\Phi`) and invertible cross matrix
  `hillCrossMatrix cL L_fam L_fam'` (`\Xi`), satisfying the stacked `tildeMatrix` and `hatMatrix`
  relations, congruence `H = Phi * H' * Phiᴴ`, explicit inverse/adjoint formulas, and five-way
  kernel equality with `choiMatrix cL`;
* over a star-ordered field (including `ℝ`, `ℚ`, and `ℂ`), any `m × nq` matrix `hatA` with
  `ker hatA.mulVecLin = ker (choiMatrix cL).mulVecLin` has full row rank `m`, invertible Gram
  matrix `hatA * hatAᴴ`, and explicit Choi factorization `choiMatrix cL = hatAᴴ * Hᵀ * hatA`
  inducing a minimal Hill representation via
  `A_k = (vecLinearEquiv K n q).symm (star (hatA.row k))`.

## Main declarations

* `Papers.arxiv_2103_14500.IsMinimalHillRep.span_eq_matricizationBlockSpan`,
  `Papers.arxiv_2103_14500.dualBlockMatrix_dualBlockMatrix`,
  `Papers.arxiv_2103_14500.exists_minimalHillRep_of_span_eq`,
  `Papers.arxiv_2103_14500.IsMinimalHillRep.exists_span_eq_dualBlockMatrix_hillMatrix`,
  `Papers.arxiv_2103_14500.exists_isHillRep_of_span_eq_matricizationBlockSpan`,
  `Papers.arxiv_2103_14500.exists_isMinimalHillRep_iff_span_eq`,
  `Papers.arxiv_2103_14500.minimalHillRep_characterization`: characterization and uniqueness of
  minimal Hill representations and arbitrary finite spanning Hill representations.
* `Papers.arxiv_2103_14500.hillTransitionMatrix`,
  `Papers.arxiv_2103_14500.hillCrossMatrix`,
  `Papers.arxiv_2103_14500.minimalHillRep_transition_relations`,
  `Papers.arxiv_2103_14500.exists_isUnit_tildeMatrix_hillMatrix_rel`: transition and cross
  matrices `\Phi` and `\Xi`, stacked block and vectorized row relations, invertibility, explicit
  inverses, congruence of Hill matrices, and five-way kernel equality.
* `Papers.arxiv_2103_14500.isMinimalHillRep_of_ker_eq_ker_choiMatrix`,
  `Papers.arxiv_2103_14500.isMinimalHillRep_of_ker_eq_ker_choiMatrix_rclike`,
  `Papers.arxiv_2103_14500.isMinimalHillRep_of_ker_eq_ker_choiMatrix_real`: kernel
  characterization of `\widehat{A}` and orthogonal-projection formula for `\mathbb{H}^T`.
* `Papers.arxiv_2103_14500.exists_counterexample_prop_whatAchar_unconjugated_complex`: explicit
  `2 × 2` complex counterexample refuting the unconjugated inverse-vectorization formula over `ℂ`.
* `Papers.arxiv_2103_14500.exists_rank_two_minimalHillRep_witness`: concrete rank-`2` complex
  `*`-linear map with non-diagonal Hermitian Hill matrix and two distinct block bases jointly
  instantiating all main theorems.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.14500v1`), Section 1
(lines 344–393) and Section 5 (`\label{S:HillReps}`, lines 980–1145):
* `\label{T:HillRepChar}`, `\label{SpanCond}`, `\label{HillMatRel}` (Theorem 5.8, lines 983–1013):
  `matricizationBlockSpan_le_span_of_isHillRep`,
  `IsMinimalHillRep.span_eq_matricizationBlockSpan`, `eq_of_isHillRep_of_linearIndependent`,
  `dualBlockMatrix_dualBlockMatrix`, `tildeMatrix_dualBlockMatrix_eq_kronecker_hillMatrix`,
  `exists_minimalHillRep_of_span_eq`,
  `IsMinimalHillRep.exists_span_eq_dualBlockMatrix_hillMatrix`,
  `exists_isMinimalHillRep_iff_span_eq`.
* `\label{T:main1}`, `\label{SpanL1Lm}`, `\label{A1Amcon}` (Theorem 1.1, lines 372–380,
  1015–1017): `exists_isHillRep_of_span_eq_matricizationBlockSpan`,
  `minimalHillRep_characterization`.
* `\label{T:LkLk'Rel}`, `\label{PhiXi}`, `\label{whatRels}`, `\label{whatIds}` (Theorem 5.9,
  lines 1024–1119): `hillTransitionMatrix`, `hillCrossMatrix`,
  `hillTransitionMatrix_eq_traceInnerMatrix`, `hillCrossMatrix_eq_traceInnerMatrix`,
  `tildeMatrix_eq_hillTransitionMatrix_kronecker_mul`,
  `tildeMatrix_eq_hillCrossMatrix_kronecker_mul`,
  `conjTranspose_hillTransitionMatrix_kronecker_mul_tildeMatrix`,
  `hatMatrix_eq_map_star_hillMatrix_mul`, `hatMatrix_eq_map_star_hillTransitionMatrix_mul`,
  `conjTranspose_map_star_hillTransitionMatrix_mul_hatMatrix`,
  `hatMatrix_eq_map_star_hillCrossMatrix_mul`,
  `hatMatrix_eq_conjTranspose_map_star_hillCrossMatrix_mul`,
  `hillMatrix_eq_hillTransitionMatrix_conj`, `hillTransitionMatrix_mul_swap`,
  `isUnit_hillTransitionMatrix`, `inv_hillTransitionMatrix`,
  `hillTransitionMatrix_mul_hillMatrix`, `conjTranspose_hillCrossMatrix`,
  `hillMatrix_eq_hillTransitionMatrix_mul_conjTranspose_hillCrossMatrix`,
  `isUnit_hillCrossMatrix`, `ker_hatMatrix_basis_eq_ker_choiMatrix`, `ker_hatMatrix_minimal_rel`,
  `minimalHillRep_transition_relations`.
* `\label{T:main2}`, `\label{LL'AA'forms}` (Theorem 1.2, lines 384–392, 1123–1125):
  `exists_isUnit_tildeMatrix_hillMatrix_rel`.
* `\label{P:whatAchar}` (Proposition 5.10, lines 1129–1143):
  `rank_eq_of_ker_mulVecLin_eq_ker_choiMatrix`,
  `isUnit_mul_conjTranspose_of_ker_eq_ker_choiMatrix`,
  `choiMatrix_eq_conjTranspose_mul_of_ker_eq`,
  `isMinimalHillRep_of_ker_eq_ker_choiMatrix`,
  `isMinimalHillRep_of_ker_eq_ker_choiMatrix_rclike`,
  `isMinimalHillRep_of_ker_eq_ker_choiMatrix_real`.

## Formalization Notes

* In Proposition 5.10 (`\label{P:whatAchar}`, `main.tex` line 1134),
  the paper reconstructs $A_k = \mathrm{vec}_{n\times q}^{-1}(\widehat{a}_k^T)$ from the $k$-th row
  $\widehat{a}_k$ of $\widehat{A}$. Because $\widehat{A}$ is defined in lines 825 and 928 with rows
  $\widehat{a}_k = \mathrm{vec}_{n\times q}(\overline{A}_k)^T$, recovering $A_k$ over $\mathbb{C}$
  requires complex conjugation: $A_k = \mathrm{vec}_{n\times q}^{-1}(\widehat{a}_k^*)$ (which
  coincides with $\mathrm{vec}_{n\times q}^{-1}(\widehat{a}_k^T)$ over $\mathbb{R}$). Theorem
  `exists_counterexample_prop_whatAchar_unconjugated_complex` exhibits a rank-$1$ $*$-linear map on
  $2 \times 2$ complex matrices satisfying all hypotheses of Proposition 5.10 for which the
  unconjugated formula fails to define a Hill representation for every $1 \times 1$ coefficient
  matrix, while `isMinimalHillRep_of_ker_eq_ker_choiMatrix` proves the conjugated statement in full
  generality.
-/

public section

namespace Papers.arxiv_2103_14500

open Matrix
open scoped Kronecker

/-! ### 1. Characterization of minimal Hill representations and spanning families -/

section MinimalCharacterization

/-- For any Hill representation `(A, H)` of `cL`, every `(i, j)`-block of `matricization cL` lies
in the span of `A`, so `matricizationBlockSpan cL ≤ Submodule.span R (Set.range A)`. -/
theorem matricizationBlockSpan_le_span_of_isHillRep {R q n ι : Type*} [CommSemiring R]
    [StarRing R] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {A : ι → Matrix n q R} {H : Matrix ι ι R}
    (hrep : IsHillRep cL A H) :
    matricizationBlockSpan cL ≤ Submodule.span R (Set.range A) := by
  rw [matricizationBlockSpan_le_iff]
  intro i j
  rw [(isHillRep_def cL A H).mp hrep, matricization_hillMap, kroneckerBlock_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [kroneckerBlock_sum]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  rw [kroneckerBlock_smul, kroneckerBlock_kronecker]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

/-- In any minimal Hill representation `(A, H)` of a `*`-linear map `cL`, the matrices `A` span
`matricizationBlockSpan cL`. -/
theorem IsMinimalHillRep.span_eq_matricizationBlockSpan {K q n : Type*} {m : ℕ}
    [Field K] [StarRing K] [Fintype q] [Finite n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {A : Fin m → Matrix n q K}
    {H : Matrix (Fin m) (Fin m) K} (hstar : IsStarLinearMatrixMap cL)
    (hmin : IsMinimalHillRep cL A H) :
    Submodule.span K (Set.range A) = matricizationBlockSpan cL := by
  cases nonempty_fintype n
  obtain ⟨hrep, hm⟩ := (isMinimalHillRep_iff_eq_rank hstar A H).mp hmin
  have hli := hmin.linearIndependent hstar
  refine (Submodule.eq_of_le_of_finrank_eq
    (matricizationBlockSpan_le_span_of_isHillRep hrep) ?_).symm
  rw [← rank_choiMatrix_eq_finrank_matricizationBlockSpan, finrank_span_eq_card hli,
    Fintype.card_fin, hm]

/-- When `A : ι → Matrix n q K` is linearly independent, the Hill matrix `H` in any Hill
representation `IsHillRep cL A H` is uniquely determined by `cL` and `A`. -/
theorem eq_of_isHillRep_of_linearIndependent {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype q] [Finite n] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {A : ι → Matrix n q K}
    {H₁ H₂ : Matrix ι ι K} (hli : LinearIndependent K A)
    (h₁ : IsHillRep cL A H₁) (h₂ : IsHillRep cL A H₂) :
    H₁ = H₂ := by
  classical
  cases nonempty_fintype n
  have hsurj := mulVec_hatMatrix_surjective hli
  have hinj := mulVec_conjTranspose_hatMatrix_injective hli
  have hchoi : (hatMatrix A)ᴴ * H₁ᵀ * hatMatrix A = (hatMatrix A)ᴴ * H₂ᵀ * hatMatrix A := by
    rw [← choiMatrix_hillMap_eq_mul, ← choiMatrix_hillMap_eq_mul,
      ← (isHillRep_def cL A H₁).mp h₁, ← (isHillRep_def cL A H₂).mp h₂]
  have hmv : ∀ v : ι → K, H₁ᵀ *ᵥ v = H₂ᵀ *ᵥ v := fun v ↦ by
    obtain ⟨u, rfl⟩ := hsurj v
    apply hinj
    simpa only [← mulVec_mulVec, Matrix.mul_assoc] using congr_arg (· *ᵥ u) hchoi
  have htr : H₁ᵀ = H₂ᵀ := by
    ext k l
    simpa [mulVec_single_one] using congr_fun (hmv (Pi.single l 1)) k
  ext k l
  exact congr_fun₂ htr l k

/-- Whenever `A : ι → Matrix n q K` is linearly independent and `H : Matrix ι ι K` is invertible,
the Choi matrix of `hillMap A H` has rank `Fintype.card ι`. -/
theorem rank_choiMatrix_hillMap_eq_card {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype q] [Fintype n] [DecidableEq q] [Fintype ι] [DecidableEq ι]
    {A : ι → Matrix n q K} {H : Matrix ι ι K}
    (hli : LinearIndependent K A) (hH : IsUnit H) :
    (choiMatrix (hillMap A H)).rank = Fintype.card ι := by
  apply le_antisymm (rank_choiMatrix_le_of_isHillRep ((isHillRep_def (hillMap A H) A H).mpr rfl))
  have hsurjA := mulVec_hatMatrix_surjective hli
  have hdetHT : IsUnit Hᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det H).mp hH
  have hle : LinearMap.range (hatMatrix A)ᴴ.mulVecLin ≤
      LinearMap.range (choiMatrix (hillMap A H)).mulVecLin := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨x, hx⟩ := hsurjA ((Hᵀ)⁻¹ *ᵥ w)
    refine ⟨x, ?_⟩
    simp only [mulVecLin_apply, choiMatrix_hillMap_eq_mul, Matrix.mul_assoc, ← mulVec_mulVec, hx]
    congr 1
    rw [mulVec_mulVec, mul_nonsing_inv _ hdetHT, one_mulVec]
  calc
    Fintype.card ι = (hatMatrix A).rank := (rank_hatMatrix_eq_card hli).symm
    _ = (hatMatrix A)ᴴ.rank := (rank_conjTranspose_of_field (hatMatrix A)).symm
    _ ≤ (choiMatrix (hillMap A H)).rank := Submodule.finrank_mono hle

/-- Involution property of `dualBlockMatrix`: for any `*`-linear map `cL` and basis `A` of
`matricizationBlockSpan cL`, taking `dualBlockMatrix cL` twice recovers `A`. -/
theorem dualBlockMatrix_dualBlockMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Finite n] [Finite q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {A : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K A)
    (hspan : Submodule.span K (Set.range A) = matricizationBlockSpan cL) :
    dualBlockMatrix cL (dualBlockMatrix cL A) = A := by
  cases nonempty_fintype n
  cases nonempty_fintype q
  have hL := isDualBlockFamily_dualBlockMatrix hspan.ge
  have hBA := isBlockCoeffFamily_blockCoeffMatrix hspan.le
  have hliL := linearIndependent_of_isDualBlockFamily hli hL hBA
  have hmat := ((isStarLinearMatrixMap_char_tfae hli hL hBA).out 1 2).mp hstar
  have hAL : IsDualBlockFamily cL (dualBlockMatrix cL A) A :=
    (matricization_eq_sum_map_star_kronecker cL (dualBlockMatrix cL A) A).mpr hmat
  exact (eq_dualBlockMatrix_of_isDualBlockFamily hliL hAL).symm

/-- For any `*`-linear map `cL` and basis `L_fam` of `matricizationBlockSpan cL`, the stacked block
matrix `tildeMatrix L_fam` satisfies
`tildeMatrix L_fam = (hillMatrix cL L_fam ⊗ₖ 1) * tildeMatrix (dualBlockMatrix cL L_fam)`. -/
theorem tildeMatrix_eq_kronecker_hillMatrix_mul_tildeMatrix_dualBlockMatrix
    {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    tildeMatrix L_fam =
      (hillMatrix cL L_fam ⊗ₖ (1 : Matrix n n K)) *
        tildeMatrix (dualBlockMatrix cL L_fam) := by
  have hA := isDualBlockFamily_dualBlockMatrix hspan.ge
  have hB := isBlockCoeffFamily_blockCoeffMatrix hspan.le
  have hiii := ((isStarLinearMatrixMap_char_tfae hli hA hB).out 1 3).mp hstar
  rw [kronecker_one_mul_tildeMatrix, hillMatrix_def]
  exact tildeMatrix_inj.mpr (funext fun k ↦ hiii k)

/-- Stacked Kronecker relation and uniqueness of `hillMatrix cL (dualBlockMatrix cL A)` for any
basis `A` of `matricizationBlockSpan cL` of a `*`-linear map `cL`. -/
theorem tildeMatrix_dualBlockMatrix_eq_kronecker_hillMatrix
    {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {A : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K A)
    (hspan : Submodule.span K (Set.range A) = matricizationBlockSpan cL) :
    tildeMatrix (dualBlockMatrix cL A) =
        (hillMatrix cL (dualBlockMatrix cL A) ⊗ₖ (1 : Matrix n n K)) * tildeMatrix A ∧
      ∀ M : Matrix ι ι K,
        tildeMatrix (dualBlockMatrix cL A) = (M ⊗ₖ (1 : Matrix n n K)) * tildeMatrix A ↔
          M = hillMatrix cL (dualBlockMatrix cL A) := by
  have hL := isDualBlockFamily_dualBlockMatrix hspan.ge
  have hBA := isBlockCoeffFamily_blockCoeffMatrix hspan.le
  have hliL := linearIndependent_of_isDualBlockFamily hli hL hBA
  have hspanL := span_dualBlockMatrix_eq_matricizationBlockSpan hstar hli hspan
  have hinv := dualBlockMatrix_dualBlockMatrix hstar hli hspan
  have hrel : tildeMatrix (dualBlockMatrix cL A) =
      (hillMatrix cL (dualBlockMatrix cL A) ⊗ₖ (1 : Matrix n n K)) * tildeMatrix A := by
    simpa only [hinv] using
      tildeMatrix_eq_kronecker_hillMatrix_mul_tildeMatrix_dualBlockMatrix hstar hliL hspanL
  refine ⟨hrel, fun M ↦ ⟨fun hM ↦ ?_, fun hM ↦ hM ▸ hrel⟩⟩
  have heq : (M ⊗ₖ (1 : Matrix n n K)) * tildeMatrix A =
      (hillMatrix cL (dualBlockMatrix cL A) ⊗ₖ (1 : Matrix n n K)) * tildeMatrix A :=
    hM.symm.trans hrel
  rw [kronecker_one_mul_tildeMatrix, kronecker_one_mul_tildeMatrix, tildeMatrix_inj] at heq
  ext k l
  have hdiff : ∑ r : ι, (M k r - hillMatrix cL (dualBlockMatrix cL A) k r) • A r = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, congr_fun heq k, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff l)

/-- Forward construction and uniqueness for minimal Hill representations from a basis `A` of
`matricizationBlockSpan cL` of size `m = (choiMatrix cL).rank`: `L_fam := dualBlockMatrix cL A` is
the unique dual family for `A`, spans `matricizationBlockSpan cL`, satisfies
`dualBlockMatrix cL L_fam = A`, and `H := hillMatrix cL L_fam` is the unique Hill matrix (and
unique Kronecker intertwiner from `tildeMatrix A` to `tildeMatrix L_fam`) making `(A, H)` a minimal
Hill representation of `cL`. -/
theorem exists_minimalHillRep_of_span_eq {K q n : Type*} {m : ℕ}
    [Field K] [StarRing K] [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL)
    (hm : m = (choiMatrix cL).rank) {A : Fin m → Matrix n q K}
    (hspan : Submodule.span K (Set.range A) = matricizationBlockSpan cL) :
    let L_fam := dualBlockMatrix cL A
    IsDualBlockFamily cL A L_fam ∧
      (∀ L' : Fin m → Matrix n q K, IsDualBlockFamily cL A L' → L' = L_fam) ∧
      Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL ∧
      LinearIndependent K L_fam ∧
      dualBlockMatrix cL L_fam = A ∧
      IsMinimalHillRep cL A (hillMatrix cL L_fam) ∧
      (hillMatrix cL L_fam).IsHermitian ∧
      (∀ M : Matrix (Fin m) (Fin m) K,
        tildeMatrix L_fam = (M ⊗ₖ (1 : Matrix n n K)) * tildeMatrix A ↔
          M = hillMatrix cL L_fam) ∧
      (∀ M : Matrix (Fin m) (Fin m) K, IsHillRep cL A M ↔ M = hillMatrix cL L_fam) := by
  have hcard : Fintype.card (Fin m) = (choiMatrix cL).rank := (Fintype.card_fin m).trans hm
  have hliA := linearIndependent_of_span_eq_matricizationBlockSpan hcard hspan
  have hL := isDualBlockFamily_dualBlockMatrix hspan.ge
  have hBA := isBlockCoeffFamily_blockCoeffMatrix hspan.le
  have hliL := linearIndependent_of_isDualBlockFamily hliA hL hBA
  have hspanL := span_dualBlockMatrix_eq_matricizationBlockSpan hstar hliA hspan
  have hinv := dualBlockMatrix_dualBlockMatrix hstar hliA hspan
  have hrep : IsHillRep cL A (hillMatrix cL (dualBlockMatrix cL A)) := by
    simpa only [hinv] using isHillRep_dualBlockMatrix_hillMatrix hstar hliL hspanL
  have hmin : IsMinimalHillRep cL A (hillMatrix cL (dualBlockMatrix cL A)) :=
    (isMinimalHillRep_iff_eq_rank hstar A _).mpr ⟨hrep, hm⟩
  have hHerm := isHermitian_hillMatrix hstar hliL hspanL
  have htilde := (tildeMatrix_dualBlockMatrix_eq_kronecker_hillMatrix hstar hliA hspan).2
  refine ⟨hL, fun L' hL' ↦ eq_dualBlockMatrix_of_isDualBlockFamily hliA hL',
    hspanL, hliL, hinv, hmin, hHerm, htilde, fun M ↦ ?_⟩
  exact ⟨fun hM ↦ eq_of_isHillRep_of_linearIndependent hliA hM hrep, fun hM ↦ hM ▸ hrep⟩

/-- Converse classification of minimal Hill representations: every minimal Hill representation
`(A, H)` of a `*`-linear map `cL` has `m = (choiMatrix cL).rank`, `A` spanning
`matricizationBlockSpan cL`, and arises canonically from `L_fam := dualBlockMatrix cL A` as
`A = dualBlockMatrix cL L_fam` and `H = hillMatrix cL L_fam`. -/
theorem IsMinimalHillRep.exists_span_eq_dualBlockMatrix_hillMatrix {K q n : Type*} {m : ℕ}
    [Field K] [StarRing K] [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {A : Fin m → Matrix n q K}
    {H : Matrix (Fin m) (Fin m) K} (hstar : IsStarLinearMatrixMap cL)
    (hmin : IsMinimalHillRep cL A H) :
    let L_fam := dualBlockMatrix cL A
    m = (choiMatrix cL).rank ∧
      Submodule.span K (Set.range A) = matricizationBlockSpan cL ∧
      Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL ∧
      A = dualBlockMatrix cL L_fam ∧
      H = hillMatrix cL L_fam ∧
      tildeMatrix L_fam = (H ⊗ₖ (1 : Matrix n n K)) * tildeMatrix A := by
  obtain ⟨hrep, hm⟩ := (isMinimalHillRep_iff_eq_rank hstar A H).mp hmin
  have hspanA := hmin.span_eq_matricizationBlockSpan hstar
  obtain ⟨_, _, hspanL, _, hinv, _, _, htilde, hrep_iff⟩ :=
    exists_minimalHillRep_of_span_eq hstar hm hspanA
  have hH : H = hillMatrix cL (dualBlockMatrix cL A) := (hrep_iff H).mp hrep
  exact ⟨hm, hspanA, hspanL, hinv.symm, hH, (htilde H).mpr hH⟩

/-- Any finite family `A : ι → Matrix n q K` spanning `matricizationBlockSpan cL` (of arbitrary
cardinality, not necessarily minimal or linearly independent) appears in a Hermitian Hill
representation of a `*`-linear map `cL`. -/
theorem exists_isHillRep_of_span_eq_matricizationBlockSpan {K q n ι : Type*}
    [Field K] [StarRing K] [Fintype q] [Finite n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL)
    {A : ι → Matrix n q K} (hspan : Submodule.span K (Set.range A) = matricizationBlockSpan cL) :
    ∃ H : Matrix ι ι K, H.IsHermitian ∧ IsHillRep cL A H := by
  cases nonempty_fintype n
  obtain ⟨L₀, hli₀, hspan₀⟩ := exists_fin_span_eq_matricizationBlockSpan cL
  let A₀ := dualBlockMatrix cL L₀
  let H₀ := hillMatrix cL L₀
  have hrep₀ : IsHillRep cL A₀ H₀ := isHillRep_dualBlockMatrix_hillMatrix hstar hli₀ hspan₀
  have hHerm₀ : H₀.IsHermitian := isHermitian_hillMatrix hstar hli₀ hspan₀
  have hspanA₀ : Submodule.span K (Set.range A₀) = Submodule.span K (Set.range A) :=
    (span_dualBlockMatrix_eq_matricizationBlockSpan hstar hli₀ hspan₀).trans hspan.symm
  have hmem : ∀ r : Fin (choiMatrix cL).rank, ∃ c : ι → K, ∑ i : ι, c i • A i = A₀ r := fun r ↦ by
    have hr : A₀ r ∈ Submodule.span K (Set.range A) :=
      hspanA₀ ▸ Submodule.subset_span ⟨r, rfl⟩
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hr
    refine ⟨f, ?_⟩
    rw [← hf, Finsupp.sum_fintype]
    intro
    exact zero_smul K _
  choose c hc using hmem
  let C : Matrix (Fin (choiMatrix cL).rank) ι K := Matrix.of fun r i ↦ c r i
  refine ⟨Cᴴ * H₀ * C, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hHerm₀.eq,
      Matrix.mul_assoc]
  · rw [isHillRep_def]
    apply (choiMatrixLinearEquiv K q q n n).injective
    have hhatA₀ : hatMatrix A₀ = C.map star * hatMatrix A := by
      rw [map_star_mul_hatMatrix_eq_hatMatrix, hatMatrix_inj]
      exact funext fun r ↦ (hc r).symm
    have hC_tr : (Cᴴ)ᵀ = C.map star := by ext i r; rfl
    have hC_ct : (C.map star)ᴴ = Cᵀ := by ext i r; simp
    simp only [choiMatrixLinearEquiv_apply, (isHillRep_def cL A₀ H₀).mp hrep₀,
      choiMatrix_hillMap_eq_mul, hhatA₀, conjTranspose_mul, transpose_mul, hC_tr, hC_ct,
      Matrix.mul_assoc]

/-- Necessary and sufficient span condition for a `Fin m`-indexed family `A` (with
`m = (choiMatrix cL).rank`) to appear in a minimal Hill representation of a `*`-linear `cL`. -/
theorem exists_isMinimalHillRep_iff_span_eq {K q n : Type*} {m : ℕ}
    [Field K] [StarRing K] [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL)
    (hm : m = (choiMatrix cL).rank) (A : Fin m → Matrix n q K) :
    (∃ H : Matrix (Fin m) (Fin m) K, H.IsHermitian ∧ IsMinimalHillRep cL A H) ↔
      Submodule.span K (Set.range A) = matricizationBlockSpan cL := by
  classical
  constructor
  · rintro ⟨H, _, hmin⟩
    exact hmin.span_eq_matricizationBlockSpan hstar
  · intro hspan
    obtain ⟨_, _, _, _, _, hmin, hHerm, _, _⟩ := exists_minimalHillRep_of_span_eq hstar hm hspan
    exact ⟨hillMatrix cL (dualBlockMatrix cL A), hHerm, hmin⟩

/-- Complete characterization of minimal and finite spanning Hill representations of a `*`-linear
matrix map `cL`:
1. Every `Fin m`-basis `L_fam` of `matricizationBlockSpan cL` (`m = (choiMatrix cL).rank`) yields a
   Hermitian minimal Hill representation `(dualBlockMatrix cL L_fam, hillMatrix cL L_fam)` whose
   operators span `matricizationBlockSpan cL`;
2. Every minimal Hill representation `(A, H)` of `cL` has size `(choiMatrix cL).rank` and arises as
   `(dualBlockMatrix cL L_fam, hillMatrix cL L_fam)` for a basis `L_fam` of
   `matricizationBlockSpan cL`;
3. Every finite family `A : ι → Matrix n q K` spanning `matricizationBlockSpan cL` appears in some
   Hermitian Hill representation of `cL`. -/
theorem minimalHillRep_characterization {K q n : Type*} {m : ℕ}
    [Field K] [StarRing K] [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL)
    (hm : m = (choiMatrix cL).rank) :
    (∀ L_fam : Fin m → Matrix n q K,
      Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL →
        (hillMatrix cL L_fam).IsHermitian ∧
          IsMinimalHillRep cL (dualBlockMatrix cL L_fam) (hillMatrix cL L_fam) ∧
          Submodule.span K (Set.range (dualBlockMatrix cL L_fam)) = matricizationBlockSpan cL) ∧
    (∀ {r : ℕ} (A : Fin r → Matrix n q K) (H : Matrix (Fin r) (Fin r) K),
      IsMinimalHillRep cL A H →
        r = (choiMatrix cL).rank ∧
          ∃ L_fam : Fin r → Matrix n q K,
            Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL ∧
              A = dualBlockMatrix cL L_fam ∧ H = hillMatrix cL L_fam) ∧
    (∀ {ι : Type*} [Fintype ι] (A : ι → Matrix n q K),
      Submodule.span K (Set.range A) = matricizationBlockSpan cL →
        ∃ H : Matrix ι ι K, H.IsHermitian ∧ IsHillRep cL A H) := by
  classical
  refine ⟨fun L_fam hspan ↦ ?_, fun A H hmin ↦ ?_, fun A hspan ↦
    exists_isHillRep_of_span_eq_matricizationBlockSpan hstar hspan⟩
  · have hli := linearIndependent_of_span_eq_matricizationBlockSpan
      ((Fintype.card_fin m).trans hm) hspan
    exact ⟨isHermitian_hillMatrix hstar hli hspan,
      (isMinimalHillRep_iff_eq_rank hstar _ _).mpr
        ⟨isHillRep_dualBlockMatrix_hillMatrix hstar hli hspan, hm⟩,
      span_dualBlockMatrix_eq_matricizationBlockSpan hstar hli hspan⟩
  · obtain ⟨hr, _, hspanL, hA, hH, _⟩ := hmin.exists_span_eq_dualBlockMatrix_hillMatrix hstar
    exact ⟨hr, dualBlockMatrix cL A, hspanL, hA, hH⟩

end MinimalCharacterization

/-! ### 2. Transition and cross matrices between minimal Hill representations -/

/-- Canonical transition matrix `\Phi` between block-basis families `L_fam` and `L_fam'` of `cL`,
defined as `traceInnerMatrix (blockCoeffMatrix cL L_fam) (dualBlockMatrix cL L_fam')`. -/
noncomputable def hillTransitionMatrix {R q n ι ι' : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι']
    (cL : Matrix q q R →ₗ[R] Matrix n n R)
    (L_fam : ι → Matrix n q R) (L_fam' : ι' → Matrix n q R) : Matrix ι ι' R :=
  traceInnerMatrix (blockCoeffMatrix cL L_fam) (dualBlockMatrix cL L_fam')

/-- Canonical cross matrix `\Xi` between block-basis families `L_fam` and `L_fam'` of `cL`,
defined as `traceInnerMatrix (blockCoeffMatrix cL L_fam) L_fam'`. -/
noncomputable def hillCrossMatrix {R q n ι ι' : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R)
    (L_fam : ι → Matrix n q R) (L_fam' : ι' → Matrix n q R) : Matrix ι ι' R :=
  traceInnerMatrix (blockCoeffMatrix cL L_fam) L_fam'

section TransitionAndCrossRelations

/-- Definitional expansion of `hillTransitionMatrix`. -/
theorem hillTransitionMatrix_def {R q n ι ι' : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι']
    (cL : Matrix q q R →ₗ[R] Matrix n n R)
    (L_fam : ι → Matrix n q R) (L_fam' : ι' → Matrix n q R) :
    hillTransitionMatrix cL L_fam L_fam' =
      traceInnerMatrix (blockCoeffMatrix cL L_fam) (dualBlockMatrix cL L_fam') := by rfl

@[simp, grind =]
theorem hillTransitionMatrix_apply {R q n ι ι' : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι']
    (cL : Matrix q q R →ₗ[R] Matrix n n R)
    (L_fam : ι → Matrix n q R) (L_fam' : ι' → Matrix n q R) (k : ι) (l : ι') :
    hillTransitionMatrix cL L_fam L_fam' k l =
      traceInnerMatrix (blockCoeffMatrix cL L_fam) (dualBlockMatrix cL L_fam') k l := by rfl

/-- Definitional expansion of `hillCrossMatrix`. -/
theorem hillCrossMatrix_def {R q n ι ι' : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R)
    (L_fam : ι → Matrix n q R) (L_fam' : ι' → Matrix n q R) :
    hillCrossMatrix cL L_fam L_fam' =
      traceInnerMatrix (blockCoeffMatrix cL L_fam) L_fam' := by rfl

@[simp, grind =]
theorem hillCrossMatrix_apply {R q n ι ι' : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R)
    (L_fam : ι → Matrix n q R) (L_fam' : ι' → Matrix n q R) (k : ι) (l : ι') :
    hillCrossMatrix cL L_fam L_fam' k l =
      traceInnerMatrix (blockCoeffMatrix cL L_fam) L_fam' k l := by rfl

private lemma blockCoeff_sum_dual_het {R q n ι ι' : Type*} [CommSemiring R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι']
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam B : ι → Matrix n q R}
    {M N : ι' → Matrix n q R} (hB : IsBlockCoeffFamily cL L_fam B)
    (hMN : IsDualBlockFamily cL M N) (k : ι) :
    L_fam k = ∑ l : ι', traceInnerMatrix B N k l • M l := by
  ext a b
  calc
    L_fam k a b
      = ∑ i : n, ∑ j : q, ∑ l : ι', B k i j * (star (N l i j) * M l a b) := by
          rw [(isBlockCoeffFamily_iff cL L_fam B).mp hB k]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(isDualBlockFamily_iff cL M N).mp hMN i j]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    _ = ∑ l : ι', ∑ i : n, ∑ j : q, B k i j * (star (N l i j) * M l a b) := by
          rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
          exact Finset.sum_comm
    _ = (∑ l : ι', traceInnerMatrix B N k l • M l) a b := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            traceInnerMatrix_apply_eq_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring

private lemma map_star_mul {R α β γ : Type*} [CommSemiring R] [StarRing R] [Fintype β]
    (M : Matrix α β R) (N : Matrix β γ R) :
    (M * N).map star = M.map star * N.map star := by
  ext i j
  simp [Matrix.mul_apply, star_sum, star_mul, mul_comm]

private lemma map_star_one {R α : Type*} [Semiring R] [StarRing R] [DecidableEq α] :
    (1 : Matrix α α R).map star = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite star]

private lemma conjTranspose_map_star {R α β : Type*} [InvolutiveStar R]
    (M : Matrix α β R) :
    (M.map star)ᴴ = Mᴴ.map star := by
  ext i j
  simp

private lemma map_star_inj {R α β : Type*} [InvolutiveStar R] {M₁ M₂ : Matrix α β R} :
    M₁.map star = M₂.map star ↔ M₁ = M₂ := by
  constructor
  · intro h
    ext i j
    exact star_injective (congr_fun₂ h i j)
  · rintro rfl; rfl

private lemma eq_of_mul_hatMatrix_eq {R ι ι' n q : Type*} [CommRing R] [StarRing R]
    [Fintype ι] {K_fam : ι → Matrix n q R} (hli : LinearIndependent R K_fam)
    {M₁ M₂ : Matrix ι' ι R} (h : M₁ * hatMatrix K_fam = M₂ * hatMatrix K_fam) :
    M₁ = M₂ := by
  have hinj := vecMul_hatMatrix_injective hli
  ext k l
  have hrow : M₁.row k ᵥ* hatMatrix K_fam = M₂.row k ᵥ* hatMatrix K_fam := by
    ext ji
    simpa [Matrix.mul_apply, vecMul, dotProduct] using congr_fun₂ h k ji
  exact congr_fun (hinj hrow) l

/-- Independence of `hillTransitionMatrix` from the choice of block-expansion coefficients `B` for
`L_fam` and dual family `A'` for `L_fam'`. -/
theorem hillTransitionMatrix_eq_traceInnerMatrix {R q n ι ι' : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι']
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam B : ι → Matrix n q R}
    {L_fam' A' : ι' → Matrix n q R}
    (hspan : Submodule.span R (Set.range L_fam) ≤ matricizationBlockSpan cL)
    (hli' : LinearIndependent R L_fam')
    (hB : IsBlockCoeffFamily cL L_fam B) (hA' : IsDualBlockFamily cL L_fam' A') :
    hillTransitionMatrix cL L_fam L_fam' = traceInnerMatrix B A' := by
  have hB₀ := isBlockCoeffFamily_blockCoeffMatrix hspan
  have hA'₀ : IsDualBlockFamily cL L_fam' (dualBlockMatrix cL L_fam') :=
    eq_dualBlockMatrix_of_isDualBlockFamily hli' hA' ▸ hA'
  have h1 := blockCoeff_sum_dual_het hB₀ hA'₀
  have h2 := blockCoeff_sum_dual_het hB hA'
  ext k l
  have hdiff : ∑ r : ι',
      (hillTransitionMatrix cL L_fam L_fam' k r - traceInnerMatrix B A' k r) • L_fam' r = 0 := by
    simp_rw [hillTransitionMatrix_apply, sub_smul, Finset.sum_sub_distrib, ← h1 k, ← h2 k, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli' _ hdiff l)

/-- Independence of `hillCrossMatrix` from the choice of block-expansion coefficients `B` for
`L_fam` when `cL` is `*`-linear and `L_fam'` is a basis of `matricizationBlockSpan cL`. -/
theorem hillCrossMatrix_eq_traceInnerMatrix {R q n ι ι' : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Finite ι']
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam B : ι → Matrix n q R}
    {L_fam' : ι' → Matrix n q R} (hstar : IsStarLinearMatrixMap cL)
    (hspan : Submodule.span R (Set.range L_fam) ≤ matricizationBlockSpan cL)
    (hli' : LinearIndependent R L_fam')
    (hspan' : Submodule.span R (Set.range L_fam') = matricizationBlockSpan cL)
    (hB : IsBlockCoeffFamily cL L_fam B) :
    hillCrossMatrix cL L_fam L_fam' = traceInnerMatrix B L_fam' := by
  have := Fintype.ofFinite ι'
  have hB₀ := isBlockCoeffFamily_blockCoeffMatrix hspan
  have hA' := isDualBlockFamily_dualBlockMatrix hspan'.ge
  have hB' := isBlockCoeffFamily_blockCoeffMatrix hspan'.le
  have hliA' := linearIndependent_of_isDualBlockFamily hli' hA' hB'
  have hLA' : IsDualBlockFamily cL (dualBlockMatrix cL L_fam') L_fam' :=
    (matricization_eq_sum_map_star_kronecker cL (dualBlockMatrix cL L_fam') L_fam').mpr
      (((isStarLinearMatrixMap_char_tfae hli' hA' hB').out 1 2).mp hstar)
  have h1 := blockCoeff_sum_dual_het hB₀ hLA'
  have h2 := blockCoeff_sum_dual_het hB hLA'
  ext k l
  have hdiff : ∑ r : ι', (hillCrossMatrix cL L_fam L_fam' k r - traceInnerMatrix B L_fam' k r) •
      dualBlockMatrix cL L_fam' r = 0 := by
    simp_rw [hillCrossMatrix_apply, sub_smul, Finset.sum_sub_distrib, ← h1 k, ← h2 k, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hliA' _ hdiff l)

/-- Pure-tensor intertwining identity `(M * (hatMatrix K₂).map star) *ᵥ kroneckerVec z x =
((idKroneckerVec ι x)ᵀ * ((M ⊗ₖ 1) * tildeMatrix K₂)) *ᵥ z` connecting Kronecker left action on
`tildeMatrix` with conjugate left action on `hatMatrix`. -/
theorem mul_map_star_hatMatrix_mulVec_kroneckerVec {R ι ι' n q : Type*} [CommSemiring R]
    [StarRing R] [Fintype ι] [Fintype ι'] [Fintype n] [Fintype q]
    [DecidableEq ι] [DecidableEq n]
    (M : Matrix ι ι' R) (K₂ : ι' → Matrix n q R) (z : q → R) (x : n → R) :
    (M * (hatMatrix K₂).map star) *ᵥ kroneckerVec z x =
      ((idKroneckerVec ι x)ᵀ * ((M ⊗ₖ (1 : Matrix n n R)) * tildeMatrix K₂)) *ᵥ z := by
  classical
  have hstarM : (M.map star).map star = M := by ext k l; simp
  rw [kronecker_one_mul_tildeMatrix, transpose_idKroneckerVec_mul_tildeMatrix,
    ← map_star_mul_hatMatrix_eq_hatMatrix, map_star_mul, hstarM]
  symm
  rw [← mulVec_mulVec, idKroneckerVec_mulVec]

/-- Equivalence between the stacked block relation `tildeMatrix K₁ = (M ⊗ₖ 1) * tildeMatrix K₂`
and the vectorized conjugate row relation `hatMatrix K₁ = M.map star * hatMatrix K₂`. -/
theorem tildeMatrix_eq_kronecker_one_mul_iff_hatMatrix_eq_map_star_mul
    {R ι ι' n q : Type*} [CommSemiring R] [StarRing R]
    [Fintype ι'] [Fintype n] [DecidableEq n]
    (K₁ : ι → Matrix n q R) (K₂ : ι' → Matrix n q R) (M : Matrix ι ι' R) :
    tildeMatrix K₁ = (M ⊗ₖ (1 : Matrix n n R)) * tildeMatrix K₂ ↔
      hatMatrix K₁ = M.map star * hatMatrix K₂ := by
  rw [kronecker_one_mul_tildeMatrix, tildeMatrix_inj, map_star_mul_hatMatrix_eq_hatMatrix,
    hatMatrix_inj]

/-- Stacked block transition identity `tildeMatrix L_fam =
(hillTransitionMatrix cL L_fam L_fam' ⊗ₖ 1) * tildeMatrix L_fam'`. -/
theorem tildeMatrix_eq_hillTransitionMatrix_kronecker_mul {R q n ι ι' : Type*} [CommSemiring R]
    [StarRing R] [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q] [Fintype ι']
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam : ι → Matrix n q R}
    {L_fam' : ι' → Matrix n q R}
    (hspan : Submodule.span R (Set.range L_fam) ≤ matricizationBlockSpan cL)
    (hspan' : matricizationBlockSpan cL ≤ Submodule.span R (Set.range L_fam')) :
    tildeMatrix L_fam =
      (hillTransitionMatrix cL L_fam L_fam' ⊗ₖ (1 : Matrix n n R)) * tildeMatrix L_fam' := by
  rw [kronecker_one_mul_tildeMatrix, tildeMatrix_inj]
  ext k : 1
  exact blockCoeff_sum_dual_het (isBlockCoeffFamily_blockCoeffMatrix hspan)
    (isDualBlockFamily_dualBlockMatrix hspan') k

/-- Vectorized row transition identity `hatMatrix L_fam =
(hillTransitionMatrix cL L_fam L_fam').map star * hatMatrix L_fam'`. -/
theorem hatMatrix_eq_map_star_hillTransitionMatrix_mul {R q n ι ι' : Type*} [CommSemiring R]
    [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι']
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam : ι → Matrix n q R}
    {L_fam' : ι' → Matrix n q R}
    (hspan : Submodule.span R (Set.range L_fam) ≤ matricizationBlockSpan cL)
    (hspan' : matricizationBlockSpan cL ≤ Submodule.span R (Set.range L_fam')) :
    hatMatrix L_fam = (hillTransitionMatrix cL L_fam L_fam').map star * hatMatrix L_fam' := by
  classical
  exact (tildeMatrix_eq_kronecker_one_mul_iff_hatMatrix_eq_map_star_mul L_fam L_fam' _).mp
    (tildeMatrix_eq_hillTransitionMatrix_kronecker_mul hspan hspan')

/-- Stacked block cross identity `tildeMatrix L_fam =
(hillCrossMatrix cL L_fam L_fam' ⊗ₖ 1) * tildeMatrix (dualBlockMatrix cL L_fam')` for `*`-linear
`cL`. -/
theorem tildeMatrix_eq_hillCrossMatrix_kronecker_mul {R q n ι ι' : Type*} [CommRing R]
    [StarRing R] [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q] [Fintype ι']
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam : ι → Matrix n q R}
    {L_fam' : ι' → Matrix n q R} (hstar : IsStarLinearMatrixMap cL)
    (hspan : Submodule.span R (Set.range L_fam) ≤ matricizationBlockSpan cL)
    (hli' : LinearIndependent R L_fam')
    (hspan' : Submodule.span R (Set.range L_fam') = matricizationBlockSpan cL) :
    tildeMatrix L_fam =
      (hillCrossMatrix cL L_fam L_fam' ⊗ₖ (1 : Matrix n n R)) *
        tildeMatrix (dualBlockMatrix cL L_fam') := by
  have hA' := isDualBlockFamily_dualBlockMatrix hspan'.ge
  have hB' := isBlockCoeffFamily_blockCoeffMatrix hspan'.le
  have hLA' : IsDualBlockFamily cL (dualBlockMatrix cL L_fam') L_fam' :=
    (matricization_eq_sum_map_star_kronecker cL (dualBlockMatrix cL L_fam') L_fam').mpr
      (((isStarLinearMatrixMap_char_tfae hli' hA' hB').out 1 2).mp hstar)
  rw [kronecker_one_mul_tildeMatrix, tildeMatrix_inj]
  ext k : 1
  exact blockCoeff_sum_dual_het (isBlockCoeffFamily_blockCoeffMatrix hspan) hLA' k

/-- Vectorized row cross identity `hatMatrix L_fam =
(hillCrossMatrix cL L_fam L_fam').map star * hatMatrix (dualBlockMatrix cL L_fam')` for `*`-linear
`cL`. -/
theorem hatMatrix_eq_map_star_hillCrossMatrix_mul {R q n ι ι' : Type*} [CommRing R]
    [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι']
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam : ι → Matrix n q R}
    {L_fam' : ι' → Matrix n q R} (hstar : IsStarLinearMatrixMap cL)
    (hspan : Submodule.span R (Set.range L_fam) ≤ matricizationBlockSpan cL)
    (hli' : LinearIndependent R L_fam')
    (hspan' : Submodule.span R (Set.range L_fam') = matricizationBlockSpan cL) :
    hatMatrix L_fam =
      (hillCrossMatrix cL L_fam L_fam').map star * hatMatrix (dualBlockMatrix cL L_fam') := by
  classical
  exact (tildeMatrix_eq_kronecker_one_mul_iff_hatMatrix_eq_map_star_mul L_fam _ _).mp
    (tildeMatrix_eq_hillCrossMatrix_kronecker_mul hstar hspan hli' hspan')

/-- Vectorized Hill-matrix identity `hatMatrix L_fam =
(hillMatrix cL L_fam).map star * hatMatrix (dualBlockMatrix cL L_fam)` for any `*`-linear `cL` and
basis `L_fam` of `matricizationBlockSpan cL`. -/
theorem hatMatrix_eq_map_star_hillMatrix_mul {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    hatMatrix L_fam =
      (hillMatrix cL L_fam).map star * hatMatrix (dualBlockMatrix cL L_fam) := by
  classical
  exact (tildeMatrix_eq_kronecker_one_mul_iff_hatMatrix_eq_map_star_mul L_fam _ _).mp
    (tildeMatrix_eq_kronecker_hillMatrix_mul_tildeMatrix_dualBlockMatrix hstar hli hspan)

/-- Mutual inverse relation `hillTransitionMatrix cL L_fam L_fam' *
hillTransitionMatrix cL L_fam' L_fam = 1` for bases `L_fam` and `L_fam'` of
`matricizationBlockSpan cL`. -/
theorem hillTransitionMatrix_mul_swap {R q n ι ι' : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι] [DecidableEq ι] [Fintype ι']
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam : ι → Matrix n q R}
    {L_fam' : ι' → Matrix n q R} (hli : LinearIndependent R L_fam)
    (hspan : Submodule.span R (Set.range L_fam) = matricizationBlockSpan cL)
    (hspan' : Submodule.span R (Set.range L_fam') = matricizationBlockSpan cL) :
    hillTransitionMatrix cL L_fam L_fam' * hillTransitionMatrix cL L_fam' L_fam = 1 := by
  apply map_star_inj.mp
  apply eq_of_mul_hatMatrix_eq hli
  rw [map_star_mul, Matrix.mul_assoc, ← hatMatrix_eq_map_star_hillTransitionMatrix_mul hspan'.le
    hspan.ge, ← hatMatrix_eq_map_star_hillTransitionMatrix_mul hspan.le hspan'.ge, map_star_one,
    Matrix.one_mul]

/-- Invertibility (`IsUnit`) of `hillTransitionMatrix cL L_fam L_fam'` for two `ι`-indexed bases of
`matricizationBlockSpan cL`. -/
theorem isUnit_hillTransitionMatrix {R q n ι : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι] [DecidableEq ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam L_fam' : ι → Matrix n q R}
    (hli : LinearIndependent R L_fam)
    (hspan : Submodule.span R (Set.range L_fam) = matricizationBlockSpan cL)
    (hli' : LinearIndependent R L_fam')
    (hspan' : Submodule.span R (Set.range L_fam') = matricizationBlockSpan cL) :
    IsUnit (hillTransitionMatrix cL L_fam L_fam') :=
  isUnit_iff_exists.mpr ⟨hillTransitionMatrix cL L_fam' L_fam,
    hillTransitionMatrix_mul_swap hli hspan hspan',
    hillTransitionMatrix_mul_swap hli' hspan' hspan⟩

/-- Explicit inverse formula `(hillTransitionMatrix cL L_fam L_fam')⁻¹ =
hillTransitionMatrix cL L_fam' L_fam`. -/
theorem inv_hillTransitionMatrix {R q n ι : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι] [DecidableEq ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam L_fam' : ι → Matrix n q R}
    (hli : LinearIndependent R L_fam)
    (hspan : Submodule.span R (Set.range L_fam) = matricizationBlockSpan cL)
    (hli' : LinearIndependent R L_fam')
    (hspan' : Submodule.span R (Set.range L_fam') = matricizationBlockSpan cL) :
    (hillTransitionMatrix cL L_fam L_fam')⁻¹ = hillTransitionMatrix cL L_fam' L_fam := by
  have hu := isUnit_hillTransitionMatrix hli hspan hli' hspan'
  have hmul := hillTransitionMatrix_mul_swap hli hspan hspan'
  calc
    (hillTransitionMatrix cL L_fam L_fam')⁻¹
      = (hillTransitionMatrix cL L_fam L_fam')⁻¹ *
          (hillTransitionMatrix cL L_fam L_fam' * hillTransitionMatrix cL L_fam' L_fam) := by
          rw [hmul, Matrix.mul_one]
    _ = ((hillTransitionMatrix cL L_fam L_fam')⁻¹ * hillTransitionMatrix cL L_fam L_fam') *
          hillTransitionMatrix cL L_fam' L_fam := (Matrix.mul_assoc _ _ _).symm
    _ = hillTransitionMatrix cL L_fam' L_fam := by
          rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul]

/-- Factorization `hillTransitionMatrix cL L_fam L_fam' * hillMatrix cL L_fam' =
hillCrossMatrix cL L_fam L_fam'` for `*`-linear `cL`. -/
theorem hillTransitionMatrix_mul_hillMatrix {K q n ι ι' : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι']
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    {L_fam' : ι' → Matrix n q K} (hstar : IsStarLinearMatrixMap cL)
    (hspan : Submodule.span K (Set.range L_fam) ≤ matricizationBlockSpan cL)
    (hli' : LinearIndependent K L_fam')
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    hillTransitionMatrix cL L_fam L_fam' * hillMatrix cL L_fam' =
      hillCrossMatrix cL L_fam L_fam' := by
  have hliA' := linearIndependent_of_isDualBlockFamily hli'
    (isDualBlockFamily_dualBlockMatrix hspan'.ge) (isBlockCoeffFamily_blockCoeffMatrix hspan'.le)
  apply map_star_inj.mp
  apply eq_of_mul_hatMatrix_eq hliA'
  rw [map_star_mul, Matrix.mul_assoc, ← hatMatrix_eq_map_star_hillMatrix_mul hstar hli' hspan',
    ← hatMatrix_eq_map_star_hillTransitionMatrix_mul hspan hspan'.ge,
    hatMatrix_eq_map_star_hillCrossMatrix_mul hstar hspan hli' hspan']

/-- Conjugate-transpose symmetry `(hillCrossMatrix cL L_fam L_fam')ᴴ =
hillCrossMatrix cL L_fam' L_fam` for `*`-linear `cL`. -/
theorem conjTranspose_hillCrossMatrix {K q n ι ι' : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Finite ι']
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    {L_fam' : ι' → Matrix n q K} (hstar : IsStarLinearMatrixMap cL)
    (hspan : Submodule.span K (Set.range L_fam) ≤ matricizationBlockSpan cL)
    (hli' : LinearIndependent K L_fam')
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    (hillCrossMatrix cL L_fam L_fam')ᴴ = hillCrossMatrix cL L_fam' L_fam := by
  have := Fintype.ofFinite ι'
  have hPhiH := hillTransitionMatrix_mul_hillMatrix hstar hspan hli' hspan'
  have hHerm' := isHermitian_hillMatrix hstar hli' hspan'
  have hL : ∀ l : ι,
      L_fam l = ∑ r : ι', hillTransitionMatrix cL L_fam L_fam' l r • L_fam' r :=
    blockCoeff_sum_dual_het (isBlockCoeffFamily_blockCoeffMatrix hspan)
      (isDualBlockFamily_dualBlockMatrix hspan'.ge)
  have hXi' : hillCrossMatrix cL L_fam' L_fam =
      hillMatrix cL L_fam' * (hillTransitionMatrix cL L_fam L_fam')ᴴ := by
    ext k l
    rw [hillCrossMatrix_apply, traceInnerMatrix_apply_eq_sum, Matrix.mul_apply]
    calc
      ∑ i : n, ∑ j : q, blockCoeffMatrix cL L_fam' k i j * star (L_fam l i j)
        = ∑ i : n, ∑ j : q, ∑ r : ι',
            blockCoeffMatrix cL L_fam' k i j *
              (star (hillTransitionMatrix cL L_fam L_fam' l r) * star (L_fam' r i j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hL l]
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : ι', ∑ i : n, ∑ j : q,
            blockCoeffMatrix cL L_fam' k i j *
              (star (hillTransitionMatrix cL L_fam L_fam' l r) * star (L_fam' r i j)) := by
            rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
            exact Finset.sum_comm
      _ = ∑ r : ι', hillMatrix cL L_fam' k r * (hillTransitionMatrix cL L_fam L_fam')ᴴ r l := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hillMatrix_apply, traceInnerMatrix_apply_eq_sum, conjTranspose_apply,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hPhiH, conjTranspose_mul, hHerm'.eq, hXi']

/-- Adjoint cross-matrix identity `hatMatrix L_fam' =
((hillCrossMatrix cL L_fam L_fam').map star)ᴴ * hatMatrix (dualBlockMatrix cL L_fam)` for
`*`-linear `cL`. -/
theorem hatMatrix_eq_conjTranspose_map_star_hillCrossMatrix_mul {K q n ι ι' : Type*} [Field K]
    [StarRing K] [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι] [Finite ι']
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    {L_fam' : ι' → Matrix n q K} (hstar : IsStarLinearMatrixMap cL)
    (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hli' : LinearIndependent K L_fam')
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    hatMatrix L_fam' =
      ((hillCrossMatrix cL L_fam L_fam').map star)ᴴ * hatMatrix (dualBlockMatrix cL L_fam) := by
  rw [conjTranspose_map_star, conjTranspose_hillCrossMatrix hstar hspan.le hli' hspan']
  exact hatMatrix_eq_map_star_hillCrossMatrix_mul hstar hspan'.le hli hspan

/-- Factorization `hillMatrix cL L_fam = hillTransitionMatrix cL L_fam L_fam' *
(hillCrossMatrix cL L_fam L_fam')ᴴ` for `*`-linear `cL`. -/
theorem hillMatrix_eq_hillTransitionMatrix_mul_conjTranspose_hillCrossMatrix {K q n ι ι' : Type*}
    [Field K] [StarRing K] [Fintype n] [Fintype q] [DecidableEq q] [Finite ι] [Fintype ι']
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    {L_fam' : ι' → Matrix n q K} (hstar : IsStarLinearMatrixMap cL)
    (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hli' : LinearIndependent K L_fam')
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    hillMatrix cL L_fam =
      hillTransitionMatrix cL L_fam L_fam' * (hillCrossMatrix cL L_fam L_fam')ᴴ := by
  have := Fintype.ofFinite ι
  have hliA := linearIndependent_of_isDualBlockFamily hli
    (isDualBlockFamily_dualBlockMatrix hspan.ge) (isBlockCoeffFamily_blockCoeffMatrix hspan.le)
  rw [conjTranspose_hillCrossMatrix hstar hspan.le hli' hspan']
  apply map_star_inj.mp
  apply eq_of_mul_hatMatrix_eq hliA
  rw [map_star_mul, Matrix.mul_assoc,
    ← hatMatrix_eq_map_star_hillCrossMatrix_mul hstar hspan'.le hli hspan,
    ← hatMatrix_eq_map_star_hillTransitionMatrix_mul hspan.le hspan'.ge,
    hatMatrix_eq_map_star_hillMatrix_mul hstar hli hspan]

/-- Congruence relation `hillMatrix cL L_fam = hillTransitionMatrix cL L_fam L_fam' *
hillMatrix cL L_fam' * (hillTransitionMatrix cL L_fam L_fam')ᴴ` between Hill matrices. -/
theorem hillMatrix_eq_hillTransitionMatrix_conj {K q n ι ι' : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Finite ι] [Fintype ι']
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    {L_fam' : ι' → Matrix n q K} (hstar : IsStarLinearMatrixMap cL)
    (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hli' : LinearIndependent K L_fam')
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    hillMatrix cL L_fam =
      hillTransitionMatrix cL L_fam L_fam' * hillMatrix cL L_fam' *
        (hillTransitionMatrix cL L_fam L_fam')ᴴ := by
  rw [hillMatrix_eq_hillTransitionMatrix_mul_conjTranspose_hillCrossMatrix hstar hli hspan
    hli' hspan', ← hillTransitionMatrix_mul_hillMatrix hstar hspan.le hli' hspan',
    conjTranspose_mul, (isHermitian_hillMatrix hstar hli' hspan').eq, Matrix.mul_assoc]

/-- Invertibility (`IsUnit`) of `hillCrossMatrix cL L_fam L_fam'` for two `ι`-indexed bases of
`matricizationBlockSpan cL` of a `*`-linear `cL`. -/
theorem isUnit_hillCrossMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι] [DecidableEq ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam L_fam' : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hli' : LinearIndependent K L_fam')
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    IsUnit (hillCrossMatrix cL L_fam L_fam') := by
  rw [← hillTransitionMatrix_mul_hillMatrix hstar hspan.le hli' hspan']
  exact (isUnit_hillTransitionMatrix hli hspan hli' hspan').mul
    (isUnit_hillMatrix hstar hli' hspan')

/-- Contragredient transition identity `((hillTransitionMatrix cL L_fam L_fam').map star)ᴴ *
hatMatrix (dualBlockMatrix cL L_fam) = hatMatrix (dualBlockMatrix cL L_fam')` on dual row
matrices. -/
theorem conjTranspose_map_star_hillTransitionMatrix_mul_hatMatrix {K q n ι : Type*}
    [Field K] [StarRing K] [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam L_fam' : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hli' : LinearIndependent K L_fam')
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    ((hillTransitionMatrix cL L_fam L_fam').map star)ᴴ * hatMatrix (dualBlockMatrix cL L_fam) =
      hatMatrix (dualBlockMatrix cL L_fam') := by
  classical
  let Xi := hillCrossMatrix cL L_fam L_fam'
  have huXi : IsUnit Xi.det :=
    (isUnit_iff_isUnit_det Xi).mp (isUnit_hillCrossMatrix hstar hli hspan hli' hspan')
  have hmul : Xi.map star *
      (((hillTransitionMatrix cL L_fam L_fam').map star)ᴴ * hatMatrix (dualBlockMatrix cL L_fam)) =
      Xi.map star * hatMatrix (dualBlockMatrix cL L_fam') := by
    calc
      Xi.map star * (((hillTransitionMatrix cL L_fam L_fam').map star)ᴴ *
          hatMatrix (dualBlockMatrix cL L_fam))
        = (hillMatrix cL L_fam).map star * hatMatrix (dualBlockMatrix cL L_fam) := by
            rw [← Matrix.mul_assoc, conjTranspose_map_star, ← map_star_mul]
            congr 2
            dsimp only [Xi]
            rw [← hillTransitionMatrix_mul_hillMatrix hstar hspan.le hli' hspan',
              ← hillMatrix_eq_hillTransitionMatrix_conj hstar hli hspan hli' hspan']
      _ = hatMatrix L_fam := (hatMatrix_eq_map_star_hillMatrix_mul hstar hli hspan).symm
      _ = Xi.map star * hatMatrix (dualBlockMatrix cL L_fam') :=
            hatMatrix_eq_map_star_hillCrossMatrix_mul hstar hspan.le hli' hspan'
  have hinv : (Xi⁻¹).map star * Xi.map star = 1 := by
    rw [← map_star_mul, nonsing_inv_mul _ huXi, map_star_one]
  calc
    ((hillTransitionMatrix cL L_fam L_fam').map star)ᴴ * hatMatrix (dualBlockMatrix cL L_fam)
      = ((Xi⁻¹).map star * Xi.map star) *
          (((hillTransitionMatrix cL L_fam L_fam').map star)ᴴ *
            hatMatrix (dualBlockMatrix cL L_fam)) := by rw [hinv, Matrix.one_mul]
    _ = (Xi⁻¹).map star * (Xi.map star * hatMatrix (dualBlockMatrix cL L_fam')) := by
          rw [Matrix.mul_assoc, hmul]
    _ = ((Xi⁻¹).map star * Xi.map star) * hatMatrix (dualBlockMatrix cL L_fam') :=
          (Matrix.mul_assoc _ _ _).symm
    _ = hatMatrix (dualBlockMatrix cL L_fam') := by rw [hinv, Matrix.one_mul]

/-- Contragredient stacked block identity `((hillTransitionMatrix cL L_fam L_fam')ᴴ ⊗ₖ 1) *
tildeMatrix (dualBlockMatrix cL L_fam) = tildeMatrix (dualBlockMatrix cL L_fam')`. -/
theorem conjTranspose_hillTransitionMatrix_kronecker_mul_tildeMatrix {K q n ι : Type*}
    [Field K] [StarRing K] [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam L_fam' : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hli' : LinearIndependent K L_fam')
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    ((hillTransitionMatrix cL L_fam L_fam')ᴴ ⊗ₖ (1 : Matrix n n K)) *
      tildeMatrix (dualBlockMatrix cL L_fam) = tildeMatrix (dualBlockMatrix cL L_fam') := by
  symm
  rw [tildeMatrix_eq_kronecker_one_mul_iff_hatMatrix_eq_map_star_mul, ← conjTranspose_map_star]
  exact (conjTranspose_map_star_hillTransitionMatrix_mul_hatMatrix hstar hli hspan hli' hspan').symm

/-- Kernel equality `ker (hatMatrix L_fam).mulVecLin = ker (choiMatrix cL).mulVecLin` for any basis
`L_fam` of `matricizationBlockSpan cL` of a `*`-linear `cL`. -/
theorem ker_hatMatrix_basis_eq_ker_choiMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    LinearMap.ker (hatMatrix L_fam).mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin := by
  classical
  have := Fintype.ofFinite ι
  rw [← ker_hatMatrix_eq_ker_choiMatrix hstar hli hspan]
  have hrel := hatMatrix_eq_map_star_hillMatrix_mul hstar hli hspan
  have huH : IsUnit (hillMatrix cL L_fam).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_hillMatrix hstar hli hspan)
  have hinv : ((hillMatrix cL L_fam)⁻¹).map star * (hillMatrix cL L_fam).map star = 1 := by
    rw [← map_star_mul, nonsing_inv_mul _ huH, map_star_one]
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hx
    calc
      hatMatrix (dualBlockMatrix cL L_fam) *ᵥ x
        = (((hillMatrix cL L_fam)⁻¹).map star * (hillMatrix cL L_fam).map star) *ᵥ
            (hatMatrix (dualBlockMatrix cL L_fam) *ᵥ x) := by rw [hinv, one_mulVec]
      _ = ((hillMatrix cL L_fam)⁻¹).map star *ᵥ
            ((hillMatrix cL L_fam).map star *ᵥ (hatMatrix (dualBlockMatrix cL L_fam) *ᵥ x)) := by
            rw [← mulVec_mulVec]
      _ = ((hillMatrix cL L_fam)⁻¹).map star *ᵥ (hatMatrix L_fam *ᵥ x) := by
            congr 1; rw [mulVec_mulVec, ← hrel]
      _ = 0 := by rw [hx, mulVec_zero]
  · intro hx
    rw [hrel, ← mulVec_mulVec, hx, mulVec_zero]

/-- Five-way kernel equality across `hatMatrix L_fam`, `hatMatrix L_fam'`,
`hatMatrix (dualBlockMatrix cL L_fam)`, `hatMatrix (dualBlockMatrix cL L_fam')`, and
`choiMatrix cL`. -/
theorem ker_hatMatrix_minimal_rel {K q n ι ι' : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι] [Fintype ι']
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    {L_fam' : ι' → Matrix n q K} (hstar : IsStarLinearMatrixMap cL)
    (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hli' : LinearIndependent K L_fam')
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    LinearMap.ker (hatMatrix L_fam).mulVecLin = LinearMap.ker (hatMatrix L_fam').mulVecLin ∧
      LinearMap.ker (hatMatrix L_fam').mulVecLin =
        LinearMap.ker (hatMatrix (dualBlockMatrix cL L_fam)).mulVecLin ∧
      LinearMap.ker (hatMatrix (dualBlockMatrix cL L_fam)).mulVecLin =
        LinearMap.ker (hatMatrix (dualBlockMatrix cL L_fam')).mulVecLin ∧
      LinearMap.ker (hatMatrix (dualBlockMatrix cL L_fam')).mulVecLin =
        LinearMap.ker (choiMatrix cL).mulVecLin := by
  have h1 := ker_hatMatrix_basis_eq_ker_choiMatrix hstar hli hspan
  have h2 := ker_hatMatrix_basis_eq_ker_choiMatrix hstar hli' hspan'
  have h3 := ker_hatMatrix_eq_ker_choiMatrix hstar hli hspan
  have h4 := ker_hatMatrix_eq_ker_choiMatrix hstar hli' hspan'
  exact ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm, h4⟩

/-- Complete transition and cross-matrix relation package for two `Fin m`-indexed spanning families
`L_fam` and `L_fam'` (`m = (choiMatrix cL).rank`) of a `*`-linear matrix map `cL`. -/
theorem minimalHillRep_transition_relations {K q n : Type*} {m : ℕ}
    [Field K] [StarRing K] [Fintype n] [Fintype q] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL)
    (hm : m = (choiMatrix cL).rank) {L_fam L_fam' : Fin m → Matrix n q K}
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    let A := dualBlockMatrix cL L_fam
    let A' := dualBlockMatrix cL L_fam'
    let H := hillMatrix cL L_fam
    let H' := hillMatrix cL L_fam'
    let Phi := hillTransitionMatrix cL L_fam L_fam'
    let Xi := hillCrossMatrix cL L_fam L_fam'
    (hatMatrix L_fam = H.map star * hatMatrix A ∧
      hatMatrix L_fam' = H'.map star * hatMatrix A' ∧
      hatMatrix L_fam = Phi.map star * hatMatrix L_fam' ∧
      (Phi.map star)ᴴ * hatMatrix A = hatMatrix A' ∧
      hatMatrix L_fam = Xi.map star * hatMatrix A' ∧
      hatMatrix L_fam' = (Xi.map star)ᴴ * hatMatrix A ∧
      H = Phi * H' * Phiᴴ) ∧
    (H = Phi * Xiᴴ ∧ Phi * H' = Xi ∧
      IsUnit Phi ∧ Phi⁻¹ = hillTransitionMatrix cL L_fam' L_fam ∧
      IsUnit Xi ∧ Xiᴴ = hillCrossMatrix cL L_fam' L_fam) ∧
    (LinearMap.ker (hatMatrix L_fam).mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin ∧
      LinearMap.ker (hatMatrix L_fam').mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin ∧
      LinearMap.ker (hatMatrix A).mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin ∧
      LinearMap.ker (hatMatrix A').mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin) := by
  have hcard : Fintype.card (Fin m) = (choiMatrix cL).rank := (Fintype.card_fin m).trans hm
  have hli := linearIndependent_of_span_eq_matricizationBlockSpan hcard hspan
  have hli' := linearIndependent_of_span_eq_matricizationBlockSpan hcard hspan'
  exact ⟨⟨hatMatrix_eq_map_star_hillMatrix_mul hstar hli hspan,
      hatMatrix_eq_map_star_hillMatrix_mul hstar hli' hspan',
      hatMatrix_eq_map_star_hillTransitionMatrix_mul hspan.le hspan'.ge,
      conjTranspose_map_star_hillTransitionMatrix_mul_hatMatrix hstar hli hspan hli' hspan',
      hatMatrix_eq_map_star_hillCrossMatrix_mul hstar hspan.le hli' hspan',
      hatMatrix_eq_conjTranspose_map_star_hillCrossMatrix_mul hstar hli hspan hli' hspan',
      hillMatrix_eq_hillTransitionMatrix_conj hstar hli hspan hli' hspan'⟩,
    ⟨hillMatrix_eq_hillTransitionMatrix_mul_conjTranspose_hillCrossMatrix hstar hli hspan hli'
        hspan',
      hillTransitionMatrix_mul_hillMatrix hstar hspan.le hli' hspan',
      isUnit_hillTransitionMatrix hli hspan hli' hspan',
      inv_hillTransitionMatrix hli hspan hli' hspan',
      isUnit_hillCrossMatrix hstar hli hspan hli' hspan',
      conjTranspose_hillCrossMatrix hstar hspan.le hli' hspan'⟩,
    ⟨ker_hatMatrix_basis_eq_ker_choiMatrix hstar hli hspan,
      ker_hatMatrix_basis_eq_ker_choiMatrix hstar hli' hspan',
      ker_hatMatrix_eq_ker_choiMatrix hstar hli hspan,
      ker_hatMatrix_eq_ker_choiMatrix hstar hli' hspan'⟩⟩

/-- Existence of an invertible `m × m` transition matrix `Phi` simultaneously intertwining the
stacked block bases `tildeMatrix L_fam` and `tildeMatrix L_fam'`, their duals `tildeMatrix A` and
`tildeMatrix A'`, and the Hill matrices `H = Phi * H' * Phiᴴ`. -/
theorem exists_isUnit_tildeMatrix_hillMatrix_rel {K q n : Type*} {m : ℕ}
    [Field K] [StarRing K] [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL)
    (hm : m = (choiMatrix cL).rank) {L_fam L_fam' : Fin m → Matrix n q K}
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hspan' : Submodule.span K (Set.range L_fam') = matricizationBlockSpan cL) :
    ∃ Phi : Matrix (Fin m) (Fin m) K,
      IsUnit Phi ∧
        tildeMatrix L_fam = (Phi ⊗ₖ (1 : Matrix n n K)) * tildeMatrix L_fam' ∧
        (Phiᴴ ⊗ₖ (1 : Matrix n n K)) * tildeMatrix (dualBlockMatrix cL L_fam) =
          tildeMatrix (dualBlockMatrix cL L_fam') ∧
        hillMatrix cL L_fam = Phi * hillMatrix cL L_fam' * Phiᴴ := by
  have hcard : Fintype.card (Fin m) = (choiMatrix cL).rank := (Fintype.card_fin m).trans hm
  have hli := linearIndependent_of_span_eq_matricizationBlockSpan hcard hspan
  have hli' := linearIndependent_of_span_eq_matricizationBlockSpan hcard hspan'
  exact ⟨hillTransitionMatrix cL L_fam L_fam',
    isUnit_hillTransitionMatrix hli hspan hli' hspan',
    tildeMatrix_eq_hillTransitionMatrix_kronecker_mul hspan.le hspan'.ge,
    conjTranspose_hillTransitionMatrix_kronecker_mul_tildeMatrix hstar hli hspan hli' hspan',
    hillMatrix_eq_hillTransitionMatrix_conj hstar hli hspan hli' hspan'⟩

end TransitionAndCrossRelations

/-! ### 3. Kernel characterization of `\widehat{A}` and complex conjugation counterexample -/

section KernelCharacterization

/-- Any `m × (q × n)` matrix `hatA` whose `mulVecLin` kernel equals `ker (choiMatrix cL).mulVecLin`
with `m = (choiMatrix cL).rank` has full row rank `m`. -/
theorem rank_eq_of_ker_mulVecLin_eq_ker_choiMatrix {K q n : Type*} {m : ℕ}
    [Field K] [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hm : m = (choiMatrix cL).rank)
    {hatA : Matrix (Fin m) (q × n) K}
    (hker : LinearMap.ker hatA.mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin) :
    hatA.rank = m := by
  have hrn₁ := hatA.mulVecLin.finrank_range_add_finrank_ker
  have hrn₂ := (choiMatrix cL).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank] at hrn₁ hrn₂
  rw [hker] at hrn₁
  omega

/-- Over a star-ordered field, if `m = (choiMatrix cL).rank` and
`ker hatA.mulVecLin = ker (choiMatrix cL).mulVecLin` for `hatA : Matrix (Fin m) (q × n) K`, then
the Gram matrix `hatA * hatAᴴ` is invertible (`IsUnit`). -/
theorem isUnit_mul_conjTranspose_of_ker_eq_ker_choiMatrix {K q n : Type*} {m : ℕ}
    [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]
    [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hm : m = (choiMatrix cL).rank)
    {hatA : Matrix (Fin m) (q × n) K}
    (hker : LinearMap.ker hatA.mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin) :
    IsUnit (hatA * hatAᴴ) := by
  have hrank : hatAᴴ.rank = Fintype.card (Fin m) := by
    rw [rank_conjTranspose_of_field, rank_eq_of_ker_mulVecLin_eq_ker_choiMatrix hm hker,
      Fintype.card_fin]
  have hinj : Function.Injective hatAᴴ.mulVec :=
    (rank_eq_card_iff_mulVec_injective hatAᴴ).mp hrank
  rw [← mulVec_injective_iff_isUnit]
  change Function.Injective (hatA * hatAᴴ).mulVecLin
  rw [← LinearMap.ker_eq_bot]
  have hgram : hatA * hatAᴴ = hatAᴴᴴ * hatAᴴ := by rw [conjTranspose_conjTranspose]
  rw [hgram, ker_mulVecLin_conjTranspose_mul_self]
  exact LinearMap.ker_eq_bot.mpr hinj

/-- Explicit orthogonal-projection factorization `choiMatrix cL = hatAᴴ * Hᵀ * hatA` with
`Hᵀ = (hatA * hatAᴴ)⁻¹ * hatA * choiMatrix cL * hatAᴴ * (hatA * hatAᴴ)⁻¹` when `cL` is `*`-linear
and `ker hatA.mulVecLin = ker (choiMatrix cL).mulVecLin`. -/
theorem choiMatrix_eq_conjTranspose_mul_of_ker_eq {K q n : Type*} {m : ℕ}
    [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]
    [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL)
    (hm : m = (choiMatrix cL).rank) {hatA : Matrix (Fin m) (q × n) K}
    (hker : LinearMap.ker hatA.mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin) :
    let H := ((hatA * hatAᴴ)⁻¹ * hatA * choiMatrix cL * hatAᴴ * (hatA * hatAᴴ)⁻¹)ᵀ
    choiMatrix cL = hatAᴴ * Hᵀ * hatA := by
  classical
  have hu : IsUnit (hatA * hatAᴴ).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_mul_conjTranspose_of_ker_eq_ker_choiMatrix hm hker)
  let P : Matrix (q × n) (q × n) K := hatAᴴ * (hatA * hatAᴴ)⁻¹ * hatA
  have hAP : hatA * (P - 1) = 0 := by
    calc
      hatA * (P - 1) = (hatA * hatAᴴ) * (hatA * hatAᴴ)⁻¹ * hatA - hatA := by
        simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  have hBL_P : choiMatrix cL * P = choiMatrix cL := by
    apply sub_eq_zero.mp
    have hmv : ∀ u : q × n → K, (choiMatrix cL * (P - 1)) *ᵥ u = 0 := fun u ↦ by
      have hu_ker : (P - 1) *ᵥ u ∈ LinearMap.ker hatA.mulVecLin := by
        simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hAP, zero_mulVec]
      rw [hker] at hu_ker
      simpa only [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec] using hu_ker
    have hzero : choiMatrix cL * (P - 1) = 0 := by
      ext ia jb
      simpa [mulVec_single_one] using congr_fun (hmv (Pi.single jb 1)) ia
    simpa [Matrix.mul_sub, Matrix.mul_one] using hzero
  have hHermGram : (hatA * hatAᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hHermP : P.IsHermitian := by
    rw [IsHermitian]
    simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, hHermGram.inv.eq,
      Matrix.mul_assoc]
  have hHermBL : (choiMatrix cL).IsHermitian :=
    (isStarLinearMatrixMap_iff_isHermitian_choiMatrix cL).mp hstar
  have hP_BL : P * choiMatrix cL = choiMatrix cL := by
    calc
      P * choiMatrix cL = (choiMatrix cL * P)ᴴ := by
        rw [conjTranspose_mul, hHermP.eq, hHermBL.eq]
      _ = choiMatrix cL := by rw [hBL_P, hHermBL.eq]
  intro H
  have hHT : Hᵀ = (hatA * hatAᴴ)⁻¹ * hatA * choiMatrix cL * hatAᴴ * (hatA * hatAᴴ)⁻¹ :=
    transpose_transpose _
  calc
    choiMatrix cL = P * choiMatrix cL * P := by rw [hP_BL, hBL_P]
    _ = hatAᴴ * Hᵀ * hatA := by
      rw [hHT]
      simp only [P, Matrix.mul_assoc]

/-- Kernel characterization of minimal Hill representations over any star-ordered field: given a
`*`-linear map `cL`, `m = (choiMatrix cL).rank`, and `hatA : Matrix (Fin m) (q × n) K` with
`ker hatA.mulVecLin = ker (choiMatrix cL).mulVecLin`, `hatA` has rank `m`, `hatA * hatAᴴ` is
invertible, `H := ((hatA * hatAᴴ)⁻¹ * hatA * choiMatrix cL * hatAᴴ * (hatA * hatAᴴ)⁻¹)ᵀ` is
Hermitian with `choiMatrix cL = hatAᴴ * Hᵀ * hatA`, and the matrices
`A_k := (vecLinearEquiv K n q).symm (star (hatA.row k))` form a minimal Hill representation `(A, H)`
of `cL`. -/
theorem isMinimalHillRep_of_ker_eq_ker_choiMatrix {K q n : Type*} {m : ℕ}
    [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]
    [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL)
    (hm : m = (choiMatrix cL).rank) {hatA : Matrix (Fin m) (q × n) K}
    (hker : LinearMap.ker hatA.mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin) :
    let H := ((hatA * hatAᴴ)⁻¹ * hatA * choiMatrix cL * hatAᴴ * (hatA * hatAᴴ)⁻¹)ᵀ
    let A : Fin m → Matrix n q K := fun k ↦ (vecLinearEquiv K n q).symm (star (hatA.row k))
    hatA.rank = m ∧
      IsUnit (hatA * hatAᴴ) ∧
      choiMatrix cL = hatAᴴ * Hᵀ * hatA ∧
      H.IsHermitian ∧
      IsMinimalHillRep cL A H := by
  intro H A
  have hfac : choiMatrix cL = hatAᴴ * Hᵀ * hatA :=
    choiMatrix_eq_conjTranspose_mul_of_ker_eq hstar hm hker
  have hhat : hatMatrix A = hatA := by
    ext k ⟨j, i⟩
    simp [A, vecLinearEquiv_symm_apply]
  have hrep : IsHillRep cL A H := by
    rw [isHillRep_def]
    apply (choiMatrixLinearEquiv K q q n n).injective
    simp only [choiMatrixLinearEquiv_apply, choiMatrix_hillMap_eq_mul, hhat, hfac]
  have hmin : IsMinimalHillRep cL A H :=
    (isMinimalHillRep_iff_eq_rank hstar A H).mpr ⟨hrep, hm⟩
  exact ⟨rank_eq_of_ker_mulVecLin_eq_ker_choiMatrix hm hker,
    isUnit_mul_conjTranspose_of_ker_eq_ker_choiMatrix hm hker,
    hfac, hmin.isHermitian hstar, hmin⟩

/-- Specialization of `isMinimalHillRep_of_ker_eq_ker_choiMatrix` to any `[RCLike 𝕜]` scalar field
(`ℝ` or `ℂ`). -/
theorem isMinimalHillRep_of_ker_eq_ker_choiMatrix_rclike {𝕜 q n : Type*} {m : ℕ}
    [RCLike 𝕜] [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hstar : IsStarLinearMatrixMap cL)
    (hm : m = (choiMatrix cL).rank) {hatA : Matrix (Fin m) (q × n) 𝕜}
    (hker : LinearMap.ker hatA.mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin) :
    let H := ((hatA * hatAᴴ)⁻¹ * hatA * choiMatrix cL * hatAᴴ * (hatA * hatAᴴ)⁻¹)ᵀ
    let A : Fin m → Matrix n q 𝕜 := fun k ↦ (vecLinearEquiv 𝕜 n q).symm (star (hatA.row k))
    hatA.rank = m ∧
      IsUnit (hatA * hatAᴴ) ∧
      choiMatrix cL = hatAᴴ * Hᵀ * hatA ∧
      H.IsHermitian ∧
      IsMinimalHillRep cL A H := by
  open scoped ComplexOrder in
  exact isMinimalHillRep_of_ker_eq_ker_choiMatrix hstar hm hker

/-- Over `ℝ`, where `star` is the identity, `(vecLinearEquiv ℝ n q).symm (hatA.row k)` directly
defines a minimal Hill representation `(A, H)` whenever `ker hatA.mulVecLin =
ker (choiMatrix cL).mulVecLin`. -/
theorem isMinimalHillRep_of_ker_eq_ker_choiMatrix_real {q n : Type*} {m : ℕ}
    [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q ℝ →ₗ[ℝ] Matrix n n ℝ} (hstar : IsStarLinearMatrixMap cL)
    (hm : m = (choiMatrix cL).rank) {hatA : Matrix (Fin m) (q × n) ℝ}
    (hker : LinearMap.ker hatA.mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin) :
    let H := ((hatA * hatAᴴ)⁻¹ * hatA * choiMatrix cL * hatAᴴ * (hatA * hatAᴴ)⁻¹)ᵀ
    IsMinimalHillRep cL (fun k ↦ (vecLinearEquiv ℝ n q).symm (hatA.row k)) H := by
  simpa using (isMinimalHillRep_of_ker_eq_ker_choiMatrix_rclike hstar hm hker).2.2.2.2

/-- Explicit `2 × 2` complex counterexample showing that omitting complex conjugation in
`A_k = (vecLinearEquiv ℂ n q).symm (star (hatA.row k))` fails over `ℂ`: there exist a `*`-linear
map `cL : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` of Choi rank `1` and a row
matrix `hatA : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ` with `ker hatA.mulVecLin =
ker (choiMatrix cL).mulVecLin` such that the unconjugated family
`fun k ↦ (vecLinearEquiv ℂ (Fin 2) (Fin 2)).symm (hatA.row k)` does not form a Hill representation
of `cL` for any `1 × 1` coefficient matrix `H'`. -/
theorem exists_counterexample_prop_whatAchar_unconjugated_complex :
    ∃ (cL : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (hatA : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ),
      IsStarLinearMatrixMap cL ∧
        (choiMatrix cL).rank = 1 ∧
        LinearMap.ker hatA.mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin ∧
        ∀ H' : Matrix (Fin 1) (Fin 1) ℂ,
          ¬ IsHillRep cL (fun k ↦ (vecLinearEquiv ℂ (Fin 2) (Fin 2)).symm (hatA.row k)) H' := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![Complex.I, 0]]
  let A₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ M₀
  let cL : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := hillMap A₀ 1
  let hatA : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ := hatMatrix A₀
  have hli₀ : LinearIndependent ℂ A₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    fin_cases k
    have h00 := congr_fun₂ hc 0 0
    simpa [A₀, M₀] using h00
  have hstar : IsStarLinearMatrixMap cL :=
    isStarLinearMatrixMap_hillMap A₀ isHermitian_one
  have hrank : (choiMatrix cL).rank = 1 :=
    rank_choiMatrix_hillMap_eq_card hli₀ isUnit_one
  have hker : LinearMap.ker hatA.mulVecLin = LinearMap.ker (choiMatrix cL).mulVecLin := by
    open scoped ComplexOrder in
    have hchoi : choiMatrix cL = hatAᴴ * hatA := by
      simp [cL, hatA, choiMatrix_hillMap_eq_mul]
    rw [hchoi, ker_mulVecLin_conjTranspose_mul_self]
  refine ⟨cL, hatA, hstar, hrank, hker, fun H' hrep ↦ ?_⟩
  have heval := (isHillRep_iff cL _ H').mp hrep (Matrix.single 0 0 1)
  have h00 := congr_fun₂ heval 0 0
  have h10 := congr_fun₂ heval 1 0
  simp only [cL, A₀, M₀, hatA, hillMap_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.single_apply, ↓reduceIte, zero_ne_one, and_self, and_false,
    false_and, mul_one, mul_zero, zero_mul, add_zero, conjTranspose_apply, row_apply,
    hatMatrix_apply, vecLinearEquiv_symm_apply, Complex.star_def, map_one,
    Complex.conj_I] at h00 h10
  have hI : Complex.I = 0 := by linear_combination (h10 + Complex.I * h00) / 2
  exact Complex.I_ne_zero hI

end KernelCharacterization

/-! ### 4. Non-degenerate rank-2 intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Operator family `A₀ = 1`, `A₁ = E_{01}` in `Matrix (Fin 2) (Fin 2) ℂ` for the rank-`2`
non-vacuity witness. -/
def nonVacuityOperators : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, Matrix.single 0 1 1]

/-- Non-diagonal Hermitian `2 × 2` complex Hill matrix `[[1, i], [-i, 2]]` of determinant `1`. -/
def nonVacuityHillMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, Complex.I], ![-Complex.I, 2]]

/-- Concrete rank-`2` `*`-linear matrix map on `Matrix (Fin 2) (Fin 2) ℂ` defined by
`hillMap nonVacuityOperators nonVacuityHillMatrix`. -/
def nonVacuityMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  hillMap nonVacuityOperators nonVacuityHillMatrix

/-- Joint intended-domain non-vacuity witness: `nonVacuityMap` is a `*`-linear map on `2 × 2`
complex matrices with Choi rank `2`, non-diagonal Hermitian Hill matrix `nonVacuityHillMatrix`,
minimal Hill representation `(nonVacuityOperators, nonVacuityHillMatrix)`, Choi kernel equality
`ker (hatMatrix nonVacuityOperators).mulVecLin = ker (choiMatrix nonVacuityMap).mulVecLin`, and two
distinct bases `L_fam ≠ L_fam'` of `matricizationBlockSpan nonVacuityMap` intertwined by an
invertible non-identity transition matrix. -/
theorem exists_rank_two_minimalHillRep_witness :
    IsStarLinearMatrixMap nonVacuityMap ∧
      nonVacuityHillMatrix.IsHermitian ∧
      nonVacuityHillMatrix 0 1 ≠ 0 ∧
      (choiMatrix nonVacuityMap).rank = 2 ∧
      IsMinimalHillRep nonVacuityMap nonVacuityOperators nonVacuityHillMatrix ∧
      LinearMap.ker (hatMatrix nonVacuityOperators).mulVecLin =
        LinearMap.ker (choiMatrix nonVacuityMap).mulVecLin ∧
      ∃ L_fam L_fam' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
        L_fam ≠ L_fam' ∧
          Submodule.span ℂ (Set.range L_fam) = matricizationBlockSpan nonVacuityMap ∧
          Submodule.span ℂ (Set.range L_fam') = matricizationBlockSpan nonVacuityMap := by
  have hHerm : nonVacuityHillMatrix.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nonVacuityHillMatrix, Complex.conj_I]
  have hnondiag : nonVacuityHillMatrix 0 1 ≠ 0 := by
    simp [nonVacuityHillMatrix, Complex.I_ne_zero]
  have hunit : IsUnit nonVacuityHillMatrix := by
    rw [isUnit_iff_isUnit_det, det_fin_two]
    have hdet : nonVacuityHillMatrix 0 0 * nonVacuityHillMatrix 1 1 -
        nonVacuityHillMatrix 0 1 * nonVacuityHillMatrix 1 0 = 1 := by
      simp only [nonVacuityHillMatrix, Fin.isValue, of_apply, cons_val_zero, cons_val_one,
        cons_val_fin_one]
      calc
        (1 : ℂ) * 2 - Complex.I * -Complex.I = 2 + Complex.I ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    rw [hdet]
    exact isUnit_one
  have hli : LinearIndependent ℂ nonVacuityOperators := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h00 : c 0 = 0 := by simpa [nonVacuityOperators, Fin.sum_univ_two] using congr_fun₂ hc 0 0
    have h01 : c 1 = 0 := by
      simpa [nonVacuityOperators, Fin.sum_univ_two, h00] using congr_fun₂ hc 0 1
    fin_cases k
    · exact h00
    · exact h01
  have hstar : IsStarLinearMatrixMap nonVacuityMap :=
    isStarLinearMatrixMap_hillMap nonVacuityOperators hHerm
  have hrank : (choiMatrix nonVacuityMap).rank = 2 :=
    rank_choiMatrix_hillMap_eq_card hli hunit
  have hmin : IsMinimalHillRep nonVacuityMap nonVacuityOperators nonVacuityHillMatrix :=
    (isMinimalHillRep_iff_eq_rank hstar _ _).mpr ⟨(isHillRep_def _ _ _).mpr rfl, hrank.symm⟩
  obtain ⟨_, hspanA, hspanL, hinv, hH, _⟩ :=
    hmin.exists_span_eq_dualBlockMatrix_hillMatrix hstar
  have hker : LinearMap.ker (hatMatrix nonVacuityOperators).mulVecLin =
      LinearMap.ker (choiMatrix nonVacuityMap).mulVecLin := by
    have hliL := linearIndependent_of_span_eq_matricizationBlockSpan
      ((Fintype.card_fin 2).trans hrank.symm) hspanL
    simpa only [← hinv] using ker_hatMatrix_eq_ker_choiMatrix hstar hliL hspanL
  refine ⟨hstar, hHerm, hnondiag, hrank, hmin, hker, nonVacuityOperators,
    dualBlockMatrix nonVacuityMap nonVacuityOperators, ?_, hspanA, hspanL⟩
  intro heq
  have htilde1 : tildeMatrix (dualBlockMatrix nonVacuityMap nonVacuityOperators) =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        tildeMatrix nonVacuityOperators := by
    rw [← heq, kronecker_one_mul_tildeMatrix]
    simp [Matrix.one_apply]
  have huniq := (tildeMatrix_dualBlockMatrix_eq_kronecker_hillMatrix hstar hli hspanA).2
  have hHeq1 : nonVacuityHillMatrix = 1 := hH.trans ((huniq 1).mp htilde1).symm
  exact hnondiag (by simp [hHeq1])

end NonVacuityWitness

end Papers.arxiv_2103_14500

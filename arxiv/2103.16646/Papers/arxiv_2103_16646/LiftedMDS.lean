module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Segah Oztas, "Lifted MDS Codes over
   Finite Fields", arXiv:2103.16646 (v1), https://arxiv.org/abs/2103.16646. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_16646.DistanceHolder
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Field-Extension Lifting of MDS Codes and Generator Matrix Diversity

This module formalizes scalar extension of linear codes along field homomorphisms
$\varphi : F \to+* E$, proving that extending a generator matrix $G$ from a base field $F$ to an
extension field $E$ preserves the dimension, row and column-subset linear independence, minimum
Hamming distance, and Maximum Distance Separable (`TauCeti.IsMDS`) property. Combining field
extension with right multiplication by a distance-holder ($dh$) or $s$-distance-holder ($s$-$dh$)
matrix $M$ over $E$ yields the lifted MDS code construction $G \cdot_{E} M$, its main
parameter-preservation theorem over arbitrary field extensions and finite fields
$\mathbb{F}_p \hookrightarrow \mathbb{F}_{p^t}$ ($p^t > n$), and the $\binom{p^t - 1}{n}$
combinatorial diversity of distinct lifted generator matrices.

## Main declarations

* `Papers.arxiv_2103_16646.finrank_generatedBy_map`,
  `Papers.arxiv_2103_16646.linearIndependent_row_map_iff`,
  `Papers.arxiv_2103_16646.linearIndepOn_col_map_iff`,
  `Papers.arxiv_2103_16646.hammingMinDist_generatedBy_map`,
  `Papers.arxiv_2103_16646.isMDS_generatedBy_map_iff`: invariance of dimension, row/column linear
  independence, minimum Hamming distance, and the MDS property under field homomorphisms
  $\varphi : F \to+* E$.
* `Papers.arxiv_2103_16646.liftedGeneratorMatrix`,
  `Papers.arxiv_2103_16646.liftedCode`,
  `Papers.arxiv_2103_16646.liftedAlgebraGeneratorMatrix`,
  `Papers.arxiv_2103_16646.liftedAlgebraCode`,
  `Papers.arxiv_2103_16646.IsLiftedMDSCode`: lifted generator matrix $G \cdot_E M$ and lifted
  linear code over an extension field.
* `Papers.arxiv_2103_16646.isMDS_liftedCode_iff`,
  `Papers.arxiv_2103_16646.finrank_liftedCode`,
  `Papers.arxiv_2103_16646.hammingMinDist_liftedCode`,
  `Papers.arxiv_2103_16646.liftedMDSCode_parameters`,
  `Papers.arxiv_2103_16646.liftedMDSCode_galoisField_parameters`: lifting an $[n, k, d]$ MDS code
  from $F$ (or $\mathbb{F}_p = \mathrm{ZMod}\ p$) to $E$ (or $\mathbb{F}_{p^t}$) via a
  distance-holder matrix produces an $[n, k, d]$ MDS code over the upper field.
* `Papers.arxiv_2103_16646.nonzeroDiagSubsets`,
  `Papers.arxiv_2103_16646.card_nonzeroDiagSubsets`,
  `Papers.arxiv_2103_16646.card_nonzeroDiagSubsets_galoisField`,
  `Papers.arxiv_2103_16646.liftedGeneratorMatrix_eq_iff_of_isDiag`,
  `Papers.arxiv_2103_16646.subsetDiagMatrix`,
  `Papers.arxiv_2103_16646.subsetLiftedGeneratorMatrices`,
  `Papers.arxiv_2103_16646.card_subsetLiftedGeneratorMatrices`,
  `Papers.arxiv_2103_16646.card_subsetLiftedGeneratorMatrices_galoisField`,
  `Papers.arxiv_2103_16646.allDistanceHolderMatrices`,
  `Papers.arxiv_2103_16646.card_allDistanceHolderMatrices`,
  `Papers.arxiv_2103_16646.allLiftedGeneratorMatrices`,
  `Papers.arxiv_2103_16646.card_allLiftedGeneratorMatrices_galoisField`,
  `Papers.arxiv_2103_16646.card_allLiftedGeneratorMatrices_eq_factorial_mul_choose_galoisField`,
  `Papers.arxiv_2103_16646.card_allLiftedGeneratorMatrices_ne_choose_galoisField`,
  `Papers.arxiv_2103_16646.exists_counterexample_remark1_galoisField`,
  `Papers.arxiv_2103_16646.exists_two_distinct_liftedCodes_gf4`: the
  $\binom{p^t - 1}{n}$ count of unordered $n$-element nonzero diagonal multiplier subsets, the
  exact $n! \binom{p^t - 1}{n} = (p^t - 1)^{\underline{n}}$ count of all distinct lifted MDS
  generator matrices $G \cdot_{\mathbb{F}_{p^t}} M$, and the disproof and concrete counterexample
  for the literal $\binom{p^t - 1}{n}$ generator-diversity count when $n \ge 2$.

## Source correspondence

* `main.tex` (`arXiv:2103.16646v1`, Section 2):
  * Definition 3 (`main.tex:149-153`): `liftedGeneratorMatrix`, `liftedCode`,
    `liftedAlgebraGeneratorMatrix`, `liftedAlgebraCode`, `IsLiftedMDSCode`.
  * Theorem 1 (``, `main.tex:160-167`): `isMDS_liftedCode_iff`,
    `finrank_liftedCode`, `hammingMinDist_liftedCode`, `liftedMDSCode_parameters`,
    `liftedMDSCode_galoisField_parameters`.
  * Remark 1 (``, `main.tex:171-173`): `nonzeroDiagSubsets`,
    `card_nonzeroDiagSubsets`, `card_nonzeroDiagSubsets_galoisField`,
    `liftedGeneratorMatrix_eq_iff_of_isDiag`, `subsetDiagMatrix`, `subsetLiftedGeneratorMatrices`,
    `card_subsetLiftedGeneratorMatrices`, `card_subsetLiftedGeneratorMatrices_galoisField`,
    `allDistanceHolderMatrices`, `allLiftedGeneratorMatrices`,
    `card_allLiftedGeneratorMatrices_galoisField`,
    `card_allLiftedGeneratorMatrices_eq_factorial_mul_choose_galoisField`,
    `card_allLiftedGeneratorMatrices_ne_choose_galoisField`,
    `exists_counterexample_remark1_galoisField`, `exists_two_distinct_liftedCodes_gf4`.

## Formalization notes

* Section 2, Remark 1 (``, `main.tex:171-173`, `arXiv:2103.16646v1`): states that the
  number of different lifted generator matrices over $\mathbb{F}_{p^t}$ ($p^t > n$) is
  $\binom{p^t - 1}{n}$. Since the $n$ diagonal entries of a distance-holder matrix are ordered
  and $M \mapsto G \cdot_{\mathbb{F}_{p^t}} M$ is injective on diagonal matrices for every MDS
  generator matrix $G$, the exact number of distinct lifted generator matrices is
  $n! \binom{p^t - 1}{n} = (p^t - 1)^{\underline{n}}$, which strictly exceeds $\binom{p^t - 1}{n}$
  for every $n \ge 2$ (`card_allLiftedGeneratorMatrices_ne_choose_galoisField`, witnessed concretely
  by `exists_counterexample_remark1_galoisField` where $6 \neq 3$ for $p = 2, t = 2, n = 2$, and
  even distinct lifted codes can exceed $\binom{p^t - 1}{n}$ by
  `exists_two_distinct_liftedCodes_gf4`). Meanwhile $\binom{p^t - 1}{n}$ counts the unordered
  $n$-element subsets of $\mathbb{F}_{p^t}^\times$
  (`card_subsetLiftedGeneratorMatrices_galoisField`). See `Papers/arxiv_2103_16646/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16646

open Matrix TauCeti

/-- Finite type instance on `GaloisField p t`. -/
local instance instFintypeGaloisField (p t : ℕ) [Fact p.Prime] : Fintype (GaloisField p t) :=
  Fintype.ofFinite (GaloisField p t)

/-- Classical decidable equality instance on `GaloisField p t`. -/
local instance instDecidableEqGaloisField (p t : ℕ) [Fact p.Prime] :
    DecidableEq (GaloisField p t) :=
  Classical.typeDecidableEq (GaloisField p t)

/-! ### 1. Scalar extension of generator matrices along field homomorphisms -/

section FieldExtensionInvariance

variable {F E κ ι : Type*} [Field F] [Field E]

/-- Applying a field homomorphism `φ : F →+* E` entrywise to a generator matrix `G` preserves the
dimension `Module.finrank` of the generated linear code. -/
theorem finrank_generatedBy_map [Fintype κ] [Finite ι] (G : Matrix κ ι F) (φ : F →+* E) :
    Module.finrank E (G.map φ).generatedBy = Module.finrank F G.generatedBy := by
  let _ := Fintype.ofFinite ι
  rw [Matrix.finrank_generatedBy, Matrix.finrank_generatedBy, Matrix.rank_map]

/-- Applying a field homomorphism `φ : F →+* E` entrywise to a matrix `G` preserves linear
independence of its rows. -/
theorem linearIndependent_row_map_iff [Finite κ] [Finite ι] (G : Matrix κ ι F) (φ : F →+* E) :
    LinearIndependent E (G.map φ).row ↔ LinearIndependent F G.row := by
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite ι
  rw [linearIndependent_iff_card_eq_finrank_span, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, Set.finrank, ← Matrix.generatedBy_eq_span_rows,
    ← Matrix.generatedBy_eq_span_rows, finrank_generatedBy_map G φ]

/-- Applying a field homomorphism `φ : F →+* E` entrywise to a matrix `G` preserves linear
independence of every subset `s` of its columns. -/
theorem linearIndepOn_col_map_iff [Finite κ] [Finite ι] (G : Matrix κ ι F) (φ : F →+* E)
    (s : Set ι) :
    LinearIndepOn E (G.map φ).col s ↔ LinearIndepOn F G.col s := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite s
  change LinearIndependent E ((G.map φ).submatrix id (Subtype.val : s → ι))ᵀ.row ↔
    LinearIndependent F (G.submatrix id (Subtype.val : s → ι))ᵀ.row
  have hsub : ((G.map φ).submatrix id (Subtype.val : s → ι))ᵀ =
      (G.submatrix id (Subtype.val : s → ι))ᵀ.map φ := rfl
  rw [hsub, linearIndependent_row_map_iff]

/-- The code generated by `G.map φ` is the zero code `⊥` if and only if `G.generatedBy = ⊥`. -/
theorem generatedBy_map_eq_bot_iff [Fintype κ] [Finite ι] (G : Matrix κ ι F) (φ : F →+* E) :
    (G.map φ).generatedBy = ⊥ ↔ G.generatedBy = ⊥ := by
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, finrank_generatedBy_map]

/-- The code generated by `G.map φ` is nonzero if and only if `G.generatedBy ≠ ⊥`. -/
theorem generatedBy_map_ne_bot_iff [Fintype κ] [Finite ι] (G : Matrix κ ι F) (φ : F →+* E) :
    (G.map φ).generatedBy ≠ ⊥ ↔ G.generatedBy ≠ ⊥ :=
  (generatedBy_map_eq_bot_iff G φ).not

/-- If `H` is a parity-check matrix for `G.generatedBy`, then `H.map φ` is a parity-check matrix
for `(G.map φ).generatedBy`. -/
theorem isParityCheckMatrix_map_of_isParityCheckMatrix {ρ : Type*} [Fintype κ] [Fintype ι]
    [Finite ρ] (G : Matrix κ ι F) {H : Matrix ρ ι F}
    (hH : G.generatedBy.IsParityCheckMatrix H) (φ : F →+* E) :
    (G.map φ).generatedBy.IsParityCheckMatrix (H.map φ) := by
  rw [LinearCode.isParityCheckMatrix_def] at hH ⊢
  have hleF : G.generatedBy ≤ H.checkedBy := hH.ge
  rw [Matrix.generatedBy_le_checkedBy_iff] at hleF
  have hleE : (G.map φ).generatedBy ≤ (H.map φ).checkedBy := by
    rw [Matrix.generatedBy_le_checkedBy_iff]
    have hmul : H.map φ * (G.map φ)ᵀ = (H * Gᵀ).map φ := by
      ext r k
      simp [Matrix.mul_apply]
    rw [hmul, hleF]
    ext r k
    simp
  refine (Submodule.eq_of_le_of_finrank_eq hleE ?_).symm
  have hdimF : Module.finrank F G.generatedBy = Module.finrank F H.checkedBy := by rw [hH]
  rw [Matrix.finrank_generatedBy, Matrix.finrank_checkedBy] at hdimF ⊢
  rw [Matrix.rank_map, Matrix.rank_map, hdimF]

/-- Applying a field homomorphism `φ : F →+* E` entrywise to any generator matrix `G` preserves the
minimum Hamming distance of the generated linear code. -/
theorem hammingMinDist_generatedBy_map [Fintype κ] [Fintype ι] [DecidableEq F] [DecidableEq E]
    (G : Matrix κ ι F) (φ : F →+* E) :
    ((G.map φ).generatedBy : Set (ι → E)).hammingMinDist =
      (G.generatedBy : Set (ι → F)).hammingMinDist := by
  by_cases hbot : G.generatedBy = ⊥
  · have hbotE : (G.map φ).generatedBy = ⊥ := (generatedBy_map_eq_bot_iff G φ).mpr hbot
    rw [hbot, hbotE]
    simp
  · have hbotE : (G.map φ).generatedBy ≠ ⊥ := (generatedBy_map_ne_bot_iff G φ).mpr hbot
    obtain ⟨H, hH, _⟩ := LinearCode.exists_isParityCheckMatrix G.generatedBy
    have hHE := isParityCheckMatrix_map_of_isParityCheckMatrix G hH φ
    refine eq_of_forall_le_iff fun d ↦ ?_
    by_cases hd : d = 0
    · subst hd
      simp
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
      rw [LinearCode.le_hammingMinDist_iff_linearIndepOn_col hbotE hHE hd1,
        LinearCode.le_hammingMinDist_iff_linearIndepOn_col hbot hH hd1]
      exact forall₂_congr fun s _ ↦ linearIndepOn_col_map_iff H φ s

/-- Applying a field homomorphism `φ : F →+* E` entrywise to a generator matrix `G` preserves the
Maximum Distance Separable (`TauCeti.IsMDS`) property of the generated code. -/
theorem isMDS_generatedBy_map_iff [Fintype κ] [Fintype ι] [DecidableEq F] [DecidableEq E]
    (G : Matrix κ ι F) (φ : F →+* E) :
    IsMDS (G.map φ).generatedBy ↔ IsMDS G.generatedBy := by
  rw [isMDS_def, isMDS_def, generatedBy_map_ne_bot_iff, finrank_generatedBy_map,
    hammingMinDist_generatedBy_map]

end FieldExtensionInvariance

/-! ### 2. Lifted MDS generator matrices and lifted MDS codes -/

section LiftedMDS

variable {F E κ ι : Type*} [Field F] [Field E] [Fintype ι]

/-- The **lifted generator matrix** $G \cdot_E M$ over an extension field $E$, obtained by mapping
the entries of $G : \mathrm{Matrix}\ \kappa\ \iota\ F$ into $E$ along $\varphi : F \to+* E$ and
multiplying on the right by $M : \mathrm{Matrix}\ \iota\ \iota\ E$. -/
def liftedGeneratorMatrix (φ : F →+* E) (G : Matrix κ ι F) (M : Matrix ι ι E) : Matrix κ ι E :=
  G.map φ * M

/-- Definitional unfolding of `liftedGeneratorMatrix`. -/
theorem liftedGeneratorMatrix_def (φ : F →+* E) (G : Matrix κ ι F) (M : Matrix ι ι E) :
    liftedGeneratorMatrix φ G M = G.map φ * M := by rfl

/-- The **lifted linear code** $C' = (G \cdot_E M).\mathrm{generatedBy}$ over $E$ generated by the
lifted generator matrix `liftedGeneratorMatrix φ G M`. -/
def liftedCode [Fintype κ] (φ : F →+* E) (G : Matrix κ ι F) (M : Matrix ι ι E) : LinearCode E ι :=
  (liftedGeneratorMatrix φ G M).generatedBy

/-- Definitional unfolding of `liftedCode`. -/
theorem liftedCode_def [Fintype κ] (φ : F →+* E) (G : Matrix κ ι F) (M : Matrix ι ι E) :
    liftedCode φ G M = (liftedGeneratorMatrix φ G M).generatedBy := by rfl

variable (F E) in
/-- Algebra-specialized lifted generator matrix $G \cdot_E M$ using `algebraMap F E`. -/
abbrev liftedAlgebraGeneratorMatrix [Algebra F E]
    (G : Matrix κ ι F) (M : Matrix ι ι E) : Matrix κ ι E :=
  liftedGeneratorMatrix (algebraMap F E) G M

variable (F E) in
/-- Definitional unfolding of `liftedAlgebraGeneratorMatrix`. -/
theorem liftedAlgebraGeneratorMatrix_def [Algebra F E]
    (G : Matrix κ ι F) (M : Matrix ι ι E) :
    liftedAlgebraGeneratorMatrix F E G M = G.map (algebraMap F E) * M := by rfl

variable (F E) in
/-- Algebra-specialized lifted linear code $(G \cdot_E M).\mathrm{generatedBy}$ using
`algebraMap F E`. -/
abbrev liftedAlgebraCode [Fintype κ] [Algebra F E]
    (G : Matrix κ ι F) (M : Matrix ι ι E) : LinearCode E ι :=
  liftedCode (algebraMap F E) G M

variable (F E) in
/-- Definitional unfolding of `liftedAlgebraCode`. -/
theorem liftedAlgebraCode_def [Fintype κ] [Algebra F E]
    (G : Matrix κ ι F) (M : Matrix ι ι E) :
    liftedAlgebraCode F E G M = (liftedAlgebraGeneratorMatrix F E G M).generatedBy := by rfl

/-- Predicate stating that `C' : LinearCode E ι` is a **lifted MDS code** of `C : LinearCode F ι`
along $\varphi : F \to+* E$ generated by a generator matrix `G` of `C` and a distance holder matrix
`M` over `E`. -/
def IsLiftedMDSCode [Fintype κ] [DecidableEq F] (φ : F →+* E) (C : LinearCode F ι)
    (G : Matrix κ ι F) (M : Matrix ι ι E) (C' : LinearCode E ι) : Prop :=
  IsMDS C ∧ C.IsGeneratorMatrix G ∧ IsDistanceHolderMatrix M ∧ C' = liftedCode φ G M

/-- Definitional unfolding of `IsLiftedMDSCode`. -/
theorem isLiftedMDSCode_def [Fintype κ] [DecidableEq F] (φ : F →+* E) (C : LinearCode F ι)
    (G : Matrix κ ι F) (M : Matrix ι ι E) (C' : LinearCode E ι) :
    IsLiftedMDSCode φ C G M C' ↔
      IsMDS C ∧ C.IsGeneratorMatrix G ∧ IsDistanceHolderMatrix M ∧ C' = liftedCode φ G M :=
  Iff.rfl

/-- For any nonsingular diagonal matrix `M` over `E`, the lifted code `liftedCode φ G M` is
monomially equivalent to the scalar-extended code `(G.map φ).generatedBy`. -/
theorem isMonomialEquivalent_generatedBy_map_liftedCode [Fintype κ] (φ : F →+* E)
    (G : Matrix κ ι F) {M : Matrix ι ι E} (hdiag : M.IsDiag) (hM : ∀ j : ι, M j j ≠ 0) :
    IsMonomialEquivalent (G.map φ).generatedBy (liftedCode φ G M) :=
  isMonomialEquivalent_generatedBy_mul_diag (G.map φ) hdiag hM

/-- For any nonsingular diagonal matrix `M` over `E`, the lifted code `liftedCode φ G M` has the
same dimension as the base code `G.generatedBy`. -/
theorem finrank_liftedCode_of_isDiag [Fintype κ] (φ : F →+* E) (G : Matrix κ ι F)
    {M : Matrix ι ι E} (hdiag : M.IsDiag) (hM : ∀ j : ι, M j j ≠ 0) :
    Module.finrank E (liftedCode φ G M) = Module.finrank F G.generatedBy := by
  rw [← (isMonomialEquivalent_generatedBy_map_liftedCode φ G hdiag hM).finrank_eq,
    finrank_generatedBy_map]

/-- For any nonsingular diagonal matrix `M` over `E`, the lifted code `liftedCode φ G M` has the
same minimum Hamming distance as the base code `G.generatedBy`. -/
theorem hammingMinDist_liftedCode_of_isDiag [Fintype κ] [DecidableEq F] [DecidableEq E]
    (φ : F →+* E) (G : Matrix κ ι F) {M : Matrix ι ι E}
    (hdiag : M.IsDiag) (hM : ∀ j : ι, M j j ≠ 0) :
    ((liftedCode φ G M : Set (ι → E)).hammingMinDist) =
      (G.generatedBy : Set (ι → F)).hammingMinDist := by
  rw [← (isMonomialEquivalent_generatedBy_map_liftedCode φ G hdiag hM).hammingMinDist_eq,
    hammingMinDist_generatedBy_map]

/-- For any nonsingular diagonal matrix `M` over `E`, the rows of `liftedGeneratorMatrix φ G M` are
linearly independent over `E` if and only if the rows of `G` are linearly independent over `F`. -/
theorem linearIndependent_row_liftedGeneratorMatrix_iff_of_isDiag [Finite κ] (φ : F →+* E)
    (G : Matrix κ ι F) {M : Matrix ι ι E} (hdiag : M.IsDiag) (hM : ∀ j : ι, M j j ≠ 0) :
    LinearIndependent E (liftedGeneratorMatrix φ G M).row ↔ LinearIndependent F G.row := by
  let _ := Fintype.ofFinite κ
  rw [linearIndependent_iff_card_eq_finrank_span, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, Set.finrank, ← Matrix.generatedBy_eq_span_rows,
    ← Matrix.generatedBy_eq_span_rows, ← liftedCode_def,
    finrank_liftedCode_of_isDiag φ G hdiag hM]

/-- For any distance holder matrix `M` over `E`, the rows of `liftedGeneratorMatrix φ G M` are
linearly independent over `E` if and only if the rows of `G` are linearly independent over `F`. -/
theorem linearIndependent_row_liftedGeneratorMatrix_iff [Finite κ] (φ : F →+* E) (G : Matrix κ ι F)
    {M : Matrix ι ι E} (hM : IsDistanceHolderMatrix M) :
    LinearIndependent E (liftedGeneratorMatrix φ G M).row ↔ LinearIndependent F G.row :=
  linearIndependent_row_liftedGeneratorMatrix_iff_of_isDiag φ G hM.isDiag hM.diag_ne_zero

variable [Fintype κ]

/-- For any nonsingular diagonal matrix `M` over `E`, the lifted code `liftedCode φ G M` is MDS
over `E` if and only if `G.generatedBy` is MDS over `F`. -/
theorem isMDS_liftedCode_iff_of_isDiag [DecidableEq F] [DecidableEq E]
    (φ : F →+* E) (G : Matrix κ ι F) {M : Matrix ι ι E}
    (hdiag : M.IsDiag) (hM : ∀ j : ι, M j j ≠ 0) :
    IsMDS (liftedCode φ G M) ↔ IsMDS G.generatedBy := by
  rw [← (isMonomialEquivalent_generatedBy_map_liftedCode φ G hdiag hM).isMDS_iff,
    isMDS_generatedBy_map_iff]

/-- For any $s$-distance holder matrix `M` over `E`, `liftedCode φ G M` has the same dimension as
`G.generatedBy`. -/
theorem finrank_liftedCode_of_isSDistanceHolderMatrix (φ : F →+* E) (G : Matrix κ ι F)
    {M : Matrix ι ι E} {s : ℕ} (hM : IsSDistanceHolderMatrix M s) :
    Module.finrank E (liftedCode φ G M) = Module.finrank F G.generatedBy :=
  finrank_liftedCode_of_isDiag φ G hM.isDiag hM.diag_ne_zero

/-- For any $s$-distance holder matrix `M` over `E`, `liftedCode φ G M` has the same minimum
Hamming distance as `G.generatedBy`. -/
theorem hammingMinDist_liftedCode_of_isSDistanceHolderMatrix [DecidableEq F] [DecidableEq E]
    (φ : F →+* E) (G : Matrix κ ι F) {M : Matrix ι ι E} {s : ℕ}
    (hM : IsSDistanceHolderMatrix M s) :
    ((liftedCode φ G M : Set (ι → E)).hammingMinDist) =
      (G.generatedBy : Set (ι → F)).hammingMinDist :=
  hammingMinDist_liftedCode_of_isDiag φ G hM.isDiag hM.diag_ne_zero

/-- For any $s$-distance holder matrix `M` over `E`, `liftedCode φ G M` is MDS over `E` if and only
if `G.generatedBy` is MDS over `F`. -/
theorem isMDS_liftedCode_iff_of_isSDistanceHolderMatrix [DecidableEq F] [DecidableEq E]
    (φ : F →+* E) (G : Matrix κ ι F) {M : Matrix ι ι E} {s : ℕ}
    (hM : IsSDistanceHolderMatrix M s) :
    IsMDS (liftedCode φ G M) ↔ IsMDS G.generatedBy :=
  isMDS_liftedCode_iff_of_isDiag φ G hM.isDiag hM.diag_ne_zero

/-- For any distance holder matrix `M` over `E`, `liftedCode φ G M` has the same dimension as
`G.generatedBy`. -/
theorem finrank_liftedCode (φ : F →+* E) (G : Matrix κ ι F)
    {M : Matrix ι ι E} (hM : IsDistanceHolderMatrix M) :
    Module.finrank E (liftedCode φ G M) = Module.finrank F G.generatedBy :=
  finrank_liftedCode_of_isSDistanceHolderMatrix φ G ((isDistanceHolderMatrix_def M).mp hM)

/-- For any distance holder matrix `M` over `E`, `liftedCode φ G M` has the same minimum Hamming
distance as `G.generatedBy`. -/
theorem hammingMinDist_liftedCode [DecidableEq F] [DecidableEq E]
    (φ : F →+* E) (G : Matrix κ ι F) {M : Matrix ι ι E} (hM : IsDistanceHolderMatrix M) :
    ((liftedCode φ G M : Set (ι → E)).hammingMinDist) =
      (G.generatedBy : Set (ι → F)).hammingMinDist :=
  hammingMinDist_liftedCode_of_isSDistanceHolderMatrix φ G ((isDistanceHolderMatrix_def M).mp hM)

/-- For any distance holder matrix `M` over `E`, `liftedCode φ G M` is MDS over `E` if and only if
`G.generatedBy` is MDS over `F`. -/
theorem isMDS_liftedCode_iff [DecidableEq F] [DecidableEq E]
    (φ : F →+* E) (G : Matrix κ ι F) {M : Matrix ι ι E} (hM : IsDistanceHolderMatrix M) :
    IsMDS (liftedCode φ G M) ↔ IsMDS G.generatedBy :=
  isMDS_liftedCode_iff_of_isSDistanceHolderMatrix φ G ((isDistanceHolderMatrix_def M).mp hM)

/-- **Lifted MDS code theorem**: if `C` is an $[n, k, d]$ MDS code over `F` with generator matrix
`G` and `M` is a distance holder matrix over an extension field `E` (via `φ : F →+* E`), then the
lifted code `C' = liftedCode φ G M` is an $[n, k, d]$ MDS code over `E` with the exact same
dimension `k` and minimum Hamming distance `d`. -/
theorem liftedMDSCode_parameters [DecidableEq F] [DecidableEq E]
    (φ : F →+* E) {C : LinearCode F ι} {G : Matrix κ ι F} {M : Matrix ι ι E}
    {C' : LinearCode E ι} (hL : IsLiftedMDSCode φ C G M C') :
    IsMDS C' ∧
      Module.finrank E C' = Module.finrank F C ∧
      (C' : Set (ι → E)).hammingMinDist = (C : Set (ι → F)).hammingMinDist := by
  rcases hL with ⟨hMDS, hG, hM, rfl⟩
  rw [LinearCode.isGeneratorMatrix_def] at hG
  subst hG
  exact ⟨(isMDS_liftedCode_iff φ G hM).mpr hMDS,
    finrank_liftedCode φ G hM,
    hammingMinDist_liftedCode φ G hM⟩

/-- **Finite-field $\mathbb{F}_p \to \mathbb{F}_{p^t}$ specialization of the lifted MDS code
theorem**: if `C` is an $[n, k, d]_p$ MDS linear code over $\mathbb{F}_p = \mathrm{ZMod}\ p$ with
generator matrix `G` and `M` is an $n \times n$ distance holder matrix over
$\mathbb{F}_{p^t} = \mathrm{GaloisField}\ p\ t$ ($t \neq 0$), then the lifted code
`C' = liftedAlgebraCode (ZMod p) (GaloisField p t) G M` is an $[n, k, d]_{p^t}$ MDS code over
$\mathbb{F}_{p^t}$ with dimension `k`, minimum Hamming distance `d`, and $n < p^t$. -/
theorem liftedMDSCode_galoisField_parameters (p t n : ℕ) [Fact p.Prime] (ht : t ≠ 0)
    {C : LinearCode (ZMod p) (Fin n)} {G : Matrix κ (Fin n) (ZMod p)}
    {M : Matrix (Fin n) (Fin n) (GaloisField p t)}
    (hMDS : IsMDS C) (hG : C.IsGeneratorMatrix G) (hM : IsDistanceHolderMatrix M) :
    let C' := liftedAlgebraCode (ZMod p) (GaloisField p t) G M
    IsMDS C' ∧
      Module.finrank (GaloisField p t) C' = Module.finrank (ZMod p) C ∧
      (C' : Set (Fin n → GaloisField p t)).hammingMinDist =
        (C : Set (Fin n → ZMod p)).hammingMinDist ∧
      n < p ^ t := by
  have hL : IsLiftedMDSCode (algebraMap (ZMod p) (GaloisField p t)) C G M
      (liftedAlgebraCode (ZMod p) (GaloisField p t) G M) := ⟨hMDS, hG, hM, rfl⟩
  obtain ⟨hMDS', hdim', hdist'⟩ := liftedMDSCode_parameters
    (algebraMap (ZMod p) (GaloisField p t)) hL
  have hlt : Fintype.card (Fin n) < Fintype.card (GaloisField p t) := hM.card_lt_card_field
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, GaloisField.card p t ht] at hlt
  exact ⟨hMDS', hdim', hdist', hlt⟩

end LiftedMDS

/-! ### 3. Combinatorial diversity of lifted generator matrices -/

section DiversitySubsets

variable {E : Type*} [Zero E]

variable (E) in
/-- The family of $n$-element subsets of nonzero elements of a finite type `E`. -/
def nonzeroDiagSubsets [Fintype E] [DecidableEq E] (n : ℕ) :
    Finset (Finset E) :=
  (Finset.univ.erase (0 : E)).powersetCard n

/-- Membership characterization for `nonzeroDiagSubsets E n`. -/
@[simp]
theorem mem_nonzeroDiagSubsets [Fintype E] [DecidableEq E] {n : ℕ} {S : Finset E} :
    S ∈ nonzeroDiagSubsets E n ↔ S ⊆ Finset.univ.erase (0 : E) ∧ S.card = n :=
  Finset.mem_powersetCard

variable (E) in
/-- The number of $n$-element subsets of $E \setminus \{0\}$ when $E$ is finite and nonempty is
$\binom{|E| - 1}{n}$. -/
@[simp]
theorem card_nonzeroDiagSubsets [Fintype E] [DecidableEq E] (n : ℕ) :
    (nonzeroDiagSubsets E n).card = Nat.choose (Fintype.card E - 1) n := by
  rw [nonzeroDiagSubsets, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ]

/-- Over $\mathbb{F}_{p^t} = \mathrm{GaloisField}\ p\ t$ ($t \neq 0$), the number of $n$-element
subsets of $\mathbb{F}_{p^t}^\times$ is $\binom{p^t - 1}{n}$. -/
theorem card_nonzeroDiagSubsets_galoisField (p t n : ℕ) [Fact p.Prime] (ht : t ≠ 0) :
    (nonzeroDiagSubsets (GaloisField p t) n).card = Nat.choose (p ^ t - 1) n := by
  rw [card_nonzeroDiagSubsets, ← Nat.card_eq_fintype_card, GaloisField.card p t ht]

/-- Given an $n$-element subset `S` of `E`, the representative $n \times n$ diagonal matrix whose
diagonal entries enumerate `S` via `(S.equivFinOfCardEq hS).symm`. -/
def subsetDiagMatrix {n : ℕ} (S : Finset E) (hS : S.card = n) :
    Matrix (Fin n) (Fin n) E :=
  Matrix.diagonal fun i ↦ ((S.equivFinOfCardEq hS).symm i : E)

/-- When $n > 0$ and $S \in \mathrm{nonzeroDiagSubsets}\ E\ n$, `subsetDiagMatrix S hS` is an
$n \times n$ distance holder matrix over `E`. -/
theorem isDistanceHolderMatrix_subsetDiagMatrix [Fintype E] [DecidableEq E]
    {n : ℕ} [NeZero n] {S : Finset E} (hS : S ∈ nonzeroDiagSubsets E n) :
    IsDistanceHolderMatrix
      (subsetDiagMatrix S (mem_nonzeroDiagSubsets.mp hS).2) := by
  rcases mem_nonzeroDiagSubsets.mp hS with ⟨hsub, hcard⟩
  rw [subsetDiagMatrix, isDistanceHolderMatrix_diagonal_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ (S.equivFinOfCardEq hcard).symm.injective (Subtype.ext hij)⟩
  have hmem : ((S.equivFinOfCardEq hcard).symm i : E) ∈ Finset.univ.erase (0 : E) :=
    hsub ((S.equivFinOfCardEq hcard).symm i).2
  exact (Finset.mem_erase.mp hmem).1

/-- Distinct $n$-element subsets $S_1, S_2 \subseteq E$ produce distinct diagonal matrices
`subsetDiagMatrix`. -/
theorem subsetDiagMatrix_injective {n : ℕ}
    {S₁ S₂ : Finset E} (hS₁ : S₁.card = n) (hS₂ : S₂.card = n)
    (h : subsetDiagMatrix S₁ hS₁ = subsetDiagMatrix S₂ hS₂) :
    S₁ = S₂ := by
  have hdiag : (subsetDiagMatrix S₁ hS₁).diag =
      (subsetDiagMatrix S₂ hS₂).diag := congrArg Matrix.diag h
  simp only [subsetDiagMatrix, Matrix.diag_diagonal] at hdiag
  ext x
  constructor
  · intro hx
    let i : Fin n := S₁.equivFinOfCardEq hS₁ ⟨x, hx⟩
    have hi1 : ((S₁.equivFinOfCardEq hS₁).symm i : E) = x := by
      simp [i]
    have hi : ((S₁.equivFinOfCardEq hS₁).symm i : E) =
        ((S₂.equivFinOfCardEq hS₂).symm i : E) := congrFun hdiag i
    rw [← hi1, hi]
    exact ((S₂.equivFinOfCardEq hS₂).symm i).2
  · intro hx
    let i : Fin n := S₂.equivFinOfCardEq hS₂ ⟨x, hx⟩
    have hi2 : ((S₂.equivFinOfCardEq hS₂).symm i : E) = x := by
      simp [i]
    have hi : ((S₁.equivFinOfCardEq hS₁).symm i : E) =
        ((S₂.equivFinOfCardEq hS₂).symm i : E) := congrFun hdiag i
    rw [← hi2, ← hi]
    exact ((S₁.equivFinOfCardEq hS₁).symm i).2

end DiversitySubsets

section DiversityMatrices

variable {F E κ ι : Type*} [Field F] [Field E]

/-- Every generator matrix `G` of an MDS code `C` omits zero columns: `G.col j ≠ 0` for all
coordinates `j : ι`. -/
theorem col_ne_zero_of_isMDS_generatedBy [Fintype κ] [Fintype ι] [DecidableEq F]
    {G : Matrix κ ι F} (hMDS : IsMDS G.generatedBy) (j : ι) : G.col j ≠ 0 := by
  intro hj0
  have hne : G.generatedBy ≠ ⊥ := hMDS.ne_bot
  have hnt : Nontrivial G.generatedBy := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hpos : 0 < Module.finrank F G.generatedBy := Module.finrank_pos
  have hle : Module.finrank F G.generatedBy ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le G.generatedBy
  have hle' : Module.finrank F G.generatedBy - 1 ≤ ({j}ᶜ : Set ι).ncard := by
    have hsum := Set.ncard_add_ncard_compl ({j} : Set ι)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hsum
    omega
  obtain ⟨t, htsub, htcard⟩ := Set.exists_subset_card_eq hle'
  have hjt : j ∉ t := fun h ↦ (htsub h) rfl
  let s : Set ι := insert j t
  have hscard : s.ncard = Module.finrank F G.generatedBy := by
    dsimp [s]
    rw [Set.ncard_insert_of_notMem hjt, htcard]
    omega
  obtain ⟨r, hli, hgen⟩ := Matrix.exists_linearIndependent_generatedBy_submatrix G
  have hG₀ : G.generatedBy.IsGeneratorMatrix (G.submatrix ((↑) : r → κ) id) :=
    (LinearCode.isGeneratorMatrix_def _ _).mpr hgen
  have hcols :=
    (LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne hG₀ hli).mp hMDS s hscard
  have hjs : j ∈ s := Set.mem_insert j t
  have hcol0 : (G.submatrix ((↑) : r → κ) id).col j = 0 := by
    ext i
    exact congrFun hj0 i.1
  exact hcols.ne_zero hjs hcol0

/-- If no column of `G` vanishes, then right multiplication `M ↦ liftedGeneratorMatrix φ G M` is
injective on diagonal matrices `M` over `E`. -/
theorem liftedGeneratorMatrix_eq_iff_of_isDiag [Fintype ι] {G : Matrix κ ι F}
    (hcol : ∀ j : ι, G.col j ≠ 0) (φ : F →+* E)
    {M₁ M₂ : Matrix ι ι E} (h₁ : M₁.IsDiag) (h₂ : M₂.IsDiag) :
    liftedGeneratorMatrix φ G M₁ = liftedGeneratorMatrix φ G M₂ ↔ M₁ = M₂ := by
  classical
  constructor
  · intro h
    rw [← h₁.diagonal_diag, ← h₂.diagonal_diag]
    congr 1
    ext j
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (hcol j)
    have hφr : φ (G r j) ≠ 0 := (map_ne_zero φ).mpr hr
    have entry_eq := congrFun (congrFun h r) j
    rw [liftedGeneratorMatrix_def, liftedGeneratorMatrix_def,
      ← h₁.diagonal_diag, ← h₂.diagonal_diag,
      Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.map_apply] at entry_eq
    exact mul_left_cancel₀ hφr entry_eq
  · rintro rfl
    rfl

/-- For any generator matrix `G` of an MDS code over `F`, distinct diagonal matrices `M₁ ≠ M₂` over
`E` yield distinct lifted generator matrices
`liftedGeneratorMatrix φ G M₁ ≠ liftedGeneratorMatrix φ G M₂`. -/
theorem liftedGeneratorMatrix_eq_iff_of_isMDS [Fintype κ] [Fintype ι] [DecidableEq F]
    {G : Matrix κ ι F} (hMDS : IsMDS G.generatedBy) (φ : F →+* E)
    {M₁ M₂ : Matrix ι ι E} (h₁ : M₁.IsDiag) (h₂ : M₂.IsDiag) :
    liftedGeneratorMatrix φ G M₁ = liftedGeneratorMatrix φ G M₂ ↔ M₁ = M₂ :=
  liftedGeneratorMatrix_eq_iff_of_isDiag (col_ne_zero_of_isMDS_generatedBy hMDS) φ h₁ h₂

/-- The finite family of representative lifted generator matrices
$G \cdot_E \mathrm{subsetDiagMatrix}(S)$ indexed by all $n$-element subsets
$S \in \mathrm{nonzeroDiagSubsets}\ E\ n$. -/
def subsetLiftedGeneratorMatrices [Fintype κ] [Fintype E] [DecidableEq E]
    (n : ℕ) (φ : F →+* E) (G : Matrix κ (Fin n) F) : Finset (Matrix κ (Fin n) E) :=
  (nonzeroDiagSubsets E n).attach.image fun S ↦
    liftedGeneratorMatrix φ G (subsetDiagMatrix S.1 (mem_nonzeroDiagSubsets.mp S.2).2)

/-- Every matrix in `subsetLiftedGeneratorMatrices n φ G` ($n > 0$) is a lifted generator matrix
`liftedGeneratorMatrix φ G M` associated with an $n \times n$ distance holder matrix `M` over
`E`. -/
theorem exists_isDistanceHolderMatrix_of_mem_subsetLiftedGeneratorMatrices
    [Fintype κ] [Fintype E] [DecidableEq E] {n : ℕ} [NeZero n]
    (φ : F →+* E) (G : Matrix κ (Fin n) F)
    {G' : Matrix κ (Fin n) E} (hG' : G' ∈ subsetLiftedGeneratorMatrices n φ G) :
    ∃ M : Matrix (Fin n) (Fin n) E,
      IsDistanceHolderMatrix M ∧ G' = liftedGeneratorMatrix φ G M := by
  unfold subsetLiftedGeneratorMatrices at hG'
  rcases Finset.mem_image.mp hG' with ⟨S, -, rfl⟩
  exact ⟨subsetDiagMatrix S.1 (mem_nonzeroDiagSubsets.mp S.2).2,
    isDistanceHolderMatrix_subsetDiagMatrix S.2, rfl⟩

/-- For any generator matrix `G` of an $[n, k, d]$ MDS code over `F` and any finite extension field
`E` (via `φ : F →+* E`), the $\binom{|E| - 1}{n}$ subsets in `nonzeroDiagSubsets E n` produce
$\binom{|E| - 1}{n}$ distinct lifted MDS generator matrices over `E`. -/
theorem card_subsetLiftedGeneratorMatrices [Fintype κ] [DecidableEq F]
    [Fintype E] [DecidableEq E] {n : ℕ} {G : Matrix κ (Fin n) F}
    (hMDS : IsMDS G.generatedBy) (φ : F →+* E) :
    (subsetLiftedGeneratorMatrices n φ G).card = Nat.choose (Fintype.card E - 1) n := by
  unfold subsetLiftedGeneratorMatrices
  have hinj : Function.Injective (fun S : {S // S ∈ nonzeroDiagSubsets E n} ↦
      liftedGeneratorMatrix φ G
        (subsetDiagMatrix S.1 (mem_nonzeroDiagSubsets.mp S.2).2)) := by
    intro S₁ S₂ h
    dsimp at h
    have hM := (liftedGeneratorMatrix_eq_iff_of_isMDS hMDS φ
      (Matrix.isDiag_diagonal _) (Matrix.isDiag_diagonal _)).mp h
    exact Subtype.ext (subsetDiagMatrix_injective _ _ hM)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, card_nonzeroDiagSubsets]

/-- Over $\mathbb{F}_{p^t} = \mathrm{GaloisField}\ p\ t$ ($t \neq 0$), any generator matrix `G` of
an $[n, k, d]_p$ MDS code over $\mathbb{F}_p = \mathrm{ZMod}\ p$ produces $\binom{p^t - 1}{n}$
distinct subset-indexed lifted MDS generator matrices over $\mathbb{F}_{p^t}$. -/
theorem card_subsetLiftedGeneratorMatrices_galoisField (p t n : ℕ) [Fact p.Prime] (ht : t ≠ 0)
    [Fintype κ] {G : Matrix κ (Fin n) (ZMod p)} (hMDS : IsMDS G.generatedBy) :
    (subsetLiftedGeneratorMatrices n (algebraMap (ZMod p) (GaloisField p t)) G).card =
      Nat.choose (p ^ t - 1) n := by
  rw [card_subsetLiftedGeneratorMatrices hMDS, ← Nat.card_eq_fintype_card,
    GaloisField.card p t ht]

end DiversityMatrices

section AllDistanceHolderMatrices

variable {E : Type*} [Zero E]

variable (E) in
/-- The finite set of all $n \times n$ distance holder matrices over a finite type `E` with `0`. -/
def allDistanceHolderMatrices [Fintype E] [DecidableEq E] (n : ℕ) :
    Finset (Matrix (Fin n) (Fin n) E) :=
  if n = 0 then ∅
  else
    (Finset.univ : Finset (Fin n ↪ {x : E // x ≠ 0})).image fun f ↦
      Matrix.diagonal fun i ↦ (f i : E)

/-- Membership characterization for `allDistanceHolderMatrices E n`. -/
@[simp]
theorem mem_allDistanceHolderMatrices [Fintype E] [DecidableEq E] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) E} :
    M ∈ allDistanceHolderMatrices E n ↔ IsDistanceHolderMatrix M := by
  unfold allDistanceHolderMatrices
  split_ifs with hn
  · subst hn
    simp only [Finset.notMem_empty, false_iff]
    intro hM
    exact IsEmpty.false hM.nonempty.some
  · have : NeZero n := ⟨hn⟩
    constructor
    · intro hM
      rcases Finset.mem_image.mp hM with ⟨f, -, rfl⟩
      rw [isDistanceHolderMatrix_diagonal_iff]
      exact ⟨fun i ↦ (f i).2, fun i j hij ↦ f.injective (Subtype.ext hij)⟩
    · intro hM
      refine Finset.mem_image.mpr
        ⟨⟨fun i ↦ ⟨M i i, hM.diag_ne_zero i⟩, ?_⟩, Finset.mem_univ _, ?_⟩
      · intro i j hij
        exact hM.injective_diag (congrArg Subtype.val hij)
      · exact hM.isDiag.diagonal_diag

variable (E) in
/-- For $n > 0$ and a finite type `E` with `0`, the number of $n \times n$ distance holder matrices
over `E` is $(|E| - 1)^{\underline{n}}$. -/
theorem card_allDistanceHolderMatrices [Fintype E] [DecidableEq E] {n : ℕ} [NeZero n] :
    (allDistanceHolderMatrices E n).card = (Fintype.card E - 1).descFactorial n := by
  unfold allDistanceHolderMatrices
  split_ifs with hn
  · exact (NeZero.ne n hn).elim
  · have hinj : Function.Injective (fun f : Fin n ↪ {x : E // x ≠ 0} ↦
        Matrix.diagonal fun i ↦ (f i : E)) := by
      intro f g h
      ext i
      have hdiag := congrFun (congrArg Matrix.diag h) i
      simpa only [Matrix.diag_diagonal] using hdiag
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin]
    have hsub : Fintype.card {x : E // x ≠ 0} = Fintype.card E - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [hsub]

variable (E) in
/-- For $n > 0$ and a finite type `E` with `0`, the number of $n \times n$ distance holder matrices
over `E` equals $n! \binom{|E| - 1}{n}$. -/
theorem card_allDistanceHolderMatrices_eq_factorial_mul_choose [Fintype E] [DecidableEq E]
    {n : ℕ} [NeZero n] :
    (allDistanceHolderMatrices E n).card =
      n.factorial * Nat.choose (Fintype.card E - 1) n := by
  rw [card_allDistanceHolderMatrices, Nat.descFactorial_eq_factorial_mul_choose]

end AllDistanceHolderMatrices

section AllLiftedMatrices

variable {F E κ : Type*} [Field F] [Field E]

/-- The finite set of all lifted generator matrices $G \cdot_E M$ as `M` ranges over all
$n \times n$ distance holder matrices over `E`. -/
def allLiftedGeneratorMatrices [Fintype κ] [Fintype E] [DecidableEq E]
    (n : ℕ) (φ : F →+* E) (G : Matrix κ (Fin n) F) : Finset (Matrix κ (Fin n) E) :=
  (allDistanceHolderMatrices E n).image (liftedGeneratorMatrix φ G)

/-- Membership characterization for `allLiftedGeneratorMatrices n φ G`. -/
@[simp]
theorem mem_allLiftedGeneratorMatrices [Fintype κ] [Fintype E] [DecidableEq E]
    {n : ℕ} {φ : F →+* E} {G : Matrix κ (Fin n) F} {G' : Matrix κ (Fin n) E} :
    G' ∈ allLiftedGeneratorMatrices n φ G ↔
      ∃ M : Matrix (Fin n) (Fin n) E,
        IsDistanceHolderMatrix M ∧ liftedGeneratorMatrix φ G M = G' := by
  simp [allLiftedGeneratorMatrices]

/-- For any generator matrix `G` of an $[n, k, d]$ MDS code over `F` and any finite extension field
`E` (via `φ : F →+* E`), the exact number of distinct lifted MDS generator matrices
`liftedGeneratorMatrix φ G M` over all $n \times n$ distance holder matrices `M` is
$(|E| - 1)^{\underline{n}}$. -/
theorem card_allLiftedGeneratorMatrices [Fintype κ] [DecidableEq F]
    [Fintype E] [DecidableEq E] {n : ℕ} {G : Matrix κ (Fin n) F}
    (hMDS : IsMDS G.generatedBy) (φ : F →+* E) :
    (allLiftedGeneratorMatrices n φ G).card = (Fintype.card E - 1).descFactorial n := by
  have : NeZero n := ⟨by
    rintro rfl
    refine hMDS.ne_bot ?_
    ext x
    simp [Subsingleton.elim x 0]⟩
  rw [allLiftedGeneratorMatrices, Finset.card_image_of_injOn,
    card_allDistanceHolderMatrices]
  intro M₁ hM₁ M₂ hM₂ hEq
  rw [Finset.mem_coe, mem_allDistanceHolderMatrices] at hM₁ hM₂
  exact (liftedGeneratorMatrix_eq_iff_of_isMDS hMDS φ hM₁.isDiag hM₂.isDiag).mp hEq

/-- Over $\mathbb{F}_{p^t} = \mathrm{GaloisField}\ p\ t$ ($t \neq 0$), the exact number of distinct
lifted MDS generator matrices `G · M` over all $n \times n$ distance holder matrices `M` is
$(p^t - 1)^{\underline{n}}$. -/
theorem card_allLiftedGeneratorMatrices_galoisField (p t n : ℕ) [Fact p.Prime] (ht : t ≠ 0)
    [Fintype κ] {G : Matrix κ (Fin n) (ZMod p)} (hMDS : IsMDS G.generatedBy) :
    (allLiftedGeneratorMatrices n (algebraMap (ZMod p) (GaloisField p t)) G).card =
      (p ^ t - 1).descFactorial n := by
  rw [card_allLiftedGeneratorMatrices hMDS, ← Nat.card_eq_fintype_card,
    GaloisField.card p t ht]

/-- Over $\mathbb{F}_{p^t} = \mathrm{GaloisField}\ p\ t$ ($t \neq 0$), the exact number of distinct
lifted MDS generator matrices `G · M` over all $n \times n$ distance holder matrices `M` is
$n! \binom{p^t - 1}{n}$. -/
theorem card_allLiftedGeneratorMatrices_eq_factorial_mul_choose_galoisField
    (p t n : ℕ) [Fact p.Prime] (ht : t ≠ 0)
    [Fintype κ] {G : Matrix κ (Fin n) (ZMod p)} (hMDS : IsMDS G.generatedBy) :
    (allLiftedGeneratorMatrices n (algebraMap (ZMod p) (GaloisField p t)) G).card =
      n.factorial * Nat.choose (p ^ t - 1) n := by
  rw [card_allLiftedGeneratorMatrices_galoisField p t n ht hMDS,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- Whenever $2 \le n < p^t$, the exact number of distinct lifted MDS generator matrices over
$\mathbb{F}_{p^t}$ strictly exceeds (and in particular does not equal) $\binom{p^t - 1}{n}$. -/
theorem card_allLiftedGeneratorMatrices_ne_choose_galoisField
    (p t n : ℕ) [Fact p.Prime] (ht : t ≠ 0) (hn : 2 ≤ n) (hlt : n < p ^ t)
    [Fintype κ] {G : Matrix κ (Fin n) (ZMod p)} (hMDS : IsMDS G.generatedBy) :
    (allLiftedGeneratorMatrices n (algebraMap (ZMod p) (GaloisField p t)) G).card ≠
      Nat.choose (p ^ t - 1) n := by
  rw [card_allLiftedGeneratorMatrices_eq_factorial_mul_choose_galoisField p t n ht hMDS]
  have hchoose_pos : 0 < Nat.choose (p ^ t - 1) n := Nat.choose_pos (by omega)
  have hfac_gt : 1 < n.factorial := by
    have h2 : Nat.factorial 2 ≤ n.factorial := Nat.factorial_le hn
    have h2' : Nat.factorial 2 = 2 := by decide
    omega
  exact ne_of_gt (lt_mul_of_one_lt_left hchoose_pos hfac_gt)

private lemma generatedBy_constOne_eq_repetitionCode (n : ℕ) :
    (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ZMod 2)).generatedBy =
      repetitionCode (ZMod 2) (Fin n) := by
  ext x
  rw [Matrix.mem_generatedBy_iff, mem_repetitionCode]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a 0, ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct]
  · rintro ⟨c, rfl⟩
    refine ⟨fun _ ↦ c, ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct]

private lemma linearIndependent_row_constOne (n : ℕ) [NeZero n] :
    LinearIndependent (ZMod 2)
      (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ZMod 2)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : g 0 = 0 := by
    simpa [Matrix.row_apply, Matrix.of_apply] using congrFun hg (0 : Fin n)
  exact Subsingleton.elim i 0 ▸ h0

/-- Concrete counterexample over $\mathbb{F}_2 \hookrightarrow \mathbb{F}_4$ with $n = 2$: the
$[2, 1, 2]_2$ repetition code generator matrix $G = [1\ 1]$ satisfies $2 < 2^2$ and yields
$2! \binom{3}{2} = 6$ distinct lifted MDS generator matrices over $\mathbb{F}_4$, whereas
$\binom{2^2 - 1}{2} = 3$. -/
theorem exists_counterexample_remark1_galoisField :
    ∃ G : Matrix (Fin 1) (Fin 2) (ZMod 2),
      LinearIndependent (ZMod 2) G.row ∧
      IsMDS G.generatedBy ∧
      Module.finrank (ZMod 2) G.generatedBy = 1 ∧
      (G.generatedBy : Set (Fin 2 → ZMod 2)).hammingMinDist = 2 ∧
      2 < 2 ^ 2 ∧
      (allLiftedGeneratorMatrices 2
        (algebraMap (ZMod 2) (GaloisField 2 2)) G).card = 6 ∧
      Nat.choose (2 ^ 2 - 1) 2 = 3 ∧
      (allLiftedGeneratorMatrices 2
        (algebraMap (ZMod 2) (GaloisField 2 2)) G).card ≠ Nat.choose (2 ^ 2 - 1) 2 := by
  let G : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have hgen : G.generatedBy = repetitionCode (ZMod 2) (Fin 2) :=
    generatedBy_constOne_eq_repetitionCode 2
  have hli : LinearIndependent (ZMod 2) G.row := linearIndependent_row_constOne 2
  have hMDS : IsMDS G.generatedBy := hgen ▸ isMDS_repetitionCode
  have hdim : Module.finrank (ZMod 2) G.generatedBy = 1 := by
    rw [Matrix.generatedBy_eq_span_rows, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp hli, Fintype.card_fin]
  have hdist : (G.generatedBy : Set (Fin 2 → ZMod 2)).hammingMinDist = 2 := by
    rw [hMDS.hammingMinDist_eq, Fintype.card_fin, hdim]
  have hcard : (allLiftedGeneratorMatrices 2
      (algebraMap (ZMod 2) (GaloisField 2 2)) G).card = 6 := by
    rw [card_allLiftedGeneratorMatrices_galoisField 2 2 2 (by norm_num) hMDS]
    decide
  have hchoose : Nat.choose (2 ^ 2 - 1) 2 = 3 := by decide
  refine ⟨G, hli, hMDS, hdim, hdist, by norm_num, hcard, hchoose, ?_⟩
  omega

/-- Concrete witness over $\mathbb{F}_2 \hookrightarrow \mathbb{F}_4$ with $n = 3$: the
$[3, 1, 3]_2$ repetition code generator matrix $G = [1\ 1\ 1]$ satisfies $3 < 2^2$ and
$\binom{2^2 - 1}{3} = 1$, yet two distance holder matrices over $\mathbb{F}_4$ produce distinct
lifted MDS codes over $\mathbb{F}_4$. -/
theorem exists_two_distinct_liftedCodes_gf4 :
    ∃ G : Matrix (Fin 1) (Fin 3) (ZMod 2),
      LinearIndependent (ZMod 2) G.row ∧
      IsMDS G.generatedBy ∧
      Module.finrank (ZMod 2) G.generatedBy = 1 ∧
      (G.generatedBy : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 ∧
      3 < 2 ^ 2 ∧
      Nat.choose (2 ^ 2 - 1) 3 = 1 ∧
      ∃ M₁ M₂ : Matrix (Fin 3) (Fin 3) (GaloisField 2 2),
        IsDistanceHolderMatrix M₁ ∧
        IsDistanceHolderMatrix M₂ ∧
        liftedAlgebraCode (ZMod 2) (GaloisField 2 2) G M₁ ≠
          liftedAlgebraCode (ZMod 2) (GaloisField 2 2) G M₂ := by
  let G : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have hgen : G.generatedBy = repetitionCode (ZMod 2) (Fin 3) :=
    generatedBy_constOne_eq_repetitionCode 3
  have hli : LinearIndependent (ZMod 2) G.row := linearIndependent_row_constOne 3
  have hMDS : IsMDS G.generatedBy := hgen ▸ isMDS_repetitionCode
  have hdim : Module.finrank (ZMod 2) G.generatedBy = 1 := by
    rw [Matrix.generatedBy_eq_span_rows, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp hli, Fintype.card_fin]
  have hdist : (G.generatedBy : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
    rw [hMDS.hammingMinDist_eq, Fintype.card_fin, hdim]
  obtain ⟨w, hw0, hw1, hw2w, hw21, -, -⟩ := exists_gf4_diagMultiplicity_example
  have hw20 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  let M₁ : Matrix (Fin 3) (Fin 3) (GaloisField 2 2) := Matrix.diagonal ![1, w, w ^ 2]
  let M₂ : Matrix (Fin 3) (Fin 3) (GaloisField 2 2) := Matrix.diagonal ![1, w ^ 2, w]
  have hM₁ : IsDistanceHolderMatrix M₁ := by
    rw [isDistanceHolderMatrix_diagonal_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [hw0, hw20]
    · fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (hw1 hij.symm).elim
        | exact (hw1 hij).elim
        | exact (hw21 hij.symm).elim
        | exact (hw21 hij).elim
        | exact (hw2w hij.symm).elim
        | exact (hw2w hij).elim
  have hM₂ : IsDistanceHolderMatrix M₂ := by
    rw [isDistanceHolderMatrix_diagonal_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [hw0, hw20]
    · fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (hw1 hij.symm).elim
        | exact (hw1 hij).elim
        | exact (hw21 hij.symm).elim
        | exact (hw21 hij).elim
        | exact (hw2w hij.symm).elim
        | exact (hw2w hij).elim
  have hne : liftedAlgebraCode (ZMod 2) (GaloisField 2 2) G M₁ ≠
      liftedAlgebraCode (ZMod 2) (GaloisField 2 2) G M₂ := by
    intro hEq
    let v : Fin 3 → GaloisField 2 2 := ![1, w, w ^ 2]
    have hv1 : v ∈ liftedAlgebraCode (ZMod 2) (GaloisField 2 2) G M₁ := by
      rw [liftedAlgebraCode_def, liftedAlgebraGeneratorMatrix_def, Matrix.mem_generatedBy_iff]
      refine ⟨fun _ ↦ 1, ?_⟩
      ext j
      simp [G, M₁, v, Matrix.vecMul, dotProduct, Matrix.mul_diagonal]
    have hv2 : v ∈ liftedAlgebraCode (ZMod 2) (GaloisField 2 2) G M₂ := hEq ▸ hv1
    rw [liftedAlgebraCode_def, liftedAlgebraGeneratorMatrix_def, Matrix.mem_generatedBy_iff] at hv2
    rcases hv2 with ⟨a, ha⟩
    have h0 : a 0 = 1 := by
      simpa [G, M₂, v, Matrix.vecMul, dotProduct, Matrix.mul_diagonal] using congrFun ha 0
    have h1 : a 0 * w ^ 2 = w := by
      simpa [G, M₂, v, Matrix.vecMul, dotProduct, Matrix.mul_diagonal] using congrFun ha 1
    rw [h0, one_mul] at h1
    exact hw2w h1
  refine ⟨G, hli, hMDS, hdim, hdist, by norm_num, by decide, M₁, M₂, hM₁, hM₂, hne⟩

end AllLiftedMatrices

end Papers.arxiv_2103_16646

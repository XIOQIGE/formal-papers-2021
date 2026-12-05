module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Segah Oztas, "Lifted MDS Codes over
   Finite Fields", arXiv:2103.16646 (v1), https://arxiv.org/abs/2103.16646. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Papers.arxiv_2103_16646.LiftedMDS

/-!
# Concrete $[8, 3, 6]$ Lifted MDS Codes from $\mathbb{F}_7$ to $\mathbb{F}_{7^3}$

This module formalizes the concrete $[8, 3, 6]$ Maximum Distance Separable (MDS) linear code over
$\mathbb{F}_7 = \mathrm{ZMod}\ 7$ and its two lifted $[8, 3, 6]$ MDS codes over
$\mathbb{F}_{7^3} = \mathrm{GaloisField}\ 7\ 3$ constructed via two distinct $8 \times 8$
distance-holder ($dh$) matrices $M_1$ and $M_2$. It establishes that:

1. The $3 \times 8$ base generator matrix $G$ over $\mathbb{F}_7$ has linearly independent rows and
   generates an $[8, 3, 6]_7$ MDS code $C$ with $\dim_{\mathbb{F}_7}(C) = 3$ and
   $d_{\min}(C) = 6$.
2. In $\mathbb{F}_{7^3} = \mathrm{GaloisField}\ 7\ 3$, there exists a primitive element
   $w \in \mathbb{F}_{7^3}^\times$ of multiplicative order $342 = 7^3 - 1$ whose $57$-th power
   equals $3 \in \mathbb{F}_7^\times \subset \mathbb{F}_{7^3}^\times$.
3. For any such primitive element $w$, both
   $M_1 = \mathrm{diag}(w^{244}, w^{28}, w^{326}, w^{294}, w^{239}, w^{76}, w^{212}, w^{84})$ and
   $M_2 = \mathrm{diag}(w^{108}, w^{191}, w^{261}, w^{312}, w^{95}, w^{249}, w^{278}, w^{47})$ are
   $8 \times 8$ distance-holder matrices (`IsDistanceHolderMatrix`), and the resulting lifted codes
   are $[8, 3, 6]_{7^3}$ MDS codes over $\mathbb{F}_{7^3}$.
4. Left-multiplying the lifted generator matrices $G \cdot_{\mathbb{F}_{7^3}} M_1$ and
   $G \cdot_{\mathbb{F}_{7^3}} M_2$ by $\mathrm{diag}(w^{-244}, w^{-28}, w^{-326})$ and
   $\mathrm{diag}(w^{-108}, w^{-191}, w^{-261})$ respectively yields the exact systematic generator
   matrices $G'$ and $G''$ displayed in the paper, which generate the same $[8, 3, 6]_{7^3}$ lifted
   MDS codes while differing strictly as matrices from the raw lifted products
   $G \cdot_{\mathbb{F}_{7^3}} M_1$ and $G \cdot_{\mathbb{F}_{7^3}} M_2$; moreover $G'$ and $G''$
   are distinct matrices generating strictly distinct $[8, 3, 6]_{7^3}$ MDS codes.

## Main declarations

* `Papers.arxiv_2103_16646.exampleGeneratorMatrix`,
  `Papers.arxiv_2103_16646.exampleBaseCode`: the $3 \times 8$ generator matrix $G$ over
  $\mathrm{ZMod}\ 7$ and its generated linear code $C$.
* `Papers.arxiv_2103_16646.linearIndependent_row_exampleGeneratorMatrix`,
  `Papers.arxiv_2103_16646.finrank_exampleBaseCode`,
  `Papers.arxiv_2103_16646.isMDS_exampleBaseCode`,
  `Papers.arxiv_2103_16646.hammingMinDist_exampleBaseCode`: proof that $C$ is an $[8, 3, 6]_7$
  MDS code over $\mathbb{F}_7$.
* `Papers.arxiv_2103_16646.exists_primitiveElement_galoisField_7_3`: existence of a primitive
  element $w \in \mathrm{GaloisField}\ 7\ 3$ of multiplicative order $342$ with $w^{57} = 3$.
* `Papers.arxiv_2103_16646.exampleDHMatrix1`, `Papers.arxiv_2103_16646.exampleDHMatrix2`,
  `Papers.arxiv_2103_16646.isDistanceHolderMatrix_exampleDHMatrix1`,
  `Papers.arxiv_2103_16646.isDistanceHolderMatrix_exampleDHMatrix2`: the two $8 \times 8$
  distance-holder matrices over $\mathbb{F}_{7^3}$.
* `Papers.arxiv_2103_16646.exampleDisplayedMatrix1`,
  `Papers.arxiv_2103_16646.exampleDisplayedMatrix2`,
  `Papers.arxiv_2103_16646.diagonal_mul_exampleDisplayedMatrix1`,
  `Papers.arxiv_2103_16646.diagonal_mul_exampleDisplayedMatrix2`,
  `Papers.arxiv_2103_16646.exampleDisplayedMatrix1_ne_liftedAlgebraGeneratorMatrix`,
  `Papers.arxiv_2103_16646.exampleDisplayedMatrix2_ne_liftedAlgebraGeneratorMatrix`,
  `Papers.arxiv_2103_16646.generatedBy_exampleDisplayedMatrix1`,
  `Papers.arxiv_2103_16646.generatedBy_exampleDisplayedMatrix2`,
  `Papers.arxiv_2103_16646.isMDS_generatedBy_exampleDisplayedMatrix1`,
  `Papers.arxiv_2103_16646.isMDS_generatedBy_exampleDisplayedMatrix2`,
  `Papers.arxiv_2103_16646.exampleDisplayedMatrix1_ne_exampleDisplayedMatrix2`,
  `generatedBy_exampleDisplayedMatrix1_ne_generatedBy_exampleDisplayedMatrix2` (in namespace
  `Papers.arxiv_2103_16646`),
  `Papers.arxiv_2103_16646.exists_galoisField_7_3_liftedMDS_examples`: exact entrywise agreement
  with the displayed systematic matrices $G'$ and $G''$, strict matrix distinctness from the raw
  lifted products $G \cdot_E M_1$ and $G \cdot_E M_2$, strict distinctness of the two generated
  codes, and verification of their $[8, 3, 6]_{7^3}$ MDS parameters over
  $\mathrm{GaloisField}\ 7\ 3$.

## Source correspondence

* `main.tex` (`arXiv:2103.16646v1`, Section 2):
  * Example 1 (``, `main.tex:175-206`): `exampleGeneratorMatrix`, `exampleBaseCode`,
    `isMDS_exampleBaseCode`, `finrank_exampleBaseCode`, `hammingMinDist_exampleBaseCode`,
    `exampleDHMatrix1`, `exampleDHMatrix2`, `isDistanceHolderMatrix_exampleDHMatrix1`,
    `isDistanceHolderMatrix_exampleDHMatrix2`, `exampleDisplayedMatrix1`,
    `exampleDisplayedMatrix2`, `diagonal_mul_exampleDisplayedMatrix1`,
    `diagonal_mul_exampleDisplayedMatrix2`,
    `exampleDisplayedMatrix1_ne_liftedAlgebraGeneratorMatrix`,
    `exampleDisplayedMatrix2_ne_liftedAlgebraGeneratorMatrix`,
    `generatedBy_exampleDisplayedMatrix1`, `generatedBy_exampleDisplayedMatrix2`,
    `isMDS_generatedBy_exampleDisplayedMatrix1`, `isMDS_generatedBy_exampleDisplayedMatrix2`,
    `exampleDisplayedMatrix1_ne_exampleDisplayedMatrix2`,
    `generatedBy_exampleDisplayedMatrix1_ne_generatedBy_exampleDisplayedMatrix2`,
    `exists_galoisField_7_3_liftedMDS_examples`.

## Formalization notes

* Section 2, Example 1 (``, `main.tex:185, 199`, `arXiv:2103.16646v1`): writes the
  literal matrix equalities $G' = G \cdot_{\mathbb{F}_{p^t}} M_1$ (`main.tex:185`) and
  $G'' = G \cdot_{\mathbb{F}_{p^t}} M_2$ (`main.tex:199`) with the displayed systematic matrices
  $G'$ and $G''$ on the right-hand side. As matrices, these literal equalities are false: at entry
  $(0, 0)$, the displayed matrices have $1$ while the raw lifted products have $w^{244} \neq 1$ and
  $w^{108} \neq 1$ (`exampleDisplayedMatrix1_ne_liftedAlgebraGeneratorMatrix`,
  `exampleDisplayedMatrix2_ne_liftedAlgebraGeneratorMatrix`). The exact relation is left diagonal
  row scaling restoring systematic form,
  $\mathrm{diag}(w^{244}, w^{28}, w^{326}) \cdot G' = G \cdot_E M_1$ and
  $\mathrm{diag}(w^{108}, w^{191}, w^{261}) \cdot G'' = G \cdot_E M_2$
  (`diagonal_mul_exampleDisplayedMatrix1`, `diagonal_mul_exampleDisplayedMatrix2`), so $G'$ and
  $G''$ generate the exact same $[8, 3, 6]_{7^3}$ lifted MDS codes as $G \cdot_E M_1$ and
  $G \cdot_E M_2$ (`generatedBy_exampleDisplayedMatrix1`,
  `generatedBy_exampleDisplayedMatrix2`). See `Papers/arxiv_2103_16646/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16646

open Matrix TauCeti

/-! ### 1. The base $[8, 3, 6]_7$ MDS code over $\mathbb{F}_7 = \mathrm{ZMod}\ 7$ -/

section BaseCodeF7

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- First row `[1, 0, 0, 6, 4, 2, 5, 3]` of the $3 \times 8$ generator matrix $G$ over
$\mathbb{F}_7$. -/
def exampleRow0 : Fin 8 → ZMod 7 := ![1, 0, 0, 6, 4, 2, 5, 3]

/-- Second row `[0, 1, 0, 3, 1, 5, 1, 3]` of the $3 \times 8$ generator matrix $G$ over
$\mathbb{F}_7$. -/
def exampleRow1 : Fin 8 → ZMod 7 := ![0, 1, 0, 3, 1, 5, 1, 3]

/-- Third row `[0, 0, 1, 3, 5, 2, 4, 6]` of the $3 \times 8$ generator matrix $G$ over
$\mathbb{F}_7$. -/
def exampleRow2 : Fin 8 → ZMod 7 := ![0, 0, 1, 3, 5, 2, 4, 6]

/-- The $3 \times 8$ generator matrix $G$ over $\mathbb{F}_7 = \mathrm{ZMod}\ 7$. -/
def exampleGeneratorMatrix : Matrix (Fin 3) (Fin 8) (ZMod 7) :=
  Matrix.of ![exampleRow0, exampleRow1, exampleRow2]

/-- The linear code $C \le \mathbb{F}_7^8$ generated by `exampleGeneratorMatrix`. -/
def exampleBaseCode : LinearCode (ZMod 7) (Fin 8) :=
  exampleGeneratorMatrix.generatedBy

/-- `exampleGeneratorMatrix` is a generator matrix for `exampleBaseCode`. -/
theorem isGeneratorMatrix_exampleGeneratorMatrix :
    exampleBaseCode.IsGeneratorMatrix exampleGeneratorMatrix :=
  Matrix.isGeneratorMatrix_generatedBy exampleGeneratorMatrix

/-- The three rows of `exampleGeneratorMatrix` are linearly independent over $\mathrm{ZMod}\ 7$. -/
theorem linearIndependent_row_exampleGeneratorMatrix :
    LinearIndependent (ZMod 7) exampleGeneratorMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have heval : ∀ j : Fin 8, (∑ i : Fin 3, g i • exampleGeneratorMatrix.row i) j = 0 :=
    fun j ↦ congrFun hg j
  fin_cases r
  · have h0 := heval 0
    simpa [Fin.sum_univ_three, exampleGeneratorMatrix, exampleRow0, exampleRow1, exampleRow2]
      using h0
  · have h1 := heval 1
    simpa [Fin.sum_univ_three, exampleGeneratorMatrix, exampleRow0, exampleRow1, exampleRow2]
      using h1
  · have h2 := heval 2
    simpa [Fin.sum_univ_three, exampleGeneratorMatrix, exampleRow0, exampleRow1, exampleRow2]
      using h2

/-- The base code `exampleBaseCode` has dimension $k = 3$ over $\mathrm{ZMod}\ 7$. -/
@[simp]
theorem finrank_exampleBaseCode :
    Module.finrank (ZMod 7) exampleBaseCode = 3 := by
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    isGeneratorMatrix_exampleGeneratorMatrix linearIndependent_row_exampleGeneratorMatrix
  simpa using h.symm

/-- The base code `exampleBaseCode` is nonzero. -/
theorem exampleBaseCode_ne_bot : exampleBaseCode ≠ ⊥ := by
  intro h
  have hfin : Module.finrank (ZMod 7) exampleBaseCode = 0 := Submodule.finrank_eq_zero.mpr h
  rw [finrank_exampleBaseCode] at hfin
  exact absurd hfin (by decide)

private lemma det_submatrix_exampleGeneratorMatrix_ne_zero
    (j₀ j₁ j₂ : Fin 8) (h01 : j₀ < j₁) (h12 : j₁ < j₂) :
    (exampleGeneratorMatrix.submatrix id ![j₀, j₁, j₂]).det ≠ 0 := by
  revert j₁ j₂ h01 h12
  fin_cases j₀ <;> decide

/-- The base code `exampleBaseCode` over $\mathbb{F}_7$ is Maximum Distance Separable
(`TauCeti.IsMDS`). -/
theorem isMDS_exampleBaseCode : IsMDS exampleBaseCode := by
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    exampleBaseCode_ne_bot isGeneratorMatrix_exampleGeneratorMatrix
    linearIndependent_row_exampleGeneratorMatrix, finrank_exampleBaseCode]
  intro s hs
  classical
  have hcard : s.toFinset.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card']
    exact hs
  let e : Fin 3 ↪o Fin 8 := s.toFinset.orderEmbOfFin hcard
  have he_eq : ![e 0, e 1, e 2] = (e : Fin 3 → Fin 8) := by
    ext i
    fin_cases i <;> rfl
  have hdet : (exampleGeneratorMatrix.submatrix id e).det ≠ 0 := by
    rw [← he_eq]
    exact det_submatrix_exampleGeneratorMatrix_ne_zero (e 0) (e 1) (e 2)
      (e.strictMono (by decide : (0 : Fin 3) < 1))
      (e.strictMono (by decide : (1 : Fin 3) < 2))
  have hli_fin : LinearIndependent (ZMod 7) (exampleGeneratorMatrix.submatrix id e).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hrange : Set.range (e : Fin 3 → Fin 8) = s := by
    simp [e]
  let fn : Fin 3 → s := fun i ↦ ⟨e i, by
    rw [← hrange]
    exact Set.mem_range_self i⟩
  have hsurj : Function.Surjective fn := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i, rfl⟩
  have hinj : Function.Injective fn := fun i j hij ↦
    e.injective (by simpa [fn] using congrArg Subtype.val hij)
  let eS : Fin 3 ≃ s := Equiv.ofBijective fn ⟨hinj, hsurj⟩
  change LinearIndependent (ZMod 7) (fun x : s ↦ exampleGeneratorMatrix.col x)
  rw [← linearIndependent_equiv eS]
  exact hli_fin

/-- The base code `exampleBaseCode` over $\mathbb{F}_7$ has minimum Hamming distance $d = 6$. -/
@[simp]
theorem hammingMinDist_exampleBaseCode :
    (exampleBaseCode : Set (Fin 8 → ZMod 7)).hammingMinDist = 6 := by
  rw [isMDS_exampleBaseCode.hammingMinDist_eq, Fintype.card_fin, finrank_exampleBaseCode]

end BaseCodeF7

/-! ### 2. Primitive element of $\mathbb{F}_{7^3}$ and two $8 \times 8$ distance-holder matrices -/

section LiftedExamplesF343

local instance instFactPrimeSeven' : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Classical decidable equality instance on `GaloisField 7 3`. -/
local instance instDecidableEqGaloisField73 : DecidableEq (GaloisField 7 3) :=
  Classical.typeDecidableEq (GaloisField 7 3)

/-- In $\mathbb{F}_{7^3} = \mathrm{GaloisField}\ 7\ 3$, there exists a primitive element
$w \in \mathbb{F}_{7^3}$ with $w \neq 0$, multiplicative order $\mathrm{orderOf}\ w = 342$,
$w^{342} = 1$, and
$w^{57} = \mathrm{algebraMap}\ (\mathrm{ZMod}\ 7)\ (\mathrm{GaloisField}\ 7\ 3)\ 3$. -/
theorem exists_primitiveElement_galoisField_7_3 :
    ∃ w : GaloisField 7 3,
      w ≠ 0 ∧ orderOf w = 342 ∧ w ^ 342 = 1 ∧
        w ^ 57 = algebraMap (ZMod 7) (GaloisField 7 3) 3 := by
  classical
  let E := GaloisField 7 3
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = 343 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 7 3 (by decide)]
    norm_num
  have hcardU : Nat.card Eˣ = 342 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardE]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord_u : orderOf u = 342 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcardU]
  have h7 : (7 : E) = 0 := by
    change algebraMap (ZMod 7) E (7 : ZMod 7) = 0
    have h7z : (7 : ZMod 7) = 0 := rfl
    rw [h7z, map_zero]
  let z : E := (u : E) ^ 57
  have hz3_ne : z ^ 3 ≠ 1 := by
    intro h
    have hu171 : u ^ 171 = 1 := by
      apply Units.ext
      simpa [z, ← pow_mul] using h
    have hdvd : orderOf u ∣ 171 := orderOf_dvd_of_pow_eq_one hu171
    rw [hord_u] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
  have hz2_ne : z ^ 2 ≠ 1 := by
    intro h
    have hu114 : u ^ 114 = 1 := by
      apply Units.ext
      simpa [z, ← pow_mul] using h
    have hdvd : orderOf u ∣ 114 := orderOf_dvd_of_pow_eq_one hu114
    rw [hord_u] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
  have hz6 : z ^ 6 = 1 := by
    have hu342 : u ^ 342 = 1 := by
      rw [← hord_u]
      exact pow_orderOf_eq_one u
    have hval := congrArg Units.val hu342
    simpa [z, ← pow_mul] using hval
  have hz3_add : z ^ 3 + 1 = 0 := by
    have hfac : (z ^ 3 - 1) * (z ^ 3 + 1) = 0 := by linear_combination hz6
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact (hz3_ne (sub_eq_zero.mp h1)).elim
    · exact h2
  have hz6_ne : z - 6 ≠ 0 := by
    intro h
    have hz1 : z + 1 = 0 := by linear_combination h + h7
    have hz2 : z ^ 2 - 1 = 0 := by linear_combination (z - 1) * hz1
    exact hz2_ne (sub_eq_zero.mp hz2)
  have hprod : (z - 3) * (z - 5) * (z - 6) = 0 := by
    linear_combination hz3_add - (2 * z ^ 2 - 9 * z + 13) * h7
  have h35 : (z - 3) * (z - 5) = 0 := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact h1
    · exact (hz6_ne h2).elim
  have hmap3 : algebraMap (ZMod 7) E 3 = (3 : E) := map_ofNat (algebraMap (ZMod 7) E) 3
  rcases mul_eq_zero.mp h35 with hz3 | hz5
  · refine ⟨(u : E), u.ne_zero, ?_, ?_, ?_⟩
    · rw [orderOf_units, hord_u]
    · have hu342 : u ^ 342 = 1 := by rw [← hord_u]; exact pow_orderOf_eq_one u
      exact congrArg Units.val hu342
    · rw [hmap3]
      exact sub_eq_zero.mp hz3
  · refine ⟨((u⁻¹ : Eˣ) : E), (u⁻¹).ne_zero, ?_, ?_, ?_⟩
    · rw [orderOf_units, orderOf_inv, hord_u]
    · have hu342 : (u⁻¹) ^ 342 = 1 := by
        rw [← hord_u, ← orderOf_inv]
        exact pow_orderOf_eq_one u⁻¹
      exact congrArg Units.val hu342
    · rw [hmap3]
      have h3z : (3 : E) * z = 1 := by
        calc (3 : E) * z = 3 * (z - 5) + 2 * 7 + 1 := by ring
          _ = 3 * 0 + 2 * 0 + 1 := by rw [hz5, h7]
          _ = 1 := by ring
      have hinv : ((u⁻¹ : Eˣ) : E) ^ 57 * z = 1 := by
        have hu1 : u⁻¹ ^ 57 * u ^ 57 = 1 := by rw [← mul_pow, inv_mul_cancel, one_pow]
        exact congrArg Units.val hu1
      calc ((u⁻¹ : Eˣ) : E) ^ 57 = ((u⁻¹ : Eˣ) : E) ^ 57 * ((3 : E) * z) := by rw [h3z, mul_one]
        _ = (((u⁻¹ : Eˣ) : E) ^ 57 * z) * 3 := by ring
        _ = 3 := by rw [hinv, one_mul]

/-- The first sequence of 8 diagonal exponents `(244, 28, 326, 294, 239, 76, 212, 84)` in
$\mathbb{F}_{7^3}^\times$. -/
def exampleExponents1 : Fin 8 → ℕ := ![244, 28, 326, 294, 239, 76, 212, 84]

/-- The second sequence of 8 diagonal exponents `(108, 191, 261, 312, 95, 249, 278, 47)` in
$\mathbb{F}_{7^3}^\times$. -/
def exampleExponents2 : Fin 8 → ℕ := ![108, 191, 261, 312, 95, 249, 278, 47]

/-- The first $8 \times 8$ distance-holder matrix
$M_1 = \mathrm{diag}(w^{244}, w^{28}, w^{326}, w^{294}, w^{239}, w^{76}, w^{212}, w^{84})$. -/
def exampleDHMatrix1 {E : Type*} [MonoidWithZero E] (w : E) : Matrix (Fin 8) (Fin 8) E :=
  Matrix.diagonal fun i : Fin 8 ↦ w ^ exampleExponents1 i

/-- The second $8 \times 8$ distance-holder matrix
$M_2 = \mathrm{diag}(w^{108}, w^{191}, w^{261}, w^{312}, w^{95}, w^{249}, w^{278}, w^{47})$. -/
def exampleDHMatrix2 {E : Type*} [MonoidWithZero E] (w : E) : Matrix (Fin 8) (Fin 8) E :=
  Matrix.diagonal fun i : Fin 8 ↦ w ^ exampleExponents2 i

private lemma injective_pow_of_orderOf_eq {E : Type*} [Field E] {w : E} (hw0 : w ≠ 0)
    (hord : orderOf w = 342) {e : Fin 8 → ℕ} (hlt : ∀ i, e i < 342) (hinj : Function.Injective e) :
    Function.Injective (fun i : Fin 8 ↦ w ^ e i) := by
  intro i j hij
  let u : Eˣ := Units.mk0 w hw0
  have hord_u : orderOf u = 342 := by rw [← orderOf_units]; exact hord
  have huij : u ^ e i = u ^ e j := Units.ext hij
  have hmod : e i ≡ e j [MOD orderOf u] := pow_eq_pow_iff_modEq.mp huij
  rw [hord_u, Nat.ModEq, Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt j)] at hmod
  exact hinj hmod

/-- For any element `w` of a field `E` with `w ≠ 0` and `orderOf w = 342`, `exampleDHMatrix1 w` is
an $8 \times 8$ distance-holder matrix (`IsDistanceHolderMatrix`). -/
theorem isDistanceHolderMatrix_exampleDHMatrix1 {E : Type*} [Field E] {w : E} (hw0 : w ≠ 0)
    (hord : orderOf w = 342) :
    IsDistanceHolderMatrix (exampleDHMatrix1 w) := by
  rw [exampleDHMatrix1, isDistanceHolderMatrix_diagonal_iff]
  refine ⟨fun i ↦ pow_ne_zero _ hw0,
    injective_pow_of_orderOf_eq hw0 hord (by decide) (by decide)⟩

/-- For any element `w` of a field `E` with `w ≠ 0` and `orderOf w = 342`, `exampleDHMatrix2 w` is
an $8 \times 8$ distance-holder matrix (`IsDistanceHolderMatrix`). -/
theorem isDistanceHolderMatrix_exampleDHMatrix2 {E : Type*} [Field E] {w : E} (hw0 : w ≠ 0)
    (hord : orderOf w = 342) :
    IsDistanceHolderMatrix (exampleDHMatrix2 w) := by
  rw [exampleDHMatrix2, isDistanceHolderMatrix_diagonal_iff]
  refine ⟨fun i ↦ pow_ne_zero _ hw0,
    injective_pow_of_orderOf_eq hw0 hord (by decide) (by decide)⟩

/-- First row of the first displayed systematic lifted generator matrix $G'$. -/
def exampleDisplayed1Row0 {E : Type*} [Semiring E] (w : E) : Fin 8 → E :=
  ![1, 0, 0, w ^ 221, w ^ 223, w ^ 288, w ^ 253, w ^ 239]

/-- Second row of the first displayed systematic lifted generator matrix $G'$. -/
def exampleDisplayed1Row1 {E : Type*} [Semiring E] (w : E) : Fin 8 → E :=
  ![0, 1, 0, w ^ 323, w ^ 211, w ^ 333, w ^ 184, w ^ 113]

/-- Third row of the first displayed systematic lifted generator matrix $G'$. -/
def exampleDisplayed1Row2 {E : Type*} [Semiring E] (w : E) : Fin 8 → E :=
  ![0, 0, 1, w ^ 25, w ^ 198, w ^ 206, 2, w ^ 271]

/-- The first displayed $3 \times 8$ systematic lifted generator matrix $G'$ over
$\mathbb{F}_{7^3}$. -/
def exampleDisplayedMatrix1 {E : Type*} [Semiring E] (w : E) : Matrix (Fin 3) (Fin 8) E :=
  Matrix.of ![exampleDisplayed1Row0 w, exampleDisplayed1Row1 w, exampleDisplayed1Row2 w]

/-- First row of the second displayed systematic lifted generator matrix $G''$. -/
def exampleDisplayed2Row0 {E : Type*} [Semiring E] (w : E) : Fin 8 → E :=
  ![1, 0, 0, w ^ 33, w ^ 215, w ^ 255, w ^ 113, w ^ 338]

/-- Second row of the second displayed systematic lifted generator matrix $G''$. -/
def exampleDisplayed2Row1 {E : Type*} [Semiring E] (w : E) : Fin 8 → E :=
  ![0, 1, 0, w ^ 178, w ^ 246, w, w ^ 87, w ^ 255]

/-- Third row of the second displayed systematic lifted generator matrix $G''$. -/
def exampleDisplayed2Row2 {E : Type*} [Semiring E] (w : E) : Fin 8 → E :=
  ![0, 0, 1, w ^ 108, w ^ 119, w ^ 102, w ^ 245, w ^ 299]

/-- The second displayed $3 \times 8$ systematic lifted generator matrix $G''$ over
$\mathbb{F}_{7^3}$. -/
def exampleDisplayedMatrix2 {E : Type*} [Semiring E] (w : E) : Matrix (Fin 3) (Fin 8) E :=
  Matrix.of ![exampleDisplayed2Row0 w, exampleDisplayed2Row1 w, exampleDisplayed2Row2 w]

private lemma pow_mul_pow_eq_of_mod_eq {E : Type*} [CommMonoid E] {w : E}
    (hw : w ^ 342 = 1) {a b c d : ℕ} (h : (a + b) % 342 = (c + d) % 342) :
    w ^ a * w ^ b = w ^ c * w ^ d := by
  rw [← pow_add, ← pow_add, ← Nat.div_add_mod (a + b) 342, ← Nat.div_add_mod (c + d) 342,
    h, pow_add, pow_add, pow_mul, pow_mul, hw, one_pow, one_pow, one_mul]

private lemma algebraMap_zmod7_eq_pow {E : Type*} [Field E] [Algebra (ZMod 7) E] {w : E}
    (hw57 : w ^ 57 = algebraMap (ZMod 7) E 3) :
    algebraMap (ZMod 7) E 1 = w ^ 0 ∧
      algebraMap (ZMod 7) E 3 = w ^ 57 ∧
      algebraMap (ZMod 7) E 2 = w ^ 114 ∧
      algebraMap (ZMod 7) E 6 = w ^ 171 ∧
      algebraMap (ZMod 7) E 4 = w ^ 228 ∧
      algebraMap (ZMod 7) E 5 = w ^ 285 ∧
      (2 : E) = w ^ 114 := by
  have h1 : algebraMap (ZMod 7) E 1 = w ^ 0 := by simp
  have h3 : algebraMap (ZMod 7) E 3 = w ^ 57 := hw57.symm
  have h2 : algebraMap (ZMod 7) E 2 = w ^ 114 := by
    have hz : (2 : ZMod 7) = 3 ^ 2 := by decide
    rw [hz, map_pow, h3, ← pow_mul]
  have h6 : algebraMap (ZMod 7) E 6 = w ^ 171 := by
    have hz : (6 : ZMod 7) = 3 ^ 3 := by decide
    rw [hz, map_pow, h3, ← pow_mul]
  have h4 : algebraMap (ZMod 7) E 4 = w ^ 228 := by
    have hz : (4 : ZMod 7) = 3 ^ 4 := by decide
    rw [hz, map_pow, h3, ← pow_mul]
  have h5 : algebraMap (ZMod 7) E 5 = w ^ 285 := by
    have hz : (5 : ZMod 7) = 3 ^ 5 := by decide
    rw [hz, map_pow, h3, ← pow_mul]
  have h2E : (2 : E) = w ^ 114 := by
    rw [← map_ofNat (algebraMap (ZMod 7) E) 2, h2]
  exact ⟨h1, h3, h2, h6, h4, h5, h2E⟩

/-- The displayed matrix $G'$ (`exampleDisplayedMatrix1 w`) is obtained from the lifted generator
matrix $G \cdot_E M_1$ by scaling the three rows by $w^{-244}$, $w^{-28}$, and $w^{-326}$ to
restore systematic form:
$\mathrm{diag}(w^{244}, w^{28}, w^{326}) \cdot G' = G \cdot_E M_1$. -/
theorem diagonal_mul_exampleDisplayedMatrix1 {E : Type*} [Field E] [Algebra (ZMod 7) E] {w : E}
    (hw342 : w ^ 342 = 1) (hw57 : w ^ 57 = algebraMap (ZMod 7) E 3) :
    Matrix.diagonal ![w ^ 244, w ^ 28, w ^ 326] * exampleDisplayedMatrix1 w =
      liftedAlgebraGeneratorMatrix (ZMod 7) E exampleGeneratorMatrix (exampleDHMatrix1 w) := by
  obtain ⟨h1, h3, h2, h6, h4, h5, h2E⟩ := algebraMap_zmod7_eq_pow hw57
  ext r j
  rw [Matrix.diagonal_mul, liftedAlgebraGeneratorMatrix_def,
    exampleDHMatrix1, Matrix.mul_diagonal, Matrix.map_apply]
  fin_cases r <;> fin_cases j
  · change w ^ 244 * 1 = algebraMap (ZMod 7) E 1 * w ^ 244; simp
  · change w ^ 244 * 0 = algebraMap (ZMod 7) E 0 * w ^ 28; simp
  · change w ^ 244 * 0 = algebraMap (ZMod 7) E 0 * w ^ 326; simp
  · change w ^ 244 * w ^ 221 = algebraMap (ZMod 7) E 6 * w ^ 294
    rw [h6]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 244 * w ^ 223 = algebraMap (ZMod 7) E 4 * w ^ 239
    rw [h4]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 244 * w ^ 288 = algebraMap (ZMod 7) E 2 * w ^ 76
    rw [h2]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 244 * w ^ 253 = algebraMap (ZMod 7) E 5 * w ^ 212
    rw [h5]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 244 * w ^ 239 = algebraMap (ZMod 7) E 3 * w ^ 84
    rw [h3]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 28 * 0 = algebraMap (ZMod 7) E 0 * w ^ 244; simp
  · change w ^ 28 * 1 = algebraMap (ZMod 7) E 1 * w ^ 28; simp
  · change w ^ 28 * 0 = algebraMap (ZMod 7) E 0 * w ^ 326; simp
  · change w ^ 28 * w ^ 323 = algebraMap (ZMod 7) E 3 * w ^ 294
    rw [h3]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 28 * w ^ 211 = algebraMap (ZMod 7) E 1 * w ^ 239
    rw [h1]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 28 * w ^ 333 = algebraMap (ZMod 7) E 5 * w ^ 76
    rw [h5]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 28 * w ^ 184 = algebraMap (ZMod 7) E 1 * w ^ 212
    rw [h1]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 28 * w ^ 113 = algebraMap (ZMod 7) E 3 * w ^ 84
    rw [h3]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 326 * 0 = algebraMap (ZMod 7) E 0 * w ^ 244; simp
  · change w ^ 326 * 0 = algebraMap (ZMod 7) E 0 * w ^ 28; simp
  · change w ^ 326 * 1 = algebraMap (ZMod 7) E 1 * w ^ 326; simp
  · change w ^ 326 * w ^ 25 = algebraMap (ZMod 7) E 3 * w ^ 294
    rw [h3]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 326 * w ^ 198 = algebraMap (ZMod 7) E 5 * w ^ 239
    rw [h5]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 326 * w ^ 206 = algebraMap (ZMod 7) E 2 * w ^ 76
    rw [h2]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 326 * (2 : E) = algebraMap (ZMod 7) E 4 * w ^ 212
    rw [h2E, h4]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 326 * w ^ 271 = algebraMap (ZMod 7) E 6 * w ^ 84
    rw [h6]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl

/-- The displayed matrix $G''$ (`exampleDisplayedMatrix2 w`) is obtained from the lifted generator
matrix $G \cdot_E M_2$ by scaling the three rows by $w^{-108}$, $w^{-191}$, and $w^{-261}$ to
restore systematic form:
$\mathrm{diag}(w^{108}, w^{191}, w^{261}) \cdot G'' = G \cdot_E M_2$. -/
theorem diagonal_mul_exampleDisplayedMatrix2 {E : Type*} [Field E] [Algebra (ZMod 7) E] {w : E}
    (hw342 : w ^ 342 = 1) (hw57 : w ^ 57 = algebraMap (ZMod 7) E 3) :
    Matrix.diagonal ![w ^ 108, w ^ 191, w ^ 261] * exampleDisplayedMatrix2 w =
      liftedAlgebraGeneratorMatrix (ZMod 7) E exampleGeneratorMatrix (exampleDHMatrix2 w) := by
  obtain ⟨h1, h3, h2, h6, h4, h5, _⟩ := algebraMap_zmod7_eq_pow hw57
  have hw1 : w = w ^ 1 := (pow_one w).symm
  ext r j
  rw [Matrix.diagonal_mul, liftedAlgebraGeneratorMatrix_def,
    exampleDHMatrix2, Matrix.mul_diagonal, Matrix.map_apply]
  fin_cases r <;> fin_cases j
  · change w ^ 108 * 1 = algebraMap (ZMod 7) E 1 * w ^ 108; simp
  · change w ^ 108 * 0 = algebraMap (ZMod 7) E 0 * w ^ 191; simp
  · change w ^ 108 * 0 = algebraMap (ZMod 7) E 0 * w ^ 261; simp
  · change w ^ 108 * w ^ 33 = algebraMap (ZMod 7) E 6 * w ^ 312
    rw [h6]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 108 * w ^ 215 = algebraMap (ZMod 7) E 4 * w ^ 95
    rw [h4]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 108 * w ^ 255 = algebraMap (ZMod 7) E 2 * w ^ 249
    rw [h2]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 108 * w ^ 113 = algebraMap (ZMod 7) E 5 * w ^ 278
    rw [h5]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 108 * w ^ 338 = algebraMap (ZMod 7) E 3 * w ^ 47
    rw [h3]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 191 * 0 = algebraMap (ZMod 7) E 0 * w ^ 108; simp
  · change w ^ 191 * 1 = algebraMap (ZMod 7) E 1 * w ^ 191; simp
  · change w ^ 191 * 0 = algebraMap (ZMod 7) E 0 * w ^ 261; simp
  · change w ^ 191 * w ^ 178 = algebraMap (ZMod 7) E 3 * w ^ 312
    rw [h3]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 191 * w ^ 246 = algebraMap (ZMod 7) E 1 * w ^ 95
    rw [h1]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 191 * w = algebraMap (ZMod 7) E 5 * w ^ 249
    nth_rw 2 [hw1]; rw [h5]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 191 * w ^ 87 = algebraMap (ZMod 7) E 1 * w ^ 278
    rw [h1]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 191 * w ^ 255 = algebraMap (ZMod 7) E 3 * w ^ 47
    rw [h3]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 261 * 0 = algebraMap (ZMod 7) E 0 * w ^ 108; simp
  · change w ^ 261 * 0 = algebraMap (ZMod 7) E 0 * w ^ 191; simp
  · change w ^ 261 * 1 = algebraMap (ZMod 7) E 1 * w ^ 261; simp
  · change w ^ 261 * w ^ 108 = algebraMap (ZMod 7) E 3 * w ^ 312
    rw [h3]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 261 * w ^ 119 = algebraMap (ZMod 7) E 5 * w ^ 95
    rw [h5]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 261 * w ^ 102 = algebraMap (ZMod 7) E 2 * w ^ 249
    rw [h2]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 261 * w ^ 245 = algebraMap (ZMod 7) E 4 * w ^ 278
    rw [h4]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl
  · change w ^ 261 * w ^ 299 = algebraMap (ZMod 7) E 6 * w ^ 47
    rw [h6]; exact pow_mul_pow_eq_of_mod_eq hw342 rfl

/-- The first displayed systematic matrix $G'$ (`exampleDisplayedMatrix1 w`) generates the exact
same linear code as the lifted generator matrix $G \cdot_E M_1$. -/
theorem generatedBy_exampleDisplayedMatrix1 {E : Type*} [Field E] [Algebra (ZMod 7) E] {w : E}
    (hw0 : w ≠ 0) (hw342 : w ^ 342 = 1) (hw57 : w ^ 57 = algebraMap (ZMod 7) E 3) :
    (exampleDisplayedMatrix1 w).generatedBy =
      liftedAlgebraCode (ZMod 7) E exampleGeneratorMatrix (exampleDHMatrix1 w) := by
  have hunit : IsUnit (Matrix.diagonal ![w ^ 244, w ^ 28, w ^ 326]) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    refine (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_).isUnit
    fin_cases r <;> exact pow_ne_zero _ hw0
  have hmul := congrArg Matrix.generatedBy (diagonal_mul_exampleDisplayedMatrix1 hw342 hw57)
  rw [Matrix.generatedBy_mul_eq_of_isUnit _ _ hunit] at hmul
  rw [liftedAlgebraCode_def]
  exact hmul

/-- The second displayed systematic matrix $G''$ (`exampleDisplayedMatrix2 w`) generates the exact
same linear code as the lifted generator matrix $G \cdot_E M_2$. -/
theorem generatedBy_exampleDisplayedMatrix2 {E : Type*} [Field E] [Algebra (ZMod 7) E] {w : E}
    (hw0 : w ≠ 0) (hw342 : w ^ 342 = 1) (hw57 : w ^ 57 = algebraMap (ZMod 7) E 3) :
    (exampleDisplayedMatrix2 w).generatedBy =
      liftedAlgebraCode (ZMod 7) E exampleGeneratorMatrix (exampleDHMatrix2 w) := by
  have hunit : IsUnit (Matrix.diagonal ![w ^ 108, w ^ 191, w ^ 261]) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    refine (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_).isUnit
    fin_cases r <;> exact pow_ne_zero _ hw0
  have hmul := congrArg Matrix.generatedBy (diagonal_mul_exampleDisplayedMatrix2 hw342 hw57)
  rw [Matrix.generatedBy_mul_eq_of_isUnit _ _ hunit] at hmul
  rw [liftedAlgebraCode_def]
  exact hmul

/-- The first displayed matrix $G'$ (`exampleDisplayedMatrix1 w`) generates an $[8, 3, 6]$ MDS code
over $E$. -/
theorem isMDS_generatedBy_exampleDisplayedMatrix1 {E : Type*} [Field E] [DecidableEq E]
    [Algebra (ZMod 7) E] {w : E} (hw0 : w ≠ 0) (hord : orderOf w = 342)
    (hw342 : w ^ 342 = 1) (hw57 : w ^ 57 = algebraMap (ZMod 7) E 3) :
    IsMDS (exampleDisplayedMatrix1 w).generatedBy ∧
      Module.finrank E (exampleDisplayedMatrix1 w).generatedBy = 3 ∧
      ((exampleDisplayedMatrix1 w).generatedBy : Set (Fin 8 → E)).hammingMinDist = 6 := by
  have hDH := isDistanceHolderMatrix_exampleDHMatrix1 hw0 hord
  rw [generatedBy_exampleDisplayedMatrix1 hw0 hw342 hw57]
  refine ⟨(isMDS_liftedCode_iff _ _ hDH).mpr isMDS_exampleBaseCode, ?_, ?_⟩
  · rw [finrank_liftedCode _ _ hDH, ← exampleBaseCode, finrank_exampleBaseCode]
  · rw [hammingMinDist_liftedCode _ _ hDH, ← exampleBaseCode, hammingMinDist_exampleBaseCode]

/-- The second displayed matrix $G''$ (`exampleDisplayedMatrix2 w`) generates an $[8, 3, 6]$ MDS
code over $E$. -/
theorem isMDS_generatedBy_exampleDisplayedMatrix2 {E : Type*} [Field E] [DecidableEq E]
    [Algebra (ZMod 7) E] {w : E} (hw0 : w ≠ 0) (hord : orderOf w = 342)
    (hw342 : w ^ 342 = 1) (hw57 : w ^ 57 = algebraMap (ZMod 7) E 3) :
    IsMDS (exampleDisplayedMatrix2 w).generatedBy ∧
      Module.finrank E (exampleDisplayedMatrix2 w).generatedBy = 3 ∧
      ((exampleDisplayedMatrix2 w).generatedBy : Set (Fin 8 → E)).hammingMinDist = 6 := by
  have hDH := isDistanceHolderMatrix_exampleDHMatrix2 hw0 hord
  rw [generatedBy_exampleDisplayedMatrix2 hw0 hw342 hw57]
  refine ⟨(isMDS_liftedCode_iff _ _ hDH).mpr isMDS_exampleBaseCode, ?_, ?_⟩
  · rw [finrank_liftedCode _ _ hDH, ← exampleBaseCode, finrank_exampleBaseCode]
  · rw [hammingMinDist_liftedCode _ _ hDH, ← exampleBaseCode, hammingMinDist_exampleBaseCode]

/-- As matrices, the displayed systematic matrix $G'$ (`exampleDisplayedMatrix1 w`) is strictly
distinct from the raw lifted product $G \cdot_E M_1$ (at entry $(0, 0)$, $1 \neq w^{244}$). -/
theorem exampleDisplayedMatrix1_ne_liftedAlgebraGeneratorMatrix {E : Type*} [Field E]
    [Algebra (ZMod 7) E] {w : E} (hw0 : w ≠ 0) (hord : orderOf w = 342) :
    exampleDisplayedMatrix1 w ≠
      liftedAlgebraGeneratorMatrix (ZMod 7) E exampleGeneratorMatrix (exampleDHMatrix1 w) := by
  intro h
  have h00 : exampleDisplayedMatrix1 w 0 0 =
      liftedAlgebraGeneratorMatrix (ZMod 7) E exampleGeneratorMatrix
        (exampleDHMatrix1 w) 0 0 :=
    congrFun (congrFun h 0) 0
  rw [liftedAlgebraGeneratorMatrix_def, exampleDHMatrix1, Matrix.mul_diagonal,
    Matrix.map_apply] at h00
  have hpow : w ^ 244 = 1 := by
    have h1 : (1 : E) = algebraMap (ZMod 7) E 1 * w ^ 244 := h00
    simpa only [map_one, one_mul] using h1.symm
  let u : Eˣ := Units.mk0 w hw0
  have hord_u : orderOf u = 342 := by rw [← orderOf_units]; exact hord
  have hu : u ^ 244 = 1 := Units.ext hpow
  have hdvd : orderOf u ∣ 244 := orderOf_dvd_of_pow_eq_one hu
  rw [hord_u] at hdvd
  exact absurd hdvd (by decide)

/-- As matrices, the displayed systematic matrix $G''$ (`exampleDisplayedMatrix2 w`) is strictly
distinct from the raw lifted product $G \cdot_E M_2$ (at entry $(0, 0)$, $1 \neq w^{108}$). -/
theorem exampleDisplayedMatrix2_ne_liftedAlgebraGeneratorMatrix {E : Type*} [Field E]
    [Algebra (ZMod 7) E] {w : E} (hw0 : w ≠ 0) (hord : orderOf w = 342) :
    exampleDisplayedMatrix2 w ≠
      liftedAlgebraGeneratorMatrix (ZMod 7) E exampleGeneratorMatrix (exampleDHMatrix2 w) := by
  intro h
  have h00 : exampleDisplayedMatrix2 w 0 0 =
      liftedAlgebraGeneratorMatrix (ZMod 7) E exampleGeneratorMatrix
        (exampleDHMatrix2 w) 0 0 :=
    congrFun (congrFun h 0) 0
  rw [liftedAlgebraGeneratorMatrix_def, exampleDHMatrix2, Matrix.mul_diagonal,
    Matrix.map_apply] at h00
  have hpow : w ^ 108 = 1 := by
    have h1 : (1 : E) = algebraMap (ZMod 7) E 1 * w ^ 108 := h00
    simpa only [map_one, one_mul] using h1.symm
  let u : Eˣ := Units.mk0 w hw0
  have hord_u : orderOf u = 342 := by rw [← orderOf_units]; exact hord
  have hu : u ^ 108 = 1 := Units.ext hpow
  have hdvd : orderOf u ∣ 108 := orderOf_dvd_of_pow_eq_one hu
  rw [hord_u] at hdvd
  exact absurd hdvd (by decide)

/-- The two displayed systematic lifted generator matrices $G'$ and $G''$ are distinct. -/
theorem exampleDisplayedMatrix1_ne_exampleDisplayedMatrix2 {E : Type*} [Field E] {w : E}
    (hw0 : w ≠ 0) (hord : orderOf w = 342) :
    exampleDisplayedMatrix1 w ≠ exampleDisplayedMatrix2 w := by
  intro h
  have h03 : exampleDisplayedMatrix1 w 0 3 = exampleDisplayedMatrix2 w 0 3 :=
    congrFun (congrFun h 0) 3
  change w ^ 221 = w ^ 33 at h03
  let u : Eˣ := Units.mk0 w hw0
  have hord_u : orderOf u = 342 := by rw [← orderOf_units]; exact hord
  have hu : u ^ 221 = u ^ 33 := Units.ext h03
  have hmod : 221 ≡ 33 [MOD orderOf u] := pow_eq_pow_iff_modEq.mp hu
  rw [hord_u] at hmod
  exact absurd hmod (by decide)

/-- The two displayed systematic lifted generator matrices $G'$ and $G''$ generate strictly
distinct $[8, 3, 6]$ linear codes over $E$. -/
theorem generatedBy_exampleDisplayedMatrix1_ne_generatedBy_exampleDisplayedMatrix2
    {E : Type*} [Field E] {w : E} (hw0 : w ≠ 0) (hord : orderOf w = 342) :
    (exampleDisplayedMatrix1 w).generatedBy ≠ (exampleDisplayedMatrix2 w).generatedBy := by
  intro h
  have hmem : (exampleDisplayedMatrix1 w).row 0 ∈ (exampleDisplayedMatrix2 w).generatedBy := by
    rw [← h]
    exact Matrix.row_mem_generatedBy (exampleDisplayedMatrix1 w) 0
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hmem
  have heval : ∀ j : Fin 8, (a ᵥ* exampleDisplayedMatrix2 w) j =
      (exampleDisplayedMatrix1 w).row 0 j := fun j ↦ congrFun ha j
  have ha0 : a 0 = 1 := by
    have h0 := heval 0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h0
    change a 0 * 1 + a 1 * 0 + a 2 * 0 = 1 at h0
    simpa only [mul_one, mul_zero, add_zero] using h0
  have ha1 : a 1 = 0 := by
    have h1 := heval 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h1
    change a 0 * 0 + a 1 * 1 + a 2 * 0 = 0 at h1
    simpa only [mul_zero, mul_one, zero_add, add_zero] using h1
  have ha2 : a 2 = 0 := by
    have h2 := heval 2
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h2
    change a 0 * 0 + a 1 * 0 + a 2 * 1 = 0 at h2
    simpa only [mul_zero, mul_one, zero_add] using h2
  have h3 := heval 3
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h3
  change a 0 * w ^ 33 + a 1 * w ^ 178 + a 2 * w ^ 108 = w ^ 221 at h3
  rw [ha0, ha1, ha2] at h3
  have hpow : w ^ 33 = w ^ 221 := by
    simpa only [one_mul, zero_mul, add_zero] using h3
  let u : Eˣ := Units.mk0 w hw0
  have hord_u : orderOf u = 342 := by rw [← orderOf_units]; exact hord
  have hu : u ^ 33 = u ^ 221 := Units.ext hpow
  have hmod : 33 ≡ 221 [MOD orderOf u] := pow_eq_pow_iff_modEq.mp hu
  rw [hord_u] at hmod
  exact absurd hmod (by decide)

/-- Complete instantiation of both $[8, 3, 6]_{7^3}$ lifted MDS codes and their displayed systematic
generator matrices $G'$ and $G''$ over $\mathbb{F}_{7^3} = \mathrm{GaloisField}\ 7\ 3$. -/
theorem exists_galoisField_7_3_liftedMDS_examples :
    ∃ w : GaloisField 7 3,
      w ≠ 0 ∧ orderOf w = 342 ∧
        IsDistanceHolderMatrix (exampleDHMatrix1 w) ∧
        IsDistanceHolderMatrix (exampleDHMatrix2 w) ∧
        IsMDS (exampleDisplayedMatrix1 w).generatedBy ∧
        Module.finrank (GaloisField 7 3) (exampleDisplayedMatrix1 w).generatedBy = 3 ∧
        ((exampleDisplayedMatrix1 w).generatedBy :
          Set (Fin 8 → GaloisField 7 3)).hammingMinDist = 6 ∧
        IsMDS (exampleDisplayedMatrix2 w).generatedBy ∧
        Module.finrank (GaloisField 7 3) (exampleDisplayedMatrix2 w).generatedBy = 3 ∧
        ((exampleDisplayedMatrix2 w).generatedBy :
          Set (Fin 8 → GaloisField 7 3)).hammingMinDist = 6 ∧
        exampleDisplayedMatrix1 w ≠ exampleDisplayedMatrix2 w ∧
        (exampleDisplayedMatrix1 w).generatedBy ≠ (exampleDisplayedMatrix2 w).generatedBy ∧
        exampleDisplayedMatrix1 w ≠
          liftedAlgebraGeneratorMatrix (ZMod 7) (GaloisField 7 3)
            exampleGeneratorMatrix (exampleDHMatrix1 w) ∧
        exampleDisplayedMatrix2 w ≠
          liftedAlgebraGeneratorMatrix (ZMod 7) (GaloisField 7 3)
            exampleGeneratorMatrix (exampleDHMatrix2 w) := by
  obtain ⟨w, hw0, hord, hw342, hw57⟩ := exists_primitiveElement_galoisField_7_3
  obtain ⟨hMDS1, hdim1, hdist1⟩ := isMDS_generatedBy_exampleDisplayedMatrix1 hw0 hord hw342 hw57
  obtain ⟨hMDS2, hdim2, hdist2⟩ := isMDS_generatedBy_exampleDisplayedMatrix2 hw0 hord hw342 hw57
  exact ⟨w, hw0, hord,
    isDistanceHolderMatrix_exampleDHMatrix1 hw0 hord,
    isDistanceHolderMatrix_exampleDHMatrix2 hw0 hord,
    hMDS1, hdim1, hdist1, hMDS2, hdim2, hdist2,
    exampleDisplayedMatrix1_ne_exampleDisplayedMatrix2 hw0 hord,
    generatedBy_exampleDisplayedMatrix1_ne_generatedBy_exampleDisplayedMatrix2 hw0 hord,
    exampleDisplayedMatrix1_ne_liftedAlgebraGeneratorMatrix hw0 hord,
    exampleDisplayedMatrix2_ne_liftedAlgebraGeneratorMatrix hw0 hord⟩

end LiftedExamplesF343

end Papers.arxiv_2103_16646

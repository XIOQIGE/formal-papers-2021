module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Brunat, Rishi Nath, "A crank-based
   approach to the theory of 3-core partitions", arXiv:2101.01512,
   https://arxiv.org/abs/2101.01512, DOI: https://doi.org/10.1090/proc/15748. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2101_01512.ThreeCoreParam

import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Pointed Abacus Examples, Self-Conjugate $3$-Cores, and the Dihedral Group $\langle R, S \rangle$

Formalizes the worked parameterization of $x^2 + 3y^2 = 448$ (including the Frobenius symbols and
pointed $3$-abacus bead configurations of $(5, 3, 1)$ and $(3, 2, 2, 1, 1)$), the conjugation
involution $\mathrm{conj}$ and reflection matrix $S \in \mathcal{O}_2(D)$, the characterization and
quadratic shift invariance of self-conjugate $3$-core partitions, and the dihedral isomorphism
$D_6 \simeq \langle R, S \rangle$ of order $12$ under standard Lean axioms:

1. **Worked parameterization at $n = 9, 37$ and $k = 448$**: `diagramFiveThreeOne` and
   `diagramThreeTwoTwoOneOne`, their Frobenius sets $(2, 0 \mid 1, 4)$ and $(4, 1 \mid 0, 2)$,
   complete slot-by-slot pointed $3$-abacus bead classifications on runners $0, 1, 2$,
   `charVecSet_nine_eq`, `charVecSet_thirtySeven_eq`, `thetaRaw` evaluations at $(-4, 1)$ and
   $(4, -3)$, and the exact $12$-element set `intSolFinset_fourHundredFortyEight_eq`.
2. **Conjugation involution and reflection matrix $S$**: `conjSol`, `conjSol_mem_intSolSet`,
   `conjSol_thetaRaw`, compatibility with `Nat.Partition.conjugate`, `sMat`,
   `sMat_mem_orthogonalGroupOf_dMat`, `sElem`, and the $1$-eigenspace theorem
   `sMat_mulVec_eq_self_iff` ($u = v$).
3. **Self-conjugate $3$-core partitions and dihedral symmetry**: `selfConjThreeCores`,
   `selfConjThreeCoreCount` ($\mathrm{asc}_3(n)$), `selfConjThreeCoresEquivSqModThree`,
   `subsingleton_selfConjThreeCores`, `selfConjThreeCoreCount_le_one`, divisibility `3 ∣ k ^ 2 - 1`
   when `¬ 3 ∣ k`, the quadratic-shift bijections `selfConjThreeCoresEquivQuad` and
   `selfConjThreeCoresEquivQuadInt`, the Baruah–Nath identity `selfConjThreeCoreCount_quad_eq`, and
   `dihedralEquivClosureRS : DihedralGroup 6 ≃* Subgroup.closure {rElem, sElem}` of cardinality
   `12`.

## Main declarations

- `diagramFiveThreeOne`, `diagramThreeTwoTwoOneOne`, `frobenius_diagramFiveThreeOne`,
  `frobenius_diagramThreeTwoTwoOneOne`, `abacus_diagramFiveThreeOne`,
  `abacus_diagramThreeTwoTwoOneOne`, `charVecSet_nine_eq`, `charVecSet_thirtySeven_eq`,
  `intSolFinset_fourHundredFortyEight_eq`.
- `conjSol`, `conjSol_mem_intSolSet`, `conjSol_thetaRaw`,
  `conjSol_thetaMap_threeCoreEquivCharVec`, `sMat`, `sElem`, `sMat_mulVec_eq_self_iff`.
- `selfConjThreeCores`, `selfConjThreeCoreCount`, `selfConjThreeCoresEquivSqModThree`,
  `subsingleton_selfConjThreeCores`, `selfConjThreeCoreCount_le_one`,
  `three_dvd_sq_sub_one_of_not_dvd`, `selfConjThreeCoresEquivQuad`,
  `selfConjThreeCoreCount_quad_eq`, `selfConjThreeCoresEquivQuadInt`,
  `selfConjThreeCoreCount_quad_int_eq`.
- `dihedralEquivClosureRS`, `natCard_closureRS`.

## Source correspondence

- `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`):
  - Example 3.5 (lines 846–985, including the two TikZ pointed $3$-abacus diagrams on lines
    861–970): `diagramFiveThreeOne`, `diagramThreeTwoTwoOneOne`, `frobenius_diagramFiveThreeOne`,
    `frobenius_diagramThreeTwoTwoOneOne`, `abacus_diagramFiveThreeOne`,
    `abacus_diagramThreeTwoTwoOneOne`, `charVecSet_nine_eq`, `charVecSet_thirtySeven_eq`,
    `thetaRaw_neg_four_one`, `thetaRaw_four_neg_three`, `intSolFinset_fourHundredFortyEight_eq`.
  - Remark 3.6 (lines 987–1029): `conjSol_quad_identity`, `conjSol`, `conjSol_mem_intSolSet`,
    `conjSol_thetaRaw`, `conjSol_thetaMap_threeCoreEquivCharVec`, `sMat`, `sElem`,
    `sMat_mulVec_eq_self_iff`, `selfConjThreeCores`, `selfConjThreeCoreCount`,
    `selfConjThreeCoresEquivSqModThree`, `subsingleton_selfConjThreeCores`,
    `selfConjThreeCoresEquivQuad`, `selfConjThreeCoreCount_quad_eq`, `dihedralEquivClosureRS`,
    `natCard_closureRS`.

## Formalization Notes

- Note on Remark 3.6 (`3cores-brunat-nath.tex`, `arXiv:2101.01512v1`, line 995): the displayed
  norm-preservation check prints $\left(\frac{1}{2}(-u + 3v)\right)^2 + \left(\frac{1}{2}(u +
  v)\right)^2 = u^2 + 3v^2$, omitting the coefficient $3$ before $\left(\frac{1}{2}(u + v)\right)^2$
  (`conjSol_quad_identity`); the definition of $\mathrm{conj}$ and all subsequent conclusions in
  Remark 3.6 are unaffected.
-/

public section

namespace Papers.arxiv_2101_01512

open Matrix

/-! ### Worked parameterization at $n = 9, 37$ and $x^2 + 3y^2 = 448$ -/

/-- The $3$-core Young diagram $\lambda = (5, 3, 1)$ of size $9$. -/
def diagramFiveThreeOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
theorem diagramFiveThreeOne_def : diagramFiveThreeOne =
    YoungDiagram.ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := (rfl)

/-- The conjugate $3$-core Young diagram $\mu = (3, 2, 2, 1, 1)$ of size $9$. -/
def diagramThreeTwoTwoOneOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![3, 2, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
theorem diagramThreeTwoTwoOneOne_def : diagramThreeTwoTwoOneOne =
    YoungDiagram.ofRowLensFin ![3, 2, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := (rfl)

/-- `diagramFiveThreeOne` and `diagramThreeTwoTwoOneOne` are transposes of each other. -/
theorem diagramFiveThreeOne_transpose :
    diagramFiveThreeOne.transpose = diagramThreeTwoTwoOneOne := by
  rw [diagramFiveThreeOne_def, diagramThreeTwoTwoOneOne_def]
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofRowLensFin]
  by_cases hi : i < 5
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 5, j.1 = i := ⟨⟨i, hi⟩, rfl⟩
    rw [YoungDiagram.rowLen_ofRowLensFin _ _ j]
    fin_cases j <;> decide
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    fin_cases k <;> dsimp <;> omega

/-- Frobenius leg and arm sets of `(5, 3, 1)`: $\mathfrak{F}(\lambda) = (2, 0 \mid 1, 4)$. -/
theorem frobenius_diagramFiveThreeOne :
    diagramFiveThreeOne.frobeniusBot = {2, 0} ∧ diagramFiveThreeOne.frobeniusTop = {1, 4} := by
  rw [diagramFiveThreeOne_def]
  let μ := YoungDiagram.ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hdur : μ.durfee = 2 := by
    have hlt : 1 < μ.durfee :=
      YoungDiagram.lt_durfee_iff.mpr
        ((YoungDiagram.mem_ofRowLensFin_iff _ _).mpr ⟨by decide, by decide⟩)
    have hnot : ¬ 2 < μ.durfee := fun h ↦ by
      obtain ⟨h2lt, h2⟩ :=
        (YoungDiagram.mem_ofRowLensFin_iff _ _).mp (YoungDiagram.lt_durfee_iff.mp h)
      rw [show (⟨2, h2lt⟩ : Fin 3) = 2 from rfl] at h2
      exact absurd h2 (by decide)
    omega
  refine ⟨?_, ?_⟩
  · rw [YoungDiagram.frobeniusBot_def, hdur, show Finset.range 2 = {0, 1} by decide]
    simp only [Finset.image_insert, Finset.image_singleton,
      YoungDiagram.frobeniusLeg_eq_colLen_sub]
    rw [YoungDiagram.colLen_ofRowLensFin, YoungDiagram.colLen_ofRowLensFin]; decide
  · rw [YoungDiagram.frobeniusTop_def, hdur, show Finset.range 2 = {0, 1} by decide]
    simp only [Finset.image_insert, Finset.image_singleton,
      YoungDiagram.frobeniusArm_eq_rowLen_sub]
    rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩,
      YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide

/-- Frobenius leg and arm sets of `(3, 2, 2, 1, 1)`: $\mathfrak{F}(\mu) = (4, 1 \mid 0, 2)$. -/
theorem frobenius_diagramThreeTwoTwoOneOne :
    diagramThreeTwoTwoOneOne.frobeniusBot = {4, 1} ∧
      diagramThreeTwoTwoOneOne.frobeniusTop = {0, 2} := by
  rw [← diagramFiveThreeOne_transpose, YoungDiagram.frobeniusBot_transpose,
    YoungDiagram.frobeniusTop_transpose, frobenius_diagramFiveThreeOne.1,
    frobenius_diagramFiveThreeOne.2]
  exact ⟨by decide, by decide⟩

/-- Pointed $3$-abacus bead configuration and characteristic vector `(-1, 2, -1)` of
`diagramFiveThreeOne` (`(5, 3, 1)`). -/
theorem abacus_diagramFiveThreeOne :
    (∀ q : ℕ, ¬ hasBlackBeadOverFence diagramFiveThreeOne 0 q) ∧
    (∀ q : ℕ, hasWhiteBeadUnderFence diagramFiveThreeOne 0 q ↔ q = 0) ∧
    (∀ q : ℕ, hasBlackBeadOverFence diagramFiveThreeOne 1 q ↔ q = 0 ∨ q = 1) ∧
    (∀ q : ℕ, ¬ hasWhiteBeadUnderFence diagramFiveThreeOne 1 q) ∧
    (∀ q : ℕ, ¬ hasBlackBeadOverFence diagramFiveThreeOne 2 q) ∧
    (∀ q : ℕ, hasWhiteBeadUnderFence diagramFiveThreeOne 2 q ↔ q = 0) ∧
    diagramFiveThreeOne.pCoreVec 3 = ![-1, 2, -1] := by
  obtain ⟨hbot, htop⟩ := frobenius_diagramFiveThreeOne
  refine ⟨fun q ↦ by simp [hasBlackBeadOverFence_iff, htop]; omega,
    fun q ↦ by simp [hasWhiteBeadUnderFence_iff, hbot],
    fun q ↦ by simp [hasBlackBeadOverFence_iff, htop],
    fun q ↦ by simp [hasWhiteBeadUnderFence_iff, hbot],
    fun q ↦ by simp [hasBlackBeadOverFence_iff, htop]; omega,
    fun q ↦ by simp [hasWhiteBeadUnderFence_iff, hbot]; omega, ?_⟩
  rw [diagramFiveThreeOne_def]; exact YoungDiagram.pCoreVec_fiveThreeOne_three

/-- Pointed $3$-abacus bead configuration and characteristic vector `(1, -2, 1)` of
`diagramThreeTwoTwoOneOne` (`(3, 2, 2, 1, 1)`). -/
theorem abacus_diagramThreeTwoTwoOneOne :
    (∀ q : ℕ, hasBlackBeadOverFence diagramThreeTwoTwoOneOne 0 q ↔ q = 0) ∧
    (∀ q : ℕ, ¬ hasWhiteBeadUnderFence diagramThreeTwoTwoOneOne 0 q) ∧
    (∀ q : ℕ, ¬ hasBlackBeadOverFence diagramThreeTwoTwoOneOne 1 q) ∧
    (∀ q : ℕ, hasWhiteBeadUnderFence diagramThreeTwoTwoOneOne 1 q ↔ q = 0 ∨ q = 1) ∧
    (∀ q : ℕ, hasBlackBeadOverFence diagramThreeTwoTwoOneOne 2 q ↔ q = 0) ∧
    (∀ q : ℕ, ¬ hasWhiteBeadUnderFence diagramThreeTwoTwoOneOne 2 q) ∧
    diagramThreeTwoTwoOneOne.pCoreVec 3 = ![1, -2, 1] := by
  obtain ⟨hbot, htop⟩ := frobenius_diagramThreeTwoTwoOneOne
  refine ⟨fun q ↦ by simp [hasBlackBeadOverFence_iff, htop]; omega,
    fun q ↦ by simp [hasWhiteBeadUnderFence_iff, hbot]; omega,
    fun q ↦ by simp [hasBlackBeadOverFence_iff, htop],
    fun q ↦ by simp [hasWhiteBeadUnderFence_iff, hbot]; omega,
    fun q ↦ by simp [hasBlackBeadOverFence_iff, htop],
    fun q ↦ by simp [hasWhiteBeadUnderFence_iff, hbot]; omega, ?_⟩
  rw [diagramThreeTwoTwoOneOne_def]; exact YoungDiagram.pCoreVec_threeTwoTwoOneOne_three.2

private theorem charVecSet_box_bounds {n : ℕ} {x y : ℤ} (hxy : (x, y) ∈ charVecSet n)
    {B : ℤ} (hB0 : 0 ≤ B) (hB : 12 * (n : ℤ) + 4 ≤ B ^ 2) :
    3 * (3 * y + 1) ^ 2 ≤ B ^ 2 ∧ (6 * x + 3 * y + 1) ^ 2 ≤ B ^ 2 := by
  have hid := theta_quad_identity x y
  rw [mem_charVecSet_iff.1 hxy] at hid
  have _ := hB0
  exact ⟨by nlinarith [sq_nonneg (6 * x + 3 * y + 1)], by nlinarith [sq_nonneg (3 * y + 1)]⟩

/-- Exact characteristic vector set at `n = 9`: `charVecSet 9 = {(2, -1), (-2, 1)}`. -/
theorem charVecSet_nine_eq : charVecSet 9 = {(2, -1), (-2, 1)} := by
  have hfin : ((Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 2).filter
      (fun xy : ℤ × ℤ ↦ 3 * xy.1 ^ 2 + 3 * xy.1 * xy.2 + 3 * xy.2 ^ 2 + xy.1 + 2 * xy.2 == 9)) =
      {(2, -1), (-2, 1)} := by decide
  ext ⟨x, y⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hxy
    obtain ⟨hy2, hx2⟩ := charVecSet_box_bounds hxy (B := 11) (by norm_num) (by norm_num)
    have hy_abs : |3 * y + 1| ≤ 7 :=
      (sq_le_sq.1 (by linarith : (3 * y + 1) ^ 2 ≤ 7 ^ 2)).trans (by norm_num)
    have hx_abs : |6 * x + 3 * y + 1| ≤ 11 := (sq_le_sq.1 hx2).trans (by norm_num)
    rw [abs_le] at hy_abs hx_abs
    have hmem : (x, y) ∈ (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 2).filter
        (fun xy : ℤ × ℤ ↦
          3 * xy.1 ^ 2 + 3 * xy.1 * xy.2 + 3 * xy.2 ^ 2 + xy.1 + 2 * xy.2 == 9) := by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, beq_iff_eq]
      exact ⟨⟨by omega, by omega⟩, mem_charVecSet_iff.1 hxy⟩
    rw [hfin] at hmem
    simpa using hmem
  · rintro (h | h) <;> rw [h, mem_charVecSet_iff] <;> norm_num

/-- Exact characteristic vector set at `n = 37`: `charVecSet 37 = {(-4, 1), (4, -3)}`. -/
theorem charVecSet_thirtySeven_eq : charVecSet 37 = {(-4, 1), (4, -3)} := by
  have hfin : ((Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 4).filter
      (fun xy : ℤ × ℤ ↦
        3 * xy.1 ^ 2 + 3 * xy.1 * xy.2 + 3 * xy.2 ^ 2 + xy.1 + 2 * xy.2 == 37)) =
      {(-4, 1), (4, -3)} := by decide
  ext ⟨x, y⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hxy
    obtain ⟨hy2, hx2⟩ := charVecSet_box_bounds hxy (B := 22) (by norm_num) (by norm_num)
    have hy_abs : |3 * y + 1| ≤ 13 :=
      (sq_le_sq.1 (by linarith : (3 * y + 1) ^ 2 ≤ 13 ^ 2)).trans (by norm_num)
    have hx_abs : |6 * x + 3 * y + 1| ≤ 22 := (sq_le_sq.1 hx2).trans (by norm_num)
    rw [abs_le] at hy_abs hx_abs
    have hmem : (x, y) ∈ (Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 4).filter
        (fun xy : ℤ × ℤ ↦
          3 * xy.1 ^ 2 + 3 * xy.1 * xy.2 + 3 * xy.2 ^ 2 + xy.1 + 2 * xy.2 == 37) := by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, beq_iff_eq]
      exact ⟨⟨by omega, by omega⟩, mem_charVecSet_iff.1 hxy⟩
    rw [hfin] at hmem
    simpa using hmem
  · rintro (h | h) <;> rw [h, mem_charVecSet_iff] <;> norm_num

/-- Evaluation `thetaRaw (-4, 1) = (-20, 4)`. -/
theorem thetaRaw_neg_four_one : thetaRaw (-4, 1) = (-20, 4) := by rw [thetaRaw_def]; norm_num

/-- Evaluation `thetaRaw (4, -3) = (16, -8)`. -/
theorem thetaRaw_four_neg_three : thetaRaw (4, -3) = (16, -8) := by rw [thetaRaw_def]; norm_num

/-- Complete $12$-element enumeration of `intSolFinset 448` ($448 = 12 \cdot 37 + 4$) derived from
`thm_main 37` and `charVecSet_thirtySeven_eq`. -/
theorem intSolFinset_fourHundredFortyEight_eq :
    intSolFinset 448 =
      {(-20, 4), (-16, -8), (4, -12), (20, -4), (16, 8), (-4, 12),
       (16, -8), (20, 4), (4, 12), (-16, 8), (-20, -4), (-4, -12)} := by
  ext uv
  have hmem : uv ∈ intSolFinset 448 ↔ uv ∈ intSolSet (12 * 37 + 4) := by
    rw [mem_intSolFinset_iff, mem_intSolSet_iff]
  rw [hmem, thm_main 37, charVecSet_thirtySeven_eq]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, Finset.mem_insert, Finset.mem_singleton]
  norm_num
  tauto

/-! ### Conjugation involution `conjSol` and reflection matrix $S \in \mathcal{O}_2(D)$ -/

/-- Exact rational quadratic identity for `conjSol` with the coefficient `3` on the second square:
`((-u + 3v) / 2)^2 + 3 * ((u + v) / 2)^2 = u^2 + 3v^2`. -/
theorem conjSol_quad_identity (u v : ℚ) :
    ((-u + 3 * v) / 2) ^ 2 + 3 * ((u + v) / 2) ^ 2 = u ^ 2 + 3 * v ^ 2 := by
  ring

/-- Integer conjugation involution `(u, v) ↦ ((-u + 3v) / 2, (u + v) / 2)`. -/
def conjSol (p : ℤ × ℤ) : ℤ × ℤ := ((-p.1 + 3 * p.2) / 2, (p.1 + p.2) / 2)
theorem conjSol_def (p : ℤ × ℤ) : conjSol p = ((-p.1 + 3 * p.2) / 2, (p.1 + p.2) / 2) := (rfl)
@[simp, grind =] theorem fst_conjSol (p : ℤ × ℤ) : (conjSol p).1 = (-p.1 + 3 * p.2) / 2 := (rfl)
@[simp, grind =] theorem snd_conjSol (p : ℤ × ℤ) : (conjSol p).2 = (p.1 + p.2) / 2 := (rfl)

private theorem two_dvd_neg_add_three_mul {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    2 ∣ -p.1 + 3 * p.2 := by
  obtain ⟨t, ht⟩ := hpar; exact ⟨2 * p.2 - t, by linarith⟩

/-- For even `k`, `conjSol` maps `intSolSet k` into itself. -/
theorem conjSol_mem_intSolSet {k : ℕ} (heven : Even k) {p : ℤ × ℤ} (hp : p ∈ intSolSet k) :
    conjSol p ∈ intSolSet k := by
  have hpar := two_dvd_add_of_mem_intSolSet heven hp
  rw [mem_intSolSet_iff] at hp ⊢
  have h2a : 2 * (conjSol p).1 = -p.1 + 3 * p.2 :=
    Int.mul_ediv_cancel' (two_dvd_neg_add_three_mul hpar)
  have h2b : 2 * (conjSol p).2 = p.1 + p.2 := Int.mul_ediv_cancel' hpar
  have h4 : 4 * ((conjSol p).1 ^ 2 + 3 * (conjSol p).2 ^ 2) = 4 * (k : ℤ) := by
    calc 4 * ((conjSol p).1 ^ 2 + 3 * (conjSol p).2 ^ 2)
      _ = (2 * (conjSol p).1) ^ 2 + 3 * (2 * (conjSol p).2) ^ 2 := by ring
      _ = 4 * (p.1 ^ 2 + 3 * p.2 ^ 2) := by rw [h2a, h2b]; ring
      _ = 4 * (k : ℤ) := by rw [hp]
  omega

/-- `conjSol` intertwines `thetaRaw` with `(x, y) ↦ (-x, x + y)`. -/
theorem conjSol_thetaRaw (x y : ℤ) :
    conjSol (thetaRaw (x, y)) = thetaRaw (-x, x + y) := by
  rw [conjSol_def, fst_thetaRaw, snd_thetaRaw, thetaRaw_def]
  ext <;> dsimp only <;> omega

/-- Partition conjugation commutes with `thetaMap n ∘ threeCoreEquivCharVec n` via `conjSol`. -/
theorem conjSol_thetaMap_threeCoreEquivCharVec (n : ℕ) (π : threeCorePartitions n) :
    conjSol (thetaMap n (threeCoreEquivCharVec n π)).1 =
      (thetaMap n (threeCoreEquivCharVec n
        ⟨π.1.conjugate, mem_threeCorePartitions_iff.2
          (Nat.Partition.isCore_conjugate_iff.2 (mem_threeCorePartitions_iff.1 π.2))⟩)).1 := by
  rw [coe_thetaMap, coe_thetaMap, threeCoreEquivCharVec_conjugate, ← conjSol_thetaRaw]

/-- The reflection matrix $S = \frac{1}{2}\begin{pmatrix} -1 & 3 \\ 1 & 1 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{R})$. -/
noncomputable def sMat : GL (Fin 2) ℝ where
  val := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 / 2 | 0, 1 => 3 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
  inv := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 / 2 | 0, 1 => 3 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem sMat_def : (sMat : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -1 / 2 | 0, 1 => 3 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 := (rfl)
@[simp, grind =] theorem sMat_00 : (sMat : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 / 2 := (rfl)
@[simp, grind =] theorem sMat_01 : (sMat : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 3 / 2 := (rfl)
@[simp, grind =] theorem sMat_10 : (sMat : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 / 2 := (rfl)
@[simp, grind =] theorem sMat_11 : (sMat : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 / 2 := (rfl)

/-- `sMat` is an involution in `GL (Fin 2) ℝ`. -/
theorem sMat_mul_self : sMat * sMat = 1 := Units.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `sMat` belongs to `orthogonalGroupOf dMat`. -/
theorem sMat_mem_orthogonalGroupOf_dMat : sMat ∈ orthogonalGroupOf dMat := by
  rw [mem_orthogonalGroupOf_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `sMat` bundled as an element of `orthogonalGroupOf dMat`. -/
noncomputable def sElem : orthogonalGroupOf dMat := ⟨sMat, sMat_mem_orthogonalGroupOf_dMat⟩
theorem sElem_def : sElem = ⟨sMat, sMat_mem_orthogonalGroupOf_dMat⟩ := (rfl)
@[simp, grind =] theorem coe_sElem : (sElem : GL (Fin 2) ℝ) = sMat := (rfl)

/-- Whenever `2 ∣ p.1 + p.2`, the real cast of `conjSol p` equals left multiplication by `sMat`. -/
theorem intCast_conjSol_eq_mulVec {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    vecOfProd (((conjSol p).1 : ℝ), ((conjSol p).2 : ℝ)) =
      (sMat : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd ((p.1 : ℝ), (p.2 : ℝ)) := by
  have h2a : (2 : ℝ) * ((conjSol p).1 : ℝ) = -(p.1 : ℝ) + 3 * (p.2 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (two_dvd_neg_add_three_mul hpar)
  have h2b : (2 : ℝ) * ((conjSol p).2 : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' hpar
  refine funext fun i ↦ ?_
  match i with
  | 0 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecOfProd_zero, vecOfProd_one,
      sMat_00, sMat_01]
    linarith
  | 1 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecOfProd_zero, vecOfProd_one,
      sMat_10, sMat_11]
    linarith

/-- The $1$-eigenspace of `sMat` in `ℝ²` is the diagonal line `v 0 = v 1`. -/
theorem sMat_mulVec_eq_self_iff (v : Fin 2 → ℝ) :
    (sMat : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v ↔ v 0 = v 1 := by
  constructor
  · intro hv
    have h0 := congrFun hv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sMat_00, sMat_01] at h0
    linarith
  · intro hv
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv] <;> linarith

/-- Whenever `2 ∣ p.1 + p.2`, `conjSol p = p` iff `p.1 = p.2`. -/
theorem conjSol_eq_self_iff {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    conjSol p = p ↔ p.1 = p.2 := by
  constructor
  · intro hp
    have hvec : (sMat : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd ((p.1 : ℝ), (p.2 : ℝ)) =
        vecOfProd ((p.1 : ℝ), (p.2 : ℝ)) := by
      rw [← intCast_conjSol_eq_mulVec hpar, hp]
    have h01 := (sMat_mulVec_eq_self_iff _).1 hvec
    simp only [vecOfProd_zero, vecOfProd_one] at h01
    exact_mod_cast h01
  · intro heq
    rw [conjSol_def, heq]
    ext <;> dsimp only <;> omega

/-! ### Self-conjugate $3$-cores, quadratic shifts, and $\langle R, S \rangle \simeq D_6$ -/

/-- The set of self-conjugate $3$-core partitions of $n$. -/
def selfConjThreeCores (n : ℕ) : Set (Nat.Partition n) := {π | π.IsCore 3 ∧ π.conjugate = π}
theorem selfConjThreeCores_def (n : ℕ) :
    selfConjThreeCores n = {π : Nat.Partition n | π.IsCore 3 ∧ π.conjugate = π} := (rfl)
@[simp, grind =] theorem mem_selfConjThreeCores_iff {n : ℕ} {π : Nat.Partition n} :
    π ∈ selfConjThreeCores n ↔ π.IsCore 3 ∧ π.conjugate = π := (Iff.rfl)

/-- Finiteness of `selfConjThreeCores n`. -/
scoped instance instFiniteSelfConjThreeCores (n : ℕ) : Finite (selfConjThreeCores n) :=
  Subtype.finite

/-- The count $\mathrm{asc}_3(n)$ of self-conjugate $3$-core partitions of $n$. -/
noncomputable def selfConjThreeCoreCount (n : ℕ) : ℕ := Nat.card (selfConjThreeCores n)
theorem selfConjThreeCoreCount_def (n : ℕ) :
    selfConjThreeCoreCount n = Nat.card (selfConjThreeCores n) := (rfl)

private theorem conjugate_eq_self_iff_fst_eq_zero {n : ℕ} (π : threeCorePartitions n) :
    π.1.conjugate = π.1 ↔ (threeCoreEquivCharVec n π).1.1 = 0 := by
  have h1 := threeCoreEquivCharVec_conjugate n π
  constructor
  · intro hconj
    have heq : (⟨π.1.conjugate, mem_threeCorePartitions_iff.2
        (Nat.Partition.isCore_conjugate_iff.2 (mem_threeCorePartitions_iff.1 π.2))⟩ :
        threeCorePartitions n) = π := Subtype.ext hconj
    rw [heq] at h1
    have := congrArg Prod.fst h1; dsimp only at this; omega
  · intro hx0
    have h2 : threeCoreEquivCharVec n ⟨π.1.conjugate, mem_threeCorePartitions_iff.2
        (Nat.Partition.isCore_conjugate_iff.2 (mem_threeCorePartitions_iff.1 π.2))⟩ =
        threeCoreEquivCharVec n π :=
      Subtype.ext (Prod.ext (by rw [h1, hx0]; norm_num) (by rw [h1, hx0]; norm_num))
    exact congrArg Subtype.val ((threeCoreEquivCharVec n).injective h2)

private def charVecZeroEquivSqModThree (n : ℕ) :
    {xy : charVecSet n // xy.1.1 = 0} ≃
      {u : ℤ // u ≡ 1 [ZMOD 3] ∧ u ^ 2 = 3 * (n : ℤ) + 1} where
  toFun xy := ⟨3 * xy.1.1.2 + 1, Int.modEq_iff_dvd.2 ⟨-xy.1.1.2, by ring⟩, by
    have h := mem_charVecSet_iff.1 xy.1.2
    rw [xy.2] at h; linarith⟩
  invFun u := ⟨⟨(0, (u.1 - 1) / 3), by
    obtain ⟨s, hs⟩ := u.2.1.symm.dvd
    have hy : u.1 = 3 * ((u.1 - 1) / 3) + 1 := by omega
    rw [mem_charVecSet_iff]
    have : (3 * ((u.1 - 1) / 3) + 1) ^ 2 = 3 * (n : ℤ) + 1 := hy ▸ u.2.2
    linarith⟩, rfl⟩
  left_inv xy := Subtype.ext <| Subtype.ext <| Prod.ext xy.2.symm (by dsimp only; omega)
  right_inv u := Subtype.ext <| by
    obtain ⟨s, hs⟩ := u.2.1.symm.dvd; dsimp only; omega

/-- Bijection between self-conjugate $3$-core partitions of $n$ and integers $u \equiv 1 \pmod 3$
with $u^2 = 3n + 1$. -/
noncomputable def selfConjThreeCoresEquivSqModThree (n : ℕ) :
    selfConjThreeCores n ≃ {u : ℤ // u ≡ 1 [ZMOD 3] ∧ u ^ 2 = 3 * (n : ℤ) + 1} :=
  (Equiv.subtypeEquivRight fun _ ↦
      mem_selfConjThreeCores_iff.trans (and_congr_left' mem_threeCorePartitions_iff.symm)).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun π : Nat.Partition n ↦ π ∈ threeCorePartitions n)
      (fun π ↦ π.conjugate = π)).symm.trans <|
      ((Equiv.subtypeEquivRight fun π : threeCorePartitions n ↦
        conjugate_eq_self_iff_fst_eq_zero π).trans
        ((threeCoreEquivCharVec n).subtypeEquiv fun _ ↦ Iff.rfl)).trans
        (charVecZeroEquivSqModThree n)

@[simp, grind =] theorem coe_selfConjThreeCoresEquivSqModThree_apply (n : ℕ)
    (π : selfConjThreeCores n) :
    (selfConjThreeCoresEquivSqModThree n π : ℤ) =
      3 * (threeCoreEquivCharVec n
        ⟨π.1, mem_threeCorePartitions_iff.2 (mem_selfConjThreeCores_iff.1 π.2).1⟩).1.2 + 1 := by
  simp [selfConjThreeCoresEquivSqModThree, charVecZeroEquivSqModThree,
    Equiv.subtypeSubtypeEquivSubtypeInter]

/-- Image of self-conjugate $3$-cores of $n$ under `thetaMap n ∘ threeCoreEquivCharVec n` equals
the diagonal solutions `(u, u) ∈ intSolSet (12 * n + 4)` in `repSet n` (the $1$-eigenspace of
`sMat` intersected with `repSet n`). -/
theorem image_thetaMap_selfConjThreeCores (n : ℕ) :
    (fun π : selfConjThreeCores n ↦
        (thetaMap n (threeCoreEquivCharVec n
          ⟨π.1, mem_threeCorePartitions_iff.2 (mem_selfConjThreeCores_iff.1 π.2).1⟩)).1) ''
      Set.univ =
    {uv : ℤ × ℤ | uv.1 = uv.2 ∧ uv.1 ≡ 1 [ZMOD 3] ∧ uv.1 ^ 2 = 3 * (n : ℤ) + 1} := by
  have htheta_eq : ∀ π : selfConjThreeCores n,
      (thetaMap n (threeCoreEquivCharVec n
        ⟨π.1, mem_threeCorePartitions_iff.2 (mem_selfConjThreeCores_iff.1 π.2).1⟩)).1 =
      ((selfConjThreeCoresEquivSqModThree n π).1, (selfConjThreeCoresEquivSqModThree n π).1) := by
    intro π
    let π' : threeCorePartitions n :=
      ⟨π.1, mem_threeCorePartitions_iff.2 (mem_selfConjThreeCores_iff.1 π.2).1⟩
    have hx0 : (threeCoreEquivCharVec n π').1.1 = 0 :=
      (conjugate_eq_self_iff_fst_eq_zero π').1 (mem_selfConjThreeCores_iff.1 π.2).2
    rw [coe_thetaMap, thetaRaw_def, hx0, coe_selfConjThreeCoresEquivSqModThree_apply]
    exact Prod.ext (by ring) rfl
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, htheta_eq, Prod.mk.injEq]
  refine ⟨fun ⟨π, hu, hv⟩ ↦ ⟨hu.symm.trans hv, hu ▸ (selfConjThreeCoresEquivSqModThree n π).2.1,
    hu ▸ (selfConjThreeCoresEquivSqModThree n π).2.2⟩, fun ⟨huv, hu1, hu2⟩ ↦ ?_⟩
  refine ⟨(selfConjThreeCoresEquivSqModThree n).symm ⟨u, hu1, hu2⟩, ?_⟩
  have happ := congrArg Subtype.val
    ((selfConjThreeCoresEquivSqModThree n).apply_symm_apply ⟨u, hu1, hu2⟩)
  exact ⟨happ, happ.trans huv⟩

/-- Every nonnegative integer `n` has at most one self-conjugate $3$-core partition. -/
theorem subsingleton_selfConjThreeCores (n : ℕ) : Subsingleton (selfConjThreeCores n) := by
  have _ : Subsingleton {u : ℤ // u ≡ 1 [ZMOD 3] ∧ u ^ 2 = 3 * (n : ℤ) + 1} := ⟨by
    rintro ⟨u₁, hu₁_mod, hu₁_sq⟩ ⟨u₂, hu₂_mod, hu₂_sq⟩
    refine Subtype.ext ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hu₁_sq.trans hu₂_sq.symm) with h | h
    · exact h
    · exfalso; subst h
      exact absurd (hu₁_mod.symm.trans hu₂_mod.neg) (by decide)⟩
  exact (selfConjThreeCoresEquivSqModThree n).injective.subsingleton

/-- Scoped `Subsingleton` instance on `selfConjThreeCores n`. -/
scoped instance instSubsingletonSelfConjThreeCores (n : ℕ) :
    Subsingleton (selfConjThreeCores n) :=
  subsingleton_selfConjThreeCores n

/-- For every `n : ℕ`, `selfConjThreeCoreCount n ≤ 1`. -/
theorem selfConjThreeCoreCount_le_one (n : ℕ) : selfConjThreeCoreCount n ≤ 1 := by
  classical
  rw [selfConjThreeCoreCount_def, Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.2 (subsingleton_selfConjThreeCores n)

/-- Whenever `¬ 3 ∣ k` in `ℕ`, `3` divides `k ^ 2 - 1` (and `1 ≤ k ^ 2`). -/
theorem three_dvd_sq_sub_one_of_not_dvd {k : ℕ} (hk : ¬ 3 ∣ k) : 3 ∣ k ^ 2 - 1 := by
  have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
  obtain ⟨q, hq⟩ : ∃ q, k = 3 * q + k % 3 := ⟨k / 3, (Nat.div_add_mod k 3).symm⟩
  rcases hmod with hm | hm <;> rw [hm] at hq
  · exact ⟨3 * q ^ 2 + 2 * q, by rw [hq]; ring_nf; omega⟩
  · exact ⟨3 * q ^ 2 + 4 * q + 1, by rw [hq]; ring_nf; omega⟩

/-- Whenever `¬ (3 : ℤ) ∣ k` in `ℤ`, `3` divides `k ^ 2 - 1`. -/
theorem int_three_dvd_sq_sub_one_of_not_dvd {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) :
    (3 : ℤ) ∣ k ^ 2 - 1 := by
  have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hq : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
  rcases hmod with hm | hm <;> rw [hm] at hq
  · exact ⟨3 * (k / 3) ^ 2 + 2 * (k / 3), by linear_combination (k + 3 * (k / 3) + 1) * hq⟩
  · exact ⟨3 * (k / 3) ^ 2 + 4 * (k / 3) + 1,
      by linear_combination (k + 3 * (k / 3) + 2) * hq⟩

private theorem nat_dvd_of_sq_dvd_sq {k m : ℕ} (hk : k ≠ 0) (hdvd : k ^ 2 ∣ m ^ 2) : k ∣ m := by
  set g := Nat.gcd k m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hk)
  set a := k / g; set b := m / g
  have hka : k = a * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left k m)).symm
  have hmb : m = b * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right k m)).symm
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have ha2b2 : a ^ 2 ∣ b ^ 2 := by
    rw [hka, hmb, mul_pow, mul_pow] at hdvd
    exact (Nat.mul_dvd_mul_iff_right (pow_pos hg 2)).1 hdvd
  have ha1 : a ^ 2 = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow 2 2) dvd_rfl ha2b2
  have ha_eq : a = 1 := by nlinarith
  rw [hka, ha_eq, one_mul]; exact Nat.gcd_dvd_right k m

private noncomputable def sqModThreeEquivQuad {k : ℕ} (hk : ¬ 3 ∣ k) (n : ℕ) :
    {u : ℤ // u ≡ 1 [ZMOD 3] ∧ u ^ 2 = 3 * (n : ℤ) + 1} ≃
      {w : ℤ // w ≡ 1 [ZMOD 3] ∧
        w ^ 2 = 3 * ((k ^ 2 * n + (k ^ 2 - 1) / 3 : ℕ) : ℤ) + 1} := by
  have hk0 : k ≠ 0 := fun h0 ↦ hk ⟨0, by omega⟩
  have hdvd3 : 3 ∣ k ^ 2 - 1 := three_dvd_sq_sub_one_of_not_dvd hk
  have hquad_id : 3 * ((k ^ 2 * n + (k ^ 2 - 1) / 3 : ℕ) : ℤ) + 1 =
      (k : ℤ) ^ 2 * (3 * (n : ℤ) + 1) := by
    have h3 : 3 * ((k ^ 2 - 1) / 3) = k ^ 2 - 1 := Nat.mul_div_cancel' hdvd3
    have h1 : 1 ≤ k ^ 2 := by have := Nat.pos_of_ne_zero hk0; nlinarith
    have hnat : 3 * (k ^ 2 * n + (k ^ 2 - 1) / 3) + 1 = k ^ 2 * (3 * n + 1) := by
      calc 3 * (k ^ 2 * n + (k ^ 2 - 1) / 3) + 1
        _ = 3 * (k ^ 2 * n) + 3 * ((k ^ 2 - 1) / 3) + 1 := by ring
        _ = 3 * (k ^ 2 * n) + ((k ^ 2 - 1) + 1) := by rw [h3, add_assoc]
        _ = k ^ 2 * (3 * n + 1) := by rw [Nat.sub_add_cancel h1]; ring
    exact_mod_cast hnat
  let ε : ℤ := if k % 3 = 1 then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have hεk : ε * (k : ℤ) ≡ 1 [ZMOD 3] := by
    dsimp only [ε]
    obtain ⟨q, hq⟩ : ∃ q, k = 3 * q + k % 3 := ⟨k / 3, (Nat.div_add_mod k 3).symm⟩
    split_ifs with hm
    · rw [hm] at hq; exact Int.modEq_iff_dvd.2 ⟨-(q : ℤ), by push_cast [hq]; ring⟩
    · have hm2 : k % 3 = 2 := by omega
      rw [hm2] at hq; exact Int.modEq_iff_dvd.2 ⟨(q : ℤ) + 1, by push_cast [hq]; ring⟩
  have hw_eq : ∀ w : {w : ℤ // w ≡ 1 [ZMOD 3] ∧
      w ^ 2 = 3 * ((k ^ 2 * n + (k ^ 2 - 1) / 3 : ℕ) : ℤ) + 1},
      (k : ℤ) * (w.1 / (k : ℤ)) = w.1 := fun w ↦ by
    refine Int.mul_ediv_cancel' (Int.natCast_dvd.2 (nat_dvd_of_sq_dvd_sq hk0 ⟨3 * n + 1, ?_⟩))
    have hsq_int : (w.1.natAbs : ℤ) ^ 2 = (k : ℤ) ^ 2 * (3 * (n : ℤ) + 1) := by
      rw [Int.natAbs_sq, w.2.2, hquad_id]
    exact_mod_cast hsq_int
  refine
    { toFun := fun u ↦ ⟨ε * (k : ℤ) * u.1, by simpa [one_mul] using hεk.mul u.2.1, ?_⟩
      invFun := fun w ↦ ⟨ε * (w.1 / (k : ℤ)), ?_, ?_⟩
      left_inv := fun u ↦ Subtype.ext ?_
      right_inv := fun w ↦ Subtype.ext ?_ }
  · calc (ε * (k : ℤ) * u.1) ^ 2 = ε ^ 2 * (k : ℤ) ^ 2 * u.1 ^ 2 := by ring
      _ = (k : ℤ) ^ 2 * (3 * (n : ℤ) + 1) := by rw [hε_sq, one_mul, u.2.2]
      _ = 3 * ((k ^ 2 * n + (k ^ 2 - 1) / 3 : ℕ) : ℤ) + 1 := hquad_id.symm
  · have hmod1 : (ε * (k : ℤ)) * (ε * (w.1 / (k : ℤ))) ≡ 1 [ZMOD 3] := by
      have hprod : (ε * (k : ℤ)) * (ε * (w.1 / (k : ℤ))) =
          ε ^ 2 * ((k : ℤ) * (w.1 / (k : ℤ))) := by ring
      rw [hprod, hε_sq, one_mul, hw_eq w]; exact w.2.1
    have hmod2 := hεk.mul_right (ε * (w.1 / (k : ℤ)))
    rw [one_mul] at hmod2
    exact hmod2.symm.trans hmod1
  · apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 hk0))
    calc (k : ℤ) ^ 2 * (ε * (w.1 / (k : ℤ))) ^ 2
      _ = ε ^ 2 * ((k : ℤ) * (w.1 / (k : ℤ))) ^ 2 := by ring
      _ = w.1 ^ 2 := by rw [hε_sq, one_mul, hw_eq w]
      _ = (k : ℤ) ^ 2 * (3 * (n : ℤ) + 1) := by rw [w.2.2, hquad_id]
  · dsimp only
    rw [show ε * (k : ℤ) * u.1 = (k : ℤ) * (ε * u.1) by ring,
      Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.2 hk0)]
    calc ε * (ε * u.1) = ε ^ 2 * u.1 := by ring
      _ = u.1 := by rw [hε_sq, one_mul]
  · dsimp only
    calc ε * (k : ℤ) * (ε * (w.1 / (k : ℤ)))
      _ = ε ^ 2 * ((k : ℤ) * (w.1 / (k : ℤ))) := by ring
      _ = w.1 := by rw [hε_sq, one_mul, hw_eq w]

/-- Explicit bijection between self-conjugate $3$-core partitions of `n` and self-conjugate
$3$-core partitions of `k ^ 2 * n + (k ^ 2 - 1) / 3` whenever `¬ 3 ∣ k`. -/
noncomputable def selfConjThreeCoresEquivQuad {k : ℕ} (hk : ¬ 3 ∣ k) (n : ℕ) :
    selfConjThreeCores n ≃ selfConjThreeCores (k ^ 2 * n + (k ^ 2 - 1) / 3) :=
  (selfConjThreeCoresEquivSqModThree n).trans <|
    (sqModThreeEquivQuad hk n).trans
      (selfConjThreeCoresEquivSqModThree (k ^ 2 * n + (k ^ 2 - 1) / 3)).symm

/-- Baruah–Nath quadratic shift identity: for every `k : ℕ` with `¬ 3 ∣ k` and every `n : ℕ`,
`selfConjThreeCoreCount n = selfConjThreeCoreCount (k ^ 2 * n + (k ^ 2 - 1) / 3)`. -/
theorem selfConjThreeCoreCount_quad_eq {k : ℕ} (hk : ¬ 3 ∣ k) (n : ℕ) :
    selfConjThreeCoreCount n = selfConjThreeCoreCount (k ^ 2 * n + (k ^ 2 - 1) / 3) := by
  rw [selfConjThreeCoreCount_def, selfConjThreeCoreCount_def]
  exact Nat.card_congr (selfConjThreeCoresEquivQuad hk n)

/-- Integer-parameter form of `selfConjThreeCoresEquivQuad` for any `k : ℤ` with `¬ (3 : ℤ) ∣ k`
(where `k.natAbs ^ 2 * n + (k.natAbs ^ 2 - 1) / 3` equals `k ^ 2 * n + (k ^ 2 - 1) / 3` in `ℤ`). -/
noncomputable def selfConjThreeCoresEquivQuadInt {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) (n : ℕ) :
    selfConjThreeCores n ≃
      selfConjThreeCores (k.natAbs ^ 2 * n + (k.natAbs ^ 2 - 1) / 3) :=
  selfConjThreeCoresEquivQuad (fun hdvd ↦ hk (Int.natCast_dvd.2 hdvd)) n

/-- Integer-parameter form of `selfConjThreeCoreCount_quad_eq` for any `k : ℤ` with
`¬ (3 : ℤ) ∣ k`, together with the exact cast identity in `ℤ`. -/
theorem selfConjThreeCoreCount_quad_int_eq {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) (n : ℕ) :
    ((k.natAbs ^ 2 * n + (k.natAbs ^ 2 - 1) / 3 : ℕ) : ℤ) =
      k ^ 2 * (n : ℤ) + (k ^ 2 - 1) / 3 ∧
    selfConjThreeCoreCount n =
      selfConjThreeCoreCount (k.natAbs ^ 2 * n + (k.natAbs ^ 2 - 1) / 3) := by
  have hk_nat : ¬ 3 ∣ k.natAbs := fun hdvd ↦ hk (Int.natCast_dvd.2 hdvd)
  have hk0 : k.natAbs ≠ 0 := fun h0 ↦ hk_nat ⟨0, by omega⟩
  have h1le : 1 ≤ k.natAbs ^ 2 := by have := Nat.pos_of_ne_zero hk0; nlinarith
  have hdvd3 := three_dvd_sq_sub_one_of_not_dvd hk_nat
  refine ⟨?_, selfConjThreeCoreCount_quad_eq hk_nat n⟩
  have h3_int := Int.mul_ediv_cancel' (int_three_dvd_sq_sub_one_of_not_dvd hk)
  have h3_nat : (3 : ℤ) * (((k.natAbs ^ 2 - 1) / 3 : ℕ) : ℤ) = k ^ 2 - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.mul_div_cancel' hdvd3)
    rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_pow, Int.natAbs_sq] at h
    exact h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]
  linarith

/-- Concrete non-vacuity witness at `n = 1` and `n = 5` (`k = 2`): both admit a unique
self-conjugate $3$-core partition (`selfConjThreeCoreCount 1 = 1` and
`selfConjThreeCoreCount 5 = 1`). -/
theorem selfConjThreeCoreCount_one_and_five :
    selfConjThreeCoreCount 1 = 1 ∧ selfConjThreeCoreCount 5 = 1 := by
  have h1 : selfConjThreeCoreCount 1 = 1 := by
    rw [selfConjThreeCoreCount_def]
    have _ : Inhabited (selfConjThreeCores 1) :=
      ⟨(selfConjThreeCoresEquivSqModThree 1).symm ⟨-2, by decide, by norm_num⟩⟩
    exact Nat.card_unique
  have h5 := selfConjThreeCoreCount_quad_eq (k := 2) (by decide) 1
  norm_num at h5
  exact ⟨h1, by omega⟩

/-! ### Dihedral group $\langle R, S \rangle \simeq D_6$ of order $12$ -/

private theorem srMat_mul_self : (sMat * rMat) * (sMat * rMat) = 1 := Units.ext <| by
  ext i j
  simp only [Units.val_mul, Units.val_one]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Multiplicative isomorphism between `DihedralGroup 6` and the subgroup
`Subgroup.closure {rElem, sElem} ≤ orthogonalGroupOf dMat` generated by `R` and `S`. -/
noncomputable def dihedralEquivClosureRS :
    DihedralGroup 6 ≃* Subgroup.closure ({rElem, sElem} : Set (orthogonalGroupOf dMat)) := by
  let G := Subgroup.closure ({rElem, sElem} : Set (orthogonalGroupOf dMat))
  have hr_mem : rElem ∈ G := Subgroup.subset_closure (by simp)
  have hs_mem : sElem ∈ G := Subgroup.subset_closure (by simp)
  let rG : G := ⟨rElem, hr_mem⟩
  let sG : G := ⟨sElem, hs_mem⟩
  let tG : G := sG * rG
  have hs_sq : sG * sG = 1 := Subtype.ext <| Subtype.ext sMat_mul_self
  have ht_sq : tG * tG = 1 := Subtype.ext <| Subtype.ext <| by
    simp only [tG, sG, rG, Subgroup.coe_mul, coe_sElem, coe_rElem, OneMemClass.coe_one]
    exact srMat_mul_self
  have hs_ne : sG ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun (congrArg (fun x : G ↦ (x.1.1 : Matrix (Fin 2) (Fin 2) ℝ)) h)
      0) 0
    simp only [sG, coe_sElem, sMat_00, OneMemClass.coe_one, Units.val_one, Matrix.one_apply_eq]
      at h00
    norm_num at h00
  have ht_ne : tG ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun (congrArg (fun x : G ↦ (x.1.1 : Matrix (Fin 2) (Fin 2) ℝ)) h)
      0) 1
    simp only [tG, sG, rG, Subgroup.coe_mul, coe_sElem, coe_rElem, Units.val_mul,
      Matrix.mul_apply, Fin.sum_univ_two, sMat_00, sMat_01, rMat_01, rMat_11,
      OneMemClass.coe_one, Units.val_one] at h01
    norm_num at h01
  have hst : sG * tG = rG := by
    dsimp only [tG]
    rw [← mul_assoc, hs_sq, one_mul]
  have hord : orderOf (sG * tG) = 6 := by
    rw [hst, ← orderOf_injective G.subtype Subtype.coe_injective]
    exact orderOf_rElem
  have hgen : Subgroup.closure ({sG, tG} : Set G) = ⊤ := by
    rw [eq_top_iff]
    have hmap : Subgroup.closure ({rElem, sElem} : Set (orthogonalGroupOf dMat)) ≤
        Subgroup.map G.subtype (Subgroup.closure ({sG, tG} : Set G)) := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · refine ⟨rG, ?_, rfl⟩
        rw [← hst]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
      · exact ⟨sG, Subgroup.subset_closure (by simp), rfl⟩
    intro g _
    obtain ⟨h, hh_mem, hh_eq⟩ := hmap g.2
    have hgh : h = g := Subtype.ext hh_eq
    exact hgh ▸ hh_mem
  exact TauCeti.dihedralGroupMulEquiv hs_sq ht_sq hs_ne ht_ne hord hgen

/-- The subgroup generated by `rElem` and `sElem` in `orthogonalGroupOf dMat` has order `12`. -/
theorem natCard_closureRS :
    Nat.card (Subgroup.closure ({rElem, sElem} : Set (orthogonalGroupOf dMat))) = 12 := by
  rw [← Nat.card_congr dihedralEquivClosureRS.toEquiv, DihedralGroup.nat_card]

end Papers.arxiv_2101_01512

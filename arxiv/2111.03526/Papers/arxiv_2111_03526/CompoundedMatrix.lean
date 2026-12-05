module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank
public import Papers.arxiv_2111_03526.LinearAlgebra

/-!
# Compounded Integer Matrices: Column Embeddings, Rank Bounds, and Positivity

Formalization of compounded integer matrices `A ×_M B` from Section 2.1
(`\label{ssec:compounde-matrices}`) of
`solutions-systems-draft_06.tex`, together with proper-solution
bijections, block-triangular rank lower bounds, and self-compounded rank and positivity lemmas.

## Main declarations

* `compRightImg`, `compLeftEmb`, `compRightEmb`, `compounded`,
  `compoundedSelf`: column embeddings and block construction of `A ×_M B` and
  `A ×_{id_Q} A`.
* `compoundedProperSolEquiv`: explicit bijection between proper solutions of
  `compounded A B P M` and pairs of proper solutions of `A` and `B` intersecting precisely along
  `(P, M)`.
* `compMatRankLB`, `compMatRankLB_swap`, `intRank_compounded_ge`,
  `intRank_compounded_ge_swap`: block-triangular rank lower bounds for punctured and
  unpunctured compounded matrices.
* `erratum_compMatRankLB_raw_index_counterexample`: concrete `Fin 1 × Fin 2` witness
  disproving the raw-index inequality stated in `\label{lemma:compMatRankLB}`.
* `intRank_compoundedSelf`, `isPositive_compoundedSelf`,
  `isPositive_compoundedSelf_of_isAbundant_card_eq_one`: exact rank identity and positivity
  transfer for `compoundedSelf A Q`.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`,
Section `\label{sec:prelimLems}`, Subsection `\label{ssec:compounde-matrices}`:
* `\label{eq:compoundedMatrix}`: `compRightImg`, `compLeftEmb`,
  `compRightEmb`, `compounded`, `compoundedSelf`,
  `compoundedProperSolEquiv`.
* `\label{lemma:compMatRankLB}`: `compMatRankLB`, `compMatRankLB_swap`,
  `intRank_compounded_ge`, `intRank_compounded_ge_swap`.
* `\label{lemma:compMatRankUB}`: `intRank_compoundedSelf`.
* `\label{lemma:compMatPos}`: `isPositive_compoundedSelf`,
  `isPositive_compoundedSelf_of_isAbundant_card_eq_one`.

## Source notes

* `\label{lemma:compMatRankLB}` defines `Q_1 = Q ∩ [m_A]` and `Q_2 = Q \ Q_1` using raw column
  indices rather than pulling back `Q` along the column permutation `\rho_A` (mapping `[m_A] \ P`
  to the first block and `P` to the middle block) and `\rho_B` (with the `|P|`-column offset on
  the last block). With raw indices, the stated bound fails already for `A = B = [[1, 0]]`,
  `P = {0}`, `M : 0 ↦ 0`, and `Q = {1}`; see
  `erratum_compMatRankLB_raw_index_counterexample`. Using preimages under
  `compLeftEmb` and `compRightEmb` restores the bound (`compMatRankLB` and
  `compMatRankLB_swap`).
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Matrix
open scoped Matrix Finset

/-! ### 1. Compounded matrix column embeddings and construction -/

section CompoundedDefs

private lemma card_le_cols_left {mA : ℕ} (P : Finset (Fin mA)) : #P ≤ mA :=
  (Finset.card_le_univ P).trans_eq (Finset.card_fin mA)

private lemma card_le_cols_right {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    #P ≤ mB := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective M M.injective

/-- Image of `P : Finset (Fin mA)` under the gluing embedding `M : ↥P ↪ Fin mB`. -/
def compRightImg {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) : Finset (Fin mB) :=
  Finset.univ.image fun p : P ↦ M p

theorem compRightImg_def {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    compRightImg P M = Finset.univ.image fun p : P ↦ M p := rfl

@[simp, grind =]
theorem mem_compRightImg {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) (j : Fin mB) :
    j ∈ compRightImg P M ↔ ∃ p : P, M p = j := by
  simp [compRightImg_def]

@[simp]
theorem compRightImg_subtype {m : ℕ} (Q : Finset (Fin m)) :
    compRightImg Q (Function.Embedding.subtype _) = Q := by
  ext j; simp

@[simp]
theorem card_compRightImg {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    #(compRightImg P M) = #P := by
  rw [compRightImg_def, Finset.card_image_of_injective _ M.injective, Finset.card_univ,
    Fintype.card_coe]

/-- Equivalence identifying `P` with its image `compRightImg P M` under the gluing embedding
`M`. -/
noncomputable def compRightImgEquiv {mA mB : ℕ} (P : Finset (Fin mA))
    (M : ↥P ↪ Fin mB) : ↥P ≃ ↥(compRightImg P M) :=
  Equiv.ofBijective
    (fun p : P ↦ ⟨M p, (mem_compRightImg P M (M p)).mpr ⟨p, rfl⟩⟩)
    ⟨fun _ _ h ↦ M.injective (congrArg Subtype.val h), fun ⟨j, hj⟩ ↦ by
      obtain ⟨p, hp⟩ := (mem_compRightImg P M j).mp hj
      exact ⟨p, Subtype.ext hp⟩⟩

@[simp]
theorem compRightImgEquiv_apply {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (p : P) : (compRightImgEquiv P M p).1 = M p := rfl

private lemma compRightImgEquiv_symm_val {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (q : ↥(compRightImg P M)) : M ((compRightImgEquiv P M).symm q) = q.1 :=
  congrArg Subtype.val ((compRightImgEquiv P M).apply_symm_apply q)

/-- Order isomorphism from `Fin (mA - #P)` onto `Pᶜ`. -/
noncomputable def leftComplOrderIso {mA : ℕ} (P : Finset (Fin mA)) :
    Fin (mA - #P) ≃o ↥Pᶜ :=
  Pᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])

theorem leftComplOrderIso_def {mA : ℕ} (P : Finset (Fin mA)) :
    leftComplOrderIso P = Pᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin]) := rfl

/-- Order isomorphism from `Fin (mB - #P)` onto `(compRightImg P M)ᶜ`. -/
noncomputable def rightComplOrderIso {mA mB : ℕ} (P : Finset (Fin mA))
    (M : ↥P ↪ Fin mB) : Fin (mB - #P) ≃o ↥(compRightImg P M)ᶜ :=
  (compRightImg P M)ᶜ.orderIsoOfFin
    (by rw [Finset.card_compl, Fintype.card_fin, card_compRightImg])

theorem rightComplOrderIso_def {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    rightComplOrderIso P M =
      (compRightImg P M)ᶜ.orderIsoOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, card_compRightImg]) := rfl

theorem rightComplOrderIso_symm_val_eq_leftComplOrderIso {mA mB : ℕ}
    {P : Finset (Fin mA)} {M : ↥P ↪ Fin mB} {Q : Finset (Fin mB)}
    (himg : compRightImg P M = Q) {j : Fin mB} (hj : j ∉ Q) :
    ((rightComplOrderIso P M).symm ⟨j, Finset.mem_compl.mpr (himg ▸ hj)⟩).1 =
      ((leftComplOrderIso Q).symm ⟨j, Finset.mem_compl.mpr hj⟩).1 := by
  subst himg
  let s := (compRightImg P M)ᶜ
  have hc1 : s.card = mB - #P := by rw [Finset.card_compl, Fintype.card_fin, card_compRightImg]
  have hc2 : s.card = mB - #(compRightImg P M) := by rw [Finset.card_compl, Fintype.card_fin]
  let a := (rightComplOrderIso P M).symm ⟨j, Finset.mem_compl.mpr hj⟩
  let b := (leftComplOrderIso (compRightImg P M)).symm ⟨j, Finset.mem_compl.mpr hj⟩
  have ha : s.orderEmbOfFin hc1 a = j :=
    (s.coe_orderIsoOfFin_apply hc1 a).symm.trans (congrArg Subtype.val
      ((rightComplOrderIso P M).apply_symm_apply ⟨j, Finset.mem_compl.mpr hj⟩))
  have hb : s.orderEmbOfFin hc2 b = j :=
    (s.coe_orderIsoOfFin_apply hc2 b).symm.trans (congrArg Subtype.val
      ((leftComplOrderIso (compRightImg P M)).apply_symm_apply ⟨j, Finset.mem_compl.mpr hj⟩))
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := s) (h := hc1) (h' := hc2)).mp
    (ha.trans hb.symm)

theorem leftComplOrderIso_symm_val_eq {mA k : ℕ} (P : Finset (Fin mA))
    (hc : #Pᶜ = k) {f : Fin k → Fin mA} (hf_mem : ∀ a, f a ∈ Pᶜ) (hf_mono : StrictMono f)
    {a : Fin k} {i : Fin mA} (hi : f a = i) :
    ((leftComplOrderIso P).symm ⟨i, hi ▸ hf_mem a⟩).1 = a.1 := by
  have hemb := Finset.orderEmbOfFin_unique hc hf_mem hf_mono
  have h1 : Pᶜ.orderEmbOfFin hc a = i := by rw [← hemb]; exact hi
  have hc2 : #Pᶜ = mA - #P := by rw [Finset.card_compl, Fintype.card_fin]
  let b : Fin (mA - #P) := (leftComplOrderIso P).symm ⟨i, hi ▸ hf_mem a⟩
  have h2 : Pᶜ.orderEmbOfFin hc2 b = i :=
    (Pᶜ.coe_orderIsoOfFin_apply hc2 b).symm.trans
      (congrArg Subtype.val ((leftComplOrderIso P).apply_symm_apply ⟨i, hi ▸ hf_mem a⟩))
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := Pᶜ) (h := hc2) (h' := hc)).mp
    (h2.trans h1.symm)

/-- Column embedding of `Fin mA` into `Fin (mA + mB - #P)`: `Pᶜ` maps to `[0, mA - #P)` and `P`
maps to `[mA - #P, mA)` in increasing order. -/
noncomputable def compLeftEmb {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    Fin mA ↪ Fin (mA + mB - #P) where
  toFun i :=
    if hi : i ∈ P then
      ⟨mA - #P + ((P.orderIsoOfFin rfl).symm ⟨i, hi⟩).1, by
        have hPA := card_le_cols_left P
        have hPB := card_le_cols_right P M
        have hlt := ((P.orderIsoOfFin rfl).symm ⟨i, hi⟩).2
        omega⟩
    else
      ⟨((leftComplOrderIso P).symm ⟨i, Finset.mem_compl.mpr hi⟩).1, by
        have hPB := card_le_cols_right P M
        have hlt := ((leftComplOrderIso P).symm ⟨i, Finset.mem_compl.mpr hi⟩).2
        omega⟩
  inj' i₁ i₂ heq := by
    by_cases h1 : i₁ ∈ P <;> by_cases h2 : i₂ ∈ P
    · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at heq
      have hidx : (P.orderIsoOfFin rfl).symm ⟨i₁, h1⟩ = (P.orderIsoOfFin rfl).symm ⟨i₂, h2⟩ :=
        Fin.ext (by omega)
      exact congrArg Subtype.val ((P.orderIsoOfFin rfl).symm.injective hidx)
    · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at heq
      have hlt := ((leftComplOrderIso P).symm ⟨i₂, Finset.mem_compl.mpr h2⟩).2
      omega
    · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at heq
      have hlt := ((leftComplOrderIso P).symm ⟨i₁, Finset.mem_compl.mpr h1⟩).2
      omega
    · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at heq
      have hidx : (leftComplOrderIso P).symm ⟨i₁, Finset.mem_compl.mpr h1⟩ =
          (leftComplOrderIso P).symm ⟨i₂, Finset.mem_compl.mpr h2⟩ := Fin.ext heq
      exact congrArg Subtype.val ((leftComplOrderIso P).symm.injective hidx)

theorem compLeftEmb_val_of_mem {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    {i : Fin mA} (hi : i ∈ P) :
    (compLeftEmb P M i).1 = mA - #P + ((P.orderIsoOfFin rfl).symm ⟨i, hi⟩).1 :=
  congrArg Fin.val (dite_eq_left_of_eq_true (eq_true hi))

theorem compLeftEmb_val_of_notMem {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    {i : Fin mA} (hi : i ∉ P) :
    (compLeftEmb P M i).1 = ((leftComplOrderIso P).symm ⟨i, Finset.mem_compl.mpr hi⟩).1 :=
  congrArg Fin.val (dite_eq_right_of_eq_false (eq_false hi))

/-- Column embedding of `Fin mB` into `Fin (mA + mB - #P)`: `j = M p` maps to `compLeftEmb P M p.1`
in `[mA - #P, mA)`, and `j ∉ compRightImg P M` maps to `[mA, mA + mB - #P)`. -/
noncomputable def compRightEmb {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    Fin mB ↪ Fin (mA + mB - #P) where
  toFun j :=
    if hj : j ∈ compRightImg P M then
      ⟨mA - #P + ((P.orderIsoOfFin rfl).symm ((compRightImgEquiv P M).symm ⟨j, hj⟩)).1, by
        have hPA := card_le_cols_left P
        have hPB := card_le_cols_right P M
        have hlt := ((P.orderIsoOfFin rfl).symm ((compRightImgEquiv P M).symm ⟨j, hj⟩)).2
        omega⟩
    else
      ⟨mA + ((rightComplOrderIso P M).symm ⟨j, Finset.mem_compl.mpr hj⟩).1, by
        have hPB := card_le_cols_right P M
        have hlt := ((rightComplOrderIso P M).symm ⟨j, Finset.mem_compl.mpr hj⟩).2
        omega⟩
  inj' j₁ j₂ heq := by
    by_cases h1 : j₁ ∈ compRightImg P M <;> by_cases h2 : j₂ ∈ compRightImg P M
    · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at heq
      have hidx : (P.orderIsoOfFin rfl).symm ((compRightImgEquiv P M).symm ⟨j₁, h1⟩) =
          (P.orderIsoOfFin rfl).symm ((compRightImgEquiv P M).symm ⟨j₂, h2⟩) := Fin.ext (by omega)
      have hp := (P.orderIsoOfFin rfl).symm.injective hidx
      exact congrArg Subtype.val ((compRightImgEquiv P M).symm.injective hp)
    · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at heq
      have hPA := card_le_cols_left P
      have hlt := ((P.orderIsoOfFin rfl).symm ((compRightImgEquiv P M).symm ⟨j₁, h1⟩)).2
      omega
    · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at heq
      have hPA := card_le_cols_left P
      have hlt := ((P.orderIsoOfFin rfl).symm ((compRightImgEquiv P M).symm ⟨j₂, h2⟩)).2
      omega
    · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at heq
      have hidx : (rightComplOrderIso P M).symm ⟨j₁, Finset.mem_compl.mpr h1⟩ =
          (rightComplOrderIso P M).symm ⟨j₂, Finset.mem_compl.mpr h2⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val ((rightComplOrderIso P M).symm.injective hidx)

theorem compRightEmb_val_of_mem {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    {j : Fin mB} (hj : j ∈ compRightImg P M) :
    (compRightEmb P M j).1 =
      mA - #P + ((P.orderIsoOfFin rfl).symm ((compRightImgEquiv P M).symm ⟨j, hj⟩)).1 :=
  congrArg Fin.val (dite_eq_left_of_eq_true (eq_true hj))

theorem compRightEmb_val_of_notMem {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    {j : Fin mB} (hj : j ∉ compRightImg P M) :
    (compRightEmb P M j).1 =
      mA + ((rightComplOrderIso P M).symm ⟨j, Finset.mem_compl.mpr hj⟩).1 :=
  congrArg Fin.val (dite_eq_right_of_eq_false (eq_false hj))

theorem compLeftEmb_lt_card_sdiff_iff {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (i : Fin mA) : (compLeftEmb P M i).1 < mA - #P ↔ i ∉ P := by
  by_cases hi : i ∈ P
  · rw [compLeftEmb_val_of_mem P M hi]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd hi h⟩
  · rw [compLeftEmb_val_of_notMem P M hi]
    exact iff_of_true ((leftComplOrderIso P).symm ⟨i, Finset.mem_compl.mpr hi⟩).2 hi

theorem compLeftEmb_lt_mA {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) (i : Fin mA) :
    (compLeftEmb P M i).1 < mA := by
  have hPA := card_le_cols_left P
  by_cases hi : i ∈ P
  · rw [compLeftEmb_val_of_mem P M hi]
    have hlt := ((P.orderIsoOfFin rfl).symm ⟨i, hi⟩).2
    omega
  · rw [compLeftEmb_val_of_notMem P M hi]
    have hlt := ((leftComplOrderIso P).symm ⟨i, Finset.mem_compl.mpr hi⟩).2
    omega

theorem card_sub_le_compRightEmb {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (j : Fin mB) : mA - #P ≤ (compRightEmb P M j).1 := by
  by_cases hj : j ∈ compRightImg P M
  · rw [compRightEmb_val_of_mem P M hj]; omega
  · rw [compRightEmb_val_of_notMem P M hj]; omega

theorem compRightEmb_ge_mA_iff {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (j : Fin mB) : mA ≤ (compRightEmb P M j).1 ↔ j ∉ compRightImg P M := by
  have hPA := card_le_cols_left P
  by_cases hj : j ∈ compRightImg P M
  · rw [compRightEmb_val_of_mem P M hj]
    have hlt := ((P.orderIsoOfFin rfl).symm ((compRightImgEquiv P M).symm ⟨j, hj⟩)).2
    exact ⟨fun h ↦ by omega, fun h ↦ absurd hj h⟩
  · rw [compRightEmb_val_of_notMem P M hj]
    exact iff_of_true (Nat.le_add_right _ _) hj

theorem compLeftEmb_eq_compRightEmb_iff {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (i : Fin mA) (j : Fin mB) :
    compLeftEmb P M i = compRightEmb P M j ↔ ∃ hi : i ∈ P, M ⟨i, hi⟩ = j := by
  constructor
  · intro heq
    have hi : i ∈ P := by
      by_contra hni
      have h1 := (compLeftEmb_lt_card_sdiff_iff P M i).mpr hni
      have h2 := card_sub_le_compRightEmb P M j
      rw [heq] at h1; omega
    have hj : j ∈ compRightImg P M := by
      by_contra hnj
      have h1 := compLeftEmb_lt_mA P M i
      have h2 := (compRightEmb_ge_mA_iff P M j).mpr hnj
      rw [heq] at h1; omega
    have hval := congrArg Fin.val heq
    rw [compLeftEmb_val_of_mem P M hi, compRightEmb_val_of_mem P M hj] at hval
    have hidx : (P.orderIsoOfFin rfl).symm ⟨i, hi⟩ =
        (P.orderIsoOfFin rfl).symm ((compRightImgEquiv P M).symm ⟨j, hj⟩) := Fin.ext (by omega)
    have hp := (P.orderIsoOfFin rfl).symm.injective hidx
    refine ⟨hi, ?_⟩
    rw [hp, compRightImgEquiv_symm_val]
  · rintro ⟨hi, rfl⟩
    have hj : M ⟨i, hi⟩ ∈ compRightImg P M :=
      (mem_compRightImg P M (M ⟨i, hi⟩)).mpr ⟨⟨i, hi⟩, rfl⟩
    have hsymm : (compRightImgEquiv P M).symm ⟨M ⟨i, hi⟩, hj⟩ = ⟨i, hi⟩ :=
      (compRightImgEquiv P M).symm_apply_apply ⟨i, hi⟩
    ext
    rw [compLeftEmb_val_of_mem P M hi, compRightEmb_val_of_mem P M hj, hsymm]

/-- Partial left inverse of `compLeftEmb P M` on `{k : Fin (mA + mB - #P) // k.1 < mA}`. -/
noncomputable def compLeftInv {mA : ℕ} (P : Finset (Fin mA)) (mB : ℕ)
    (k : Fin (mA + mB - #P)) (hk : k.1 < mA) : Fin mA :=
  if hk1 : k.1 < mA - #P then
    ((leftComplOrderIso P) ⟨k.1, hk1⟩).1
  else
    ((P.orderIsoOfFin rfl) ⟨k.1 - (mA - #P), by omega⟩).1

/-- Partial left inverse of `compRightEmb P M` on `{k : Fin (mA + mB - #P) // mA - #P ≤ k.1}`. -/
noncomputable def compRightInv {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (k : Fin (mA + mB - #P)) (hk : mA - #P ≤ k.1) : Fin mB :=
  if hk2 : k.1 < mA then
    M ((P.orderIsoOfFin rfl) ⟨k.1 - (mA - #P), by omega⟩)
  else
    ((rightComplOrderIso P M) ⟨k.1 - mA, by
      have hPB := card_le_cols_right P M
      have hlt := k.2
      omega⟩).1

@[simp]
theorem compLeftEmb_compLeftInv {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (k : Fin (mA + mB - #P)) (hk : k.1 < mA) :
    compLeftEmb P M (compLeftInv P mB k hk) = k := by
  by_cases hk1 : k.1 < mA - #P
  · have hmem : ((leftComplOrderIso P) ⟨k.1, hk1⟩).1 ∈ Pᶜ :=
      ((leftComplOrderIso P) ⟨k.1, hk1⟩).2
    have hnot : ((leftComplOrderIso P) ⟨k.1, hk1⟩).1 ∉ P := Finset.mem_compl.mp hmem
    have hinv : compLeftInv P mB k hk = ((leftComplOrderIso P) ⟨k.1, hk1⟩).1 := by
      simp [compLeftInv, hk1]
    ext
    rw [hinv, compLeftEmb_val_of_notMem P M hnot]
    simp
  · have hmem : ((P.orderIsoOfFin rfl) ⟨k.1 - (mA - #P), by omega⟩).1 ∈ P :=
      ((P.orderIsoOfFin rfl) ⟨k.1 - (mA - #P), by omega⟩).2
    have hinv : compLeftInv P mB k hk = ((P.orderIsoOfFin rfl) ⟨k.1 - (mA - #P), by omega⟩).1 := by
      simp [compLeftInv, hk1]
    ext
    rw [hinv, compLeftEmb_val_of_mem P M hmem]
    simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
    omega

@[simp]
theorem compLeftInv_compLeftEmb {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (i : Fin mA) :
    compLeftInv P mB (compLeftEmb P M i) (compLeftEmb_lt_mA P M i) = i :=
  (compLeftEmb P M).injective (compLeftEmb_compLeftInv P M _ _)

@[simp]
theorem compRightEmb_compRightInv {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (k : Fin (mA + mB - #P)) (hk : mA - #P ≤ k.1) :
    compRightEmb P M (compRightInv P M k hk) = k := by
  by_cases hk2 : k.1 < mA
  · let p : P := (P.orderIsoOfFin rfl) ⟨k.1 - (mA - #P), by omega⟩
    have hj : M p ∈ compRightImg P M := (mem_compRightImg P M (M p)).mpr ⟨p, rfl⟩
    have hsymm : (compRightImgEquiv P M).symm ⟨M p, hj⟩ = p :=
      (compRightImgEquiv P M).symm_apply_apply p
    have hinv : compRightInv P M k hk = M p := by simp [compRightInv, hk2, p]
    ext
    rw [hinv, compRightEmb_val_of_mem P M hj, hsymm]
    simp only [p, OrderIso.symm_apply_apply]
    omega
  · have hPB := card_le_cols_right P M
    have hlt := k.2
    have hmem : ((rightComplOrderIso P M) ⟨k.1 - mA, by omega⟩).1 ∈ (compRightImg P M)ᶜ :=
      ((rightComplOrderIso P M) ⟨k.1 - mA, by omega⟩).2
    have hnot : ((rightComplOrderIso P M) ⟨k.1 - mA, by omega⟩).1 ∉ compRightImg P M :=
      Finset.mem_compl.mp hmem
    have hinv : compRightInv P M k hk = ((rightComplOrderIso P M) ⟨k.1 - mA, by omega⟩).1 := by
      simp [compRightInv, hk2]
    ext
    rw [hinv, compRightEmb_val_of_notMem P M hnot]
    simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
    omega

@[simp]
theorem compRightInv_compRightEmb {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (j : Fin mB) :
    compRightInv P M (compRightEmb P M j) (card_sub_le_compRightEmb P M j) = j :=
  (compRightEmb P M).injective (compRightEmb_compRightInv P M _ _)

theorem exists_compLeftEmb_of_lt {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (k : Fin (mA + mB - #P)) (hk : k.1 < mA) : ∃! i : Fin mA, compLeftEmb P M i = k :=
  ⟨compLeftInv P mB k hk, compLeftEmb_compLeftInv P M k hk,
    fun _ hi ↦ (compLeftEmb P M).injective (hi.trans (compLeftEmb_compLeftInv P M k hk).symm)⟩

theorem exists_compRightEmb_of_le {mA mB : ℕ} (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (k : Fin (mA + mB - #P)) (hk : mA - #P ≤ k.1) : ∃! j : Fin mB, compRightEmb P M j = k :=
  ⟨compRightInv P M k hk, compRightEmb_compRightInv P M k hk,
    fun _ hj ↦ (compRightEmb P M).injective (hj.trans (compRightEmb_compRightInv P M k hk).symm)⟩

/-- Compounded matrix `A ×_M B` obtained by placing `A^{[mA] \ P}` in columns `[0, mA - #P)`,
gluing `A^P` above `B^{M(P)}` in `[mA - #P, mA)`, and placing `B^{[mB] \ M(P)}` in
`[mA, mA + mB - #P)`. -/
noncomputable def compounded {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    Matrix (Fin (rA + rB)) (Fin (mA + mB - #P)) ℤ :=
  Matrix.of fun a k ↦
    if ha : a.1 < rA then
      if hk : k.1 < mA then A ⟨a.1, ha⟩ (compLeftInv P mB k hk) else 0
    else
      if hk : mA - #P ≤ k.1 then B ⟨a.1 - rA, by omega⟩ (compRightInv P M k hk) else 0

theorem compounded_def {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    compounded A B P M = Matrix.of fun a k ↦
      if ha : a.1 < rA then
        if hk : k.1 < mA then A ⟨a.1, ha⟩ (compLeftInv P mB k hk) else 0
      else
        if hk : mA - #P ≤ k.1 then B ⟨a.1 - rA, by omega⟩ (compRightInv P M k hk) else 0 := rfl

@[simp, grind =]
theorem compounded_top_compLeftEmb {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) (a : Fin rA) (i : Fin mA) :
    compounded A B P M (Fin.castAdd rB a) (compLeftEmb P M i) = A a i := by
  simp [compounded_def, compLeftEmb_lt_mA]

@[simp, grind =]
theorem compounded_top_ge {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) (a : Fin rA)
    {k : Fin (mA + mB - #P)} (hk : mA ≤ k.1) :
    compounded A B P M (Fin.castAdd rB a) k = 0 := by
  simp [compounded_def, Nat.not_lt_of_ge hk]

@[simp, grind =]
theorem compounded_bot_compRightEmb {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) (b : Fin rB) (j : Fin mB) :
    compounded A B P M (Fin.natAdd rA b) (compRightEmb P M j) = B b j := by
  have hna : ¬ (rA + b.1 < rA) := by omega
  have hge : mA - #P ≤ (compRightEmb P M j).1 := card_sub_le_compRightEmb P M j
  rw [compounded_def, of_apply]
  change (if ha : rA + b.1 < rA then _
    else if hk : mA - #P ≤ (compRightEmb P M j).1 then _ else _) = _
  rw [dite_eq_right hna, dite_eq_left hge]
  simp

@[simp, grind =]
theorem compounded_bot_lt {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) (b : Fin rB)
    {k : Fin (mA + mB - #P)} (hk : k.1 < mA - #P) :
    compounded A B P M (Fin.natAdd rA b) k = 0 := by
  have hna : ¬ (rA + b.1 < rA) := by omega
  have hnot : ¬ (mA - #P ≤ k.1) := Nat.not_le_of_lt hk
  rw [compounded_def, of_apply]
  change (if ha : rA + b.1 < rA then _ else if hk' : mA - #P ≤ k.1 then _ else _) = 0
  rw [dite_eq_right hna, dite_eq_right hnot]

/-- Self-compounded matrix `A ×_{id_Q} A` identifying the columns indexed by `Q`. -/
noncomputable def compoundedSelf {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) : Matrix (Fin (r + r)) (Fin (m + m - #Q)) ℤ :=
  compounded A A Q (Function.Embedding.subtype _)

theorem compoundedSelf_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    compoundedSelf A Q = compounded A A Q (Function.Embedding.subtype _) := rfl

/-- Matrix-vector multiplication by `compounded A B P M` decomposes as `Fin.append` of the two
halves evaluated along `compLeftEmb` and `compRightEmb`. -/
theorem compounded_mulVec_append {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) (z : Fin (mA + mB - #P) → ℤ) :
    (compounded A B P M) *ᵥ z =
      Fin.append (A *ᵥ (z ∘ compLeftEmb P M)) (B *ᵥ (z ∘ compRightEmb P M)) := by
  classical
  ext a
  rcases Nat.lt_or_ge a.1 rA with ha | ha
  · have ha_eq : a = Fin.castAdd rB ⟨a.1, ha⟩ := Fin.ext rfl
    rw [ha_eq, Fin.append_left]
    simp only [mulVec, dotProduct, Function.comp_apply]
    have hsplit : (∑ k : Fin (mA + mB - #P),
        compounded A B P M (Fin.castAdd rB ⟨a.1, ha⟩) k * z k) =
        ∑ k ∈ (Finset.univ.filter fun k : Fin (mA + mB - #P) ↦ k.1 < mA),
          compounded A B P M (Fin.castAdd rB ⟨a.1, ha⟩) k * z k := by
      refine (Finset.sum_filter_of_ne fun k _ hk0 ↦ ?_).symm
      by_contra hlt
      rw [compounded_top_ge _ _ _ _ _ (Nat.le_of_not_lt hlt), zero_mul] at hk0
      exact hk0 rfl
    rw [hsplit]
    refine (Finset.sum_bij (fun i _ ↦ compLeftEmb P M i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, compLeftEmb_lt_mA P M i⟩)
      (fun _ _ _ _ h ↦ (compLeftEmb P M).injective h)
      (fun k hk ↦ ?_)
      (fun i _ ↦ by rw [compounded_top_compLeftEmb])).symm
    obtain ⟨i, hi, -⟩ := exists_compLeftEmb_of_lt P M k (Finset.mem_filter.mp hk).2
    exact ⟨i, Finset.mem_univ _, hi⟩
  · have hb_eq : a = Fin.natAdd rA ⟨a.1 - rA, by omega⟩ := Fin.ext (by simp; omega)
    rw [hb_eq, Fin.append_right]
    simp only [mulVec, dotProduct, Function.comp_apply]
    have hsplit : (∑ k : Fin (mA + mB - #P),
        compounded A B P M (Fin.natAdd rA ⟨a.1 - rA, by omega⟩) k * z k) =
        ∑ k ∈ (Finset.univ.filter fun k : Fin (mA + mB - #P) ↦ mA - #P ≤ k.1),
          compounded A B P M (Fin.natAdd rA ⟨a.1 - rA, by omega⟩) k * z k := by
      refine (Finset.sum_filter_of_ne fun k _ hk0 ↦ ?_).symm
      by_contra hle
      rw [compounded_bot_lt _ _ _ _ _ (Nat.lt_of_not_ge hle), zero_mul] at hk0
      exact hk0 rfl
    rw [hsplit]
    refine (Finset.sum_bij (fun j _ ↦ compRightEmb P M j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_sub_le_compRightEmb P M j⟩)
      (fun _ _ _ _ h ↦ (compRightEmb P M).injective h)
      (fun k hk ↦ ?_)
      (fun j _ ↦ by rw [compounded_bot_compRightEmb])).symm
    obtain ⟨j, hj, -⟩ := exists_compRightEmb_of_le P M k (Finset.mem_filter.mp hk).2
    exact ⟨j, Finset.mem_univ _, hj⟩

theorem mem_solSet_compounded {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (bA : Fin rA → ℤ) (bB : Fin rB → ℤ) (z : Fin (mA + mB - #P) → ℤ) :
    z ∈ solSet (compounded A B P M) (Fin.append bA bB) ↔
      (z ∘ compLeftEmb P M) ∈ solSet A bA ∧ (z ∘ compRightEmb P M) ∈ solSet B bB := by
  simp only [mem_solSet, compounded_mulVec_append]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa using congrFun h (Fin.castAdd rB i)
    · simpa using congrFun h (Fin.natAdd rA j)
  · rintro ⟨hA, hB⟩
    rw [hA, hB]

theorem mem_properSolSet_compounded {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (bA : Fin rA → ℤ) (bB : Fin rB → ℤ) (z : Fin (mA + mB - #P) → ℤ) :
    z ∈ properSolSet (compounded A B P M) (Fin.append bA bB) ↔
      (z ∘ compLeftEmb P M) ∈ properSolSet A bA ∧
      (z ∘ compRightEmb P M) ∈ properSolSet B bB ∧
      ∀ i j, z (compLeftEmb P M i) = z (compRightEmb P M j) ↔ ∃ hi : i ∈ P, M ⟨i, hi⟩ = j := by
  simp only [mem_properSolSet]
  rw [← mem_solSet, mem_solSet_compounded, mem_solSet, mem_solSet]
  constructor
  · rintro ⟨⟨hA, hB⟩, hinj⟩
    refine ⟨⟨hA, hinj.comp (compLeftEmb P M).injective⟩,
      ⟨hB, hinj.comp (compRightEmb P M).injective⟩, fun i j ↦ ?_⟩
    rw [hinj.eq_iff, compLeftEmb_eq_compRightEmb_iff]
  · rintro ⟨⟨hA, hinjA⟩, ⟨hB, hinjB⟩, hmatch⟩
    refine ⟨⟨hA, hB⟩, fun k₁ k₂ hz ↦ ?_⟩
    rcases Nat.lt_or_ge k₁.1 mA with h1 | h1 <;> rcases Nat.lt_or_ge k₂.1 mA with h2 | h2
    · obtain ⟨i₁, hi₁, -⟩ := exists_compLeftEmb_of_lt P M k₁ h1
      obtain ⟨i₂, hi₂, -⟩ := exists_compLeftEmb_of_lt P M k₂ h2
      subst hi₁ hi₂
      exact congrArg (compLeftEmb P M) (hinjA hz)
    · obtain ⟨i₁, hi₁, -⟩ := exists_compLeftEmb_of_lt P M k₁ h1
      obtain ⟨j₂, hj₂, -⟩ := exists_compRightEmb_of_le P M k₂ (le_trans (Nat.sub_le _ _) h2)
      subst hi₁ hj₂
      exact (compLeftEmb_eq_compRightEmb_iff P M i₁ j₂).mpr ((hmatch i₁ j₂).mp hz)
    · obtain ⟨j₁, hj₁, -⟩ := exists_compRightEmb_of_le P M k₁ (le_trans (Nat.sub_le _ _) h1)
      obtain ⟨i₂, hi₂, -⟩ := exists_compLeftEmb_of_lt P M k₂ h2
      subst hj₁ hi₂
      exact ((compLeftEmb_eq_compRightEmb_iff P M i₂ j₁).mpr ((hmatch i₂ j₁).mp hz.symm)).symm
    · obtain ⟨j₁, hj₁, -⟩ := exists_compRightEmb_of_le P M k₁ (le_trans (Nat.sub_le _ _) h1)
      obtain ⟨j₂, hj₂, -⟩ := exists_compRightEmb_of_le P M k₂ (le_trans (Nat.sub_le _ _) h2)
      subst hj₁ hj₂
      exact congrArg (compRightEmb P M) (hinjB hz)

/-- Equivalence between proper solutions of `(compounded A B P M) *ᵥ z = Fin.append bA bB` in
`T^{mA + mB - #P}` and pairs of proper solutions `(x, y)` of `A *ᵥ x = bA` and `B *ᵥ y = bB` in
`T` matching precisely along `(P, M)`. -/
noncomputable def compoundedProperSolEquiv {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (bA : Fin rA → ℤ) (bB : Fin rB → ℤ) (T : Set ℤ) :
    {z : Fin (mA + mB - #P) → ℤ |
        z ∈ properSolSet (compounded A B P M) (Fin.append bA bB) ∧ ∀ k, z k ∈ T} ≃
      {p : (Fin mA → ℤ) × (Fin mB → ℤ) |
        p.1 ∈ properSolSet A bA ∧ p.2 ∈ properSolSet B bB ∧
        (∀ i, p.1 i ∈ T) ∧ (∀ j, p.2 j ∈ T) ∧
        ∀ i j, p.1 i = p.2 j ↔ ∃ hi : i ∈ P, M ⟨i, hi⟩ = j} where
  toFun z := ⟨(z.1 ∘ compLeftEmb P M, z.1 ∘ compRightEmb P M), by
    have hz := (mem_properSolSet_compounded A B P M bA bB z.1).mp z.2.1
    exact ⟨hz.1, hz.2.1, fun i ↦ z.2.2 _, fun j ↦ z.2.2 _, hz.2.2⟩⟩
  invFun p :=
    ⟨fun k ↦ if hk : k.1 < mA then p.1.1 (compLeftInv P mB k hk)
      else p.1.2 (compRightInv P M k (le_trans (Nat.sub_le _ _) (Nat.le_of_not_lt hk))), by
      let z : Fin (mA + mB - #P) → ℤ := fun k ↦
        if hk : k.1 < mA then p.1.1 (compLeftInv P mB k hk)
        else p.1.2 (compRightInv P M k (le_trans (Nat.sub_le _ _) (Nat.le_of_not_lt hk)))
      have hzL_app (i : Fin mA) : z (compLeftEmb P M i) = p.1.1 i := by
        simp [z, compLeftEmb_lt_mA]
      have hzL : z ∘ compLeftEmb P M = p.1.1 := funext hzL_app
      have hzR_app (j : Fin mB) : z (compRightEmb P M j) = p.1.2 j := by
        by_cases hj : (compRightEmb P M j).1 < mA
        · obtain ⟨i, hi, -⟩ := exists_compLeftEmb_of_lt P M (compRightEmb P M j) hj
          have hpair := (compLeftEmb_eq_compRightEmb_iff P M i j).mp hi
          rw [← hi, hzL_app]
          exact (p.2.2.2.2.2 i j).mpr hpair
        · simp [z, hj]
      have hzR : z ∘ compRightEmb P M = p.1.2 := funext hzR_app
      refine ⟨(mem_properSolSet_compounded A B P M bA bB z).mpr ?_, fun k ↦ ?_⟩
      · refine ⟨hzL ▸ p.2.1, hzR ▸ p.2.2.1, fun i j ↦ ?_⟩
        rw [hzL_app, hzR_app]
        exact p.2.2.2.2.2 i j
      · by_cases hk : k.1 < mA
        · simp [hk, p.2.2.2.1]
        · simp [hk, p.2.2.2.2.1]⟩
  left_inv z := Subtype.ext (funext fun k ↦ by
    by_cases hk : k.1 < mA
    · simp only [hk, ↓reduceDIte, Function.comp_apply, compLeftEmb_compLeftInv]
    · simp only [hk, ↓reduceDIte, Function.comp_apply, compRightEmb_compRightInv])
  right_inv p := Subtype.ext (Prod.ext
    (funext fun i ↦ by simp [compLeftEmb_lt_mA])
    (funext fun j ↦ by
      by_cases hj : (compRightEmb P M j).1 < mA
      · obtain ⟨i, hi, -⟩ := exists_compLeftEmb_of_lt P M (compRightEmb P M j) hj
        have hpair := (compLeftEmb_eq_compRightEmb_iff P M i j).mp hi
        change (if hk : (compRightEmb P M j).1 < mA then
          p.1.1 (compLeftInv P mB (compRightEmb P M j) hk) else _) = p.1.2 j
        have hinv : compLeftInv P mB (compRightEmb P M j) hj = i :=
          (compLeftEmb P M).injective (by rw [compLeftEmb_compLeftInv, hi])
        rw [dite_eq_left hj, hinv]
        exact (p.2.2.2.2.2 i j).mpr hpair
      · simp [hj]))

@[simp, grind =]
theorem compoundedProperSolEquiv_apply {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (bA : Fin rA → ℤ) (bB : Fin rB → ℤ) (T : Set ℤ)
    (z : {z : Fin (mA + mB - #P) → ℤ |
      z ∈ properSolSet (compounded A B P M) (Fin.append bA bB) ∧ ∀ k, z k ∈ T}) :
    (compoundedProperSolEquiv A B P M bA bB T z).1 =
      (z.1 ∘ compLeftEmb P M, z.1 ∘ compRightEmb P M) := rfl

@[simp, grind =]
theorem compoundedProperSolEquiv_symm_apply_compLeftEmb {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (bA : Fin rA → ℤ) (bB : Fin rB → ℤ) (T : Set ℤ)
    (p : {p : (Fin mA → ℤ) × (Fin mB → ℤ) |
      p.1 ∈ properSolSet A bA ∧ p.2 ∈ properSolSet B bB ∧
      (∀ i, p.1 i ∈ T) ∧ (∀ j, p.2 j ∈ T) ∧
      ∀ i j, p.1 i = p.2 j ↔ ∃ hi : i ∈ P, M ⟨i, hi⟩ = j}) (i : Fin mA) :
    ((compoundedProperSolEquiv A B P M bA bB T).symm p).1 (compLeftEmb P M i) = p.1.1 i :=
  congrArg (fun q ↦ q.1.1 i) ((compoundedProperSolEquiv A B P M bA bB T).apply_symm_apply p)

@[simp, grind =]
theorem compoundedProperSolEquiv_symm_apply_compRightEmb {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB)
    (bA : Fin rA → ℤ) (bB : Fin rB → ℤ) (T : Set ℤ)
    (p : {p : (Fin mA → ℤ) × (Fin mB → ℤ) |
      p.1 ∈ properSolSet A bA ∧ p.2 ∈ properSolSet B bB ∧
      (∀ i, p.1 i ∈ T) ∧ (∀ j, p.2 j ∈ T) ∧
      ∀ i j, p.1 i = p.2 j ↔ ∃ hi : i ∈ P, M ⟨i, hi⟩ = j}) (j : Fin mB) :
    ((compoundedProperSolEquiv A B P M bA bB T).symm p).1 (compRightEmb P M j) = p.1.2 j :=
  congrArg (fun q ↦ q.1.2 j) ((compoundedProperSolEquiv A B P M bA bB T).apply_symm_apply p)

end CompoundedDefs

/-! ### 2. Rank bounds, raw-index witness, self-compounding rank, and positivity -/

section CompoundedRankAndPositivity

/-- Lower bound on the integer rank of a punctured compounded matrix `(A ×_M B)^{\bar Q}`
using the canonical preimages `Q₁` and `Q₂` along `compLeftEmb` and `compRightEmb`. -/
theorem compMatRankLB {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) (Q : Finset (Fin (mA + mB - #P))) :
    let Q₁ := Finset.univ.filter fun i : Fin mA ↦ compLeftEmb P M i ∈ Q
    let Q₂ := Finset.univ.filter fun j : Fin mB ↦ compRightEmb P M j ∈ Q
    intRank (colSubmatrix A Q₁ᶜ) + intRank (colSubmatrix B ((compRightImg P M)ᶜ \ Q₂)) ≤
      intRank (colSubmatrix (compounded A B P M) Qᶜ) := by
  classical
  intro Q₁ Q₂
  let C : Matrix (Fin (rA + rB)) ↥Qᶜ ℚ :=
    (colSubmatrix (compounded A B P M) Qᶜ).map ((↑) : ℤ → ℚ)
  let rGroup : Fin (rA + rB) → Fin 2 := fun a ↦ if a.1 < rA then 0 else 1
  let cGroup : ↥Qᶜ → Fin 2 := fun k ↦ if k.1.1 < mA then 0 else 1
  have hbt : C.IsLowerBlockTriangularBy rGroup cGroup := by
    intro a k hak
    have ha : a.1 < rA := by
      by_contra h
      have h1 : rGroup a = 1 := by simp [rGroup, h]
      rw [h1, Fin.lt_def] at hak
      have hlt := (cGroup k).2
      simp only [Fin.val_one] at hak
      omega
    have hk : mA ≤ k.1.1 := by
      by_contra h
      have hlt : k.1.1 < mA := Nat.lt_of_not_le h
      simp only [rGroup, ha, ↓reduceIte, cGroup, hlt] at hak
      exact lt_irrefl _ hak
    have ha_eq : a = Fin.castAdd rB ⟨a.1, ha⟩ := Fin.ext rfl
    simp only [C, map_apply, colSubmatrix_apply]
    rw [ha_eq, compounded_top_ge _ _ _ _ _ hk, Int.cast_zero]
  have hsum := hbt.sum_rank_diagFiberBlock_le
  rw [Fin.sum_univ_two] at hsum
  have h0 : (C.diagFiberBlock rGroup cGroup 0).rank = intRank (colSubmatrix A Q₁ᶜ) := by
    let eR : Fin rA ≃ {a : Fin (rA + rB) // rGroup a = 0} :=
      { toFun := fun a ↦ ⟨Fin.castAdd rB a, by simp [rGroup]⟩
        invFun := fun a ↦ ⟨a.1.1, by
          by_contra h
          have h1 : rGroup a.1 = 1 := by simp [rGroup, h]
          rw [a.2] at h1; exact absurd h1 (by decide)⟩
        left_inv := fun a ↦ Fin.ext rfl
        right_inv := fun a ↦ Subtype.ext (Fin.ext rfl) }
    let eC : ↥Q₁ᶜ ≃ {k : ↥Qᶜ // cGroup k = 0} :=
      { toFun := fun i ↦
          ⟨⟨compLeftEmb P M i.1, Finset.mem_compl.mpr fun hmem ↦
            Finset.mem_compl.mp i.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩,
            by simp [cGroup, compLeftEmb_lt_mA]⟩
        invFun := fun k ↦
          have hklt : k.1.1.1 < mA := by
            by_contra h
            have h1 : cGroup k.1 = 1 := by simp [cGroup, h]
            rw [k.2] at h1; exact absurd h1 (by decide)
          ⟨compLeftInv P mB k.1.1 hklt, Finset.mem_compl.mpr fun hmem ↦ by
            have hmem' := (Finset.mem_filter.mp hmem).2
            rw [compLeftEmb_compLeftInv] at hmem'
            exact Finset.mem_compl.mp k.1.2 hmem'⟩
        left_inv := fun i ↦ Subtype.ext (compLeftInv_compLeftEmb P M i.1)
        right_inv := fun k ↦ by
          have hklt : k.1.1.1 < mA := by
            by_contra h
            have h1 : cGroup k.1 = 1 := by simp [cGroup, h]
            rw [k.2] at h1; exact absurd h1 (by decide)
          exact Subtype.ext (Subtype.ext (compLeftEmb_compLeftInv P M k.1.1 hklt)) }
    have hsub : (C.diagFiberBlock rGroup cGroup 0).submatrix eR eC =
        (colSubmatrix A Q₁ᶜ).map ((↑) : ℤ → ℚ) := by
      ext a i
      simp [C, diagFiberBlock_apply, eR, eC]
    rw [intRank_def, ← hsub, rank_submatrix]
  have h1 : (C.diagFiberBlock rGroup cGroup 1).rank =
      intRank (colSubmatrix B ((compRightImg P M)ᶜ \ Q₂)) := by
    let eR : Fin rB ≃ {a : Fin (rA + rB) // rGroup a = 1} :=
      { toFun := fun b ↦ ⟨Fin.natAdd rA b, by simp [rGroup]⟩
        invFun := fun a ↦
          have ha : ¬ a.1.1 < rA := by
            intro h
            have h0 : rGroup a.1 = 0 := by simp [rGroup, h]
            rw [a.2] at h0; exact absurd h0 (by decide)
          ⟨a.1.1 - rA, by omega⟩
        left_inv := fun b ↦ Fin.ext (by simp)
        right_inv := fun a ↦ by
          have ha : ¬ a.1.1 < rA := by
            intro h
            have h0 : rGroup a.1 = 0 := by simp [rGroup, h]
            rw [a.2] at h0; exact absurd h0 (by decide)
          exact Subtype.ext (Fin.ext (by simp; omega)) }
    let eC : ↥((compRightImg P M)ᶜ \ Q₂) ≃ {k : ↥Qᶜ // cGroup k = 1} :=
      { toFun := fun j ↦
          have hj : j.1 ∉ compRightImg P M :=
            Finset.mem_compl.mp (Finset.mem_sdiff.mp j.2).1
          have hjQ : j.1 ∉ Q₂ := (Finset.mem_sdiff.mp j.2).2
          have hge : mA ≤ (compRightEmb P M j.1).1 :=
            (compRightEmb_ge_mA_iff P M j.1).mpr hj
          have hnlt : ¬ (compRightEmb P M j.1).1 < mA := Nat.not_lt_of_ge hge
          ⟨⟨compRightEmb P M j.1, Finset.mem_compl.mpr fun hmem ↦
            hjQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩,
            by simp [cGroup, hnlt]⟩
        invFun := fun k ↦
          have hkge : mA ≤ k.1.1.1 := by
            by_contra h
            have h0 : cGroup k.1 = 0 := by simp [cGroup, Nat.lt_of_not_le h]
            rw [k.2] at h0; exact absurd h0 (by decide)
          have hPA := card_le_cols_left P
          have hkge' : mA - #P ≤ k.1.1.1 := le_trans (Nat.sub_le _ _) hkge
          let j := compRightInv P M k.1.1 hkge'
          have hj_eq : compRightEmb P M j = k.1.1 := compRightEmb_compRightInv P M k.1.1 hkge'
          have hj_nmem : j ∉ compRightImg P M :=
            (compRightEmb_ge_mA_iff P M j).mp (hj_eq ▸ hkge)
          have hj_nQ₂ : j ∉ Q₂ := fun hmem ↦ by
            have hmem' := (Finset.mem_filter.mp hmem).2
            rw [hj_eq] at hmem'
            exact Finset.mem_compl.mp k.1.2 hmem'
          ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hj_nmem, hj_nQ₂⟩⟩
        left_inv := fun j ↦ Subtype.ext (compRightInv_compRightEmb P M j.1)
        right_inv := fun k ↦ by
          have hkge : mA ≤ k.1.1.1 := by
            by_contra h
            have h0 : cGroup k.1 = 0 := by simp [cGroup, Nat.lt_of_not_le h]
            rw [k.2] at h0; exact absurd h0 (by decide)
          have hPA := card_le_cols_left P
          exact Subtype.ext (Subtype.ext
            (compRightEmb_compRightInv P M k.1.1 (le_trans (Nat.sub_le _ _) hkge))) }
    have hsub : (C.diagFiberBlock rGroup cGroup 1).submatrix eR eC =
        (colSubmatrix B ((compRightImg P M)ᶜ \ Q₂)).map ((↑) : ℤ → ℚ) := by
      ext b j
      simp [C, diagFiberBlock_apply, eR, eC]
    rw [intRank_def, ← hsub, rank_submatrix]
  rw [← h0, ← h1]
  exact hsum

/-- Swapped orientation of `compMatRankLB`, preserving all columns of `B^{\bar Q₂}` and
the remaining `A^{Pᶜ \ Q₁}` columns. -/
theorem compMatRankLB_swap {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) (Q : Finset (Fin (mA + mB - #P))) :
    let Q₁ := Finset.univ.filter fun i : Fin mA ↦ compLeftEmb P M i ∈ Q
    let Q₂ := Finset.univ.filter fun j : Fin mB ↦ compRightEmb P M j ∈ Q
    intRank (colSubmatrix B Q₂ᶜ) + intRank (colSubmatrix A (Pᶜ \ Q₁)) ≤
      intRank (colSubmatrix (compounded A B P M) Qᶜ) := by
  classical
  intro Q₁ Q₂
  let C : Matrix (Fin (rA + rB)) ↥Qᶜ ℚ :=
    (colSubmatrix (compounded A B P M) Qᶜ).map ((↑) : ℤ → ℚ)
  let rGroup : Fin (rA + rB) → Fin 2 := fun a ↦ if a.1 < rA then 1 else 0
  let cGroup : ↥Qᶜ → Fin 2 := fun k ↦ if k.1.1 < mA - #P then 1 else 0
  have hbt : C.IsLowerBlockTriangularBy rGroup cGroup := by
    intro a k hak
    have ha : ¬ a.1 < rA := by
      intro h
      have h1 : rGroup a = 1 := by simp [rGroup, h]
      rw [h1, Fin.lt_def] at hak
      have hlt := (cGroup k).2
      simp only [Fin.val_one] at hak
      omega
    have hk : k.1.1 < mA - #P := by
      by_contra h
      simp only [rGroup, ha, ↓reduceIte, cGroup, h] at hak
      exact lt_irrefl _ hak
    have ha_eq : a = Fin.natAdd rA ⟨a.1 - rA, by omega⟩ := Fin.ext (by simp; omega)
    simp only [C, map_apply, colSubmatrix_apply]
    rw [ha_eq, compounded_bot_lt _ _ _ _ _ hk, Int.cast_zero]
  have hsum := hbt.sum_rank_diagFiberBlock_le
  rw [Fin.sum_univ_two] at hsum
  have h0 : (C.diagFiberBlock rGroup cGroup 0).rank = intRank (colSubmatrix B Q₂ᶜ) := by
    let eR : Fin rB ≃ {a : Fin (rA + rB) // rGroup a = 0} :=
      { toFun := fun b ↦ ⟨Fin.natAdd rA b, by simp [rGroup]⟩
        invFun := fun a ↦
          have ha : ¬ a.1.1 < rA := by
            intro h
            have h1 : rGroup a.1 = 1 := by simp [rGroup, h]
            rw [a.2] at h1; exact absurd h1 (by decide)
          ⟨a.1.1 - rA, by omega⟩
        left_inv := fun b ↦ Fin.ext (by simp)
        right_inv := fun a ↦ by
          have ha : ¬ a.1.1 < rA := by
            intro h
            have h1 : rGroup a.1 = 1 := by simp [rGroup, h]
            rw [a.2] at h1; exact absurd h1 (by decide)
          exact Subtype.ext (Fin.ext (by simp; omega)) }
    let eC : ↥Q₂ᶜ ≃ {k : ↥Qᶜ // cGroup k = 0} :=
      { toFun := fun j ↦
          have hjge : mA - #P ≤ (compRightEmb P M j.1).1 := card_sub_le_compRightEmb P M j.1
          have hnlt : ¬ (compRightEmb P M j.1).1 < mA - #P := Nat.not_lt_of_ge hjge
          ⟨⟨compRightEmb P M j.1, Finset.mem_compl.mpr fun hmem ↦
            Finset.mem_compl.mp j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩,
            by simp [cGroup, hnlt]⟩
        invFun := fun k ↦
          have hkge : mA - #P ≤ k.1.1.1 := by
            by_contra h
            have h1 : cGroup k.1 = 1 := by simp [cGroup, Nat.lt_of_not_le h]
            rw [k.2] at h1; exact absurd h1 (by decide)
          ⟨compRightInv P M k.1.1 hkge, Finset.mem_compl.mpr fun hmem ↦ by
            have hmem' := (Finset.mem_filter.mp hmem).2
            rw [compRightEmb_compRightInv] at hmem'
            exact Finset.mem_compl.mp k.1.2 hmem'⟩
        left_inv := fun j ↦ Subtype.ext (compRightInv_compRightEmb P M j.1)
        right_inv := fun k ↦ by
          have hkge : mA - #P ≤ k.1.1.1 := by
            by_contra h
            have h1 : cGroup k.1 = 1 := by simp [cGroup, Nat.lt_of_not_le h]
            rw [k.2] at h1; exact absurd h1 (by decide)
          exact Subtype.ext (Subtype.ext (compRightEmb_compRightInv P M k.1.1 hkge)) }
    have hsub : (C.diagFiberBlock rGroup cGroup 0).submatrix eR eC =
        (colSubmatrix B Q₂ᶜ).map ((↑) : ℤ → ℚ) := by
      ext b j
      simp [C, diagFiberBlock_apply, eR, eC]
    rw [intRank_def, ← hsub, rank_submatrix]
  have h1 : (C.diagFiberBlock rGroup cGroup 1).rank = intRank (colSubmatrix A (Pᶜ \ Q₁)) := by
    let eR : Fin rA ≃ {a : Fin (rA + rB) // rGroup a = 1} :=
      { toFun := fun a ↦ ⟨Fin.castAdd rB a, by simp [rGroup]⟩
        invFun := fun a ↦ ⟨a.1.1, by
          by_contra h
          have h0 : rGroup a.1 = 0 := by simp [rGroup, h]
          rw [a.2] at h0; exact absurd h0 (by decide)⟩
        left_inv := fun a ↦ Fin.ext rfl
        right_inv := fun a ↦ Subtype.ext (Fin.ext rfl) }
    let eC : ↥(Pᶜ \ Q₁) ≃ {k : ↥Qᶜ // cGroup k = 1} :=
      { toFun := fun i ↦
          have hiP : i.1 ∉ P := Finset.mem_compl.mp (Finset.mem_sdiff.mp i.2).1
          have hiQ : i.1 ∉ Q₁ := (Finset.mem_sdiff.mp i.2).2
          have hlt : (compLeftEmb P M i.1).1 < mA - #P :=
            (compLeftEmb_lt_card_sdiff_iff P M i.1).mpr hiP
          ⟨⟨compLeftEmb P M i.1, Finset.mem_compl.mpr fun hmem ↦
            hiQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩,
            by simp [cGroup, hlt]⟩
        invFun := fun k ↦
          have hklt' : k.1.1.1 < mA - #P := by
            by_contra h
            have h0 : cGroup k.1 = 0 := by simp [cGroup, h]
            rw [k.2] at h0; exact absurd h0 (by decide)
          have hPA := card_le_cols_left P
          have hklt : k.1.1.1 < mA := lt_of_lt_of_le hklt' (Nat.sub_le _ _)
          let i := compLeftInv P mB k.1.1 hklt
          have hi_eq : compLeftEmb P M i = k.1.1 := compLeftEmb_compLeftInv P M k.1.1 hklt
          have hi_nP : i ∉ P :=
            (compLeftEmb_lt_card_sdiff_iff P M i).mp (hi_eq ▸ hklt')
          have hi_nQ₁ : i ∉ Q₁ := fun hmem ↦ by
            have hmem' := (Finset.mem_filter.mp hmem).2
            rw [hi_eq] at hmem'
            exact Finset.mem_compl.mp k.1.2 hmem'
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hi_nP, hi_nQ₁⟩⟩
        left_inv := fun i ↦ Subtype.ext (compLeftInv_compLeftEmb P M i.1)
        right_inv := fun k ↦ by
          have hklt' : k.1.1.1 < mA - #P := by
            by_contra h
            have h0 : cGroup k.1 = 0 := by simp [cGroup, h]
            rw [k.2] at h0; exact absurd h0 (by decide)
          have hPA := card_le_cols_left P
          exact Subtype.ext (Subtype.ext
            (compLeftEmb_compLeftInv P M k.1.1 (lt_of_lt_of_le hklt' (Nat.sub_le _ _)))) }
    have hsub : (C.diagFiberBlock rGroup cGroup 1).submatrix eR eC =
        (colSubmatrix A (Pᶜ \ Q₁)).map ((↑) : ℤ → ℚ) := by
      ext a i
      simp [C, diagFiberBlock_apply, eR, eC]
    rw [intRank_def, ← hsub, rank_submatrix]
  rw [← h0, ← h1]
  exact hsum

/-- Rank lower bound for an unpunctured compounded matrix `A ×_M B`:
`rk(A) + rk(B^{\bar M(P)}) ≤ rk(A ×_M B)`. -/
theorem intRank_compounded_ge {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    intRank A + intRank (colSubmatrix B (compRightImg P M)ᶜ) ≤ intRank (compounded A B P M) := by
  have h := compMatRankLB A B P M ∅
  have h1 : (Finset.univ.filter fun i : Fin mA ↦ compLeftEmb P M i ∈ (∅ : Finset _)) = ∅ := by
    ext; simp
  have h2 : (Finset.univ.filter fun j : Fin mB ↦ compRightEmb P M j ∈ (∅ : Finset _)) = ∅ := by
    ext; simp
  dsimp only at h
  rw [h1, h2] at h
  have hc1 : (∅ : Finset (Fin mA))ᶜ = Finset.univ := Finset.compl_empty
  have hc2 : (∅ : Finset (Fin (mA + mB - #P)))ᶜ = Finset.univ := Finset.compl_empty
  rw [hc1, hc2, Finset.sdiff_empty, intRank_colSubmatrix_univ, intRank_colSubmatrix_univ] at h
  exact h

/-- Swapped rank lower bound for an unpunctured compounded matrix `A ×_M B`:
`rk(B) + rk(A^{\bar P}) ≤ rk(A ×_M B)`. -/
theorem intRank_compounded_ge_swap {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (P : Finset (Fin mA)) (M : ↥P ↪ Fin mB) :
    intRank B + intRank (colSubmatrix A Pᶜ) ≤ intRank (compounded A B P M) := by
  have h := compMatRankLB_swap A B P M ∅
  have h1 : (Finset.univ.filter fun i : Fin mA ↦ compLeftEmb P M i ∈ (∅ : Finset _)) = ∅ := by
    ext; simp
  have h2 : (Finset.univ.filter fun j : Fin mB ↦ compRightEmb P M j ∈ (∅ : Finset _)) = ∅ := by
    ext; simp
  dsimp only at h
  rw [h1, h2] at h
  have hc1 : (∅ : Finset (Fin mB))ᶜ = Finset.univ := Finset.compl_empty
  have hc2 : (∅ : Finset (Fin (mA + mB - #P)))ᶜ = Finset.univ := Finset.compl_empty
  rw [hc1, hc2, Finset.sdiff_empty, intRank_colSubmatrix_univ, intRank_colSubmatrix_univ] at h
  exact h

private lemma intRank_pos_of_entry_ne_zero {r m : Type*} [Fintype m]
    {A : Matrix r m ℤ} {i : r} {j : m} (hij : A i j ≠ 0) : 0 < intRank A := by
  classical
  refine Nat.pos_of_ne_zero fun hr0 ↦ ?_
  have hbot : LinearMap.range (A.map ((↑) : ℤ → ℚ)).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [← Matrix.rank, ← intRank_def]; exact hr0)
  have hmem : (A.map ((↑) : ℤ → ℚ)).mulVecLin (Pi.single j 1) ∈
      LinearMap.range (A.map ((↑) : ℤ → ℚ)).mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hi := congrFun hmem i
  simp only [coe_mulVecLin, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_apply, Pi.zero_apply,
    Int.cast_eq_zero] at hi
  exact hij hi

private def erratumMat : Matrix (Fin 1) (Fin 2) ℤ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private def erratumP : Finset (Fin 2) := {0}

private lemma card_erratumP : #erratumP = 1 := Finset.card_singleton 0

private def erratumM : ↥erratumP ↪ Fin 2 :=
  ⟨fun _ ↦ 0, fun p₁ p₂ _ ↦ Subtype.ext
    ((Finset.mem_singleton.mp p₁.2).trans (Finset.mem_singleton.mp p₂.2).symm)⟩

private def erratumQ : Finset (Fin (2 + 2 - #erratumP)) := {⟨1, by rw [card_erratumP]; decide⟩}

/-- **Raw-index slicing witness for `\label{lemma:compMatRankLB}`:**
When `Q₁ = Q ∩ [mA]` and `Q₂ = Q \ Q₁` are taken using raw column indices (ignoring the
permutation `\rho_A` moving `[mA] \ P` before `P` and the `|P|` offset on the right block), the
claimed inequality `rk((A ×_M B)^{\bar Q}) ≥ rk(A^{[mA] \ Q₁}) + rk(B^{\bar M(P) \ Q₂})` fails
for `A = B = [1 0]`, `P = {0}`, `M : 0 ↦ 0`, and `Q = {1}`. -/
theorem erratum_compMatRankLB_raw_index_counterexample :
    ∃ (A B : Matrix (Fin 1) (Fin 2) ℤ) (P : Finset (Fin 2)) (M : ↥P ↪ Fin 2)
      (Q : Finset (Fin (2 + 2 - #P))) (Q₁ Q₂ : Finset (Fin 2)),
      P = {0} ∧ (Finset.image Fin.val Q : Finset ℕ) = {1} ∧
        Q₁ = (Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) ∈ Finset.image Fin.val Q) ∧
        Q₂ = (Finset.univ.filter fun j : Fin 2 ↦ 2 + (j : ℕ) ∈ Finset.image Fin.val Q) ∧
        Q₁ = {1} ∧ Q₂ = ∅ ∧
        intRank (colSubmatrix (compounded A B P M) Qᶜ) = 0 ∧
        intRank (colSubmatrix (compounded A B P M) Qᶜ) <
          intRank (colSubmatrix A Q₁ᶜ) +
            intRank (colSubmatrix B ((compRightImg P M)ᶜ \ Q₂)) := by
  have hcardP : #erratumP = 1 := card_erratumP
  have hL1_val : (compLeftEmb erratumP erratumM 1).1 = 0 := by
    have h1 : (1 : Fin 2) ∉ erratumP := by decide
    rw [compLeftEmb_val_of_notMem erratumP erratumM h1]
    have hlt := ((leftComplOrderIso erratumP).symm ⟨1, Finset.mem_compl.mpr h1⟩).2
    omega
  have hR1_val : (compRightEmb erratumP erratumM 1).1 = 2 := by
    have h1 : (1 : Fin 2) ∉ compRightImg erratumP erratumM := by
      intro hmem
      obtain ⟨p, hp⟩ := (mem_compRightImg erratumP erratumM 1).mp hmem
      have hp0 : erratumM p = 0 := rfl
      rw [hp0] at hp
      exact absurd hp (by decide)
    rw [compRightEmb_val_of_notMem erratumP erratumM h1]
    have hlt := ((rightComplOrderIso erratumP erratumM).symm ⟨1, Finset.mem_compl.mpr h1⟩).2
    omega
  have hzero : colSubmatrix (compounded erratumMat erratumMat erratumP erratumM) erratumQᶜ = 0 := by
    ext a k
    have hk_ne : k.1.1 ≠ 1 := by
      intro hk1
      have hmem : k.1 ∈ erratumQ := by
        simp only [erratumQ, Finset.mem_singleton]
        exact Fin.ext hk1
      exact Finset.mem_compl.mp k.2 hmem
    have hk_lt := k.1.2
    have hk_cases : k.1.1 = 0 ∨ k.1.1 = 2 := by omega
    rcases hk_cases with hk0 | hk2
    · have hk_eq : k.1 = compLeftEmb erratumP erratumM 1 := Fin.ext (hk0.trans hL1_val.symm)
      have ha_cases : a = Fin.castAdd 1 0 ∨ a = Fin.natAdd 1 0 := by
        fin_cases a <;> [left; right] <;> rfl
      rcases ha_cases with rfl | rfl
      · simp only [colSubmatrix_apply, hk_eq, compounded_top_compLeftEmb]
        simp [erratumMat]
      · simp only [colSubmatrix_apply]
        exact compounded_bot_lt erratumMat erratumMat erratumP erratumM 0
          (by simp only [hk0, hcardP]; omega)
    · have hk_eq : k.1 = compRightEmb erratumP erratumM 1 := Fin.ext (hk2.trans hR1_val.symm)
      have ha_cases : a = Fin.castAdd 1 0 ∨ a = Fin.natAdd 1 0 := by
        fin_cases a <;> [left; right] <;> rfl
      rcases ha_cases with rfl | rfl
      · simp only [colSubmatrix_apply]
        exact compounded_top_ge erratumMat erratumMat erratumP erratumM 0 (by simp [hk2])
      · simp only [colSubmatrix_apply, hk_eq, compounded_bot_compRightEmb]
        simp [erratumMat]
  have hrank0 : intRank (colSubmatrix (compounded erratumMat erratumMat erratumP erratumM)
      erratumQᶜ) = 0 := by
    rw [hzero, intRank_zero]
  have hQimg : (Finset.image Fin.val erratumQ : Finset ℕ) = {1} := by
    simp [erratumQ]
  have hQ₁ : (Finset.univ.filter fun i : Fin 2 ↦
      (i : ℕ) ∈ Finset.image Fin.val erratumQ) = {1} := by
    rw [hQimg]; decide
  have hQ₂ : (Finset.univ.filter fun j : Fin 2 ↦
      2 + (j : ℕ) ∈ Finset.image Fin.val erratumQ) = ∅ := by
    rw [hQimg]; decide
  let j₀ : ↥({1} : Finset (Fin 2))ᶜ := ⟨0, by decide⟩
  have hpos : 0 < intRank (colSubmatrix erratumMat ({1} : Finset (Fin 2))ᶜ) :=
    intRank_pos_of_entry_ne_zero (i := 0) (j := j₀) (by simp [erratumMat, j₀])
  refine ⟨erratumMat, erratumMat, erratumP, erratumM, erratumQ, {1}, ∅, rfl, hQimg,
    hQ₁.symm, hQ₂.symm, rfl, rfl, hrank0, ?_⟩
  rw [hrank0]
  exact Nat.add_pos_left hpos _

private lemma compRightInv_subtype_notMem {m : ℕ} (Q : Finset (Fin m))
    {k : Fin (m + m - #Q)} (hk : m ≤ k.1) :
    compRightInv Q (Function.Embedding.subtype _) k (le_trans (Nat.sub_le _ _) hk) ∉ Q := by
  have heq := compRightEmb_compRightInv Q (Function.Embedding.subtype _) k
    (le_trans (Nat.sub_le _ _) hk)
  have hge : m ≤ (compRightEmb Q (Function.Embedding.subtype _)
      (compRightInv Q (Function.Embedding.subtype _) k (le_trans (Nat.sub_le _ _) hk))).1 := by
    rw [heq]; exact hk
  simpa using (compRightEmb_ge_mA_iff Q (Function.Embedding.subtype _) _).mp hge

/-- **Exact rank of the self-compounded matrix (`\label{lemma:compMatRankUB}`):**
`rk(A ×_{id_Q} A) = rk(A) + rk(A^{\bar Q})`. -/
theorem intRank_compoundedSelf {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    intRank (compoundedSelf A Q) = intRank A + intRank (colSubmatrix A Qᶜ) := by
  classical
  refine le_antisymm ?_ ?_
  · let Mℚ : Matrix (Fin (r + r)) (Fin (m + m - #Q)) ℚ :=
      (compoundedSelf A Q).map ((↑) : ℤ → ℚ)
    let Aℚ : Matrix (Fin r) (Fin m) ℚ := A.map ((↑) : ℤ → ℚ)
    let Acℚ : Matrix (Fin r) ↥Qᶜ ℚ := (colSubmatrix A Qᶜ).map ((↑) : ℤ → ℚ)
    let idQ : ↥Q ↪ Fin m := Function.Embedding.subtype _
    let L₁ : (Fin m → ℚ) →ₗ[ℚ] (Fin (m + m - #Q) → ℚ) :=
      { toFun := fun w k ↦ if hk : k.1 < m then w (compLeftInv Q m k hk) else 0
        map_add' := fun u v ↦ funext fun k ↦ by
          by_cases hk : k.1 < m <;> simp [hk]
        map_smul' := fun c u ↦ funext fun k ↦ by
          by_cases hk : k.1 < m <;> simp [hk] }
    let L₂ : (↥Qᶜ → ℚ) →ₗ[ℚ] (Fin (m + m - #Q) → ℚ) :=
      { toFun := fun w k ↦
          if hk1 : k.1 < m - #Q then -w ((leftComplOrderIso Q) ⟨k.1, hk1⟩)
          else if hk2 : m ≤ k.1 then
            w ⟨compRightInv Q idQ k (le_trans (Nat.sub_le _ _) hk2),
              Finset.mem_compl.mpr (compRightInv_subtype_notMem Q hk2)⟩
          else 0
        map_add' := fun u v ↦ funext fun k ↦ by
          by_cases hk1 : k.1 < m - #Q
          · simp [hk1]; ring
          · by_cases hk2 : m ≤ k.1 <;> simp [hk1, hk2]
        map_smul' := fun c u ↦ funext fun k ↦ by
          by_cases hk1 : k.1 < m - #Q
          · simp [hk1]
          · by_cases hk2 : m ≤ k.1 <;> simp [hk1, hk2] }
    have hrange : LinearMap.range Mℚᵀ.mulVecLin ≤
        Submodule.map L₁ (LinearMap.range Aℚᵀ.mulVecLin) ⊔
          Submodule.map L₂ (LinearMap.range Acℚᵀ.mulVecLin) := by
      rintro _ ⟨v, rfl⟩
      let v₁ : Fin r → ℚ := fun a ↦ v (Fin.castAdd r a)
      let v₂ : Fin r → ℚ := fun a ↦ v (Fin.natAdd r a)
      have heq : Mℚᵀ.mulVecLin v = L₁ (Aℚᵀ.mulVecLin (v₁ + v₂)) + L₂ (Acℚᵀ.mulVecLin v₂) := by
        ext k
        simp only [coe_mulVecLin, Pi.add_apply, mulVec, dotProduct, transpose_apply,
          LinearMap.coe_mk, AddHom.coe_mk, L₁, L₂]
        rw [Fin.sum_univ_add]
        change (∑ a : Fin r, Mℚ (Fin.castAdd r a) k * v₁ a) +
            (∑ a : Fin r, Mℚ (Fin.natAdd r a) k * v₂ a) = _
        by_cases hk2 : k.1 < m
        · by_cases hk1 : k.1 < m - #Q
          · have hinv : compLeftInv Q m k hk2 = ((leftComplOrderIso Q) ⟨k.1, hk1⟩).1 := by
              simp [compLeftInv, hk1]
            have hcol : compLeftEmb Q idQ ((leftComplOrderIso Q) ⟨k.1, hk1⟩).1 = k := by
              rw [← hinv, compLeftEmb_compLeftInv]
            have htop (a : Fin r) : Mℚ (Fin.castAdd r a) k =
                Aℚ a ((leftComplOrderIso Q) ⟨k.1, hk1⟩).1 := by
              simp only [Mℚ, Aℚ, map_apply, compoundedSelf_def]
              conv_lhs => rw [← hcol]
              rw [compounded_top_compLeftEmb]
            have hbot (a : Fin r) : Mℚ (Fin.natAdd r a) k = 0 := by
              simp only [Mℚ, map_apply, compoundedSelf_def]
              rw [compounded_bot_lt _ _ _ _ _ hk1, Int.cast_zero]
            simp only [hk2, ↓reduceDIte, hk1, hinv, htop, hbot, zero_mul, Finset.sum_const_zero,
              add_zero, Acℚ, colSubmatrix_apply, Aℚ, map_apply, mul_add, Finset.sum_add_distrib]
            change (∑ x : Fin r, (A x ((leftComplOrderIso Q) ⟨k.1, hk1⟩).1 : ℚ) * v₁ x) =
              (∑ x : Fin r, (A x ((leftComplOrderIso Q) ⟨k.1, hk1⟩).1 : ℚ) * v₁ x) +
              (∑ x : Fin r, (A x ((leftComplOrderIso Q) ⟨k.1, hk1⟩).1 : ℚ) * v₂ x) +
              -(∑ x : Fin r, (A x ((leftComplOrderIso Q) ⟨k.1, hk1⟩).1 : ℚ) * v₂ x)
            rw [add_assoc, add_neg_cancel, add_zero]
          · have hinv_mem : compLeftInv Q m k hk2 ∈ Q := by
              by_contra hni
              have hlt := (compLeftEmb_lt_card_sdiff_iff Q idQ (compLeftInv Q m k hk2)).mpr hni
              rw [compLeftEmb_compLeftInv] at hlt
              exact hk1 hlt
            have hcolL : compLeftEmb Q idQ (compLeftInv Q m k hk2) = k :=
              compLeftEmb_compLeftInv Q idQ k hk2
            have hcolR : compRightEmb Q idQ (compLeftInv Q m k hk2) = k :=
              ((compLeftEmb_eq_compRightEmb_iff Q idQ _ _).mpr ⟨hinv_mem, rfl⟩).symm.trans hcolL
            have htop (a : Fin r) : Mℚ (Fin.castAdd r a) k = Aℚ a (compLeftInv Q m k hk2) := by
              simp only [Mℚ, Aℚ, map_apply, compoundedSelf_def]
              conv_lhs => rw [← hcolL]
              rw [compounded_top_compLeftEmb]
            have hbot (a : Fin r) : Mℚ (Fin.natAdd r a) k = Aℚ a (compLeftInv Q m k hk2) := by
              simp only [Mℚ, Aℚ, map_apply, compoundedSelf_def]
              conv_lhs => rw [← hcolR]
              rw [compounded_bot_compRightEmb]
            have hnle : ¬ m ≤ k.1 := Nat.not_le_of_lt hk2
            simp only [hk2, ↓reduceDIte, hk1, hnle, add_zero, htop, hbot, mul_add,
              Finset.sum_add_distrib]
        · have hm : m ≤ k.1 := Nat.le_of_not_lt hk2
          have hm_sub : m - #Q ≤ k.1 := le_trans (Nat.sub_le _ _) hm
          have hPA := card_le_cols_left Q
          have hn1 : ¬ k.1 < m - #Q := by omega
          have hcolR : compRightEmb Q idQ (compRightInv Q idQ k hm_sub) = k :=
            compRightEmb_compRightInv Q idQ k hm_sub
          have htop (a : Fin r) : Mℚ (Fin.castAdd r a) k = 0 := by
            simp only [Mℚ, map_apply, compoundedSelf_def]
            rw [compounded_top_ge _ _ _ _ _ hm, Int.cast_zero]
          have hbot (a : Fin r) : Mℚ (Fin.natAdd r a) k =
              Aℚ a (compRightInv Q idQ k hm_sub) := by
            simp only [Mℚ, Aℚ, map_apply, compoundedSelf_def]
            conv_lhs => rw [← hcolR]
            rw [compounded_bot_compRightEmb]
          simp only [hk2, ↓reduceDIte, hn1, hm, zero_mul, Finset.sum_const_zero, zero_add, htop,
            hbot, Acℚ, map_apply, colSubmatrix_apply, Aℚ]
      rw [heq]
      exact Submodule.add_mem_sup
        (Submodule.mem_map_of_mem ⟨v₁ + v₂, rfl⟩)
        (Submodule.mem_map_of_mem ⟨v₂, rfl⟩)
    let S₁ : Submodule ℚ (Fin (m + m - #Q) → ℚ) := Submodule.map L₁ (LinearMap.range Aℚᵀ.mulVecLin)
    let S₂ : Submodule ℚ (Fin (m + m - #Q) → ℚ) := Submodule.map L₂ (LinearMap.range Acℚᵀ.mulVecLin)
    calc intRank (compoundedSelf A Q)
        = Mℚ.rank := rfl
      _ = Mℚᵀ.rank := (rank_transpose Mℚ).symm
      _ = Module.finrank ℚ (LinearMap.range Mℚᵀ.mulVecLin) := rfl
      _ ≤ Module.finrank ℚ ↥(S₁ ⊔ S₂) := Submodule.finrank_mono hrange
      _ ≤ Module.finrank ℚ ↥S₁ + Module.finrank ℚ ↥S₂ :=
          Submodule.finrank_add_le_finrank_add_finrank S₁ S₂
      _ ≤ Module.finrank ℚ (LinearMap.range Aℚᵀ.mulVecLin) +
            Module.finrank ℚ (LinearMap.range Acℚᵀ.mulVecLin) :=
          add_le_add (Submodule.finrank_map_le L₁ _) (Submodule.finrank_map_le L₂ _)
      _ = intRank A + intRank (colSubmatrix A Qᶜ) := by
          rw [← Matrix.rank, ← Matrix.rank, rank_transpose, rank_transpose]; rfl
  · have h := intRank_compounded_ge A A Q (Function.Embedding.subtype _)
    rw [compRightImg_subtype] at h
    exact h

private lemma compLeftEmb_subtype_eq_compRightEmb_of_mem {m : ℕ} (Q : Finset (Fin m))
    {i : Fin m} (hi : i ∈ Q) :
    compLeftEmb Q (Function.Embedding.subtype _) i =
      compRightEmb Q (Function.Embedding.subtype _) i :=
  (compLeftEmb_eq_compRightEmb_iff Q (Function.Embedding.subtype _) i i).mpr ⟨hi, rfl⟩

/-- **Positivity of the self-compounded matrix (`\label{lemma:compMatPos}`):**
If `A` is positive and `A^{\bar Q} y = 0` has an everywhere-nonzero integer solution `y`, then
`compoundedSelf A Q` is positive. -/
theorem isPositive_compoundedSelf {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} {Q : Finset (Fin m)}
    (hA : IsPositive A) (hy : ∃ y : ↥Qᶜ → ℤ, colSubmatrix A Qᶜ *ᵥ y = 0 ∧ ∀ j, y j ≠ 0) :
    IsPositive (compoundedSelf A Q) := by
  let idQ : ↥Q ↪ Fin m := Function.Embedding.subtype _
  let liftVec (w : Fin m → ℤ) : Fin (m + m - #Q) → ℤ := fun k ↦
    if hk : k.1 < m then w (compLeftInv Q m k hk)
    else w (compRightInv Q idQ k (le_trans (Nat.sub_le _ _) (Nat.le_of_not_lt hk)))
  have hL (w : Fin m → ℤ) : liftVec w ∘ compLeftEmb Q idQ = w := funext fun i ↦ by
    simp [liftVec, compLeftEmb_lt_mA]
  have hR (w : Fin m → ℤ) : liftVec w ∘ compRightEmb Q idQ = w := funext fun j ↦ by
    change liftVec w (compRightEmb Q idQ j) = w j
    by_cases hj : (compRightEmb Q idQ j).1 < m
    · have hjQ : j ∈ Q := by
        by_contra hnj
        have hge := (compRightEmb_ge_mA_iff Q idQ j).mpr (by simpa [idQ] using hnj)
        omega
      rw [← compLeftEmb_subtype_eq_compRightEmb_of_mem Q hjQ]
      dsimp only [liftVec]
      rw [dite_eq_left (compLeftEmb_lt_mA Q idQ j), compLeftInv_compLeftEmb]
    · simp [liftVec, hj]
  refine ⟨?_, fun k₁ k₂ hne ↦ ?_⟩
  · obtain ⟨x, hx0, hxpos⟩ := hA.1
    refine ⟨liftVec x, ?_, fun k ↦ ?_⟩
    · rw [mem_solSet] at hx0 ⊢
      rw [compoundedSelf_def, compounded_mulVec_append, hL, hR, hx0]
      ext a
      rcases Nat.lt_or_ge a.1 r with ha | ha
      · exact (Fin.append_left (0 : Fin r → ℤ) (0 : Fin r → ℤ) ⟨a.1, ha⟩).symm ▸ rfl
      · have ha_eq : a = Fin.natAdd r ⟨a.1 - r, by omega⟩ := Fin.ext (by simp; omega)
        rw [ha_eq, Fin.append_right]; rfl
    · by_cases hk : k.1 < m
      · simp [liftVec, hk, hxpos]
      · simp [liftVec, hk, hxpos]
  · let colMap (k : Fin (m + m - #Q)) : Fin m :=
      if hk : k.1 < m then compLeftInv Q m k hk
      else compRightInv Q idQ k (le_trans (Nat.sub_le _ _) (Nat.le_of_not_lt hk))
    by_cases hcol : colMap k₁ ≠ colMap k₂
    · obtain ⟨w, hw0, hw_ne⟩ := hA.2 (colMap k₁) (colMap k₂) hcol
      refine ⟨liftVec w, ?_, ?_⟩
      · rw [mem_solSet] at hw0 ⊢
        rw [compoundedSelf_def, compounded_mulVec_append, hL, hR, hw0]
        ext a
        rcases Nat.lt_or_ge a.1 r with ha | ha
        · have ha_eq : a = Fin.castAdd r ⟨a.1, ha⟩ := Fin.ext rfl
          rw [ha_eq, Fin.append_left]; rfl
        · have ha_eq : a = Fin.natAdd r ⟨a.1 - r, by omega⟩ := Fin.ext (by simp; omega)
          rw [ha_eq, Fin.append_right]; rfl
      · have h_eq (k : Fin (m + m - #Q)) : liftVec w k = w (colMap k) := by
          by_cases hk : k.1 < m <;> simp [liftVec, colMap, hk]
        rw [h_eq, h_eq]
        exact hw_ne
    · push Not at hcol
      obtain ⟨y, hy0, hynz⟩ := hy
      let u : Fin (m + m - #Q) → ℤ := fun k ↦
        if hk1 : k.1 < m - #Q then
          y ((leftComplOrderIso Q) ⟨k.1, hk1⟩)
        else 0
      have huL : A *ᵥ (u ∘ compLeftEmb Q idQ) = 0 := by
        ext a
        simp only [mulVec, dotProduct, Function.comp_apply, Pi.zero_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Qᶜ)]
        have h1 : (∑ i ∈ Finset.univ.filter (· ∈ Qᶜ), A a i * u (compLeftEmb Q idQ i)) = 0 := by
          have hfilt : Finset.univ.filter (· ∈ Qᶜ) = Qᶜ := by ext i; simp
          rw [hfilt, ← Finset.sum_coe_sort Qᶜ]
          have hsub : ∀ i : ↥Qᶜ, A a i.1 * u (compLeftEmb Q idQ i.1) = A a i.1 * y i := by
            intro ⟨i, hi⟩
            have hi' : i ∉ Q := Finset.mem_compl.mp hi
            have hk1 : (compLeftEmb Q idQ i).1 < m - #Q :=
              (compLeftEmb_lt_card_sdiff_iff Q idQ i).mpr hi'
            have hidx : ⟨(compLeftEmb Q idQ i).1, hk1⟩ =
                (leftComplOrderIso Q).symm ⟨i, hi⟩ :=
              Fin.ext (compLeftEmb_val_of_notMem Q idQ hi')
            simp only [u, hk1, ↓reduceDIte, hidx, OrderIso.apply_symm_apply]
          simp only [hsub]
          simpa [mulVec, dotProduct, colSubmatrix_apply] using congrFun hy0 a
        have h2 : (∑ i ∈ Finset.univ.filter (· ∉ Qᶜ), A a i * u (compLeftEmb Q idQ i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hiQ : i ∈ Q := by simpa using (Finset.mem_filter.mp hi).2
          have hn : ¬ (compLeftEmb Q idQ i).1 < m - #Q := by
            rw [compLeftEmb_lt_card_sdiff_iff]; exact not_not.mpr hiQ
          simp [u, hn]
        rw [h1, h2, add_zero]
      have huR : A *ᵥ (u ∘ compRightEmb Q idQ) = 0 := by
        have hzero : u ∘ compRightEmb Q idQ = 0 := funext fun j ↦ by
          have hge := card_sub_le_compRightEmb Q idQ j
          have hn : ¬ (compRightEmb Q idQ j).1 < m - #Q := Nat.not_lt_of_ge hge
          simp [u, hn]
        rw [hzero, mulVec_zero]
      have hu0 : (compoundedSelf A Q) *ᵥ u = 0 := by
        rw [compoundedSelf_def, compounded_mulVec_append, huL, huR]
        ext a
        rcases Nat.lt_or_ge a.1 r with ha | ha
        · have ha_eq : a = Fin.castAdd r ⟨a.1, ha⟩ := Fin.ext rfl
          rw [ha_eq, Fin.append_left]; rfl
        · have ha_eq : a = Fin.natAdd r ⟨a.1 - r, by omega⟩ := Fin.ext (by simp; omega)
          rw [ha_eq, Fin.append_right]; rfl
      have hPA := card_le_cols_left Q
      by_cases h1 : k₁.1 < m <;> by_cases h2 : k₂.1 < m
      · have heq : k₁ = k₂ := by
          calc k₁ = compLeftEmb Q idQ (colMap k₁) := by
                simp [colMap, h1]
            _ = compLeftEmb Q idQ (colMap k₂) := congrArg (compLeftEmb Q idQ) hcol
            _ = k₂ := by simp [colMap, h2]
        exact absurd heq hne
      · have hk₂ : m ≤ k₂.1 := Nat.le_of_not_lt h2
        have hcolR : compRightEmb Q idQ (colMap k₂) = k₂ := by
          simp [colMap, h2]
        have hi_nmem : colMap k₂ ∉ Q := by
          rw [← hcolR] at hk₂
          simpa [idQ] using (compRightEmb_ge_mA_iff Q idQ (colMap k₂)).mp hk₂
        have hk₁ : k₁.1 < m - #Q := by
          have hcolL : compLeftEmb Q idQ (colMap k₁) = k₁ := by simp [colMap, h1]
          rw [← hcolL, compLeftEmb_lt_card_sdiff_iff, hcol]
          exact hi_nmem
        refine ⟨u, hu0, ?_⟩
        have hu1 : u k₁ ≠ 0 := by
          simp only [u, hk₁, ↓reduceDIte]
          exact hynz _
        have hu2 : u k₂ = 0 := by
          have hn : ¬ k₂.1 < m - #Q := by omega
          simp [u, hn]
        rw [hu2]
        exact hu1
      · have hk₁ : m ≤ k₁.1 := Nat.le_of_not_lt h1
        have hcolR : compRightEmb Q idQ (colMap k₁) = k₁ := by
          simp [colMap, h1]
        have hi_nmem : colMap k₁ ∉ Q := by
          rw [← hcolR] at hk₁
          simpa [idQ] using (compRightEmb_ge_mA_iff Q idQ (colMap k₁)).mp hk₁
        have hk₂ : k₂.1 < m - #Q := by
          have hcolL : compLeftEmb Q idQ (colMap k₂) = k₂ := by simp [colMap, h2]
          rw [← hcolL, compLeftEmb_lt_card_sdiff_iff, ← hcol]
          exact hi_nmem
        refine ⟨u, hu0, ?_⟩
        have hu1 : u k₁ = 0 := by
          have hn : ¬ k₁.1 < m - #Q := by omega
          simp [u, hn]
        have hu2 : u k₂ ≠ 0 := by
          simp only [u, hk₂, ↓reduceDIte]
          exact hynz _
        rw [hu1]
        exact hu2.symm
      · have heq : k₁ = k₂ := by
          calc k₁ = compRightEmb Q idQ (colMap k₁) := by
                simp [colMap, h1]
            _ = compRightEmb Q idQ (colMap k₂) := congrArg (compRightEmb Q idQ) hcol
            _ = k₂ := by simp [colMap, h2]
        exact absurd heq hne

/-- If `A` is positive and abundant and `#Q = 1`, then `compoundedSelf A Q` is positive. -/
theorem isPositive_compoundedSelf_of_isAbundant_card_eq_one {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Q : Finset (Fin m)}
    (hA : IsPositive A) (hAb : IsAbundant A) (hQ : #Q = 1) :
    IsPositive (compoundedSelf A Q) := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hQ
  have hcompl : ({i} : Finset (Fin m))ᶜ = Finset.univ.erase i := by
    ext j; simp
  refine isPositive_compoundedSelf hA ?_
  rw [hcompl]
  exact hAb.exists_ne_zero_sol_colSubmatrix_erase i

end CompoundedRankAndPositivity

end Papers.arxiv_2111_03526

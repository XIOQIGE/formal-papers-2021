module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2101_04148.Defs

/-!
# Convex-Classes, Non-Convex Witnesses, Full-Row Nesting, and a 4-Matrix Class

Formalization of the convex-class structure theory and examples in Section 4 of
Richard A. Brualdi and Geir Dahl, *Convex $(0,1)$-Matrices and Their Epitopes*
(`arXiv:2101.04148v1`), covering Theorem `\ref{thm:convex-class}` (pairwise interval trichotomy,
size inclusion, interchange restriction, disjoint-support consequences, and a counterexample to
the adjacent-singleton prose remark), Example `\ref{ex:nonconvex}`, full-row and full-column
nesting, and the explicit 4-matrix convex-class for `R = (1,4,6,4,1)`, `S = (1,2,4,4,3,2)`.

## Main declarations

* `Papers.arxiv_2101_04148.IsConvexClass.rowSupport_trichotomy` and
  `Papers.arxiv_2101_04148.IsConvexClass.colSupport_trichotomy`: pairwise interval trichotomy
  in Theorem `\ref{thm:convex-class}`.
* `Papers.arxiv_2101_04148.IsConvexClass.rowSupport_subset_of_card_lt` and
  `Papers.arxiv_2101_04148.IsConvexClass.colSupport_subset_of_card_lt`: strict-cardinality
  inclusion consequence.
* `Papers.arxiv_2101_04148.IsConvexClass.interchange_lines` and
  `Papers.arxiv_2101_04148.IsConvexClass.exists_interchange_lines`: line restriction on
  interchanges inside a convex-class.
* `Papers.arxiv_2101_04148.IsConvexClass.card_eq_one_of_disjoint_rowSupport` and
  `Papers.arxiv_2101_04148.IsConvexClass.card_eq_one_of_disjoint_colSupport`: nonempty
  disjoint supports in a convex-class matrix must both have cardinality `1`.
* `Papers.arxiv_2101_04148.convexClass_adjacent_singleton_counterexample`: counterexample
  (`I₃`) to the prose remark in Section 4 claiming distinct singleton supports must be adjacent.
* `Papers.arxiv_2101_04148.ex_nonconvex_witnesses` and
  `Papers.arxiv_2101_04148.ex_nonconvex_lineSum_typo_empty`: verification of Example
  `\ref{ex:nonconvex}` (`A₁` and `A₂`, using corrected `S₂ = (3, 2)` for `A₂`, plus emptiness of
  the misprinted class `A((2, 1, 2), (3, 1))`).
* `Papers.arxiv_2101_04148.IsConvex.full_row_nesting`,
  `Papers.arxiv_2101_04148.IsConvex.exists_full_row_interval`,
  `Papers.arxiv_2101_04148.IsConvex.full_col_nesting`, and
  `Papers.arxiv_2101_04148.IsConvex.exists_full_col_interval`: contiguous full lines and
  nested supports above and below.
* `Papers.arxiv_2101_04148.exFourA`, `Papers.arxiv_2101_04148.exFourB`,
  `Papers.arxiv_2101_04148.exFourA'`, `Papers.arxiv_2101_04148.exFourB'`,
  `Papers.arxiv_2101_04148.zeroOneClass_exFour_eq`,
  `Papers.arxiv_2101_04148.isConvexClass_exFour`, and
  `Papers.arxiv_2101_04148.ncard_zeroOneClass_exFour`: the 4-matrix convex-class example for
  `R = (1,4,6,4,1)` and `S = (1,2,4,4,3,2)`.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2101.04148v1`),
lines 917–1009 (`\ref{thm:convex-class}`, `\ref{ex:nonconvex}`, full-row nesting, and the
4-matrix convex-class example).

## Formalization notes

1. In the proof of `\ref{thm:convex-class}` (`arXiv:2101.04148v1`, line 940), the prose states
   that conditions (i)–(iii) imply that if `|I| = |I'| = 1` and `I ≠ I'`, then `I = {k}` and
   `I' = {k + 1}` for some `k`. Condition (i) imposes no adjacency requirement on singleton
   intervals, and the `3 × 3` identity matrix in the convex-class `R = S = (1, 1, 1)` has
   non-adjacent singleton row supports `{0}` and `{2}`; see
   `convexClass_adjacent_singleton_counterexample` and `README.md` (`## Formalization Notes`).
2. In Example `\ref{ex:nonconvex}` (`arXiv:2101.04148v1`, line 955), the second example states
   `R = (2, 1, 2)` and `S = (3, 1)` for the `3 × 2` matrix `A₂ = [[1, 1], [1, 0], [1, 1]]`.
   Because `2 + 1 + 2 = 5 ≠ 4 = 3 + 1`, the class `\mathcal{A}((2, 1, 2), (3, 1))` is empty
   (see `ex_nonconvex_lineSum_typo_empty`); the true column sums of `A₂` are `S₂ = (3, 2)`. With
   `S₂ = ![3, 2]`, `A₂ ∈ \mathcal{A}(R₂, S₂)`, pairwise trichotomy holds, `A₂` is non-convex,
   and `\mathcal{A}(R₂, S₂)` is not a convex-class (`ex_nonconvex_witnesses`).
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 1. Support-interval helpers and Theorem `\ref{thm:convex-class}` -/

private lemma rowSupport_transpose_eq (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    rowSupport Aᵀ j = colSupport A j := by
  ext i; simp [Matrix.transpose_apply]

private lemma rowSupport_eq_Icc_of_isRowConvex {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsRowConvex A)
    {i : Fin m} (hne : (rowSupport A i).Nonempty) :
    ∃ a b : Fin n, a ≤ b ∧ rowSupport A i = Finset.Icc a b := by
  let a := (rowSupport A i).min' hne
  let b := (rowSupport A i).max' hne
  have ha : A i a = 1 := mem_rowSupport.mp (min'_mem _ hne)
  have hb : A i b = 1 := mem_rowSupport.mp (max'_mem _ hne)
  refine ⟨a, b, min'_le _ _ (max'_mem _ hne), ?_⟩
  ext j
  simp only [mem_rowSupport, Finset.mem_Icc]
  exact ⟨fun hj ↦ ⟨min'_le _ _ (mem_rowSupport.mpr hj), le_max' _ _ (mem_rowSupport.mpr hj)⟩,
    fun ⟨h1, h2⟩ ↦ hA.eq_one_of_le_of_le i h1 h2 ha hb⟩

private lemma shift_one_of_convexClass {R : Fin m → ℕ} {S : Fin n → ℕ}
    (hRS : IsConvexClass R S) {A : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S)
    {r₁ r₂ : Fin m} (hr_ne : r₁ ≠ r₂) {x₁ y₁ x₂ y₂ : Fin n}
    (hxy1 : x₁ ≤ y₁) (hxy2 : x₂ ≤ y₂)
    (hsup1 : rowSupport A r₁ = Finset.Icc x₁ y₁)
    (hsup2 : rowSupport A r₂ = Finset.Icc x₂ y₂)
    (_hnsub : ¬ (rowSupport A r₁ ⊆ rowSupport A r₂ ∨ rowSupport A r₂ ⊆ rowSupport A r₁))
    (hn11 : ¬ ((rowSupport A r₁).card = 1 ∧ (rowSupport A r₂).card = 1))
    (hxlt : x₁ < x₂) (hylt : y₁ < y₂) :
    x₂.1 = x₁.1 + 1 ∧ y₂.1 = y₁.1 + 1 := by
  have hAC : IsConvex A := (isConvexClass_iff R S).mp hRS A hA
  have hA11 : A r₁ x₁ = 1 :=
    mem_rowSupport.mp (hsup1 ▸ Finset.mem_Icc.mpr ⟨le_rfl, hxy1⟩)
  have hA12 : A r₁ y₂ = 0 := by
    apply eq_zero_of_ne_one hAC.isZeroOneValued
    intro hmem
    have : y₂ ∈ Finset.Icc x₁ y₁ := hsup1 ▸ mem_rowSupport.mpr hmem
    rw [Finset.mem_Icc] at this; omega
  have hA21 : A r₂ x₁ = 0 := by
    apply eq_zero_of_ne_one hAC.isZeroOneValued
    intro hmem
    have : x₁ ∈ Finset.Icc x₂ y₂ := hsup2 ▸ mem_rowSupport.mpr hmem
    rw [Finset.mem_Icc] at this; omega
  have hA22 : A r₂ y₂ = 1 :=
    mem_rowSupport.mp (hsup2 ▸ Finset.mem_Icc.mpr ⟨hxy2, le_rfl⟩)
  let B : Matrix (Fin m) (Fin n) ℕ :=
    if h : r₁ < r₂ then applyInterchange A r₁ r₂ x₁ y₂
    else applyInterchange A r₂ r₁ x₁ y₂
  have hxy_lt : x₁ < y₂ := lt_of_lt_of_le hxlt hxy2
  have hB_mem : B ∈ zeroOneClass R S := by
    dsimp [B]
    split_ifs with hlt
    · exact (isInterchange_applyInterchange hlt hxy_lt
        (Or.inl ⟨hA11, hA12, hA21, hA22⟩)).mem_zeroOneClass hA
    · exact (isInterchange_applyInterchange (lt_of_le_of_ne (not_lt.mp hlt) hr_ne.symm)
        hxy_lt (Or.inr ⟨hA21, hA22, hA11, hA12⟩)).mem_zeroOneClass hA
  have hBC : IsConvex B := (isConvexClass_iff R S).mp hRS B hB_mem
  have hB_r1_one : B r₁ y₂ = 1 := by
    dsimp [B]; split_ifs <;> simp [applyInterchange_apply, hA12]
  have hB_r2_one : B r₂ x₁ = 1 := by
    dsimp [B]; split_ifs <;> simp [applyInterchange_apply, hA21]
  have hB_eq1 : ∀ j : Fin n, j ≠ x₁ → j ≠ y₂ → B r₁ j = A r₁ j := by
    intro j hj1 hj2; dsimp [B]; split_ifs <;> simp [applyInterchange_apply, hj1, hj2]
  have hB_eq2 : ∀ j : Fin n, j ≠ x₁ → j ≠ y₂ → B r₂ j = A r₂ j := by
    intro j hj1 hj2; dsimp [B]; split_ifs <;> simp [applyInterchange_apply, hj1, hj2]
  have hbig : x₁ < y₁ ∨ x₂ < y₂ := by
    by_contra hnot
    push Not at hnot
    apply hn11
    rw [hsup1, hsup2, Fin.card_Icc, Fin.card_Icc]
    have he1 : y₁.1 = x₁.1 := le_antisymm hnot.1 hxy1
    have he2 : y₂.1 = x₂.1 := le_antisymm hnot.2 hxy2
    omega
  have hx_eq : x₂.1 = x₁.1 + 1 := by
    by_contra hgap
    have hx_gap : x₁.1 + 1 < x₂.1 := by omega
    by_cases hlen2 : x₂ < y₂
    · let xm : Fin n := ⟨x₁.1 + 1, by omega⟩
      have hxm_ne1 : xm ≠ x₁ := Fin.ne_of_val_ne (by dsimp [xm]; omega)
      have hxm_ne2 : xm ≠ y₂ := Fin.ne_of_val_ne (by dsimp [xm]; omega)
      have hB_xm_r2 : B r₂ xm = 0 := by
        rw [hB_eq2 xm hxm_ne1 hxm_ne2]
        apply eq_zero_of_ne_one hAC.isZeroOneValued
        intro hmem
        have : xm ∈ Finset.Icc x₂ y₂ := hsup2 ▸ mem_rowSupport.mpr hmem
        simp only [Finset.mem_Icc, Fin.le_def] at this
        dsimp [xm] at this; omega
      have hx2_ne1 : x₂ ≠ x₁ := ne_of_gt hxlt
      have hx2_ne2 : x₂ ≠ y₂ := ne_of_lt hlen2
      have hB_x2 : B r₂ x₂ = 1 := by
        rw [hB_eq2 x₂ hx2_ne1 hx2_ne2]
        exact mem_rowSupport.mp (hsup2 ▸ Finset.mem_Icc.mpr ⟨le_rfl, hxy2⟩)
      have h1 := hBC.row_eq_one_of_le_of_le r₂
        (show x₁ ≤ xm from Fin.le_iff_val_le_val.mpr (by dsimp [xm]; omega))
        (show xm ≤ x₂ from Fin.le_iff_val_le_val.mpr (by dsimp [xm]; omega)) hB_r2_one hB_x2
      omega
    · have hx2_eq_y2 : x₂ = y₂ := le_antisymm hxy2 (not_lt.mp hlen2)
      have hxy1_lt : x₁ < y₁ := hbig.resolve_right hlen2
      let xm : Fin n := ⟨x₁.1 + 1, by omega⟩
      have hA1m : A r₁ xm = 1 :=
        mem_rowSupport.mp (hsup1 ▸ Finset.mem_Icc.mpr
          ⟨Fin.le_iff_val_le_val.mpr (by dsimp [xm]; omega),
           Fin.le_iff_val_le_val.mpr (by dsimp [xm]; omega)⟩)
      have hA2m : A r₂ xm = 0 := by
        apply eq_zero_of_ne_one hAC.isZeroOneValued
        intro hmem
        have : xm ∈ Finset.Icc x₂ y₂ := hsup2 ▸ mem_rowSupport.mpr hmem
        simp only [Finset.mem_Icc, Fin.le_def] at this
        dsimp [xm] at this; omega
      have hxm_lt : xm < y₂ := Fin.lt_def.mpr (by dsimp [xm]; omega)
      let B' : Matrix (Fin m) (Fin n) ℕ :=
        if h : r₁ < r₂ then applyInterchange A r₁ r₂ xm y₂
        else applyInterchange A r₂ r₁ xm y₂
      have hB'_mem : B' ∈ zeroOneClass R S := by
        dsimp [B']
        split_ifs with hlt
        · exact (isInterchange_applyInterchange hlt hxm_lt
            (Or.inl ⟨hA1m, hA12, hA2m, hA22⟩)).mem_zeroOneClass hA
        · exact (isInterchange_applyInterchange (lt_of_le_of_ne (not_lt.mp hlt) hr_ne.symm)
            hxm_lt (Or.inr ⟨hA2m, hA22, hA1m, hA12⟩)).mem_zeroOneClass hA
      have hB'C : IsConvex B' := (isConvexClass_iff R S).mp hRS B' hB'_mem
      have hB'_x1 : B' r₁ x₁ = 1 := by
        have hx1_ne_xm : x₁ ≠ xm := Fin.ne_of_val_ne (by dsimp [xm]; omega)
        have hx1_ne_y2 : x₁ ≠ y₂ := ne_of_lt hxy_lt
        dsimp [B']; split_ifs <;> simp [applyInterchange_apply, hx1_ne_xm, hx1_ne_y2, hA11]
      have hB'_xm : B' r₁ xm = 0 := by
        dsimp [B']; split_ifs <;> simp [applyInterchange_apply, hA1m]
      have hB'_y2 : B' r₁ y₂ = 1 := by
        dsimp [B']; split_ifs <;> simp [applyInterchange_apply, hA12]
      have hmid := hB'C.row_eq_one_of_le_of_le r₁
        (show x₁ ≤ xm from Fin.le_iff_val_le_val.mpr (by dsimp [xm]; omega))
        hxm_lt.le hB'_x1 hB'_y2
      omega
  have hy_eq : y₂.1 = y₁.1 + 1 := by
    by_contra hgap
    have hy_gap : y₁.1 + 1 < y₂.1 := by omega
    by_cases hlen1 : x₁ < y₁
    · let ym : Fin n := ⟨y₂.1 - 1, by omega⟩
      have hym_ne1 : ym ≠ x₁ := Fin.ne_of_val_ne (by dsimp [ym]; omega)
      have hym_ne2 : ym ≠ y₂ := Fin.ne_of_val_ne (by dsimp [ym]; omega)
      have hB_ym_r1 : B r₁ ym = 0 := by
        rw [hB_eq1 ym hym_ne1 hym_ne2]
        apply eq_zero_of_ne_one hAC.isZeroOneValued
        intro hmem
        have : ym ∈ Finset.Icc x₁ y₁ := hsup1 ▸ mem_rowSupport.mpr hmem
        simp only [Finset.mem_Icc, Fin.le_def] at this
        dsimp [ym] at this; omega
      have hy1_ne1 : y₁ ≠ x₁ := ne_of_gt hlen1
      have hy1_ne2 : y₁ ≠ y₂ := ne_of_lt hylt
      have hB_y1 : B r₁ y₁ = 1 := by
        rw [hB_eq1 y₁ hy1_ne1 hy1_ne2]
        exact mem_rowSupport.mp (hsup1 ▸ Finset.mem_Icc.mpr ⟨hxy1, le_rfl⟩)
      have h1 := hBC.row_eq_one_of_le_of_le r₁
        (show y₁ ≤ ym from Fin.le_iff_val_le_val.mpr (by dsimp [ym]; omega))
        (show ym ≤ y₂ from Fin.le_iff_val_le_val.mpr (by dsimp [ym]; omega)) hB_y1 hB_r1_one
      omega
    · have hx1_eq_y1 : x₁ = y₁ := le_antisymm hxy1 (not_lt.mp hlen1)
      have hxy2_lt : x₂ < y₂ := hbig.resolve_left hlen1
      let ym : Fin n := ⟨y₂.1 - 1, by omega⟩
      have hA2m : A r₂ ym = 1 :=
        mem_rowSupport.mp (hsup2 ▸ Finset.mem_Icc.mpr
          ⟨Fin.le_iff_val_le_val.mpr (by dsimp [ym]; omega),
           Fin.le_iff_val_le_val.mpr (by dsimp [ym]; omega)⟩)
      have hA1m : A r₁ ym = 0 := by
        apply eq_zero_of_ne_one hAC.isZeroOneValued
        intro hmem
        have : ym ∈ Finset.Icc x₁ y₁ := hsup1 ▸ mem_rowSupport.mpr hmem
        simp only [Finset.mem_Icc, Fin.le_def] at this
        dsimp [ym] at this; omega
      have hx1_lt_ym : x₁ < ym := Fin.lt_def.mpr (by dsimp [ym]; omega)
      let B' : Matrix (Fin m) (Fin n) ℕ :=
        if h : r₁ < r₂ then applyInterchange A r₁ r₂ x₁ ym
        else applyInterchange A r₂ r₁ x₁ ym
      have hB'_mem : B' ∈ zeroOneClass R S := by
        dsimp [B']
        split_ifs with hlt
        · exact (isInterchange_applyInterchange hlt hx1_lt_ym
            (Or.inl ⟨hA11, hA1m, hA21, hA2m⟩)).mem_zeroOneClass hA
        · exact (isInterchange_applyInterchange (lt_of_le_of_ne (not_lt.mp hlt) hr_ne.symm)
            hx1_lt_ym (Or.inr ⟨hA21, hA2m, hA11, hA1m⟩)).mem_zeroOneClass hA
      have hB'C : IsConvex B' := (isConvexClass_iff R S).mp hRS B' hB'_mem
      have hB'_x1 : B' r₂ x₁ = 1 := by
        dsimp [B']; split_ifs <;> simp [applyInterchange_apply, hA21]
      have hB'_ym : B' r₂ ym = 0 := by
        dsimp [B']; split_ifs <;> simp [applyInterchange_apply, hA2m]
      have hB'_y2 : B' r₂ y₂ = 1 := by
        have hy2_ne_x1 : y₂ ≠ x₁ := ne_of_gt hxy_lt
        have hy2_ne_ym : y₂ ≠ ym := Fin.ne_of_val_ne (by dsimp [ym]; omega)
        dsimp [B']; split_ifs <;> simp [applyInterchange_apply, hy2_ne_x1, hy2_ne_ym, hA22]
      have hmid := hB'C.row_eq_one_of_le_of_le r₂ hx1_lt_ym.le
        (Fin.le_iff_val_le_val.mpr (by dsimp [ym]; omega)) hB'_x1 hB'_y2
      omega
  exact ⟨hx_eq, hy_eq⟩

/-- **Theorem (`\ref{thm:convex-class}`, horizontal intervals):** Let $\mathcal{A}(R, S)$ be a
convex-class and $A \in \mathcal{A}(R, S)$. For any two rows $i_1, i_2$ of $A$, at least one of
`(i)` $|I_1| = |I_2| = 1$, `(ii)` $I_1 \subseteq I_2$ or $I_2 \subseteq I_1$, or `(iii)` $I_1, I_2$
form a 1-shift pair holds. -/
theorem IsConvexClass.rowSupport_trichotomy {R : Fin m → ℕ} {S : Fin n → ℕ}
    (hRS : IsConvexClass R S) {A : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S)
    (i₁ i₂ : Fin m) :
    ((rowSupport A i₁).card = 1 ∧ (rowSupport A i₂).card = 1) ∨
    (rowSupport A i₁ ⊆ rowSupport A i₂ ∨ rowSupport A i₂ ⊆ rowSupport A i₁) ∨
    IsOneShiftPair (rowSupport A i₁) (rowSupport A i₂) := by
  have hAC : IsConvex A := (isConvexClass_iff R S).mp hRS A hA
  by_cases hzero : (rowSupport A i₁).card = 0 ∨ (rowSupport A i₂).card = 0
  · right; left
    rcases hzero with h1 | h2
    · left; rw [card_eq_zero.mp h1]; exact empty_subset _
    · right; rw [card_eq_zero.mp h2]; exact empty_subset _
  · push Not at hzero
    by_cases h11 : (rowSupport A i₁).card = 1 ∧ (rowSupport A i₂).card = 1
    · exact Or.inl h11
    · by_cases hsub : rowSupport A i₁ ⊆ rowSupport A i₂ ∨ rowSupport A i₂ ⊆ rowSupport A i₁
      · exact Or.inr (Or.inl hsub)
      · push Not at hsub
        right; right
        have hne_i : i₁ ≠ i₂ := by
          intro h; apply hsub.1; rw [h]
        obtain ⟨a₁, b₁, hab₁, hI₁⟩ :=
          rowSupport_eq_Icc_of_isRowConvex hAC.1 (card_pos.mp (Nat.pos_of_ne_zero hzero.1))
        obtain ⟨a₂, b₂, hab₂, hI₂⟩ :=
          rowSupport_eq_Icc_of_isRowConvex hAC.1 (card_pos.mp (Nat.pos_of_ne_zero hzero.2))
        have hlt_pairs : (a₁ < a₂ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ b₂ < b₁) := by
          rcases lt_trichotomy a₁ a₂ with ha | ha | ha
          · left
            refine ⟨ha, ?_⟩
            by_contra hnot
            apply hsub.2
            rw [hI₁, hI₂]
            exact Finset.Icc_subset_Icc ha.le (not_lt.mp hnot)
          · exfalso
            subst ha
            rcases le_total b₁ b₂ with hb | hb
            · apply hsub.1; rw [hI₁, hI₂]; exact Finset.Icc_subset_Icc le_rfl hb
            · apply hsub.2; rw [hI₁, hI₂]; exact Finset.Icc_subset_Icc le_rfl hb
          · right
            refine ⟨ha, ?_⟩
            by_contra hnot
            apply hsub.1
            rw [hI₁, hI₂]
            exact Finset.Icc_subset_Icc ha.le (not_lt.mp hnot)
        rcases hlt_pairs with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨hxa, hya⟩ :=
            shift_one_of_convexClass hRS hA hne_i hab₁ hab₂ hI₁ hI₂ (not_or.mpr hsub) h11 ha hb
          have h12 : a₁ < b₁ := lt_of_le_of_ne hab₁ fun heq ↦ by
            apply h11
            rw [hI₁, hI₂, Fin.card_Icc, Fin.card_Icc]
            have : b₁.1 = a₁.1 := congrArg Fin.val heq.symm
            omega
          refine ⟨a₁, b₁, h12, by omega, Or.inl ⟨hI₁, ?_⟩⟩
          rw [hI₂]
          congr 1 <;> ext <;> [exact hxa; exact hya]
        · obtain ⟨hxa, hya⟩ :=
            shift_one_of_convexClass hRS hA hne_i.symm hab₂ hab₁ hI₂ hI₁ (not_or.mpr hsub.symm)
              (fun h ↦ h11 ⟨h.2, h.1⟩) ha hb
          have h21 : a₂ < b₂ := lt_of_le_of_ne hab₂ fun heq ↦ by
            apply h11
            rw [hI₁, hI₂, Fin.card_Icc, Fin.card_Icc]
            have : b₂.1 = a₂.1 := congrArg Fin.val heq.symm
            omega
          refine ⟨a₂, b₂, h21, by omega, Or.inr ⟨hI₂, ?_⟩⟩
          rw [hI₁]
          congr 1 <;> ext <;> [exact hxa; exact hya]

/-- **Theorem (`\ref{thm:convex-class}`, vertical intervals):** Let $\mathcal{A}(R, S)$ be a
convex-class and $A \in \mathcal{A}(R, S)$. For any two columns $j_1, j_2$ of $A$, at least one
of `(i)` $|J_1| = |J_2| = 1$, `(ii)` $J_1 \subseteq J_2$ or $J_2 \subseteq J_1$, or `(iii)`
$J_1, J_2$ form a 1-shift pair holds. -/
theorem IsConvexClass.colSupport_trichotomy {R : Fin m → ℕ} {S : Fin n → ℕ}
    (hRS : IsConvexClass R S) {A : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S)
    (j₁ j₂ : Fin n) :
    ((colSupport A j₁).card = 1 ∧ (colSupport A j₂).card = 1) ∨
    (colSupport A j₁ ⊆ colSupport A j₂ ∨ colSupport A j₂ ⊆ colSupport A j₁) ∨
    IsOneShiftPair (colSupport A j₁) (colSupport A j₂) := by
  have hAT : Aᵀ ∈ zeroOneClass S R := ⟨fun j i ↦ hA.1 i j, hA.2.2, hA.2.1⟩
  have hrow := hRS.symm_transpose.rowSupport_trichotomy hAT j₁ j₂
  simpa only [rowSupport_transpose_eq] using hrow

/-- **Theorem (`\ref{thm:convex-class}`, row-size inclusion):** In a convex-class
$\mathcal{A}(R, S)$, whenever one row has strictly fewer ones than another, the smaller
horizontal interval is contained in the larger one. -/
theorem IsConvexClass.rowSupport_subset_of_card_lt {R : Fin m → ℕ} {S : Fin n → ℕ}
    (hRS : IsConvexClass R S) {A : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S)
    {i₁ i₂ : Fin m} (hlt : (rowSupport A i₁).card < (rowSupport A i₂).card) :
    rowSupport A i₁ ⊆ rowSupport A i₂ := by
  rcases hRS.rowSupport_trichotomy hA i₁ i₂ with ⟨h1, h2⟩ | (hsub | hsub) | hshift
  · omega
  · exact hsub
  · exfalso; have := card_le_card hsub; omega
  · exfalso; have := hshift.card_eq; omega

/-- **Theorem (`\ref{thm:convex-class}`, column-size inclusion):** In a convex-class
$\mathcal{A}(R, S)$, whenever one column has strictly fewer ones than another, the smaller
vertical interval is contained in the larger one. -/
theorem IsConvexClass.colSupport_subset_of_card_lt {R : Fin m → ℕ} {S : Fin n → ℕ}
    (hRS : IsConvexClass R S) {A : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S)
    {j₁ j₂ : Fin n} (hlt : (colSupport A j₁).card < (colSupport A j₂).card) :
    colSupport A j₁ ⊆ colSupport A j₂ := by
  have hAT : Aᵀ ∈ zeroOneClass S R := ⟨fun j i ↦ hA.1 i j, hA.2.2, hA.2.1⟩
  rw [← rowSupport_transpose_eq A j₁, ← rowSupport_transpose_eq A j₂]
  exact hRS.symm_transpose.rowSupport_subset_of_card_lt hAT
    (by simpa only [rowSupport_transpose_eq] using hlt)

/-- **Theorem (`\ref{thm:convex-class}`, interchange restriction):** Every `2 × 2` interchange in a
convex-class $\mathcal{A}(R, S)$ takes place in two rows (and two columns) that either each have a
single `1` or form a 1-shift pair. -/
theorem IsConvexClass.interchange_lines {R : Fin m → ℕ} {S : Fin n → ℕ}
    (hRS : IsConvexClass R S) {A : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (hswap : (A i₁ j₁ = 1 ∧ A i₁ j₂ = 0 ∧ A i₂ j₁ = 0 ∧ A i₂ j₂ = 1) ∨
      (A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0)) :
    (((rowSupport A i₁).card = 1 ∧ (rowSupport A i₂).card = 1) ∨
      IsOneShiftPair (rowSupport A i₁) (rowSupport A i₂)) ∧
    (((colSupport A j₁).card = 1 ∧ (colSupport A j₂).card = 1) ∨
      IsOneShiftPair (colSupport A j₁) (colSupport A j₂)) := by
  have h1 : (rowSupport A i₁).card = 1 ∧ (rowSupport A i₂).card = 1 ∨
      IsOneShiftPair (rowSupport A i₁) (rowSupport A i₂) := by
    rcases hRS.rowSupport_trichotomy hA i₁ i₂ with h11 | (hsub | hsub) | hshift
    · exact Or.inl h11
    · exfalso
      rcases hswap with ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩
      · have : j₁ ∈ rowSupport A i₂ := hsub (mem_rowSupport.mpr h11)
        rw [mem_rowSupport] at this; omega
      · have : j₂ ∈ rowSupport A i₂ := hsub (mem_rowSupport.mpr h12)
        rw [mem_rowSupport] at this; omega
    · exfalso
      rcases hswap with ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩
      · have : j₂ ∈ rowSupport A i₁ := hsub (mem_rowSupport.mpr h22)
        rw [mem_rowSupport] at this; omega
      · have : j₁ ∈ rowSupport A i₁ := hsub (mem_rowSupport.mpr h21)
        rw [mem_rowSupport] at this; omega
    · exact Or.inr hshift
  have h2 : (colSupport A j₁).card = 1 ∧ (colSupport A j₂).card = 1 ∨
      IsOneShiftPair (colSupport A j₁) (colSupport A j₂) := by
    rcases hRS.colSupport_trichotomy hA j₁ j₂ with h11 | (hsub | hsub) | hshift
    · exact Or.inl h11
    · exfalso
      rcases hswap with ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩
      · have : i₁ ∈ colSupport A j₂ := hsub (mem_colSupport.mpr h11)
        rw [mem_colSupport] at this; omega
      · have : i₂ ∈ colSupport A j₂ := hsub (mem_colSupport.mpr h21)
        rw [mem_colSupport] at this; omega
    · exfalso
      rcases hswap with ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩
      · have : i₂ ∈ colSupport A j₁ := hsub (mem_colSupport.mpr h22)
        rw [mem_colSupport] at this; omega
      · have : i₁ ∈ colSupport A j₁ := hsub (mem_colSupport.mpr h12)
        rw [mem_colSupport] at this; omega
    · exact Or.inr hshift
  exact ⟨h1, h2⟩

/-- Existential `IsInterchange` form of the convex-class interchange line restriction. -/
theorem IsConvexClass.exists_interchange_lines {R : Fin m → ℕ} {S : Fin n → ℕ}
    (hRS : IsConvexClass R S) {A B : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S)
    (hAB : IsInterchange A B) :
    ∃ i₁ i₂ : Fin m, ∃ j₁ j₂ : Fin n, i₁ < i₂ ∧ j₁ < j₂ ∧
      (∀ i : Fin m, ∀ j : Fin n, (i ≠ i₁ ∧ i ≠ i₂) ∨ (j ≠ j₁ ∧ j ≠ j₂) → B i j = A i j) ∧
      (((rowSupport A i₁).card = 1 ∧ (rowSupport A i₂).card = 1) ∨
        IsOneShiftPair (rowSupport A i₁) (rowSupport A i₂)) ∧
      (((colSupport A j₁).card = 1 ∧ (colSupport A j₂).card = 1) ∨
        IsOneShiftPair (colSupport A j₁) (colSupport A j₂)) := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, hswap, hout⟩ := hAB
  have hpat : (A i₁ j₁ = 1 ∧ A i₁ j₂ = 0 ∧ A i₂ j₁ = 0 ∧ A i₂ j₂ = 1) ∨
      (A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0) := by
    rcases hswap with h | h
    · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨hr, hc⟩ := hRS.interchange_lines hA hpat
  exact ⟨i₁, i₂, j₁, j₂, hi, hj, hout, hr, hc⟩

private lemma not_disjoint_of_isOneShiftPair {k : ℕ} {I I' : Finset (Fin k)}
    (h : IsOneShiftPair I I') : ¬ Disjoint I I' := by
  obtain ⟨a, b, hab, hb, hcase⟩ := h
  intro hdisj
  let x : Fin k := ⟨a.1 + 1, by omega⟩
  have hx1 : x ∈ Finset.Icc a b := Finset.mem_Icc.mpr
    ⟨Fin.le_iff_val_le_val.mpr (by dsimp [x]; omega),
     Fin.le_iff_val_le_val.mpr (by dsimp [x]; omega)⟩
  have hx2 : x ∈ Finset.Icc ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, hb⟩ :=
    Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_iff_val_le_val.mpr (by dsimp [x]; omega)⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Finset.disjoint_left.mp hdisj hx1 hx2
  · exact Finset.disjoint_left.mp hdisj hx2 hx1

/-- **Theorem (`\ref{thm:convex-class}`, disjoint row supports):** In a convex-class matrix `A`,
any two nonempty disjoint row supports both have cardinality `1`. -/
theorem IsConvexClass.card_eq_one_of_disjoint_rowSupport {R : Fin m → ℕ} {S : Fin n → ℕ}
    (hRS : IsConvexClass R S) {A : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S)
    {i₁ i₂ : Fin m} (hne₁ : (rowSupport A i₁).Nonempty) (hne₂ : (rowSupport A i₂).Nonempty)
    (hdisj : Disjoint (rowSupport A i₁) (rowSupport A i₂)) :
    (rowSupport A i₁).card = 1 ∧ (rowSupport A i₂).card = 1 := by
  rcases hRS.rowSupport_trichotomy hA i₁ i₂ with h11 | (hsub | hsub) | hshift
  · exact h11
  · exfalso; obtain ⟨j, hj⟩ := hne₁; exact Finset.disjoint_left.mp hdisj hj (hsub hj)
  · exfalso; obtain ⟨j, hj⟩ := hne₂; exact Finset.disjoint_left.mp hdisj (hsub hj) hj
  · exact False.elim (not_disjoint_of_isOneShiftPair hshift hdisj)

/-- **Theorem (`\ref{thm:convex-class}`, disjoint column supports):** In a convex-class matrix
`A`, any two nonempty disjoint column supports both have cardinality `1`. -/
theorem IsConvexClass.card_eq_one_of_disjoint_colSupport {R : Fin m → ℕ} {S : Fin n → ℕ}
    (hRS : IsConvexClass R S) {A : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S)
    {j₁ j₂ : Fin n} (hne₁ : (colSupport A j₁).Nonempty) (hne₂ : (colSupport A j₂).Nonempty)
    (hdisj : Disjoint (colSupport A j₁) (colSupport A j₂)) :
    (colSupport A j₁).card = 1 ∧ (colSupport A j₂).card = 1 := by
  have hAT : Aᵀ ∈ zeroOneClass S R := ⟨fun j i ↦ hA.1 i j, hA.2.2, hA.2.1⟩
  simpa only [rowSupport_transpose_eq] using
    hRS.symm_transpose.card_eq_one_of_disjoint_rowSupport hAT
      (by simpa only [rowSupport_transpose_eq] using hne₁)
      (by simpa only [rowSupport_transpose_eq] using hne₂)
      (by simpa only [rowSupport_transpose_eq] using hdisj)

private lemma isConvex_of_lineSum_le_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hzo : A.IsZeroOneValued) (hR : ∀ i : Fin m, A.rowSum i ≤ 1)
    (hC : ∀ j : Fin n, A.colSum j ≤ 1) :
    IsConvex A := by
  refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12 h23 hj1 hj3 ↦ ?_)
    (fun j i₁ i₂ i₃ h12 h23 hi1 hi3 ↦ ?_)
  · have hjeq : j₁ = j₃ := by
      by_contra hne
      have hsub : ({j₁, j₃} : Finset (Fin n)) ⊆ univ.filter fun j ↦ A i j = 1 := by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        simp only [mem_filter, mem_univ, true_and]
        rcases hj with rfl | rfl <;> assumption
      have h2 := card_le_card hsub
      rw [card_pair hne, ← rowSum_eq_card_filter hzo] at h2
      exact absurd (h2.trans (hR i)) (by omega)
    have h12' : j₁ = j₂ := le_antisymm h12 (h23.trans hjeq.symm.le)
    rwa [← h12']
  · have hieq : i₁ = i₃ := by
      by_contra hne
      have hsub : ({i₁, i₃} : Finset (Fin m)) ⊆ univ.filter fun i ↦ A i j = 1 := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        simp only [mem_filter, mem_univ, true_and]
        rcases hi with rfl | rfl <;> assumption
      have h2 := card_le_card hsub
      rw [card_pair hne, ← colSum_eq_card_filter hzo] at h2
      exact absurd (h2.trans (hC j)) (by omega)
    have h12' : i₁ = i₂ := le_antisymm h12 (h23.trans hieq.symm.le)
    rwa [← h12']

/-- **Counterexample to the adjacent-singleton prose remark (`\ref{thm:convex-class}` proof):**
The `3 × 3` identity matrix `I₃ = (1 : Matrix (Fin 3) (Fin 3) ℕ)` lies in the convex-class
with `R = S = ![1, 1, 1]`, has no zero lines, and its rows `0` and `2` have distinct singleton
row supports `{0}` and `{2}` which are not adjacent. -/
theorem convexClass_adjacent_singleton_counterexample :
    let I₃ : Matrix (Fin 3) (Fin 3) ℕ := 1
    let R : Fin 3 → ℕ := ![1, 1, 1]
    IsConvexClass R R ∧ I₃ ∈ zeroOneClass R R ∧ HasNoZeroLines I₃ ∧
      (rowSupport I₃ 0).card = 1 ∧ (rowSupport I₃ 2).card = 1 ∧
      rowSupport I₃ 0 ≠ rowSupport I₃ 2 ∧
      ∀ a b : Fin 3, rowSupport I₃ 0 = {a} → rowSupport I₃ 2 = {b} →
        a.1 + 1 ≠ b.1 ∧ b.1 + 1 ≠ a.1 := by
  intro I₃ R
  have hCC : IsConvexClass R R := by
    rw [isConvexClass_iff]
    intro A hA
    exact isConvex_of_lineSum_le_one hA.1
      (fun i ↦ by rw [hA.2.1]; fin_cases i <;> simp [R])
      (fun j ↦ by rw [hA.2.2]; fin_cases j <;> simp [R])
  refine ⟨hCC, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, fun a b ha hb ↦ ?_⟩
  have h0 : a = 0 := by
    have : (0 : Fin 3) ∈ rowSupport I₃ 0 := by decide
    rw [ha, mem_singleton] at this
    exact this.symm
  have h2 : b = 2 := by
    have : (2 : Fin 3) ∈ rowSupport I₃ 2 := by decide
    rw [hb, mem_singleton] at this
    exact this.symm
  subst h0 h2
  omega

/-! ### 2. Example `\ref{ex:nonconvex}` -/

/-- **Verification of Example `\ref{ex:nonconvex}` (Section 4):**
1. `A₁` (`R = (2,3,3)`, `S = (2,3,2,1)`) is convex and lies in $\mathcal{A}(R, S)$, yet rows `0`
   and `2` and columns `0` and `3` violate the trichotomy of `\ref{thm:convex-class}`, an
   interchange produces a non-convex matrix in $\mathcal{A}(R, S)$, and $\mathcal{A}(R, S)$ is
   not a convex-class.
2. `A₂` (`R₂ = (2, 1, 2)`, `S₂ = (3, 2)`, correcting the typo `S = (3, 1)` on line 955 of
   `main.tex`, where total sums `5 ≠ 4` make $\mathcal{A}(R_2, (3, 1)) = \emptyset$ as shown
   in `ex_nonconvex_lineSum_typo_empty`) lies in $\mathcal{A}(R_2, S_2)$ and satisfies the
   pairwise trichotomy on all pairs of rows and all pairs of columns, yet `A₂` is not convex
   and $\mathcal{A}(R_2, S_2)$ is not a convex-class. -/
theorem ex_nonconvex_witnesses :
    let R₁ : Fin 3 → ℕ := ![2, 3, 3]
    let S₁ : Fin 4 → ℕ := ![2, 3, 2, 1]
    let A₁ : Matrix (Fin 3) (Fin 4) ℕ := Matrix.of fun i j ↦
      if (i.1 = 0 ∧ j.1 ≤ 1) ∨ (i.1 = 1 ∧ j.1 ≤ 2) ∨ (i.1 = 2 ∧ 1 ≤ j.1) then 1 else 0
    let B₁ : Matrix (Fin 3) (Fin 4) ℕ := applyInterchange A₁ 0 2 0 3
    let R₂ : Fin 3 → ℕ := ![2, 1, 2]
    let S₂ : Fin 2 → ℕ := ![3, 2]
    let A₂ : Matrix (Fin 3) (Fin 2) ℕ := Matrix.of fun i j ↦
      if i.1 = 0 ∨ i.1 = 2 ∨ (i.1 = 1 ∧ j.1 = 0) then 1 else 0
    (IsConvex A₁ ∧ A₁ ∈ zeroOneClass R₁ S₁ ∧
      ¬ (((rowSupport A₁ 0).card = 1 ∧ (rowSupport A₁ 2).card = 1) ∨
        (rowSupport A₁ 0 ⊆ rowSupport A₁ 2 ∨ rowSupport A₁ 2 ⊆ rowSupport A₁ 0) ∨
        IsOneShiftPair (rowSupport A₁ 0) (rowSupport A₁ 2)) ∧
      ¬ (((colSupport A₁ 0).card = 1 ∧ (colSupport A₁ 3).card = 1) ∨
        (colSupport A₁ 0 ⊆ colSupport A₁ 3 ∨ colSupport A₁ 3 ⊆ colSupport A₁ 0) ∨
        IsOneShiftPair (colSupport A₁ 0) (colSupport A₁ 3)) ∧
      (B₁ ∈ zeroOneClass R₁ S₁ ∧ ¬ IsConvex B₁) ∧
      ¬ IsConvexClass R₁ S₁) ∧
    (A₂ ∈ zeroOneClass R₂ S₂ ∧
      (∀ i₁ i₂ : Fin 3,
        ((rowSupport A₂ i₁).card = 1 ∧ (rowSupport A₂ i₂).card = 1) ∨
        (rowSupport A₂ i₁ ⊆ rowSupport A₂ i₂ ∨ rowSupport A₂ i₂ ⊆ rowSupport A₂ i₁) ∨
        IsOneShiftPair (rowSupport A₂ i₁) (rowSupport A₂ i₂)) ∧
      (∀ j₁ j₂ : Fin 2,
        ((colSupport A₂ j₁).card = 1 ∧ (colSupport A₂ j₂).card = 1) ∨
        (colSupport A₂ j₁ ⊆ colSupport A₂ j₂ ∨ colSupport A₂ j₂ ⊆ colSupport A₂ j₁) ∨
        IsOneShiftPair (colSupport A₂ j₁) (colSupport A₂ j₂)) ∧
      ¬ IsConvex A₂ ∧ ¬ IsConvexClass R₂ S₂) := by
  intro R₁ S₁ A₁ B₁ R₂ S₂ A₂
  have hA₁C : IsConvex A₁ := by decide
  have hA₁mem : A₁ ∈ zeroOneClass R₁ S₁ := ⟨by decide, by decide, by decide⟩
  have hrow02 : ¬ (((rowSupport A₁ 0).card = 1 ∧ (rowSupport A₁ 2).card = 1) ∨
      (rowSupport A₁ 0 ⊆ rowSupport A₁ 2 ∨ rowSupport A₁ 2 ⊆ rowSupport A₁ 0) ∨
      IsOneShiftPair (rowSupport A₁ 0) (rowSupport A₁ 2)) := by
    rintro (h11 | hsub | hshift)
    · revert h11; decide
    · revert hsub; decide
    · have hcard := hshift.card_eq
      revert hcard; decide
  have hcol03 : ¬ (((colSupport A₁ 0).card = 1 ∧ (colSupport A₁ 3).card = 1) ∨
      (colSupport A₁ 0 ⊆ colSupport A₁ 3 ∨ colSupport A₁ 3 ⊆ colSupport A₁ 0) ∨
      IsOneShiftPair (colSupport A₁ 0) (colSupport A₁ 3)) := by
    rintro (h11 | hsub | hshift)
    · revert h11; decide
    · revert hsub; decide
    · have hcard := hshift.card_eq
      revert hcard; decide
  have hB₁mem : B₁ ∈ zeroOneClass R₁ S₁ :=
    (isInterchange_applyInterchange (by decide : (0 : Fin 3) < 2) (by decide : (0 : Fin 4) < 3)
      (Or.inl (by decide))).mem_zeroOneClass hA₁mem
  have hB₁nC : ¬ IsConvex B₁ := by decide
  have hNCC₁ : ¬ IsConvexClass R₁ S₁ := by
    intro hCC
    exact hB₁nC ((isConvexClass_iff R₁ S₁).mp hCC B₁ hB₁mem)
  have hA₂mem : A₂ ∈ zeroOneClass R₂ S₂ := ⟨by decide, by decide, by decide⟩
  have hA₂row : ∀ i₁ i₂ : Fin 3,
      ((rowSupport A₂ i₁).card = 1 ∧ (rowSupport A₂ i₂).card = 1) ∨
      (rowSupport A₂ i₁ ⊆ rowSupport A₂ i₂ ∨ rowSupport A₂ i₂ ⊆ rowSupport A₂ i₁) ∨
      IsOneShiftPair (rowSupport A₂ i₁) (rowSupport A₂ i₂) := fun i₁ i₂ ↦
    Or.inr (Or.inl (by revert i₁ i₂; decide))
  have hA₂col : ∀ j₁ j₂ : Fin 2,
      ((colSupport A₂ j₁).card = 1 ∧ (colSupport A₂ j₂).card = 1) ∨
      (colSupport A₂ j₁ ⊆ colSupport A₂ j₂ ∨ colSupport A₂ j₂ ⊆ colSupport A₂ j₁) ∨
      IsOneShiftPair (colSupport A₂ j₁) (colSupport A₂ j₂) := fun j₁ j₂ ↦
    Or.inr (Or.inl (by revert j₁ j₂; decide))
  have hA₂nC : ¬ IsConvex A₂ := by decide
  have hNCC₂ : ¬ IsConvexClass R₂ S₂ := by
    intro hCC
    exact hA₂nC ((isConvexClass_iff R₂ S₂).mp hCC A₂ hA₂mem)
  exact ⟨⟨hA₁C, hA₁mem, hrow02, hcol03, ⟨hB₁mem, hB₁nC⟩, hNCC₁⟩,
    ⟨hA₂mem, hA₂row, hA₂col, hA₂nC, hNCC₂⟩⟩

/-- **Counterexample witness for Example `\ref{ex:nonconvex}` (`main.tex` line 955):**
With `R = (2, 1, 2)` and the stated `S = (3, 1)`, the row-sum total `5` differs from the
column-sum total `4`, so $\mathcal{A}((2, 1, 2), (3, 1)) = \emptyset$. -/
theorem ex_nonconvex_lineSum_typo_empty :
    zeroOneClass ![2, 1, 2] ![3, 1] = ∅ := by
  ext A
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hA
  have hsum := Matrix.sum_rowSum_eq_sum_colSum A
  rw [hA.2.1, hA.2.2] at hsum
  simp [Fin.sum_univ_three, Fin.sum_univ_two] at hsum

/-! ### 3. Full-row and full-column nesting -/

/-- **Full-row nesting property (Section 4):** In any convex matrix `A` of size `m × n`, all full
rows (`A.rowSum i = n`) form a contiguous block, every full row has support `Finset.univ`, and the
remaining rows above and below are nested. -/
theorem IsConvex.full_row_nesting {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {p p' : Fin m} (hp : A.rowSum p = n) (hp' : A.rowSum p' = n) :
    (∀ i : Fin m, p ≤ i → i ≤ p' → A.rowSum i = n ∧ rowSupport A i = Finset.univ) ∧
    (∀ i₁ i₂ : Fin m, i₁ ≤ i₂ → i₂ ≤ p → rowSupport A i₁ ⊆ rowSupport A i₂) ∧
    (∀ i₁ i₂ : Fin m, p' ≤ i₁ → i₁ ≤ i₂ → rowSupport A i₂ ⊆ rowSupport A i₁) := by
  have hfull : ∀ r : Fin m, A.rowSum r = n → ∀ j : Fin n, A r j = 1 := by
    intro r hr j
    rw [rowSum_eq_card_filter hA.isZeroOneValued] at hr
    have heq := Finset.eq_univ_of_card _ (hr.trans (Fintype.card_fin n).symm)
    have hmem : j ∈ univ.filter fun j' : Fin n ↦ A r j' = 1 := by rw [heq]; exact mem_univ j
    exact (mem_filter.mp hmem).2
  refine ⟨fun i hpi hip' ↦ ?_, fun i₁ i₂ h12 h2p j hj ↦ ?_, fun i₁ i₂ hp1 h12 j hj ↦ ?_⟩
  · have hall : univ.filter (fun j : Fin n ↦ A i j = 1) = univ := by
      rw [Finset.eq_univ_iff_forall]
      intro j
      simp only [mem_filter, mem_univ, true_and]
      exact hA.col_eq_one_of_le_of_le j hpi hip' (hfull p hp j) (hfull p' hp' j)
    refine ⟨?_, ?_⟩
    · rw [rowSum_eq_card_filter hA.isZeroOneValued, hall, Finset.card_univ, Fintype.card_fin]
    · rw [rowSupport_def, hall]
  · simp only [mem_rowSupport] at hj ⊢
    exact hA.col_eq_one_of_le_of_le j h12 h2p hj (hfull p hp j)
  · simp only [mem_rowSupport] at hj ⊢
    exact hA.col_eq_one_of_le_of_le j hp1 h12 (hfull p' hp' j) hj

/-- **Contiguity of full rows (Section 4):** If a convex `m × n` matrix `A` has at least one full
row (`A.rowSum i = n`), then the set of all full rows is a nonempty closed interval `[p, p']`. -/
theorem IsConvex.exists_full_row_interval {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    (hfull : ∃ i : Fin m, A.rowSum i = n) :
    ∃ p p' : Fin m, p ≤ p' ∧ ∀ i : Fin m, A.rowSum i = n ↔ p ≤ i ∧ i ≤ p' := by
  let S : Finset (Fin m) := univ.filter fun i : Fin m ↦ A.rowSum i = n
  have hSne : S.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hfull
    exact ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
  let p := S.min' hSne
  let p' := S.max' hSne
  have hp : A.rowSum p = n := (mem_filter.mp (min'_mem S hSne)).2
  have hp' : A.rowSum p' = n := (mem_filter.mp (max'_mem S hSne)).2
  refine ⟨p, p', min'_le S p' (max'_mem S hSne), fun i ↦ ⟨fun hi ↦ ?_, fun ⟨hpi, hip'⟩ ↦ ?_⟩⟩
  · have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ i, hi⟩
    exact ⟨min'_le S i hiS, le_max' S i hiS⟩
  · exact ((hA.full_row_nesting hp hp').1 i hpi hip').1

/-- **Full-column nesting property (Section 4):** Dual to `IsConvex.full_row_nesting`, in any
convex matrix `A` of size `m × n`, all full columns (`A.colSum j = m`) form a contiguous block,
every full column has support `Finset.univ`, and the remaining columns left and right are nested. -/
theorem IsConvex.full_col_nesting {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {q q' : Fin n} (hq : A.colSum q = m) (hq' : A.colSum q' = m) :
    (∀ j : Fin n, q ≤ j → j ≤ q' → A.colSum j = m ∧ colSupport A j = Finset.univ) ∧
    (∀ j₁ j₂ : Fin n, j₁ ≤ j₂ → j₂ ≤ q → colSupport A j₁ ⊆ colSupport A j₂) ∧
    (∀ j₁ j₂ : Fin n, q' ≤ j₁ → j₁ ≤ j₂ → colSupport A j₂ ⊆ colSupport A j₁) := by
  have hAT : IsConvex Aᵀ := (isConvex_transpose_iff A).mpr hA
  have hnest := hAT.full_row_nesting (by simpa [Matrix.rowSum_transpose] using hq)
    (by simpa [Matrix.rowSum_transpose] using hq')
  simpa only [Matrix.rowSum_transpose, rowSupport_transpose_eq] using hnest

/-- **Contiguity of full columns (Section 4):** Dual to `IsConvex.exists_full_row_interval`, if a
convex `m × n` matrix `A` has at least one full column (`A.colSum j = m`), then the set of all
full columns is a nonempty closed interval `[q, q']`. -/
theorem IsConvex.exists_full_col_interval {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    (hfull : ∃ j : Fin n, A.colSum j = m) :
    ∃ q q' : Fin n, q ≤ q' ∧ ∀ j : Fin n, A.colSum j = m ↔ q ≤ j ∧ j ≤ q' := by
  have hAT : IsConvex Aᵀ := (isConvex_transpose_iff A).mpr hA
  simpa only [Matrix.rowSum_transpose] using
    hAT.exists_full_row_interval (by simpa [Matrix.rowSum_transpose] using hfull)

/-! ### 4. Four-matrix convex-class example for `R = (1,4,6,4,1)`, `S = (1,2,4,4,3,2)` -/

/-- Row-sum vector `(1, 4, 6, 4, 1)` for the 4-matrix convex-class example in Section 4. -/
@[expose] def exFourR : Fin 5 → ℕ := ![1, 4, 6, 4, 1]

/-- Column-sum vector `(1, 2, 4, 4, 3, 2)` for the 4-matrix convex-class example in Section 4. -/
@[expose] def exFourS : Fin 6 → ℕ := ![1, 2, 4, 4, 3, 2]

lemma exFourR_def : exFourR = ![1, 4, 6, 4, 1] := rfl
lemma exFourS_def : exFourS = ![1, 2, 4, 4, 3, 2] := rfl

@[simp, grind =] lemma exFourR_apply (i : Fin 5) : exFourR i = ![1, 4, 6, 4, 1] i := rfl
@[simp, grind =] lemma exFourS_apply (j : Fin 6) : exFourS j = ![1, 2, 4, 4, 3, 2] j := rfl

/-- First convex matrix `A` in the 4-matrix convex-class example for `R = (1,4,6,4,1)` and
`S = (1,2,4,4,3,2)`. -/
@[expose] def exFourA : Matrix (Fin 5) (Fin 6) ℕ :=
  Matrix.of
    ![![0, 0, 1, 0, 0, 0],
      ![0, 1, 1, 1, 1, 0],
      ![1, 1, 1, 1, 1, 1],
      ![0, 0, 1, 1, 1, 1],
      ![0, 0, 0, 1, 0, 0]]

/-- Second convex matrix `B`, obtained from `exFourA` by an interchange on rows `1, 3` and
columns `1, 5`. -/
@[expose] def exFourB : Matrix (Fin 5) (Fin 6) ℕ :=
  Matrix.of
    ![![0, 0, 1, 0, 0, 0],
      ![0, 0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1],
      ![0, 1, 1, 1, 1, 0],
      ![0, 0, 0, 1, 0, 0]]

/-- Third convex matrix `A'`, obtained from `exFourA` by swapping the singleton rows `0` and `4`
via an interchange on columns `2, 3`. -/
@[expose] def exFourA' : Matrix (Fin 5) (Fin 6) ℕ :=
  Matrix.of
    ![![0, 0, 0, 1, 0, 0],
      ![0, 1, 1, 1, 1, 0],
      ![1, 1, 1, 1, 1, 1],
      ![0, 0, 1, 1, 1, 1],
      ![0, 0, 1, 0, 0, 0]]

/-- Fourth convex matrix `B'`, obtained from `exFourB` by swapping the singleton rows `0` and `4`
via an interchange on columns `2, 3`. -/
@[expose] def exFourB' : Matrix (Fin 5) (Fin 6) ℕ :=
  Matrix.of
    ![![0, 0, 0, 1, 0, 0],
      ![0, 0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1],
      ![0, 1, 1, 1, 1, 0],
      ![0, 0, 1, 0, 0, 0]]

lemma exFourA_def : exFourA = Matrix.of
    ![![0, 0, 1, 0, 0, 0],
      ![0, 1, 1, 1, 1, 0],
      ![1, 1, 1, 1, 1, 1],
      ![0, 0, 1, 1, 1, 1],
      ![0, 0, 0, 1, 0, 0]] := rfl

lemma exFourB_def : exFourB = Matrix.of
    ![![0, 0, 1, 0, 0, 0],
      ![0, 0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1],
      ![0, 1, 1, 1, 1, 0],
      ![0, 0, 0, 1, 0, 0]] := rfl

lemma exFourA'_def : exFourA' = Matrix.of
    ![![0, 0, 0, 1, 0, 0],
      ![0, 1, 1, 1, 1, 0],
      ![1, 1, 1, 1, 1, 1],
      ![0, 0, 1, 1, 1, 1],
      ![0, 0, 1, 0, 0, 0]] := rfl

lemma exFourB'_def : exFourB' = Matrix.of
    ![![0, 0, 0, 1, 0, 0],
      ![0, 0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1],
      ![0, 1, 1, 1, 1, 0],
      ![0, 0, 1, 0, 0, 0]] := rfl

@[simp, grind =] lemma exFourA_apply (i : Fin 5) (j : Fin 6) : exFourA i j =
    ![![0, 0, 1, 0, 0, 0],
      ![0, 1, 1, 1, 1, 0],
      ![1, 1, 1, 1, 1, 1],
      ![0, 0, 1, 1, 1, 1],
      ![0, 0, 0, 1, 0, 0]] i j := rfl

@[simp, grind =] lemma exFourB_apply (i : Fin 5) (j : Fin 6) : exFourB i j =
    ![![0, 0, 1, 0, 0, 0],
      ![0, 0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1],
      ![0, 1, 1, 1, 1, 0],
      ![0, 0, 0, 1, 0, 0]] i j := rfl

@[simp, grind =] lemma exFourA'_apply (i : Fin 5) (j : Fin 6) : exFourA' i j =
    ![![0, 0, 0, 1, 0, 0],
      ![0, 1, 1, 1, 1, 0],
      ![1, 1, 1, 1, 1, 1],
      ![0, 0, 1, 1, 1, 1],
      ![0, 0, 1, 0, 0, 0]] i j := rfl

@[simp, grind =] lemma exFourB'_apply (i : Fin 5) (j : Fin 6) : exFourB' i j =
    ![![0, 0, 0, 1, 0, 0],
      ![0, 0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1],
      ![0, 1, 1, 1, 1, 0],
      ![0, 0, 1, 0, 0, 0]] i j := rfl

/-- The four explicit matrices `exFourA`, `exFourB`, `exFourA'`, `exFourB'` all lie in
`convexClass exFourR exFourS` and are related by the Section 4 interchanges. -/
theorem exFour_mem_convexClass :
    exFourA ∈ convexClass exFourR exFourS ∧ exFourB ∈ convexClass exFourR exFourS ∧
    exFourA' ∈ convexClass exFourR exFourS ∧ exFourB' ∈ convexClass exFourR exFourS ∧
    IsInterchange exFourA exFourB ∧ IsInterchange exFourA exFourA' ∧
    IsInterchange exFourB exFourB' := by
  rw [exFourR_def, exFourS_def, exFourA_def, exFourB_def, exFourA'_def, exFourB'_def]
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · have heq : applyInterchange (Matrix.of
        ![![0, 0, 1, 0, 0, 0],
          ![0, 1, 1, 1, 1, 0],
          ![1, 1, 1, 1, 1, 1],
          ![0, 0, 1, 1, 1, 1],
          ![0, 0, 0, 1, 0, 0]]) 1 3 1 5 = Matrix.of
        ![![0, 0, 1, 0, 0, 0],
          ![0, 0, 1, 1, 1, 1],
          ![1, 1, 1, 1, 1, 1],
          ![0, 1, 1, 1, 1, 0],
          ![0, 0, 0, 1, 0, 0]] := by decide
    rw [← heq]
    exact isInterchange_applyInterchange (by decide : (1 : Fin 5) < 3)
      (by decide : (1 : Fin 6) < 5) (Or.inl (by decide))
  · have heq : applyInterchange (Matrix.of
        ![![0, 0, 1, 0, 0, 0],
          ![0, 1, 1, 1, 1, 0],
          ![1, 1, 1, 1, 1, 1],
          ![0, 0, 1, 1, 1, 1],
          ![0, 0, 0, 1, 0, 0]]) 0 4 2 3 = Matrix.of
        ![![0, 0, 0, 1, 0, 0],
          ![0, 1, 1, 1, 1, 0],
          ![1, 1, 1, 1, 1, 1],
          ![0, 0, 1, 1, 1, 1],
          ![0, 0, 1, 0, 0, 0]] := by decide
    rw [← heq]
    exact isInterchange_applyInterchange (by decide : (0 : Fin 5) < 4)
      (by decide : (2 : Fin 6) < 3) (Or.inl (by decide))
  · have heq : applyInterchange (Matrix.of
        ![![0, 0, 1, 0, 0, 0],
          ![0, 0, 1, 1, 1, 1],
          ![1, 1, 1, 1, 1, 1],
          ![0, 1, 1, 1, 1, 0],
          ![0, 0, 0, 1, 0, 0]]) 0 4 2 3 = Matrix.of
        ![![0, 0, 0, 1, 0, 0],
          ![0, 0, 1, 1, 1, 1],
          ![1, 1, 1, 1, 1, 1],
          ![0, 1, 1, 1, 1, 0],
          ![0, 0, 1, 0, 0, 0]] := by decide
    rw [← heq]
    exact isInterchange_applyInterchange (by decide : (0 : Fin 5) < 4)
      (by decide : (2 : Fin 6) < 3) (Or.inl (by decide))

private lemma matrix_fin5x6_eq_of_rows (M : Matrix (Fin 5) (Fin 6) ℕ)
    (r0 r1 r2 r3 r4 : Fin 6 → ℕ)
    (h0 : ∀ j, M 0 j = r0 j) (h1 : ∀ j, M 1 j = r1 j) (h2 : ∀ j, M 2 j = r2 j)
    (h3 : ∀ j, M 3 j = r3 j) (h4 : ∀ j, M 4 j = r4 j) :
    M = Matrix.of ![r0, r1, r2, r3, r4] := by
  ext i j
  fin_cases i
  · exact h0 j
  · exact h1 j
  · exact h2 j
  · exact h3 j
  · exact h4 j

private lemma fin6_row_eq (f : Fin 6 → ℕ) (a b c d e g : ℕ)
    (h0 : f 0 = a) (h1 : f 1 = b) (h2 : f 2 = c) (h3 : f 3 = d) (h4 : f 4 = e) (h5 : f 5 = g) :
    ∀ j, f j = ![a, b, c, d, e, g] j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma exFour_unique_choices {M : Matrix (Fin 5) (Fin 6) ℕ}
    (hM : M ∈ zeroOneClass exFourR exFourS) :
    M = exFourA ∨ M = exFourB ∨ M = exFourA' ∨ M = exFourB' := by
  have hzo : ∀ i j, M i j = 0 ∨ M i j = 1 := hM.1
  have hle : ∀ i j, M i j ≤ 1 := entry_le_one hM.1
  have hr : ∀ i : Fin 5,
      M i 0 + M i 1 + M i 2 + M i 3 + M i 4 + M i 5 = exFourR i := fun i ↦ by
    have h := congr_fun hM.2.1 i
    rw [Matrix.rowSum_apply, Fin.sum_univ_six] at h
    simpa only [add_assoc] using h
  have hc : ∀ j : Fin 6,
      M 0 j + M 1 j + M 2 j + M 3 j + M 4 j = exFourS j := fun j ↦ by
    have h := congr_fun hM.2.2 j
    rw [Matrix.colSum_apply, Fin.sum_univ_five] at h
    simpa only [add_assoc] using h
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3; have hr4 := hr 4
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
  have hc3 := hc 3; have hc4 := hc 4; have hc5 := hc 5
  simp only [exFourR_apply, exFourS_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hr0 hr1 hr2 hr3 hr4 hc0 hc1 hc2 hc3 hc4 hc5
  have h20 : M 2 0 = 1 := by
    have := hle 2 0; have := hle 2 1; have := hle 2 2
    have := hle 2 3; have := hle 2 4; have := hle 2 5; omega
  have h21 : M 2 1 = 1 := by
    have := hle 2 0; have := hle 2 1; have := hle 2 2
    have := hle 2 3; have := hle 2 4; have := hle 2 5; omega
  have h22 : M 2 2 = 1 := by
    have := hle 2 0; have := hle 2 1; have := hle 2 2
    have := hle 2 3; have := hle 2 4; have := hle 2 5; omega
  have h23 : M 2 3 = 1 := by
    have := hle 2 0; have := hle 2 1; have := hle 2 2
    have := hle 2 3; have := hle 2 4; have := hle 2 5; omega
  have h24 : M 2 4 = 1 := by
    have := hle 2 0; have := hle 2 1; have := hle 2 2
    have := hle 2 3; have := hle 2 4; have := hle 2 5; omega
  have h25 : M 2 5 = 1 := by
    have := hle 2 0; have := hle 2 1; have := hle 2 2
    have := hle 2 3; have := hle 2 4; have := hle 2 5; omega
  have h00 : M 0 0 = 0 := by omega
  have h10 : M 1 0 = 0 := by omega
  have h30 : M 3 0 = 0 := by omega
  have h40 : M 4 0 = 0 := by omega
  have h12 : M 1 2 = 1 := by
    have := hle 1 1; have := hle 1 2; have := hle 1 3; have := hle 1 4; have := hle 1 5
    have := hle 3 1; have := hle 3 2; have := hle 3 3; have := hle 3 4; have := hle 3 5; omega
  have h13 : M 1 3 = 1 := by
    have := hle 1 1; have := hle 1 2; have := hle 1 3; have := hle 1 4; have := hle 1 5
    have := hle 3 1; have := hle 3 2; have := hle 3 3; have := hle 3 4; have := hle 3 5; omega
  have h14 : M 1 4 = 1 := by
    have := hle 1 1; have := hle 1 2; have := hle 1 3; have := hle 1 4; have := hle 1 5
    have := hle 3 1; have := hle 3 2; have := hle 3 3; have := hle 3 4; have := hle 3 5; omega
  have h32 : M 3 2 = 1 := by
    have := hle 1 1; have := hle 1 2; have := hle 1 3; have := hle 1 4; have := hle 1 5
    have := hle 3 1; have := hle 3 2; have := hle 3 3; have := hle 3 4; have := hle 3 5; omega
  have h33 : M 3 3 = 1 := by
    have := hle 1 1; have := hle 1 2; have := hle 1 3; have := hle 1 4; have := hle 1 5
    have := hle 3 1; have := hle 3 2; have := hle 3 3; have := hle 3 4; have := hle 3 5; omega
  have h34 : M 3 4 = 1 := by
    have := hle 1 1; have := hle 1 2; have := hle 1 3; have := hle 1 4; have := hle 1 5
    have := hle 3 1; have := hle 3 2; have := hle 3 3; have := hle 3 4; have := hle 3 5; omega
  have h01 : M 0 1 = 0 := by
    have := hle 1 1; have := hle 1 5; have := hle 3 1; have := hle 3 5; omega
  have h41 : M 4 1 = 0 := by
    have := hle 1 1; have := hle 1 5; have := hle 3 1; have := hle 3 5; omega
  have h05 : M 0 5 = 0 := by
    have := hle 1 1; have := hle 1 5; have := hle 3 1; have := hle 3 5; omega
  have h45 : M 4 5 = 0 := by
    have := hle 1 1; have := hle 1 5; have := hle 3 1; have := hle 3 5; omega
  have h04 : M 0 4 = 0 := by omega
  have h44 : M 4 4 = 0 := by omega
  have hr2_eq := fin6_row_eq (M 2) 1 1 1 1 1 1 h20 h21 h22 h23 h24 h25
  have hrow04 :
      ((∀ j, M 0 j = ![0, 0, 1, 0, 0, 0] j) ∧ (∀ j, M 4 j = ![0, 0, 0, 1, 0, 0] j)) ∨
      ((∀ j, M 0 j = ![0, 0, 0, 1, 0, 0] j) ∧ (∀ j, M 4 j = ![0, 0, 1, 0, 0, 0] j)) := by
    rcases hzo 0 2 with h02 | h02
    · right
      have h03 : M 0 3 = 1 := by omega
      have h42 : M 4 2 = 1 := by omega
      have h43 : M 4 3 = 0 := by omega
      exact ⟨fin6_row_eq (M 0) 0 0 0 1 0 0 h00 h01 h02 h03 h04 h05,
        fin6_row_eq (M 4) 0 0 1 0 0 0 h40 h41 h42 h43 h44 h45⟩
    · left
      have h03 : M 0 3 = 0 := by omega
      have h42 : M 4 2 = 0 := by omega
      have h43 : M 4 3 = 1 := by omega
      exact ⟨fin6_row_eq (M 0) 0 0 1 0 0 0 h00 h01 h02 h03 h04 h05,
        fin6_row_eq (M 4) 0 0 0 1 0 0 h40 h41 h42 h43 h44 h45⟩
  have hrow13 :
      ((∀ j, M 1 j = ![0, 1, 1, 1, 1, 0] j) ∧ (∀ j, M 3 j = ![0, 0, 1, 1, 1, 1] j)) ∨
      ((∀ j, M 1 j = ![0, 0, 1, 1, 1, 1] j) ∧ (∀ j, M 3 j = ![0, 1, 1, 1, 1, 0] j)) := by
    rcases hzo 1 1 with h11 | h11
    · right
      have h15 : M 1 5 = 1 := by omega
      have h31 : M 3 1 = 1 := by omega
      have h35 : M 3 5 = 0 := by omega
      exact ⟨fin6_row_eq (M 1) 0 0 1 1 1 1 h10 h11 h12 h13 h14 h15,
        fin6_row_eq (M 3) 0 1 1 1 1 0 h30 h31 h32 h33 h34 h35⟩
    · left
      have h15 : M 1 5 = 0 := by omega
      have h31 : M 3 1 = 0 := by omega
      have h35 : M 3 5 = 1 := by omega
      exact ⟨fin6_row_eq (M 1) 0 1 1 1 1 0 h10 h11 h12 h13 h14 h15,
        fin6_row_eq (M 3) 0 0 1 1 1 1 h30 h31 h32 h33 h34 h35⟩
  rcases hrow04 with ⟨hr0_eq, hr4_eq⟩ | ⟨hr0_eq, hr4_eq⟩ <;>
    rcases hrow13 with ⟨hr1_eq, hr3_eq⟩ | ⟨hr1_eq, hr3_eq⟩
  · left; rw [exFourA_def]
    exact matrix_fin5x6_eq_of_rows M _ _ _ _ _ hr0_eq hr1_eq hr2_eq hr3_eq hr4_eq
  · right; left; rw [exFourB_def]
    exact matrix_fin5x6_eq_of_rows M _ _ _ _ _ hr0_eq hr1_eq hr2_eq hr3_eq hr4_eq
  · right; right; left; rw [exFourA'_def]
    exact matrix_fin5x6_eq_of_rows M _ _ _ _ _ hr0_eq hr1_eq hr2_eq hr3_eq hr4_eq
  · right; right; right; rw [exFourB'_def]
    exact matrix_fin5x6_eq_of_rows M _ _ _ _ _ hr0_eq hr1_eq hr2_eq hr3_eq hr4_eq

/-- **Exact characterization of the Ryser class (`R = (1,4,6,4,1)`, `S = (1,2,4,4,3,2)`):**
$\mathcal{A}(R, S) = \{ A, B, A', B' \}$. -/
theorem zeroOneClass_exFour_eq :
    zeroOneClass exFourR exFourS = {exFourA, exFourB, exFourA', exFourB'} := by
  ext M
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨exFour_unique_choices, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact convexClass_subset_zeroOneClass _ _ exFour_mem_convexClass.1
  · exact convexClass_subset_zeroOneClass _ _ exFour_mem_convexClass.2.1
  · exact convexClass_subset_zeroOneClass _ _ exFour_mem_convexClass.2.2.1
  · exact convexClass_subset_zeroOneClass _ _ exFour_mem_convexClass.2.2.2.1

/-- The Ryser class for `R = (1,4,6,4,1)` and `S = (1,2,4,4,3,2)` is a convex-class. -/
theorem isConvexClass_exFour : IsConvexClass exFourR exFourS := by
  rw [isConvexClass_iff, zeroOneClass_exFour_eq]
  rintro M (rfl | rfl | rfl | rfl)
  · exact exFour_mem_convexClass.1.1
  · exact exFour_mem_convexClass.2.1.1
  · exact exFour_mem_convexClass.2.2.1.1
  · exact exFour_mem_convexClass.2.2.2.1.1

/-- The convex-class for `R = (1,4,6,4,1)` and `S = (1,2,4,4,3,2)` contains exactly `4` matrices.
-/
theorem ncard_zeroOneClass_exFour : (zeroOneClass exFourR exFourS).ncard = 4 := by
  rw [zeroOneClass_exFour_eq]
  have hAB : exFourA ≠ exFourB := by
    intro h; have := congr_fun (congr_fun h 1) 1; simp at this
  have hAA' : exFourA ≠ exFourA' := by
    intro h; have := congr_fun (congr_fun h 0) 2; simp at this
  have hAB' : exFourA ≠ exFourB' := by
    intro h; have := congr_fun (congr_fun h 0) 2; simp at this
  have hBA' : exFourB ≠ exFourA' := by
    intro h; have := congr_fun (congr_fun h 0) 2; simp at this
  have hBB' : exFourB ≠ exFourB' := by
    intro h; have := congr_fun (congr_fun h 0) 2; simp at this
  have hA'B' : exFourA' ≠ exFourB' := by
    intro h; have := congr_fun (congr_fun h 1) 1; simp at this
  rw [Set.ncard_insert_of_notMem (by simp [hAB, hAA', hAB']),
    Set.ncard_insert_of_notMem (by simp [hBA', hBB']),
    Set.ncard_insert_of_notMem (by simp [hA'B']),
    Set.ncard_singleton]

end Papers.arxiv_2101_04148

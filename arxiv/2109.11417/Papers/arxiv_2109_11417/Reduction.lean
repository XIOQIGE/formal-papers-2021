module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laia Amorós, Oleksandra Gasanova, Laura
   Jakobsson, "A machine learning approach to commutative algebra: Distinguishing table vs
   non-table ideals", arXiv:2109.11417, https://arxiv.org/abs/2109.11417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11417.ReductionRules
public import Papers.arxiv_2109_11417.ReductionSingularity

/-!
# Termination of Table Reduction and Existence of Normal Forms

Proof that Appendix A Rules 1–4 terminate on every proper generalised table to yield a normal-form
generalised table with the exact same monomial ideal and combinatorial socle degree in
`MvPolynomial σ K` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».GenTable.colorEntryCount`: color-entry termination measure.
- `Papers.«arxiv-2109.11417».LabeledTable.IsProper.exists_isNormalForm_list`: component reduction.
- `Papers.«arxiv-2109.11417».GenTable.IsProper.exists_isNormalForm_ideal_eq`,
  `Papers.«arxiv-2109.11417».Table.IsProper.exists_isNormalForm_ideal_eq`,
  `Papers.«arxiv-2109.11417».IsProperTableIdeal.exists_isNormalForm`,
  `Papers.«arxiv-2109.11417».IsTableIdeal.eq_top_or_exists_isNormalForm`: existence of
  normal-form generalised tables for all proper table ideals.

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: §2.2 (`\label{sec:new_results}`) and Appendix A (`\label{reduction}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

/-! ### 6. Termination and normal-form reduction of generalised tables -/

private lemma biSup_cons {α β : Type*} [CompleteLattice β] (x : α) (xs : List α) (f : α → β) :
    (⨆ y ∈ x :: xs, f y) = f x ⊔ ⨆ y ∈ xs, f y :=
  le_antisymm (iSup₂_le fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ le_sup_left)
    fun hy' ↦ (le_iSup₂ (f := fun z (_ : z ∈ xs) ↦ f z) y hy').trans le_sup_right)
    (sup_le (le_iSup₂ (f := fun z (_ : z ∈ x :: xs) ↦ f z) x List.mem_cons_self)
      (iSup₂_le fun y hy ↦ le_iSup₂ (f := fun z (_ : z ∈ x :: xs) ↦ f z) y
        (List.mem_cons_of_mem x hy)))

private lemma biUnion_cons {α β : Type*} (x : α) (xs : List α) (f : α → Set β) :
    (⋃ y ∈ x :: xs, f y) = f x ∪ ⋃ y ∈ xs, f y := by
  ext v; simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
  exact ⟨fun ⟨y, hy, hv⟩ ↦ hy.elim (fun h ↦ Or.inl (h ▸ hv)) fun h ↦ Or.inr ⟨y, h, hv⟩,
    fun h ↦ h.elim (fun hv ↦ ⟨x, Or.inl rfl, hv⟩) fun ⟨y, hy, hv⟩ ↦ ⟨y, Or.inr hy, hv⟩⟩

private lemma range_perm_trans {m : ℕ} {σ : Type*} (π : Equiv.Perm (Fin m)) (vars : Fin m ↪ σ) :
    Set.range (π.toEmbedding.trans vars) = Set.range vars := by
  ext v; simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩

private lemma swap_fix_of_lt {s m : ℕ} {j last : Fin m} (hj : s ≤ j.1) (hl : s ≤ last.1)
    (k : Fin m) (hk : k.1 < s) : Equiv.swap j last k = k :=
  Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)

namespace LabeledTable

/-- Every proper labeled table `L` reduces to a pairwise variable-disjoint list of normal-form
labeled tables partitioning `Set.range L.vars` and preserving the monomial ideal `L.ideal K`,
combinatorial socle degree `L.socleDeg`, and color-entry bound `L.s * L.m`. -/
theorem IsProper.exists_isNormalForm_list.{u, v} {σ : Type u} {L : LabeledTable σ}
    (hL : L.IsProper) :
    ∃ xs : List (LabeledTable σ), (∀ A ∈ xs, A.IsNormalForm) ∧
      xs.Pairwise (fun A₁ A₂ ↦ Disjoint (Set.range A₁.vars) (Set.range A₂.vars)) ∧
      (⋃ A ∈ xs, Set.range A.vars) = Set.range L.vars ∧
      (∀ (K : Type v) [CommSemiring K], (⨆ A ∈ xs, A.ideal K) = L.ideal K) ∧
      (xs.map LabeledTable.socleDeg).sum = L.socleDeg ∧
      (xs.map fun A ↦ A.s * A.m).sum ≤ L.s * L.m := by
  suffices h : ∀ M : ℕ, ∀ (L : LabeledTable σ), L.s * L.m = M → L.IsProper →
      ∃ xs : List (LabeledTable σ), (∀ A ∈ xs, A.IsNormalForm) ∧
        xs.Pairwise (fun A₁ A₂ ↦ Disjoint (Set.range A₁.vars) (Set.range A₂.vars)) ∧
        (⋃ A ∈ xs, Set.range A.vars) = Set.range L.vars ∧
        (∀ (K : Type v) [CommSemiring K], (⨆ A ∈ xs, A.ideal K) = L.ideal K) ∧
        (xs.map LabeledTable.socleDeg).sum = L.socleDeg ∧
        (xs.map fun A ↦ A.s * A.m).sum ≤ L.s * L.m from h (L.s * L.m) L rfl hL
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    rintro ⟨s, m, T, vars⟩ hM hL; dsimp only at hM ⊢; rw [mk_isProper_iff] at hL
    have step1 : ∀ (L₁ : LabeledTable σ), L₁.s * L₁.m < M → L₁.IsProper →
        Set.range L₁.vars = Set.range vars →
        (∀ (K : Type v) [CommSemiring K], L₁.ideal K = T.labeledIdeal K vars) →
        L₁.socleDeg = T.socleDeg →
        ∃ xs : List (LabeledTable σ), (∀ A ∈ xs, A.IsNormalForm) ∧
          xs.Pairwise (fun A₁ A₂ ↦ Disjoint (Set.range A₁.vars) (Set.range A₂.vars)) ∧
          (⋃ A ∈ xs, Set.range A.vars) = Set.range vars ∧
          (∀ (K : Type v) [CommSemiring K], (⨆ A ∈ xs, A.ideal K) =
            ({ s := s, m := m, table := T, vars := vars } : LabeledTable σ).ideal K) ∧
          (xs.map LabeledTable.socleDeg).sum =
            ({ s := s, m := m, table := T, vars := vars } : LabeledTable σ).socleDeg ∧
          (xs.map fun A ↦ A.s * A.m).sum ≤ s * m :=
      fun L₁ hlt hL₁ hrng hid hsoc ↦ by
        obtain ⟨xs, hnf, hpw, hu, hi, hs_eq, hcnt⟩ := ih (L₁.s * L₁.m) hlt L₁ rfl hL₁
        exact ⟨xs, hnf, hpw, hu.trans hrng,
          fun K _ ↦ (hi K).trans ((hid K).trans (mk_ideal K s m T vars).symm),
          hs_eq.trans (hsoc.trans (mk_socleDeg s m T vars).symm), hcnt.trans (hM ▸ hlt.le)⟩
    by_cases hnf : T.IsNormalForm
    · refine ⟨[{ s := s, m := m, table := T, vars := vars }], by simp [hnf], by simp, by simp,
        fun K _ ↦ ?_, by simp, by simp⟩
      rw [biSup_cons]; simp
    · have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by
        subst hs0; exact hnf ((T.isNormalForm_zero_iff).mpr hL.topEntry_pos)
      by_cases hdiag : ∃ i : Fin s, T.diagAlpha i = 0
      · obtain ⟨i, hi⟩ := hdiag
        exact step1 { s := i.1, m := m, table := T.cutAtDiagZero i hi, vars := vars }
          (hM ▸ Nat.mul_lt_mul_of_pos_right i.2 T.cols_pos)
          ((mk_isProper_iff _ _ _ _).mpr ((T.cutAtDiagZero_isProper_iff i hi).mpr hL)) rfl
          (fun K _ ↦ (mk_ideal K _ _ _ _).trans (T.cutAtDiagZero_labeledIdeal i hi K vars))
          ((mk_socleDeg _ _ _ _).trans (T.cutAtDiagZero_socleDeg i hi))
      · push Not at hdiag
        by_cases hzero_col : ∃ j : Fin m, s ≤ j.1 ∧ ∀ i : Fin s, T.alpha i j = 0
        · obtain ⟨j, hj, hzero⟩ := hzero_col
          have hsm : s + 1 < m :=
            T.succ_lt_cols_of_diagAlpha_ne_zero_of_alpha_eq_zero hs hdiag hj hzero
          let last : Fin m := ⟨m - 1, by omega⟩
          let π : Equiv.Perm (Fin m) := Equiv.swap j last
          have hfix : ∀ k : Fin m, k.1 < s → π k = k := swap_fix_of_lt hj (by dsimp [last]; omega)
          let T₀ := T.permuteCols π hfix; let vars₀ := π.toEmbedding.trans vars
          have hzero₀ : ∀ i : Fin s, T₀.alpha i ⟨m - 1, by omega⟩ = 0 := fun i ↦ by
            rw [Table.alpha_apply, show (⟨m - 1, by omega⟩ : Fin m) = last from rfl]
            change (T.permuteCols π hfix).entry i.succ last = 0
            rw [Table.permuteCols_entry, Equiv.swap_apply_right, ← Table.alpha_apply]
            exact hzero i
          have hL₀ : T₀.IsProper := (T.permuteCols_isProper_iff π hfix).mpr hL
          let vars₁ : Fin (m - 1) ↪ σ := (Fin.castLEEmb (by omega : m - 1 ≤ m)).trans vars₀
          let L₁ : LabeledTable σ :=
            { s := s, m := m - 1, table := T₀.dropLastZeroCol hsm hzero₀, vars := vars₁ }
          let S : LabeledTable σ := LabeledTable.singleton (vars₀ last) (T₀.entry 0 last)
          have hlt : L₁.s * L₁.m < M := by
            dsimp [L₁]; rw [← hM]; exact Nat.mul_lt_mul_of_pos_left (by omega) hs
          obtain ⟨xs₁, hnf₁, hpw₁, hu₁, hi₁, hsoc₁, hcnt₁⟩ := ih (L₁.s * L₁.m) hlt L₁ rfl
            ((mk_isProper_iff _ _ _ _).mpr (T₀.dropLastZeroCol_isProper hsm hzero₀ hL₀))
          refine ⟨S :: xs₁, fun A hA ↦ (List.mem_cons.mp hA).elim
              (fun hS ↦ hS ▸ (singleton_isNormalForm_iff _ _).mpr (hL₀.topEntry_pos last))
              (hnf₁ A), ?_, ?_, fun K _ ↦ ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]; refine ⟨fun A hA ↦ ?_, hpw₁⟩
            have hsub : Set.range A.vars ⊆ Set.range vars₁ :=
              (Set.subset_iUnion₂ (s := fun B (_ : B ∈ xs₁) ↦ Set.range B.vars) A hA).trans hu₁.le
            refine Disjoint.mono_right hsub ?_
            rw [range_singleton_vars, Set.disjoint_singleton_left]
            rintro ⟨k, hk⟩; have hkeq : (⟨k.1, by omega⟩ : Fin m) = last := vars₀.injective hk
            have := congrArg Fin.val hkeq; dsimp [last] at this; omega
          · rw [biUnion_cons, range_singleton_vars, hu₁]
            refine (?_ : {vars₀ last} ∪ Set.range vars₁ = Set.range vars₀).trans
              (range_perm_trans π vars)
            ext v; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
            exact ⟨fun h ↦ h.elim (fun hv ↦ ⟨last, hv.symm⟩) fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩,
              fun ⟨k, hk⟩ ↦ if hkm : k.1 < m - 1 then Or.inr ⟨⟨k.1, hkm⟩, hk⟩
                else Or.inl (hk ▸ congrArg vars₀ (Fin.ext (by dsimp [last]; have := k.2; omega)))⟩
          · rw [biSup_cons, hi₁ K, sup_comm, L₁.ideal_def K]
            exact (T₀.dropLastZeroCol_labeledIdeal_sup_singleton hsm hzero₀ K vars₀).trans
              ((T.permuteCols_labeledIdeal K π hfix vars).trans (mk_ideal K s m T vars).symm)
          · rw [List.map_cons, List.sum_cons, hsoc₁, add_comm, L₁.socleDeg_def]
            exact (T₀.dropLastZeroCol_socleDeg_add hsm hzero₀ hL₀ vars₀).trans
              ((T.permuteCols_socleDeg π hfix).trans (mk_socleDeg s m T vars).symm)
          · rw [List.map_cons, List.sum_cons, singleton_s, Nat.zero_mul, zero_add]
            exact hcnt₁.trans (hM ▸ hlt.le)
        · push Not at hzero_col
          have hnot_lt : ¬ ∀ j : Fin m, (∑ i : Fin s, T.alpha i j) < T.entry 0 j := fun hlt_all ↦
            hnf ((T.isNormalForm_iff_of_pos hs).mpr ⟨hdiag, hzero_col, hlt_all⟩)
          push Not at hnot_lt; obtain ⟨j, hj_ge⟩ := hnot_lt
          have hsing_j : (∑ i : Fin s, T.alpha i j) = T.entry 0 j :=
            le_antisymm (by simpa [Table.alpha_apply] using T.col_sum_le j) hj_ge
          by_cases hj_lt : j.1 < s
          · let i : Fin s := ⟨j.1, hj_lt⟩
            have hsing_i : (∑ u : Fin s, T.alpha u ⟨i.1, i.2.trans T.lt_cols⟩) =
                T.entry 0 ⟨i.1, i.2.trans T.lt_cols⟩ := hsing_j
            let π := Table.shiftColToLast (⟨i.1, i.2.trans T.lt_cols⟩ : Fin m)
            exact step1
              { s := s - 1, m := m, table := T.removeConstrainedSingularity i hsing_i,
                vars := π.toEmbedding.trans vars }
              (hM ▸ Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hs Nat.zero_lt_one) T.cols_pos)
              ((mk_isProper_iff _ _ _ _).mpr ((T.removeConstrainedSingularity_isProper_iff i
                hsing_i).mpr hL))
              (range_perm_trans π vars)
              (fun K _ ↦ (mk_ideal K _ _ _ _).trans
                (T.removeConstrainedSingularity_labeledIdeal i hsing_i K vars))
              ((mk_socleDeg _ _ _ _).trans (T.removeConstrainedSingularity_socleDeg i hsing_i))
          · let last : Fin m := ⟨m - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩
            let π : Equiv.Perm (Fin m) := Equiv.swap j last
            have hfix : ∀ k : Fin m, k.1 < s → π k = k :=
              swap_fix_of_lt (Nat.not_lt.mp hj_lt) (by dsimp [last]; have := T.lt_cols; omega)
            let T₀ := T.permuteCols π hfix; let vars₀ := π.toEmbedding.trans vars
            have hsing₀ : (∑ i : Fin s, T₀.alpha i ⟨m - 1, Nat.sub_lt T₀.cols_pos
                Nat.zero_lt_one⟩) = T₀.entry 0 ⟨m - 1, Nat.sub_lt T₀.cols_pos Nat.zero_lt_one⟩ := by
              rw [show (⟨m - 1, Nat.sub_lt T₀.cols_pos Nat.zero_lt_one⟩ : Fin m) = last from rfl]
              simp only [T₀, Table.alpha_apply, Table.permuteCols_entry, π, Equiv.swap_apply_right]
              simpa [Table.alpha_apply] using hsing_j
            exact step1
              { s := s - 1, m := m, table := T₀.removeLastColSingularity hs hsing₀, vars := vars₀ }
              (hM ▸ Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hs Nat.zero_lt_one) T.cols_pos)
              ((mk_isProper_iff _ _ _ _).mpr ((T₀.removeLastColSingularity_isProper_iff hs
                hsing₀).mpr ((T.permuteCols_isProper_iff π hfix).mpr hL)))
              (range_perm_trans π vars)
              (fun K _ ↦ (mk_ideal K _ _ _ _).trans
                ((T₀.removeLastColSingularity_labeledIdeal hs hsing₀ K vars₀).trans
                  (T.permuteCols_labeledIdeal K π hfix vars)))
              ((mk_socleDeg _ _ _ _).trans ((T₀.removeLastColSingularity_socleDeg hs
                hsing₀).trans (T.permuteCols_socleDeg π hfix)))

end LabeledTable

namespace GenTable

/-- Total number of color-row entries `(G.components.map fun L ↦ L.s * L.m).sum` across all
components of `G : GenTable σ`, serving as the termination measure for normal-form reduction. -/
def colorEntryCount {σ : Type*} (G : GenTable σ) : ℕ :=
  (G.components.map fun L ↦ L.s * L.m).sum

lemma colorEntryCount_def {σ : Type*} (G : GenTable σ) :
    G.colorEntryCount = (G.components.map fun L ↦ L.s * L.m).sum := by rfl

/-- Every proper generalised table `G : GenTable σ` reduces to a normal-form generalised table
`G'` defining the exact same monomial ideal `G'.ideal K = G.ideal K` over every commutative
semiring `K` and having the same combinatorial socle degree, with
`G'.colorEntryCount ≤ G.colorEntryCount`. -/
theorem IsProper.exists_isNormalForm_colorEntryCount_le.{u, v} {σ : Type u} {G : GenTable σ}
    (hG : G.IsProper) :
    ∃ G' : GenTable σ, G'.IsNormalForm ∧
      (∀ (K : Type v) [CommSemiring K], G'.ideal K = G.ideal K) ∧
      G'.socleDeg = G.socleDeg ∧ G'.colorEntryCount ≤ G.colorEntryCount := by
  classical
  let red : LabeledTable σ → List (LabeledTable σ) := fun L ↦
    if hL : L.IsProper then (LabeledTable.IsProper.exists_isNormalForm_list.{u, v} hL).choose
    else [L]
  have hspec : ∀ L ∈ G.components,
      (∀ A ∈ red L, A.IsNormalForm) ∧
      (red L).Pairwise (fun A₁ A₂ ↦ Disjoint (Set.range A₁.vars) (Set.range A₂.vars)) ∧
      (⋃ A ∈ red L, Set.range A.vars) = Set.range L.vars ∧
      (∀ (K : Type v) [CommSemiring K], (⨆ A ∈ red L, A.ideal K) = L.ideal K) ∧
      ((red L).map LabeledTable.socleDeg).sum = L.socleDeg ∧
      ((red L).map fun A ↦ A.s * A.m).sum ≤ L.s * L.m := fun L hL ↦ by
    have hL' : L.IsProper := isProper_iff.mp hG L hL
    have heq : red L = (LabeledTable.IsProper.exists_isNormalForm_list.{u, v} hL').choose :=
      dite_eq_left hL'
    rw [heq]; exact (LabeledTable.IsProper.exists_isNormalForm_list.{u, v} hL').choose_spec
  let G' : GenTable σ :=
    { components := G.components.flatMap red
      pairwise_disjoint := by
        rw [List.pairwise_flatMap]; refine ⟨fun L hL ↦ (hspec L hL).2.1, ?_⟩
        refine G.pairwise_disjoint.imp_of_mem fun {L₁ L₂} hL₁ hL₂ hdisj A₁ hA₁ A₂ hA₂ ↦
          hdisj.mono
            ((hspec L₁ hL₁).2.2.1 ▸ Set.subset_iUnion₂ (s := fun A _ ↦ Set.range A.vars) A₁ hA₁)
            ((hspec L₂ hL₂).2.2.1 ▸ Set.subset_iUnion₂ (s := fun A _ ↦ Set.range A.vars) A₂ hA₂)
      iUnion_vars_eq_univ := by
        have hu : (⋃ A ∈ G.components.flatMap red, Set.range A.vars) =
            ⋃ L ∈ G.components, Set.range L.vars := by
          ext v; simp only [List.mem_flatMap, Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨A, ⟨L, hL, hAL⟩, hv⟩ ↦ ⟨L, hL,
              (hspec L hL).2.2.1 ▸ Set.mem_iUnion₂.mpr ⟨A, hAL, hv⟩⟩,
            fun ⟨L, hL, hv⟩ ↦
              let ⟨A, hAL, hvA⟩ := Set.mem_iUnion₂.mp ((hspec L hL).2.2.1.symm ▸ hv)
              ⟨A, ⟨L, hL, hAL⟩, hvA⟩⟩
        exact hu.trans G.iUnion_vars_eq_univ }
  refine ⟨G', ?_, fun K _ ↦ ?_, ?_, ?_⟩
  · rw [isNormalForm_iff]; simp only [G', List.mem_flatMap]
    exact fun A ⟨L, hL, hA⟩ ↦ (hspec L hL).1 A hA
  · rw [ideal_eq_biSup, ideal_eq_biSup]; dsimp only [G']
    have haux : ∀ xs : List (LabeledTable σ), (∀ L ∈ xs, L ∈ G.components) →
        (⨆ A ∈ xs.flatMap red, A.ideal K) = ⨆ L ∈ xs, L.ideal K := fun xs hxs ↦ by
      induction xs with
      | nil => simp
      | cons L xs' ih =>
        rw [List.flatMap_cons, biSup_cons]
        refine le_antisymm (iSup₂_le fun A hA ↦ ?_) (sup_le ?_ ?_)
        · rcases List.mem_append.mp hA with hAL | hAxs
          · exact ((le_iSup₂ (f := fun B (_ : B ∈ red L) ↦ B.ideal K) A hAL).trans
              ((hspec L (hxs L List.mem_cons_self)).2.2.2.1 K).le).trans le_sup_left
          · exact ((le_iSup₂ (f := fun B (_ : B ∈ xs'.flatMap red) ↦ B.ideal K) A hAxs).trans
              (ih fun B hB ↦ hxs B (List.mem_cons_of_mem L hB)).le).trans le_sup_right
        · rw [← (hspec L (hxs L List.mem_cons_self)).2.2.2.1 K]
          exact iSup₂_le fun A hAL ↦ le_iSup₂ (f := fun C (_ : C ∈ red L ++ xs'.flatMap red) ↦
            C.ideal K) A (List.mem_append_left _ hAL)
        · rw [← ih fun B hB ↦ hxs B (List.mem_cons_of_mem L hB)]
          exact iSup₂_le fun A hAxs ↦ le_iSup₂ (f := fun C (_ : C ∈ red L ++ xs'.flatMap red) ↦
            C.ideal K) A (List.mem_append_right _ hAxs)
    exact haux G.components fun _ h ↦ h
  · rw [socleDeg_def, socleDeg_def]; dsimp only [G']
    have haux : ∀ xs : List (LabeledTable σ), (∀ L ∈ xs, L ∈ G.components) →
        ((xs.flatMap red).map LabeledTable.socleDeg).sum =
          (xs.map LabeledTable.socleDeg).sum := fun xs hxs ↦ by
      induction xs with
      | nil => rfl
      | cons L xs' ih => simp [List.map_append, List.sum_append,
          (hspec L (hxs L List.mem_cons_self)).2.2.2.2.1,
          ih fun B hB ↦ hxs B (List.mem_cons_of_mem L hB)]
    exact haux G.components fun _ h ↦ h
  · rw [colorEntryCount_def, colorEntryCount_def]; dsimp only [G']
    have haux : ∀ xs : List (LabeledTable σ), (∀ L ∈ xs, L ∈ G.components) →
        ((xs.flatMap red).map fun A ↦ A.s * A.m).sum ≤
          (xs.map fun L ↦ L.s * L.m).sum := fun xs hxs ↦ by
      induction xs with
      | nil => exact le_rfl
      | cons L xs' ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        exact Nat.add_le_add (hspec L (hxs L List.mem_cons_self)).2.2.2.2.2
          (ih fun B hB ↦ hxs B (List.mem_cons_of_mem L hB))
    exact haux G.components fun _ h ↦ h

/-- Every proper generalised table `G : GenTable σ` reduces to a normal-form generalised table `G'`
defining the exact same monomial ideal over every commutative semiring and having the same
combinatorial socle degree. -/
theorem IsProper.exists_isNormalForm_ideal_eq.{u, v} {σ : Type u} {G : GenTable σ}
    (hG : G.IsProper) :
    ∃ G' : GenTable σ, G'.IsNormalForm ∧
      (∀ (K : Type v) [CommSemiring K], G'.ideal K = G.ideal K) ∧ G'.socleDeg = G.socleDeg :=
  let ⟨G', hnf, hid, hsoc, _⟩ := hG.exists_isNormalForm_colorEntryCount_le
  ⟨G', hnf, hid, hsoc⟩

end GenTable

/-- Every proper single `(s, n)`-table `T` reduces to a normal-form generalised table on `Fin n`
defining the exact same monomial ideal and combinatorial socle degree. -/
theorem Table.IsProper.exists_isNormalForm_ideal_eq {s n : ℕ} {T : Table s n} (hT : T.IsProper) :
    ∃ G : GenTable (Fin n), G.IsNormalForm ∧
      (∀ (K : Type*) [CommSemiring K], G.ideal K = T.ideal K) ∧ G.socleDeg = T.socleDeg := by
  obtain ⟨G, hnf, hid, hsoc⟩ :=
    ((GenTable.ofTable_isProper_iff T).mpr hT).exists_isNormalForm_ideal_eq
  exact ⟨G, hnf, fun K _ ↦ (hid K).trans (GenTable.ofTable_ideal K T),
    hsoc.trans (GenTable.ofTable_socleDeg T)⟩

/-- Every proper table ideal `I` in `MvPolynomial σ K` is generated by a normal-form generalised
table. -/
theorem IsProperTableIdeal.exists_isNormalForm {σ K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsProperTableIdeal I) :
    ∃ G : GenTable σ, G.IsNormalForm ∧ G.ideal K = I := by
  obtain ⟨G₀, hG₀, rfl⟩ := isProperTableIdeal_iff.mp hI
  obtain ⟨G, hnf, hid, _⟩ := hG₀.exists_isNormalForm_ideal_eq
  exact ⟨G, hnf, hid K⟩

/-- Over any nontrivial commutative semiring `K`, every table ideal `I` in `MvPolynomial σ K` is
either the unit ideal `⊤` or generated by a normal-form generalised table. -/
theorem IsTableIdeal.eq_top_or_exists_isNormalForm {σ K : Type*} [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsTableIdeal I) :
    I = ⊤ ∨ ∃ G : GenTable σ, G.IsNormalForm ∧ G.ideal K = I := by
  by_cases htop : I = ⊤
  · exact Or.inl htop
  · exact Or.inr
      ((isProperTableIdeal_iff_isTableIdeal_and_ne_top.mpr ⟨hI, htop⟩).exists_isNormalForm)

end Papers.arxiv_2109_11417

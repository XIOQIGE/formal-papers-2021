module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On the packing/covering
   conjecture of infinite matroids", arXiv:2103.14881, https://arxiv.org/abs/2103.14881, DOI:
   https://doi.org/10.1007/s11856-023-2595-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14881.Defs

/-!
# Preliminary Lemmas and Preparation (`§3`)

This module formalizes Section 3 (*Preliminary lemmas and preparation*) of Attila Joó's paper
*"On the Packing/Covering Conjecture of Infinite Matroids"* (`arXiv:2103.14881`), proving all
results under standard Lean axioms on top of `Mathlib`, `PaperLib`, and
`Papers.arxiv_2103_14881.Defs`.

## Main declarations

- `simult_exchange_indep_and_closure`: simultaneous fundamental-circuit exchange.
- `exists_bipartition_or_isAugmentingPath`, `exists_not_edmonds_literal_span`,
  `edmonds_augmentingPath_xor`: Edmonds' augmenting-path dichotomy, literal typo disproof, and
  repaired `Xor` theorem.
- `circuit_multi_elimination`, `exists_mem_fundCircuit_of_subset_closure`: infinite circuit
  multi-elimination and fundamental-circuit extraction without finitarity.
- `wave_iUnion`, `wave_sUnion`, `finitary_cofinitary_intersection`,
  `exists_isBase_indep_of_finitary_cofinitary_hasStrongWaveCondition`: wave unions and mixed
  finitary/cofinitary intersection.
- `coindep_of_hasWaveCondition_loops`, `contractTo_eRank_eq_zero_of_hasWaveCondition_loops`,
  `coindep_properClosure_of_isFeasible`, `contractTo_properClosure_eRank_eq_zero_of_isFeasible`,
  `isWave_union_of_contract_delete`, `maxWave_contract_delete_eq_empty`,
  `hasStrongWaveCondition_contract_maxWave_delete`, `hasStrongWaveCondition_restrict_contractTo`,
  `isFeasible_union_of_contract`, `isNiceFeasible_union_of_contract`,
  `mem_commonBases_contract_singleton_of_isWave`, `isNiceFeasible_of_mem_commonBases_maxWave`,
  `isNiceFeasible_union_of_mem_commonBases_maxWave`, `hasStrongWaveCondition_delete_of_loops`,
  `isWave_sdiff_common_loops_and_commonBases_eq`, `isWave_delete_and_commonBases_eq`,
  `commonBases_contract_delete_eq_of_closure_eq`: wave, feasibility, and `commonBases` lemmas.

## Source correspondence

In `main.tex` (Section 3, lines 336–596):
- `\label{prop: simult change}`: `simult_exchange_indep_and_closure`.
- `\label{l: augP Edmonds}`: `exists_not_edmonds_literal_span`, `edmonds_augmentingPath_xor`,
  `exists_bipartition_or_isAugmentingPath`.
- `\label{Circuit elim}`, `\label{cor: Noutgoing arc}`: `circuit_multi_elimination`,
  `exists_mem_fundCircuit_of_subset_closure`.
- `\label{wave union}`, `\label{cor: applyMixed}`: `wave_iUnion`,
  `wave_sUnion`, `finitary_cofinitary_intersection`,
  `exists_isBase_indep_of_finitary_cofinitary_hasStrongWaveCondition`.
- `\label{o: Mloop}`, Obs (L470–473), `\label{one more edge}`:
  `coindep_*`, `contractTo_*`, `isWave_union_of_contract_delete`,
  `maxWave_contract_delete_eq_empty`, `hasStrongWaveCondition_*`,
  `isFeasible_union_of_contract`, `isNiceFeasible_union_of_contract`,
  `mem_commonBases_contract_singleton_of_isWave`.
- `\label{prop: WB nice feasible}`, `\label{l: minorsChanged}`:
  `isNiceFeasible_*_maxWave`, `hasStrongWaveCondition_delete_of_loops`,
  `isWave_sdiff_common_loops_and_commonBases_eq`, `isWave_delete_and_commonBases_eq`,
  `commonBases_contract_delete_eq_of_closure_eq`.

## Formalization Notes

- In Lemma 3.2 (`\label{l: augP Edmonds}`, line 373), `\mathsf{span}_{N}(I\vartriangle P) =
  \mathsf{span}_{M}(I+x_{1})` is a subscript typo for `\mathsf{span}_{N}(I+x_{1})`. Both the
  disproof (`exists_not_edmonds_literal_span`) and repaired theorem (`edmonds_augmentingPath_xor`)
  are formalized.
- Minor source typos: Claim 3.3 (line 387) writes `$C \cap X = \{x\}$` for `$C_x \cap X = \{x\}$`,
  and Corollary 3.16 (line 552) writes `$\mathcal{I}_M \cap \mathcal{I}_M$` for
  `$\mathcal{I}_M \cap \mathcal{I}_N$`; both use their intended statements.
-/

public section

open Set Function Matroid

namespace Papers.arxiv_2103_14881

/-! ### 1. Classical Results (`§3.1`) -/

section ClassicalResults

variable {α : Type*} {M N : Matroid α} {I : Set α}

/-- Simultaneous fundamental-circuit exchange: replacing `f 0, ..., f (m - 1)` in an independent
set `I` by `e 0, ..., e (m - 1) ∈ M.closure I \ I` preserves independence and closure whenever
`f j ∈ M.fundCircuit (e j) I` for all `j` and `f j ∉ M.fundCircuit (e k) I` for `k < j`. -/
theorem simult_exchange_indep_and_closure {m : ℕ} {e f : Fin m → α} (hI : M.Indep I)
    (he : ∀ j : Fin m, e j ∈ M.closure I \ I) (hf : ∀ j : Fin m, f j ∈ I)
    (hmem : ∀ j : Fin m, f j ∈ M.fundCircuit (e j) I)
    (hnot : ∀ ⦃k j : Fin m⦄, k < j → f j ∉ M.fundCircuit (e k) I) :
    M.Indep ((I ∪ range e) \ range f) ∧ M.closure ((I ∪ range e) \ range f) = M.closure I := by
  induction m generalizing I with
  | zero =>
    simp only [range_eq_empty, union_empty, sdiff_empty]
    exact ⟨hI, trivial⟩
  | succ m ih =>
    let last : Fin (m + 1) := Fin.last m
    let I' : Set α := insert (e last) I \ {f last}
    have hlast_cl : e last ∈ M.closure I := (he last).1
    have hlast_not : e last ∉ I := (he last).2
    have hflast_mem : f last ∈ M.fundCircuit (e last) I := hmem last
    have hI' : M.Indep I' := (hI.mem_fundCircuit_iff hlast_cl hlast_not).mp hflast_mem
    have hC_last : M.IsCircuit (M.fundCircuit (e last) I) :=
      hI.fundCircuit_isCircuit hlast_cl hlast_not
    have hflast_cl : f last ∈ M.closure I' := M.closure_subset_closure
      (sdiff_subset_sdiff_left (M.fundCircuit_subset_insert (e last) I))
      (hC_last.mem_closure_sdiff_singleton_of_mem hflast_mem)
    have hcl' : M.closure I' = M.closure I := by
      refine Subset.antisymm
        ((M.closure_subset_closure sdiff_subset).trans_eq
          (closure_insert_eq_of_mem_closure hlast_cl))
        (closure_subset_closure_of_subset_closure fun z hz ↦ ?_)
      rcases eq_or_ne z (f last) with rfl | hzne
      · exact hflast_cl
      · exact M.mem_closure_of_mem ⟨mem_insert_of_mem _ hz, hzne⟩ hI'.subset_ground
    let e' : Fin m → α := e ∘ Fin.castSucc
    let f' : Fin m → α := f ∘ Fin.castSucc
    have he'_ne : ∀ j : Fin m, e' j ≠ e last := fun j hjeq ↦
      hnot (Fin.castSucc_lt_last j) (by have h : e last = e j.castSucc := hjeq.symm; rwa [← h])
    have hf'_ne : ∀ j : Fin m, f' j ≠ f last := fun j hjeq ↦
      hnot (Fin.castSucc_lt_last j) (hjeq ▸ hmem j.castSucc)
    have he' : ∀ j : Fin m, e' j ∈ M.closure I' \ I' := fun j ↦
      ⟨hcl'.symm ▸ (he j.castSucc).1, fun hmemI' ↦
        (mem_insert_iff.mp hmemI'.1).elim (he'_ne j) (he j.castSucc).2⟩
    have hf' : ∀ j : Fin m, f' j ∈ I' := fun j ↦
      ⟨mem_insert_of_mem _ (hf j.castSucc), hf'_ne j⟩
    have hfc_eq : ∀ j : Fin m, M.fundCircuit (e' j) I' = M.fundCircuit (e' j) I := fun j ↦ by
      have hCj := hI.fundCircuit_isCircuit (he j.castSucc).1 (he j.castSucc).2
      have hsub : M.fundCircuit (e' j) I ⊆ insert (e' j) I' := fun z hz ↦ by
        rcases M.fundCircuit_subset_insert (e' j) I hz with rfl | hzI
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ ⟨mem_insert_of_mem _ hzI,
            fun hzf ↦ hnot (Fin.castSucc_lt_last j) (hzf ▸ hz)⟩
      exact (hCj.eq_fundCircuit_of_subset hI' hsub).symm
    have hmem' : ∀ j : Fin m, f' j ∈ M.fundCircuit (e' j) I' := fun j ↦
      (hfc_eq j).symm ▸ hmem j.castSucc
    have hnot' : ∀ ⦃k j : Fin m⦄, k < j → f' j ∉ M.fundCircuit (e' k) I' := fun k j hkj ↦ by
      rw [hfc_eq k]
      exact hnot hkj
    have hind := ih hI' he' hf' hmem' hnot'
    have hset_eq : (I' ∪ range e') \ range f' = (I ∪ range e) \ range f := by
      have hre : range e = insert (e last) (range e') := by
        ext z; simp only [mem_range, mem_insert_iff, Fin.exists_fin_succ', e', comp_apply]; tauto
      have hrf : range f = insert (f last) (range f') := by
        ext z; simp only [mem_range, mem_insert_iff, Fin.exists_fin_succ', f', comp_apply]; tauto
      rw [hre, hrf]
      ext z
      simp only [I', mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨fun ⟨h, hzf'⟩ ↦ ?_, fun ⟨hz, hzf, hzf'⟩ ↦ ?_⟩
      · rcases h with ⟨rfl | hzI, hzf⟩ | ⟨j, rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), hzf, hzf'⟩
        · exact ⟨Or.inl hzI, hzf, hzf'⟩
        · exact ⟨Or.inr (Or.inr ⟨j, rfl⟩), fun hzl ↦ (he j.castSucc).2 <| by
            have hfm := hf last
            rwa [← hzl] at hfm, hzf'⟩
      · rcases hz with hzI | rfl | hze'
        · exact ⟨Or.inl ⟨Or.inr hzI, hzf⟩, hzf'⟩
        · exact ⟨Or.inl ⟨Or.inl rfl, hzf⟩, hzf'⟩
        · exact ⟨Or.inr hze', hzf'⟩
    rw [hset_eq, hcl'] at hind
    exact hind

/-- For any common independent set `I` of `M` and `N` with `M.E = N.E`, either there exists an
optimal spanning bipartition `M.E = E_M ⊔ E_N` for `I` or there exists a `Matroid.IsAugmentingPath`
for `I`. -/
theorem exists_bipartition_or_isAugmentingPath (hE : M.E = N.E) (hIM : M.Indep I)
    (hIN : N.Indep I) :
    (∃ E_M E_N, Disjoint E_M E_N ∧ E_M ∪ E_N = M.E ∧
      E_M ⊆ M.closure (I ∩ E_M) ∧ E_N ⊆ N.closure (I ∩ E_N)) ∨
    (∃ P, M.IsAugmentingPath N I P) := by
  by_cases hP : ∃ P, M.IsAugmentingPath N I P
  · exact Or.inr hP
  · obtain ⟨hEM, hbM, hbN⟩ :=
      Matroid.exists_bipartition_of_not_exists_isAugmentingPath hE hIM hIN hP
    refine Or.inl ⟨_, _, disjoint_sdiff_self_right, union_sdiff_cancel hEM, hbM.subset_closure, ?_⟩
    have hIN_sdiff :
        I ∩ (M.E \ {y ∈ M.E | ∃ x ∈ M.E \ N.closure I,
          Relation.ReflTransGen (M.exchangeArc N I) x y}) =
        I \ {y ∈ M.E | ∃ x ∈ M.E \ N.closure I,
          Relation.ReflTransGen (M.exchangeArc N I) x y} := by
      rw [← inter_sdiff_assoc, inter_eq_self_of_subset_left hIM.subset_ground]
    rw [hIN_sdiff]
    exact hbN.subset_closure

/-- Counterexample refuting the literal span equality `N.closure (symmDiff I P) =
M.closure (insert (x 0) I)`, witnessed by `M = unifOn {0, 1} 1`, `N = freeOn {0, 1}`, and `I = ∅`
on `ℕ`. -/
theorem exists_not_edmonds_literal_span :
    ∃ (M N : Matroid ℕ) (I : Set ℕ), M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧
      ¬ Xor
        (∃ E_M E_N, Disjoint E_M E_N ∧ E_M ∪ E_N = M.E ∧
          E_M ⊆ M.closure (I ∩ E_M) ∧ E_N ⊆ N.closure (I ∩ E_N))
        (∃ (n : ℕ) (x : Fin (2 * n + 1) → ℕ), Function.Injective x ∧ range x ⊆ M.E ∧
          x 0 ∈ N.E \ N.closure I ∧ x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure I ∧
          M.Indep (symmDiff I (range x)) ∧ N.Indep (symmDiff I (range x)) ∧
          M.closure (symmDiff I (range x)) = M.closure (insert (x ⟨2 * n, by omega⟩) I) ∧
          N.closure (symmDiff I (range x)) = M.closure (insert (x 0) I)) := by
  let E : Set ℕ := {0, 1}
  let M : Matroid ℕ := unifOn E 1
  let N : Matroid ℕ := freeOn E
  have hE : M.E = N.E := by rw [unifOn_ground, freeOn_ground]
  have hM0 : M.closure ∅ = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    have hxE : x ∈ E := (M.closure_subset_ground ∅) hx
    have hsing : M.Indep {x} := unifOn_indep_iff.mpr ⟨singleton_subset_iff.mpr hxE, by simp⟩
    have hnot := (M.empty_indep.mem_closure_iff_of_notMem (notMem_empty x)).mp hx
    exact hnot.not_indep (by simpa using hsing)
  have hN0 : N.closure ∅ = ∅ := by simp [N, freeOn_closure_eq]
  have hnot1 : ¬ ∃ E_M E_N, Disjoint E_M E_N ∧ E_M ∪ E_N = M.E ∧
      E_M ⊆ M.closure (∅ ∩ E_M) ∧ E_N ⊆ N.closure (∅ ∩ E_N) := by
    rintro ⟨E_M, E_N, _, hunion, hclM, hclN⟩
    have hEM_empty : E_M = ∅ := subset_empty_iff.mp (hclM.trans_eq (by rw [empty_inter, hM0]))
    have hEN_empty : E_N = ∅ := subset_empty_iff.mp (hclN.trans_eq (by rw [empty_inter, hN0]))
    rw [hEM_empty, hEN_empty, empty_union, unifOn_ground] at hunion
    have h0E : (0 : ℕ) ∈ E := by simp [E]
    rw [← hunion] at h0E
    exact h0E
  have hnot2 : ¬ ∃ (n : ℕ) (x : Fin (2 * n + 1) → ℕ), Function.Injective x ∧ range x ⊆ M.E ∧
      x 0 ∈ N.E \ N.closure ∅ ∧ x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure ∅ ∧
      M.Indep (symmDiff ∅ (range x)) ∧ N.Indep (symmDiff ∅ (range x)) ∧
      M.closure (symmDiff ∅ (range x)) = M.closure (insert (x ⟨2 * n, by omega⟩) ∅) ∧
      N.closure (symmDiff ∅ (range x)) = M.closure (insert (x 0) ∅) := by
    rintro ⟨n, x, hx_inj, _, hx0, _, hM_ind, _, _, hN_eq⟩
    have hsd : symmDiff (∅ : Set ℕ) (range x) = range x := by simp
    rw [hsd] at hM_ind hN_eq
    have hle1 : (range x).encard ≤ 1 := (unifOn_indep_iff.mp hM_ind).2
    have hcard : (range x).encard = (2 * n + 1 : ℕ) := by
      rw [hx_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hn0 : n = 0 := by
      rw [hcard] at hle1
      have hnat : 2 * n + 1 ≤ 1 := ENat.natCast_le_natCast.mp hle1
      omega
    subst hn0
    have hrange_eq : range x = {x 0} := by
      ext y; simp only [mem_range, mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.fin_one_eq_zero i] at hi; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
    have hx0E : x 0 ∈ E := by simpa [N] using hx0.1
    have hN_lhs : N.closure (range x) = {x 0} := by
      rw [hrange_eq, freeOn_closure_eq, inter_eq_left.mpr (singleton_subset_iff.mpr hx0E)]
    let y : ℕ := if x 0 = 0 then 1 else 0
    have hyE : y ∈ E := by dsimp only [y]; split_ifs <;> simp [E]
    have hy_ne : y ≠ x 0 := by
      dsimp only [y]; split_ifs with h
      · rw [h]; exact one_ne_zero
      · exact Ne.symm h
    have hx0_ind : M.Indep {x 0} := unifOn_indep_iff.mpr ⟨singleton_subset_iff.mpr hx0E, by simp⟩
    have hpair_not : ¬ M.Indep (insert y {x 0}) := by
      intro hdep
      have hle := (unifOn_indep_iff.mp hdep).2
      rw [encard_insert_of_notMem (by simpa using hy_ne), encard_singleton] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)
    have hy_clM : y ∈ M.closure {x 0} :=
      (hx0_ind.mem_closure_iff_of_notMem (by simpa using hy_ne)).mpr
        ⟨hpair_not, insert_subset hyE (singleton_subset_iff.mpr hx0E)⟩
    rw [hN_lhs, insert_empty_eq] at hN_eq
    exact hy_ne (mem_singleton_iff.mp (hN_eq ▸ hy_clM))
  refine ⟨M, N, ∅, hE, M.empty_indep, N.empty_indep, fun hxor ↦ ?_⟩
  exact hxor.elim (fun h ↦ hnot1 h.1) (fun h ↦ hnot2 h.1)

private lemma isBasis_encard_diff_le {K : Matroid α} {B X J : Set α}
    (hB : K.IsBasis B X) (hJ : K.Indep J) (hJX : J ⊆ X) :
    (J \ B).encard ≤ (B \ J).encard := by
  have hB_base : (K ↾ X).IsBase B := isBase_restrict_iff'.mpr hB.isBasis'
  have hJ_ind : (K ↾ X).Indep J := hJ.indep_restrict_of_subset hJX
  have hBJ_ind : (K ↾ X).Indep (B ∩ J) := hB_base.indep.inter_right J
  have hcon_base : ((K ↾ X) ／ (B ∩ J)).IsBase (B \ J) := by
    have hs1 : (B \ J) ∪ (B ∩ J) = B := Set.sdiff_union_inter B J
    have hdj : Disjoint (B \ J) (B ∩ J) := disjoint_sdiff_left.mono_right inter_subset_right
    rw [hBJ_ind.contract_isBase_iff, hs1]
    exact ⟨hB_base, hdj⟩
  have hcon_ind : ((K ↾ X) ／ (B ∩ J)).Indep (J \ B) := by
    have hs1 : (J \ B) ∪ (B ∩ J) = J := by rw [inter_comm]; exact Set.sdiff_union_inter J B
    have hdj : Disjoint (J \ B) (B ∩ J) := disjoint_sdiff_left.mono_right inter_subset_left
    rw [hBJ_ind.contract_indep_iff, hs1]
    exact ⟨hdj, hJ_ind⟩
  exact hcon_ind.encard_le_eRank.trans_eq hcon_base.encard_eq_eRank.symm

/-- Edmonds' augmenting-path dichotomy: for any common independent set `I` of `M` and `N` on
`M.E = N.E`, `Xor` holds between (1) an optimal spanning bipartition `M.E = E_M ⊔ E_N` for `I` and
(2) an odd-cardinality set `P = range x` augmenting `I` with
`M.closure (symmDiff I P) = M.closure (insert (x (2n)) I)` and
`N.closure (symmDiff I P) = N.closure (insert (x 0) I)`. -/
theorem edmonds_augmentingPath_xor (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I) :
    Xor
      (∃ E_M E_N, Disjoint E_M E_N ∧ E_M ∪ E_N = M.E ∧
        E_M ⊆ M.closure (I ∩ E_M) ∧ E_N ⊆ N.closure (I ∩ E_N))
      (∃ (n : ℕ) (x : Fin (2 * n + 1) → α), Function.Injective x ∧ range x ⊆ M.E ∧
        x 0 ∈ N.E \ N.closure I ∧ x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure I ∧
        M.Indep (symmDiff I (range x)) ∧ N.Indep (symmDiff I (range x)) ∧
        M.closure (symmDiff I (range x)) = M.closure (insert (x ⟨2 * n, by omega⟩) I) ∧
        N.closure (symmDiff I (range x)) = N.closure (insert (x 0) I)) := by
  have hnot_both :
      (∃ E_M E_N, Disjoint E_M E_N ∧ E_M ∪ E_N = M.E ∧
        E_M ⊆ M.closure (I ∩ E_M) ∧ E_N ⊆ N.closure (I ∩ E_N)) →
      (∃ (n : ℕ) (x : Fin (2 * n + 1) → α), Function.Injective x ∧ range x ⊆ M.E ∧
        x 0 ∈ N.E \ N.closure I ∧ x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure I ∧
        M.Indep (symmDiff I (range x)) ∧ N.Indep (symmDiff I (range x)) ∧
        M.closure (symmDiff I (range x)) = M.closure (insert (x ⟨2 * n, by omega⟩) I) ∧
        N.closure (symmDiff I (range x)) = N.closure (insert (x 0) I)) →
      False := by
    rintro ⟨E_M, E_N, hdj, hunion, hclM, hclN⟩ ⟨n, x, _, hPE, _, hxlast, hJM, hJN, hcl_eq, _⟩
    set P := range x
    set J := symmDiff I P
    have hbM : M.IsBasis (I ∩ E_M) E_M :=
      (hIM.inter_right E_M).isBasis_of_subset_of_subset_closure inter_subset_right hclM
    have hbN : N.IsBasis (I ∩ E_N) E_N :=
      (hIN.inter_right E_N).isBasis_of_subset_of_subset_closure inter_subset_right hclN
    have hleM : ((P \ I) ∩ E_M).encard ≤ ((I ∩ P) ∩ E_M).encard := by
      have h1 : (J ∩ E_M) \ (I ∩ E_M) = (P \ I) ∩ E_M := by
        ext z; simp only [J, mem_sdiff, mem_inter_iff, Set.mem_symmDiff]; tauto
      have h2 : (I ∩ E_M) \ (J ∩ E_M) = (I ∩ P) ∩ E_M := by
        ext z; simp only [J, mem_sdiff, mem_inter_iff, Set.mem_symmDiff]; tauto
      rw [← h1, ← h2]
      exact isBasis_encard_diff_le hbM (hJM.inter_right E_M) inter_subset_right
    have hleN : ((P \ I) ∩ E_N).encard ≤ ((I ∩ P) ∩ E_N).encard := by
      have h1 : (J ∩ E_N) \ (I ∩ E_N) = (P \ I) ∩ E_N := by
        ext z; simp only [J, mem_sdiff, mem_inter_iff, Set.mem_symmDiff]; tauto
      have h2 : (I ∩ E_N) \ (J ∩ E_N) = (I ∩ P) ∩ E_N := by
        ext z; simp only [J, mem_sdiff, mem_inter_iff, Set.mem_symmDiff]; tauto
      rw [← h1, ← h2]
      exact isBasis_encard_diff_le hbN (hJN.inter_right E_N) inter_subset_right
    have hsplit : ∀ S ⊆ M.E, S.encard = (S ∩ E_M).encard + (S ∩ E_N).encard := fun S hSE ↦ by
      have hun : S = S ∩ E_M ∪ S ∩ E_N := by
        rw [← inter_union_distrib_left, hunion, inter_eq_self_of_subset_left hSE]
      conv_lhs => rw [hun]
      exact encard_union_eq (hdj.mono inter_subset_right inter_subset_right)
    have hle_total : (P \ I).encard ≤ (I ∩ P).encard := by
      rw [hsplit (P \ I) (sdiff_subset.trans hPE), hsplit (I ∩ P) (inter_subset_right.trans hPE)]
      exact add_le_add hleM hleN
    set K : Set α := I \ P
    set w : α := x ⟨2 * n, by omega⟩
    have hK_indM : M.Indep K := hIM.subset sdiff_subset
    have heq1 : (P \ I) ∪ K = J := by
      ext z; simp only [J, K, mem_union, mem_sdiff, Set.mem_symmDiff]; tauto
    have heq2 : insert w (I ∩ P) ∪ K = insert w I := by
      ext z; simp only [K, mem_union, mem_insert_iff, mem_inter_iff, mem_sdiff]; tauto
    have hJ_con : (M ／ K).Indep (P \ I) := by
      rw [hK_indM.contract_indep_iff, heq1]
      exact ⟨disjoint_sdiff_left.mono_right sdiff_subset, hJM⟩
    have hIns_ind : M.Indep (insert w I) := hIM.insert_indep_iff.mpr (Or.inl hxlast)
    have hw_not_IP : w ∉ I ∩ P := fun h ↦ hxlast.2 (M.subset_closure I hIM.subset_ground h.1)
    have hIns_con : (M ／ K).Indep (insert w (I ∩ P)) := by
      rw [hK_indM.contract_indep_iff, heq2]
      have hdjK : Disjoint (insert w (I ∩ P)) K := disjoint_right.mpr fun z hzK hzIns ↦ by
        rcases mem_insert_iff.mp hzIns with rfl | hzIP
        · exact hxlast.2 (M.subset_closure I hIM.subset_ground hzK.1)
        · exact hzK.2 hzIP.2
      exact ⟨hdjK, hIns_ind⟩
    have hcl_con : (M ／ K).closure (P \ I) = (M ／ K).closure (insert w (I ∩ P)) := by
      rw [contract_closure_eq, contract_closure_eq, heq1, heq2, hcl_eq]
    have hbase1 : ((M ／ K) ↾ (M ／ K).closure (P \ I)).IsBase (P \ I) :=
      isBase_restrict_iff'.mpr hJ_con.isBasis_closure.isBasis'
    have hbase2 : ((M ／ K) ↾ (M ／ K).closure (P \ I)).IsBase (insert w (I ∩ P)) := by
      rw [hcl_con]
      exact isBase_restrict_iff'.mpr hIns_con.isBasis_closure.isBasis'
    have hcard_eq : (P \ I).encard = (insert w (I ∩ P)).encard := by
      rw [hbase1.encard_eq_eRank, hbase2.encard_eq_eRank]
    rw [encard_insert_of_notMem hw_not_IP] at hcard_eq
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp ((finite_range x).inter_of_right I).encard_lt_top.ne
    rw [hcard_eq, ← hk, ← Nat.cast_one, ← Nat.cast_add] at hle_total
    exact absurd (ENat.natCast_le_natCast.mp hle_total) (by omega)
  rcases exists_bipartition_or_isAugmentingPath hE hIM hIN with h1 | ⟨P, hP⟩
  · exact Or.inl ⟨h1, hnot_both h1⟩
  · obtain ⟨n, x, hx, rfl⟩ := hP.exists_chain
    have h2 : ∃ (n : ℕ) (x : Fin (2 * n + 1) → α), Function.Injective x ∧ range x ⊆ M.E ∧
        x 0 ∈ N.E \ N.closure I ∧ x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure I ∧
        M.Indep (symmDiff I (range x)) ∧ N.Indep (symmDiff I (range x)) ∧
        M.closure (symmDiff I (range x)) = M.closure (insert (x ⟨2 * n, by omega⟩) I) ∧
        N.closure (symmDiff I (range x)) = N.closure (insert (x 0) I) :=
      ⟨n, x, hx.injective, hx.range_subset_ground hE hIM.subset_ground, hE ▸ hx.start_mem,
        hx.end_mem, hP.indep_symmDiff_left hE hIM, hP.indep_symmDiff_right hE hIN,
        hP.closure_symmDiff_left hE hIM hx rfl, hP.closure_symmDiff_right hE hIN hx rfl⟩
    exact Or.inr ⟨h2, fun h1 ↦ hnot_both h1 h2⟩

/-- Infinite circuit multi-elimination: eliminating a family `Cx` indexed by `X ⊆ C \ {e}` with
`Cx x ∩ X = {x}` and `e ∉ Cx x` leaves a circuit containing `e` inside `(C ∪ ⋃ x ∈ X, Cx x) \ X`. -/
theorem circuit_multi_elimination {C X : Set α} {Cx : α → Set α} {e : α} (hC : M.IsCircuit C)
    (heC : e ∈ C) (hX : X ⊆ C \ {e})
    (hCx : ∀ x ∈ X, M.IsCircuit (Cx x) ∧ Cx x ∩ X = {x} ∧ e ∉ Cx x) :
    ∃ C', M.IsCircuit C' ∧ e ∈ C' ∧ C' ⊆ (C ∪ ⋃ x ∈ X, Cx x) \ X := by
  have hmem_Cx : ∀ i : X, i.1 ∈ Cx i.1 := fun i ↦ by
    have hmem : i.1 ∈ Cx i.1 ∩ X := by rw [(hCx i.1 i.2).2.1]; exact mem_singleton i.1
    exact hmem.1
  have hunique : ∀ ⦃i i' : X⦄, i.1 ∈ Cx i'.1 → i = i' := fun i i' hii' ↦ by
    have hmem : i.1 ∈ Cx i'.1 ∩ X := ⟨hii', i.2⟩
    rw [(hCx i'.1 i'.2).2.1, mem_singleton_iff] at hmem
    exact Subtype.ext hmem
  obtain ⟨C', hC'sub, hC', heC'⟩ := hC.strong_multi_elimination (fun x : X ↦ x.1)
    (fun x : X ↦ Cx x.1) e (fun x ↦ (hCx x.1 x.2).1) (fun x ↦ (hX x.2).1) hmem_Cx hunique heC
    (fun x ↦ (hCx x.1 x.2).2.2)
  refine ⟨C', hC', heC', hC'sub.trans ?_⟩
  rw [Subtype.range_coe_subtype, iUnion_coe_set]
  exact Subset.rfl

/-- Fundamental-circuit extraction inside `I`-spanned circuits of an arbitrary matroid `M`. -/
theorem exists_mem_fundCircuit_of_subset_closure {C : Set α} {e : α} (hI : M.Indep I)
    (hC : M.IsCircuit C) (hCcl : C ⊆ M.closure I) (he : e ∈ I ∩ C) :
    ∃ f ∈ C \ I, e ∈ M.fundCircuit f I := by
  by_contra hno
  push Not at hno
  set X : Set α := C \ I
  have hX : X ⊆ C \ {e} := fun x ⟨hxC, hxI⟩ ↦ ⟨hxC, fun hxe ↦ hxI (hxe ▸ he.1)⟩
  have hCx : ∀ x ∈ X, M.IsCircuit (M.fundCircuit x I) ∧ M.fundCircuit x I ∩ X = {x} ∧
      e ∉ M.fundCircuit x I := fun x ⟨hxC, hxI⟩ ↦ by
    refine ⟨hI.fundCircuit_isCircuit (hCcl hxC) hxI, ?_, hno x ⟨hxC, hxI⟩⟩
    ext z; simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hzC, hzX⟩ ↦ (M.fundCircuit_subset_insert x I hzC).resolve_right hzX.2,
      fun hzx ↦ ⟨hzx ▸ M.mem_fundCircuit x I, hzx ▸ ⟨hxC, hxI⟩⟩⟩
  obtain ⟨C', hC', _, hC'sub⟩ := circuit_multi_elimination hC he.2 hX hCx
  have hC'I : C' ⊆ I := fun z hz ↦ by
    obtain ⟨hzU, hzX⟩ := hC'sub hz
    rcases hzU with hzC | hzUni
    · exact by_contra fun hzI ↦ hzX ⟨hzC, hzI⟩
    · simp only [mem_iUnion, exists_prop] at hzUni
      obtain ⟨x, hxX, hzCx⟩ := hzUni
      exact (M.fundCircuit_subset_insert x I hzCx).elim (fun hzx ↦ False.elim (hzX (hzx ▸ hxX))) id
  exact hC'.not_indep (hI.subset hC'I)

end ClassicalResults

/-! ### 2. Waves, Mixed Intersection, and Technical `commonBases` Lemmas (`§3.1–3.3`) -/

section WavesAndBasicFacts

variable {α : Type*} {M N : Matroid α} {W W₀ W₁ X L I I₀ I₁ B : Set α} {e : α}

/-- Arbitrary indexed unions of `(M, N)`-waves are `(M, N)`-waves. -/
theorem wave_iUnion {ι : Sort*} {W : ι → Set α} (h : ∀ i, M.IsWave N (W i)) :
    M.IsWave N (⋃ i, W i) :=
  Matroid.IsWave.iUnion h

/-- Arbitrary unions of families of `(M, N)`-waves are `(M, N)`-waves. -/
theorem wave_sUnion {𝒮 : Set (Set α)} (h : ∀ W ∈ 𝒮, M.IsWave N W) : M.IsWave N (⋃₀ 𝒮) :=
  Matroid.IsWave.sUnion h

/-- Mixed finitary/cofinitary matroid intersection. -/
theorem finitary_cofinitary_intersection [M.Finitary] [N.Cofinitary] (hE : M.E = N.E) :
    M.HasIntersectionProperty N :=
  Matroid.HasIntersectionProperty.of_finitary_cofinitary hE

/-- If `M` is finitary, `N` is cofinitary, and `M.HasStrongWaveCondition N` holds, then `N` admits
an `M`-independent base. -/
theorem exists_isBase_indep_of_finitary_cofinitary_hasStrongWaveCondition [M.Finitary]
    [N.Cofinitary] (hcond : M.HasStrongWaveCondition N) : ∃ B, N.IsBase B ∧ M.Indep B :=
  (finitary_cofinitary_intersection hcond.ground_eq).exists_isBase_indep_of_hasWaveCondition
    hcond.hasWaveCondition

/-- Under `M.HasWaveCondition N`, every set `L` of `M`-loops is coindependent in `N`. -/
theorem coindep_of_hasWaveCondition_loops (h : M.HasWaveCondition N)
    (hL : ∀ e ∈ L, M.IsLoop e) : N.Coindep L :=
  h.coindep_of_loops hL

/-- Under `M.HasWaveCondition N`, every set `L` of `M`-loops satisfies
`(N.contractTo L).eRank = 0`. -/
theorem contractTo_eRank_eq_zero_of_hasWaveCondition_loops (h : M.HasWaveCondition N)
    (hL : ∀ e ∈ L, M.IsLoop e) : (N.contractTo L).eRank = 0 := by
  have hco : N.Coindep L := coindep_of_hasWaveCondition_loops h hL
  have hbas_con : (N.contractTo L).IsBase ∅ := by
    rw [contractTo_isBase_iff_dual_restrict_isBase hco.subset_ground (empty_subset L), sdiff_empty,
      isBase_restrict_iff (by simpa using hco.subset_ground)]
    exact hco.indep.isBasis_self
  simpa using hbas_con.encard_eq_eRank.symm

/-- If `I` is feasible for `(M, N)`, then `properClosure M I` is coindependent in `N`. -/
theorem coindep_properClosure_of_isFeasible (hI : M.IsFeasible N I) :
    N.Coindep (properClosure M I) := by
  have hL : ∀ e ∈ properClosure M I, (M ／ I).IsLoop e := fun e he ↦
    contract_isLoop_iff_mem_closure.mpr (mem_properClosure_iff.mp he)
  have hco : (N ／ I).Coindep (properClosure M I) :=
    coindep_of_hasWaveCondition_loops hI.hasWaveCondition_contract hL
  rw [coindep_def, dual_contract, delete_indep_iff] at hco
  exact hco.1

/-- If `I` is feasible for `(M, N)`, then `(N.contractTo (properClosure M I)).eRank = 0`. -/
theorem contractTo_properClosure_eRank_eq_zero_of_isFeasible (hI : M.IsFeasible N I) :
    (N.contractTo (properClosure M I)).eRank = 0 := by
  have hL : ∀ e ∈ properClosure M I, (M ／ I).IsLoop e := fun e he ↦
    contract_isLoop_iff_mem_closure.mpr (mem_properClosure_iff.mp he)
  have hr : ((N ／ I).contractTo (properClosure M I)).eRank = 0 :=
    contractTo_eRank_eq_zero_of_hasWaveCondition_loops hI.hasWaveCondition_contract hL
  rwa [contract_contractTo_of_disjoint (disjoint_properClosure M I).symm] at hr

/-- If `W₀` is an `(M, N)`-wave and `W₁` is an `(M ／ W₀, N ＼ W₀)`-wave, then `W₀ ∪ W₁` is an
`(M, N)`-wave. -/
theorem isWave_union_of_contract_delete (h₀ : M.IsWave N W₀)
    (h₁ : (M ／ W₀).IsWave (N ＼ W₀) W₁) : M.IsWave N (W₀ ∪ W₁) :=
  h₀.union_of_contract_delete h₁

/-- The maximum `(M ／ M.maxWave N, N ＼ M.maxWave N)`-wave is empty. -/
theorem maxWave_contract_delete_eq_empty (M N : Matroid α) :
    (M ／ M.maxWave N).maxWave (N ＼ M.maxWave N) = ∅ :=
  Matroid.maxWave_contract_maxWave_delete_eq_empty M N

/-- For `M.E = N.E`, `(M ／ M.maxWave N).HasStrongWaveCondition (N ＼ M.maxWave N)` holds. -/
theorem hasStrongWaveCondition_contract_maxWave_delete (hE : M.E = N.E) :
    (M ／ M.maxWave N).HasStrongWaveCondition (N ＼ M.maxWave N) :=
  Matroid.hasStrongWaveCondition_contract_maxWave_delete hE

/-- `HasStrongWaveCondition` descends to `(M ↾ X, N.contractTo X)` for every `X ⊆ M.E`. -/
theorem hasStrongWaveCondition_restrict_contractTo (hcond : M.HasStrongWaveCondition N)
    (hX : X ⊆ M.E) : (M ↾ X).HasStrongWaveCondition (N.contractTo X) := by
  have hXN : X ⊆ N.E := hX.trans_eq hcond.ground_eq
  have hE_res : (M ↾ X).E = (N.contractTo X).E := by
    rw [restrict_ground_eq, contractTo_ground_of_subset hXN]
  have hwave_up : ∀ W, (M ↾ X).IsWave (N.contractTo X) W → M.IsWave N W := by
    intro W ⟨hWX, _, B, hBM, hBN⟩
    rw [restrict_ground_eq] at hWX
    refine ⟨hWX.trans hX, hWX.trans hXN, B, ?_, ?_⟩
    · rwa [M.restrict_restrict_eq hWX] at hBM
    · rwa [contractTo_contractTo_of_subset hWX] at hBN
  refine ⟨⟨hE_res, fun W hW ↦ ?_⟩, fun e he ↦ ?_⟩
  · have hWX : W ⊆ X := by simpa using hW.subset_ground_left
    obtain ⟨B, hBN, hBM⟩ := hcond.hasWaveCondition.exists_isBase_indep (hwave_up W hW)
    exact ⟨B, by rwa [contractTo_contractTo_of_subset hWX], by rwa [M.restrict_restrict_eq hWX]⟩
  · have hW : (M ↾ X).IsWave (N.contractTo X) ((M ↾ X).maxWave (N.contractTo X)) :=
      maxWave_isWave _ _
    have heM : M.IsLoop e := hcond.isLoop_of_mem_of_isWave (hwave_up _ hW) he
    have heX : e ∈ X := by simpa using hW.subset_ground_left he
    rw [← singleton_dep, dep_iff, restrict_ground_eq, singleton_subset_iff, and_iff_left heX]
    exact fun hind ↦ heM.not_indep_of_mem (mem_singleton e) hind.of_restrict

/-- Feasible set pasting across contractions. -/
theorem isFeasible_union_of_contract (hI₀M : M.Indep I₀) (hI₀N : N.Indep I₀)
    (hI₁ : (M ／ I₀).IsFeasible (N ／ I₀) I₁) : M.IsFeasible N (I₀ ∪ I₁) :=
  hI₁.union_of_contract hI₀M hI₀N

/-- Nice feasible set pasting across contractions. -/
theorem isNiceFeasible_union_of_contract (hI₀M : M.Indep I₀) (hI₀N : N.Indep I₀)
    (hI₁ : (M ／ I₀).IsNiceFeasible (N ／ I₀) I₁) : M.IsNiceFeasible N (I₀ ∪ I₁) :=
  hI₁.union_of_contract hI₀M hI₀N

/-- Single-edge contraction wave lemma in terms of `commonBases`. -/
theorem mem_commonBases_contract_singleton_of_isWave (hcond : M.HasStrongWaveCondition N)
    (hW : (M ／ {e}).IsWave (N ／ {e}) W) (hBM : ((M ／ {e}) ↾ W).IsBase B)
    (hBN : ((N ／ {e}).contractTo W).Indep B) :
    B ∈ commonBases (M ／ {e}) (N ／ {e}) W :=
  mem_commonBases_iff.mpr
    ⟨hBM, hcond.isBase_contract_singleton_contractTo hW.subset_ground_left hBM hBN⟩

end WavesAndBasicFacts

/-! ### 3. Technical Lemmas on `commonBases` (`§3.3`) -/

section CommonBasesTechnical

variable {α : Type*} {M N : Matroid α} {W L I B : Set α}

/-- Every element of `commonBases M N (M.maxWave N)` is nice feasible for `(M, N)`. -/
theorem isNiceFeasible_of_mem_commonBases_maxWave (hE : M.E = N.E)
    (hB : B ∈ commonBases M N (M.maxWave N)) : M.IsNiceFeasible N B := by
  obtain ⟨hBM, hBN⟩ := mem_commonBases_iff.mp hB
  exact Matroid.isNiceFeasible_of_isBase_maxWave hE hBM hBN

/-- Extending a common independent set `I` by a common base at `(M ／ I).maxWave (N ／ I)` yields
a nice feasible set for `(M, N)`. -/
theorem isNiceFeasible_union_of_mem_commonBases_maxWave (hE : M.E = N.E) (hIM : M.Indep I)
    (hIN : N.Indep I) (hB : B ∈ commonBases (M ／ I) (N ／ I) ((M ／ I).maxWave (N ／ I))) :
    M.IsNiceFeasible N (I ∪ B) :=
  isNiceFeasible_union_of_contract hIM hIN
    (isNiceFeasible_of_mem_commonBases_maxWave (by simp [hE]) hB)

/-- Deleting a set `L` of `M`-loops preserves `HasStrongWaveCondition`. -/
theorem hasStrongWaveCondition_delete_of_loops (hcond : M.HasStrongWaveCondition N)
    (hL : ∀ e ∈ L, M.IsLoop e) : (M ＼ L).HasStrongWaveCondition (N ＼ L) := by
  have hLM : L ⊆ M.E := fun e he ↦ (hL e he).mem_ground
  have hLN : L ⊆ N.E := hLM.trans_eq hcond.ground_eq
  have hE_del : (M ＼ L).E = (N ＼ L).E := by simp [hcond.ground_eq]
  have hwave_LW : ∀ W, (M ＼ L).IsWave (N ＼ L) W → M.IsWave N (L ∪ W) := by
    intro W ⟨hWM, _, B, hBM, hBN⟩
    rw [delete_ground, subset_sdiff] at hWM
    have hL_cl : L ⊆ M.closure B := fun e he ↦
      M.closure_subset_closure (empty_subset B) (isLoop_iff.mp (hL e he))
    have hBM_W : (M ↾ W).IsBase B := by
      rwa [delete_eq_restrict, M.restrict_restrict_eq (subset_sdiff.mpr hWM)] at hBM
    have hbas_W : M.IsBasis B W := (isBase_restrict_iff hWM.1).mp hBM_W
    have hBM_LW : (M ↾ (L ∪ W)).IsBase B := by
      rw [isBase_restrict_iff (union_subset hLM hWM.1)]
      exact hbas_W.indep.isBasis_of_subset_of_subset_closure
        (hbas_W.subset.trans subset_union_right) (union_subset hL_cl hbas_W.subset_closure)
    have hBN_LW : (N.contractTo (L ∪ W)).Indep B := by
      rw [delete_contractTo, delete_indep_iff] at hBN; exact hBN.1
    exact ⟨union_subset hLM hWM.1, union_subset hLN (hWM.1.trans_eq hcond.ground_eq),
      B, hBM_LW, hBN_LW⟩
  refine ⟨⟨hE_del, fun W hW ↦ ?_⟩, fun e he ↦ ?_⟩
  · have htriv := hcond.isTrivialWave_of_isWave (hwave_LW W hW)
    have hco : N.Coindep (L ∪ W) := hcond.hasWaveCondition.coindep_of_loops htriv.2.2
    have hWN : W ⊆ (N ＼ L).E := hW.subset_ground_right
    have hdj : Disjoint W L := by
      rw [delete_ground, subset_sdiff] at hWN; exact hWN.2
    have hNstar_ind : (N ＼ L)✶.Indep W := by
      rw [dual_delete, (hco.indep.subset subset_union_left).contract_indep_iff]
      exact ⟨hdj, by rw [union_comm]; exact hco.indep⟩
    have hbas_N : ((N ＼ L).contractTo W).IsBase ∅ := by
      rw [contractTo_isBase_iff_dual_restrict_isBase hWN (empty_subset W), sdiff_empty,
        isBase_restrict_iff (by simpa using hWN)]
      exact hNstar_ind.isBasis_self
    exact ⟨∅, hbas_N, empty_indep _⟩
  · have hW : (M ＼ L).IsWave (N ＼ L) ((M ＼ L).maxWave (N ＼ L)) := maxWave_isWave _ _
    have heM : M.IsLoop e := hcond.isLoop_of_mem_of_isWave (hwave_LW _ hW) (Or.inr he)
    have he_del : e ∈ (M ＼ L).E := hW.subset_ground_left he
    rw [← singleton_dep, dep_iff, singleton_subset_iff, and_iff_left he_del]
    exact fun hind ↦ heM.not_indep_of_mem (mem_singleton e) (delete_indep_iff.mp hind).1

private lemma restrict_sdiff_isBase_iff_of_loops {K : Matroid α} {W L B : Set α}
    (hL : ∀ x ∈ L, K.IsLoop x) : (K ↾ (W \ L)).IsBase B ↔ (K ↾ W).IsBase B := by
  have hind : ∀ T, (K ↾ (W \ L)).Indep T ↔ (K ↾ W).Indep T := fun T ↦ by
    rw [restrict_indep_iff, restrict_indep_iff]
    exact ⟨fun ⟨hT, hTWL⟩ ↦ ⟨hT, hTWL.trans sdiff_subset⟩,
      fun ⟨hT, hTW⟩ ↦ ⟨hT, subset_sdiff.mpr ⟨hTW, disjoint_left.mpr fun x hxT hxL ↦
        (hL x hxL).not_indep_of_mem hxT hT⟩⟩⟩
  simp_rw [isBase_iff_maximal_indep, maximal_subset_iff, hind]

private lemma contractTo_sdiff_indep_and_isBase_iff_of_loops {K : Matroid α} {W L S : Set α}
    (hLW : L ⊆ W) (hL : ∀ x ∈ L, K.IsLoop x) :
    ((K.contractTo (W \ L)).Indep S ↔ (K.contractTo W).Indep S) ∧
      ((K.contractTo (W \ L)).IsBase S ↔ (K.contractTo W).IsBase S) := by
  have hL_loops : L ⊆ (K.contractTo W).loops := fun x hxL ↦ isLoop_iff.mp <| by
    rw [contractTo_def, contract_isLoop_iff_mem_closure]
    exact ⟨K.closure_subset_closure (empty_subset _) (isLoop_iff.mp (hL x hxL)),
      fun hx ↦ hx.2 (hLW hxL)⟩
  have hbas : (K.contractTo W).IsBasis ∅ L :=
    (isBasis_iff_empty_of_subset_loops hL_loops).mpr rfl
  have hcon_eq : K.contractTo (W \ L) = (K.contractTo W) ／ L := by
    rw [← contractTo_contract_sdiff (sdiff_subset : W \ L ⊆ W), sdiff_sdiff_cancel_left hLW]
  have hind : ∀ T, (K.contractTo (W \ L)).Indep T ↔ (K.contractTo W).Indep T := fun T ↦ by
    rw [hcon_eq, hbas.contract_indep_iff, union_empty]
    exact ⟨fun h ↦ h.1, fun hT ↦ ⟨hT, disjoint_left.mpr fun x hxL hxT ↦
      (isLoop_iff.mpr (hL_loops hxL)).not_indep_of_mem hxT hT⟩⟩
  exact ⟨hind S, by simp_rw [isBase_iff_maximal_indep, maximal_subset_iff, hind]⟩

/-- Removing a set `L` of common loops of `M` and `N` from a wave `W` yields a wave `W \ L` with
`commonBases M N W = commonBases M N (W \ L)`. -/
theorem isWave_sdiff_common_loops_and_commonBases_eq (hW : M.IsWave N W)
    (hLM : ∀ e ∈ L, M.IsLoop e) (hLN : ∀ e ∈ L, N.IsLoop e) :
    M.IsWave N (W \ L) ∧ commonBases M N W = commonBases M N (W \ L) := by
  have hWL_eq : W \ (W ∩ L) = W \ L := by ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
  have hN_equiv : ∀ S, ((N.contractTo (W \ L)).Indep S ↔ (N.contractTo W).Indep S) ∧
      ((N.contractTo (W \ L)).IsBase S ↔ (N.contractTo W).IsBase S) := fun S ↦ by
    rw [← hWL_eq]
    exact contractTo_sdiff_indep_and_isBase_iff_of_loops inter_subset_left fun _ hx ↦ hLN _ hx.2
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hBM, hBN⟩ := hW.exists_isBase_indep
    refine ⟨sdiff_subset.trans hW.subset_ground_left, sdiff_subset.trans hW.subset_ground_right,
      B, (restrict_sdiff_isBase_iff_of_loops hLM).mpr hBM, (hN_equiv B).1.mpr hBN⟩
  · ext B
    simp only [mem_commonBases_iff, restrict_sdiff_isBase_iff_of_loops hLM, (hN_equiv B).2]

/-- If `W` is an `(M, N)`-wave and `L ⊆ W` consists of `M`-loops with `(N.contractTo L).eRank = 0`,
then `W \ L` is an `(M ＼ L, N ＼ L)`-wave and
`commonBases M N W = commonBases (M ＼ L) (N ＼ L) (W \ L)`. -/
theorem isWave_delete_and_commonBases_eq (hW : M.IsWave N W) (hLW : L ⊆ W)
    (hLM : ∀ e ∈ L, M.IsLoop e) (hrN : (N.contractTo L).eRank = 0) :
    (M ＼ L).IsWave (N ＼ L) (W \ L) ∧
      commonBases M N W = commonBases (M ＼ L) (N ＼ L) (W \ L) := by
  have hWN : W ⊆ N.E := hW.subset_ground_right
  have hLN : L ⊆ N.E := hLW.trans hWN
  have hN_coind : N.Coindep L := by
    have hbas : (N.contractTo L).IsBase ∅ := by rw [eRank_eq_zero_iff.mp hrN, loopyOn_isBase_iff]
    rw [contractTo_isBase_iff_dual_restrict_isBase hLN (empty_subset L), sdiff_empty] at hbas
    exact hbas.indep.of_restrict
  have hNW_coind : (N.contractTo W).Coindep L := by
    rw [coindep_def, contractTo_dual_of_subset hWN]
    exact hN_coind.indep.indep_restrict_of_subset hLW
  have hM_del : (M ＼ L) ↾ (W \ L) = M ↾ (W \ L) := by
    rw [delete_eq_restrict, M.restrict_restrict_eq (sdiff_subset_sdiff_left hW.subset_ground_left)]
  have hN_del : (N ＼ L).contractTo (W \ L) = (N.contractTo W) ＼ L := by
    rw [delete_contractTo, union_sdiff_cancel hLW]
  have hM_base : ∀ B, ((M ＼ L) ↾ (W \ L)).IsBase B ↔ (M ↾ W).IsBase B := fun B ↦ by
    rw [hM_del]; exact restrict_sdiff_isBase_iff_of_loops hLM
  have hdj_of_base : ∀ B, (M ↾ W).IsBase B → Disjoint B L := fun B hB ↦
    disjoint_left.mpr fun x hxB hxL ↦ (hLM x hxL).not_indep_of_mem hxB hB.indep.of_restrict
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hBM, hBN⟩ := hW.exists_isBase_indep
    refine ⟨sdiff_subset_sdiff_left hW.subset_ground_left, sdiff_subset_sdiff_left hWN,
      B, (hM_base B).mpr hBM, by rw [hN_del, delete_indep_iff]; exact ⟨hBN, hdj_of_base B hBM⟩⟩
  · ext B
    simp only [mem_commonBases_iff]
    rw [hM_base B, hN_del, hNW_coind.delete_isBase_iff]
    exact ⟨fun ⟨hBM, hBN⟩ ↦ ⟨hBM, hBN, hdj_of_base B hBM⟩, fun ⟨hBM, hBN, _⟩ ↦ ⟨hBM, hBN⟩⟩

private lemma contract_delete_eq_of_closure_eq {K : Matroid α} {X₀ Y₀ X₁ Y₁ : Set α}
    (hZ : X₀ ∪ Y₀ = X₁ ∪ Y₁) (hcl : K.closure X₀ = K.closure X₁) :
    K ／ X₀ ＼ Y₀ = K ／ X₁ ＼ Y₁ := by
  have hE : (K ／ X₀ ＼ Y₀).E = (K ／ X₁ ＼ Y₁).E := by
    rw [delete_ground, contract_ground, sdiff_sdiff, hZ, delete_ground, contract_ground,
      sdiff_sdiff]
  refine ext_indep hE fun S hSE ↦ ?_
  rw [delete_ground, contract_ground, sdiff_sdiff] at hSE
  have hdj₀Y : Disjoint S Y₀ := disjoint_of_subset_left hSE
    (disjoint_sdiff_left.mono_right subset_union_right)
  have hdj₁Y : Disjoint S Y₁ := disjoint_of_subset_left hSE
    (hZ ▸ disjoint_sdiff_left.mono_right subset_union_right)
  have hdj₀X : Disjoint S X₀ := disjoint_of_subset_left hSE
    (disjoint_sdiff_left.mono_right subset_union_left)
  have hdj₁X : Disjoint S X₁ := disjoint_of_subset_left hSE
    (hZ ▸ disjoint_sdiff_left.mono_right subset_union_left)
  rw [delete_indep_iff, delete_indep_iff, and_iff_left hdj₀Y, and_iff_left hdj₁Y,
    ← K.contract_inter_ground_eq X₀, ← K.contract_inter_ground_eq X₁]
  obtain ⟨B₀, hB₀⟩ := K.exists_isBasis (X₀ ∩ K.E)
  obtain ⟨B₁, hB₁⟩ := K.exists_isBasis (X₁ ∩ K.E)
  have hU : K.closure B₀ = K.closure B₁ := by
    rw [hB₀.closure_eq_closure, K.closure_inter_ground, hcl, ← K.closure_inter_ground,
      ← hB₁.closure_eq_closure]
  set U := K.closure B₀
  have hB₀U : K.IsBasis B₀ U := hB₀.indep.isBasis_of_subset_of_subset_closure
    (K.subset_closure B₀ hB₀.indep.subset_ground) Subset.rfl
  have hB₁U : K.IsBasis B₁ U := hB₁.indep.isBasis_of_subset_of_subset_closure
    (hU ▸ K.subset_closure B₁ hB₁.indep.subset_ground) hU.subset
  rw [hB₀.contract_indep_iff, hB₁.contract_indep_iff,
    and_iff_left (hdj₀X.symm.mono_left inter_subset_left),
    and_iff_left (hdj₁X.symm.mono_left inter_subset_left)]
  by_cases hdjU : Disjoint U S
  · have h₀ := hB₀U.contract_indep_iff (J := S)
    have h₁ := hB₁U.contract_indep_iff (J := S)
    rw [and_iff_left hdjU] at h₀ h₁
    rw [← h₀, ← h₁]
  · obtain ⟨s, hsU, hsS⟩ := not_disjoint_iff.mp hdjU
    refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
    · have hsB₀ : s ∉ B₀ := fun hs ↦ (hdj₀X.notMem_of_mem_left hsS) (hB₀.subset hs).1
      exact ((hB₀.indep.insert_indep_iff_of_notMem hsB₀).mp
        (h.subset (insert_subset (Or.inl hsS) subset_union_right))).2 hsU
    · have hsB₁ : s ∉ B₁ := fun hs ↦ (hdj₁X.notMem_of_mem_left hsS) (hB₁.subset hs).1
      exact ((hB₁.indep.insert_indep_iff_of_notMem hsB₁).mp
        (h.subset (insert_subset (Or.inl hsS) subset_union_right))).2 (hU ▸ hsU)

/-- Minor invariance of `commonBases` under span-equivalent contraction/deletion partitions. -/
theorem commonBases_contract_delete_eq_of_closure_eq {X₀ Y₀ X₁ Y₁ X : Set α}
    (hdj₀ : Disjoint X₀ Y₀) (hdj₁ : Disjoint X₁ Y₁) (hZ : X₀ ∪ Y₀ = X₁ ∪ Y₁)
    (hclM : M.closure X₀ = M.closure X₁) (hclN : N✶.closure Y₀ = N✶.closure Y₁) :
    commonBases (M ／ X₀ ＼ Y₀) (N ／ X₀ ＼ Y₀) X =
      commonBases (M ／ X₁ ＼ Y₁) (N ／ X₁ ＼ Y₁) X := by
  have hM : M ／ X₀ ＼ Y₀ = M ／ X₁ ＼ Y₁ := contract_delete_eq_of_closure_eq hZ hclM
  have hN_dual : (N ／ X₀ ＼ Y₀)✶ = (N ／ X₁ ＼ Y₁)✶ := by
    rw [dual_delete, dual_contract, dual_delete, dual_contract,
      ← N✶.contract_delete_comm hdj₀.symm, ← N✶.contract_delete_comm hdj₁.symm]
    exact contract_delete_eq_of_closure_eq (by rw [union_comm Y₀ X₀, union_comm Y₁ X₁, hZ]) hclN
  have hN : N ／ X₀ ＼ Y₀ = N ／ X₁ ＼ Y₁ := dual_inj.mp hN_dual
  rw [hM, hN]

end CommonBasesTechnical

end Papers.arxiv_2103_14881

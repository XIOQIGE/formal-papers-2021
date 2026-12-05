module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Enumerative.WeightedLahStirling
public import PaperLib.Combinatorics.Enumerative.WeightedLahUnimodal
public import Papers.arxiv_2110_11549.Identities

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse Paving Schubert Matroids and Uniform Ehrhart Dominance

Sparse paving matroids, the classification of sparse paving Schubert matroids
(`Proposition \ref{sps}`), dominance of $U_{2,n}$ by $U_{k,n}$ (`Lemma \ref{uk2}`), and
Stirling/weighted-Lah identities (`Lemma \ref{stil}`, `\eqref{w1}`, `\eqref{mu2k}`,
`\eqref{newu2k}`) for Neil J. Y. Fan and Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*
(`arXiv:2110.11549`).

## Main declarations

- **Sparse paving matroids**: `IsSparsePaving`, `IsSparsePaving.dual`, `IsSparsePaving.iso`,
  `isSparsePaving_unif`, `isSparsePaving_iff_isBase_or_circuit_hyperplane`.
- **Classification (`Proposition \ref{sps}`)**: `spSet`, `sparsePavingSchubert`,
  `blocksSet_spBlocks`, `blocksSchubert_spBlocks_iso`, `isBase_sparsePavingSchubert_iff`,
  `isSparsePaving_sparsePavingSchubert`, `prop_sps_counterexample`,
  `isSparsePaving_schubertMatroid_iff`, `isSparsePaving_schubertMatroid_of_last_mem_iff`.
- **Uniform dominance & Stirling identities (`Lemma \ref{uk2}`, `Lemma \ref{stil}`)**:
  `not_weightedLah_one_six_four_le`, `coeff_unifEhrhartPoly_two_le`,
  `stirlingFirst_succ_succ_eq_sum`, `weightedLah_one_succ`,
  `factorial_mul_coeff_unifEhrhartPoly_two`,
  `factorial_mul_coeff_unifEhrhartPoly_two_recurrence_le`.

## Source correspondence

- `main.tex` (`314-316, 347-350, 1513-1535, 1559-1681`).

## Formalization Notes

- `Proposition \ref{sps}` (`main.tex:314-315, 1518-1523`) omits uniform Schubert matroids
  `unifSet r n` (`prop_sps_counterexample`) and boundary cases `spSet 1 n`, `spSet (n - 1) n`;
  `isSparsePaving_schubertMatroid_iff` classifies all `S`.
- In `Lemma \ref{uk2}` (`main.tex:1580`), Case 2 asserts $W(1, n, 4) \le W(2, n, 4)$ for
  $n \ge 6$, which fails at $n = 6$ ($130 > 85$, `not_weightedLah_one_six_four_le`);
  $W(0, n, 4) \le W(1, n, 4)$ alone proves `coeff_unifEhrhartPoly_two_le` unconditionally.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2110_11549

/-! ### 1. Sparse Paving Matroids and Circuit-Hyperplanes -/

section SparsePavingMatroids

/-- A matroid `M` is *sparse paving* if both `M` and its dual `M✶` are paving (`main.tex:348`). -/
def IsSparsePaving {α : Type*} (M : Matroid α) : Prop := M.IsPaving ∧ M✶.IsPaving

theorem isSparsePaving_def {α : Type*} (M : Matroid α) :
    IsSparsePaving M ↔ M.IsPaving ∧ M✶.IsPaving := by simp only [IsSparsePaving]

@[simp, grind =]
theorem isSparsePaving_iff {α : Type*} {M : Matroid α} :
    IsSparsePaving M ↔ M.IsPaving ∧ M✶.IsPaving := by simp only [IsSparsePaving]

/-- Sparse pavingness is closed under matroid duality (`main.tex:348`). -/
theorem IsSparsePaving.dual {α : Type*} {M : Matroid α} (h : IsSparsePaving M) :
    IsSparsePaving M✶ := by rw [isSparsePaving_iff, Matroid.dual_dual]; exact ⟨h.2, h.1⟩

/-- Sparse pavingness is preserved across matroid isomorphisms. -/
theorem IsSparsePaving.iso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (h : IsSparsePaving M) (φ : M.Iso N) : IsSparsePaving N := ⟨h.1.iso φ, h.2.iso φ.dual⟩

/-- Every canonical uniform matroid `Matroid.unif k n` is sparse paving. -/
theorem isSparsePaving_unif (k n : ℕ) : IsSparsePaving (Matroid.unif k n) := by
  refine ⟨Matroid.isPaving_unif k n, ?_⟩
  by_cases hkn : k ≤ n
  · rw [Matroid.unif_dual_eq hkn]; exact Matroid.isPaving_unif (n - k) n
  · have hfree : Matroid.unif k n = Matroid.freeOn Set.univ := by
      rw [Matroid.unif_def]; refine Matroid.unifOn_eq_freeOn ?_
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (by omega : n ≤ k)
    rw [hfree, Matroid.freeOn_dual_eq]; intro C _; simp

private lemma isCircuit_of_isPaving_of_dep {α : Type*} {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) {T : Set α} (hD : M.Dep T) (hcard : T.ncard = M.rank) : M.IsCircuit T := by
  rw [Matroid.isCircuit_def]; refine ⟨hD, fun I hI hIT ↦ ?_⟩
  by_contra hne; have hTfin : T.Finite := M.set_finite T hD.subset_ground
  exact hI.not_indep (hP.indep_of_ncard_lt_rank hI.subset_ground (hTfin.subset hIT)
    (hcard ▸ Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.mpr ⟨hIT, hne⟩) hTfin))

private lemma isPaving_of_isBase_or_circuit_hyperplane {α : Type*} {M : Matroid α} [M.Finite]
    (h : ∀ T ⊆ M.E, T.ncard = M.rank → M.IsBase T ∨ (M.IsCircuit T ∧ M.IsHyperplane T)) :
    M.IsPaving := by
  rw [Matroid.isPaving_iff_forall_indep]; intro I hIE hlt
  obtain ⟨T, hIT, hTE, hTenc⟩ :=
    Set.exists_superset_subset_encard_eq hIE hlt.le M.eRank_le_encard_ground
  have hTfin : T.Finite := M.set_finite T hTE
  have hTcard : T.ncard = M.rank :=
    Nat.cast_injective (by rwa [hTfin.cast_ncard_eq, M.cast_rank_eq])
  have hss : I ⊂ T := ssubset_of_subset_of_ne hIT fun heq ↦ hlt.ne (heq ▸ hTenc)
  exact (h T hTE hTcard).elim (fun hB ↦ hB.indep.subset hIT) (fun ⟨hC, _⟩ ↦ hC.ssubset_indep hss)

/-- Circuit-hyperplane characterization of sparse paving matroids (`main.tex:349, 1513`):
a finite matroid `M` is sparse paving iff every `M.rank`-subset of `M.E` is a base or a
circuit-hyperplane. -/
theorem isSparsePaving_iff_isBase_or_circuit_hyperplane {α : Type*} {M : Matroid α} [M.Finite] :
    IsSparsePaving M ↔
      ∀ T ⊆ M.E, T.ncard = M.rank → M.IsBase T ∨ (M.IsCircuit T ∧ M.IsHyperplane T) := by
  refine ⟨fun ⟨hP, hPd⟩ T hTE hTcard ↦ ?_,
    fun h ↦ ⟨isPaving_of_isBase_or_circuit_hyperplane h, ?_⟩⟩
  · have hTfin : T.Finite := M.set_finite T hTE
    by_cases hI : M.Indep T
    · refine Or.inl (hI.isBase_of_eRk_ge hTfin ?_)
      rw [hI.eRk_eq_encard, ← hTfin.cast_ncard_eq, hTcard, M.cast_rank_eq]
    · have hD : M.Dep T := (Matroid.not_indep_iff hTE).mp hI
      have hC : M.IsCircuit T := isCircuit_of_isPaving_of_dep hP hD hTcard
      have hK_card : (M.E \ T).ncard = M✶.rank := by
        have := Matroid.rank_add_dual_rank M; have := Set.ncard_sdiff hTE hTfin; omega
      have hK_dep : M✶.Dep (M.E \ T) := by
        rw [Matroid.dep_iff]
        refine ⟨fun hKI ↦ ?_, by rw [Matroid.dual_ground]; exact Set.sdiff_subset⟩
        obtain ⟨B', hB'base, hB'sub⟩ := hKI.exists_isBase_superset
        have hB'E : B' ⊆ M.E := by simpa [Matroid.dual_ground] using hB'base.subset_ground
        have hMB : M.IsBase (M.E \ B') := (Matroid.dual_isBase_iff hB'E).mp hB'base
        have hBT : M.E \ B' ⊆ T := fun x hx ↦ by_contra fun hxT ↦ hx.2 (hB'sub ⟨hx.1, hxT⟩)
        have hEq : M.E \ B' = T :=
          Set.eq_of_subset_of_ncard_le hBT (by rw [hTcard, ← hMB.ncard_eq_rank]) hTfin
        exact hI (hEq ▸ hMB.indep)
      have hKC : M✶.IsCircuit (M.E \ T) := isCircuit_of_isPaving_of_dep hPd hK_dep hK_card
      exact Or.inr ⟨hC,
        Matroid.isHyperplane_iff_compl_isCocircuit.mpr ⟨Matroid.isCocircuit_def.mpr hKC, hTE⟩⟩
  · refine isPaving_of_isBase_or_circuit_hyperplane fun K hKE hKcard ↦ ?_
    rw [Matroid.dual_ground] at hKE
    have hKfin : K.Finite := M.set_finite K hKE
    have hTcard : (M.E \ K).ncard = M.rank := by
      have := Matroid.rank_add_dual_rank M; have := Set.ncard_sdiff hKE hKfin; omega
    rcases h (M.E \ K) Set.sdiff_subset hTcard with hB | ⟨hC, hHyp⟩
    · exact Or.inl ((Matroid.dual_isBase_iff hKE).mpr hB)
    · have hKC : M✶.IsCircuit K := by
        have hco := (Matroid.isHyperplane_iff_compl_isCocircuit.mp hHyp).1
        rwa [Set.sdiff_sdiff_cancel_left hKE, Matroid.isCocircuit_def] at hco
      have hKHyp : M✶.IsHyperplane K := by
        rw [Matroid.isHyperplane_iff_compl_isCocircuit, Matroid.isCocircuit_def,
          Matroid.dual_dual, Matroid.dual_ground]; exact ⟨hC, hKE⟩
      exact Or.inr ⟨hKC, hKHyp⟩

end SparsePavingMatroids

/-! ### 2. Classification of Sparse Paving Schubert Matroids (`Proposition \ref{sps}`) -/

section SparsePavingSchubert

/-- The `0`-indexed set `{k - 1} ∪ {k + 1, ..., n - 1}` of `Sp_{k,n}` (`main.tex:315, 1521`). -/
def spSet (k n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 = k - 1 ∨ k + 1 ≤ i.1

theorem spSet_def (k n : ℕ) :
    spSet k n = Finset.univ.filter fun i : Fin n ↦ i.1 = k - 1 ∨ k + 1 ≤ i.1 := by simp only [spSet]

@[simp, grind =]
theorem mem_spSet_iff {k n : ℕ} {i : Fin n} :
    i ∈ spSet k n ↔ i.1 = k - 1 ∨ k + 1 ≤ i.1 := by simp [spSet]

theorem spSet_eq_insert_unifSet {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    spSet k n = insert (⟨k - 1, by omega⟩ : Fin n) (unifSet (n - k - 1) n) := by
  ext i; simp only [mem_spSet_iff, Finset.mem_insert, unifSet_def, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.ext_iff]; omega

theorem spSet_card {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) : (spSet k n).card = n - k := by
  rw [spSet_eq_insert_unifSet hk hkn]
  have hnot : (⟨k - 1, by omega⟩ : Fin n) ∉ unifSet (n - k - 1) n := by simp [unifSet_def]; omega
  rw [Finset.card_insert_of_notMem hnot, unifSet_card (by omega)]; omega

/-- The sparse paving Schubert matroid $\mathrm{Sp}_{k,n}$ (`main.tex:314-315, 1515-1516`). -/
def sparsePavingSchubert (k n : ℕ) : Matroid (Fin n) := schubertMatroid (spSet k n)

theorem sparsePavingSchubert_def (k n : ℕ) :
    sparsePavingSchubert k n = schubertMatroid (spSet k n) := by simp only [sparsePavingSchubert]

@[simp, grind =]
theorem sparsePavingSchubert_E (k n : ℕ) : (sparsePavingSchubert k n).E = Set.univ := by
  simp [sparsePavingSchubert]

theorem sparsePavingSchubert_rank {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (sparsePavingSchubert k n).rank = n - k := by
  rw [sparsePavingSchubert_def, schubertMatroid_rank, spSet_card hk hkn]

theorem blocksLen_spBlocks {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    blocksLen [(k - 1, 1), (1, n - k - 1)] = n := by
  simp only [blocksLen_cons, blocksLen_nil, Nat.add_zero]; omega

/-- For `2 ≤ k` and `k + 2 ≤ n`, `blocksSet [(k - 1, 1), (1, n - k - 1)]` maps onto `spSet k n`
under `Fin.castOrderIso` (`main.tex:314, 1515`). -/
theorem blocksSet_spBlocks {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    (blocksSet [(k - 1, 1), (1, n - k - 1)]).map
      (Fin.castOrderIso (blocksLen_spBlocks hk hkn)).toEmbedding = spSet k n := by
  ext i; simp only [Finset.mem_map, RelIso.coe_toEmbedding, mem_blocksSet_iff,
    blocksMembership_cons, blocksMembership_nil, mem_spSet_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [Fin.castOrderIso_apply, Fin.val_cast]
    by_cases h1 : j.1 < k - 1
    · simp [h1] at hj
    · by_cases h2 : j.1 < k - 1 + 1
      · left; omega
      · simp only [h1, h2, ↓reduceIte] at hj
        by_cases h3 : j.1 - (k - 1 + 1) < 1 <;> [simp [h3] at hj; (right; omega)]
  · intro hi
    refine ⟨⟨i.1, by rw [blocksLen_spBlocks hk hkn]; exact i.isLt⟩, ?_, Fin.ext rfl⟩
    rcases hi with h1 | h2
    · simp [show ¬ (i.1 < k - 1) by omega, show i.1 < k - 1 + 1 by omega]
    · simp [show ¬ (i.1 < k - 1) by omega, show ¬ (i.1 < k - 1 + 1) by omega,
        show ¬ (i.1 - (k - 1 + 1) < 1) by omega,
        show i.1 - (k - 1 + 1) < 1 + (n - k - 1) by have := i.isLt; omega]

/-- Canonical isomorphism `blocksSchubert [(k - 1, 1), (1, n - k - 1)] ≅ sparsePavingSchubert k n`
for `2 ≤ k` and `k + 2 ≤ n` (`main.tex:1515, 1546`). -/
def blocksSchubert_spBlocks_iso {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    (blocksSchubert [(k - 1, 1), (1, n - k - 1)]).Iso (sparsePavingSchubert k n) := by
  let e := Fin.castOrderIso (blocksLen_spBlocks hk hkn)
  refine Matroid.Iso.ofEquiv (f := e.toEquiv) (Matroid.ext_isBase ?_ fun B _ ↦ ?_)
  · rw [Matroid.mapEquiv_ground_eq, blocksSchubert_def, schubertMatroid_E,
      sparsePavingSchubert_E, Set.image_univ, Equiv.range_eq_univ]
  · obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
    rw [Matroid.mapEquiv_isBase_iff, blocksSchubert_def, sparsePavingSchubert_def]
    have himg : e.toEquiv.symm '' (Bf : Set (Fin n)) =
        ((Bf.map e.symm.toEmbedding : Finset (Fin (blocksLen [(k - 1, 1), (1, n - k - 1)]))) :
          Set _) := by ext x; simp
    rw [himg, schubertMatroid_isBase_iff, schubertMatroid_isBase_iff,
      ← Finset.galeLe_map_orderEmbedding_iff e.toOrderEmbedding]
    have hmap : (Bf.map e.symm.toEmbedding).map e.toOrderEmbedding.toEmbedding = Bf := by
      ext y; simp only [Finset.mem_map]
      exact ⟨fun ⟨z, ⟨w, hw, hzw⟩, hzy⟩ ↦ by rw [← hzy, ← hzw]; simpa [e] using hw,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, by simp [e]⟩⟩
    have hsp : (blocksSet [(k - 1, 1), (1, n - k - 1)]).map e.toOrderEmbedding.toEmbedding =
        spSet k n := blocksSet_spBlocks hk hkn
    rw [hmap, hsp]

theorem ehrhartCount_sparsePavingSchubert_eq_blocksSchubert {k n : ℕ} (hk : 2 ≤ k)
    (hkn : k + 2 ≤ n) (t : ℕ) :
    (sparsePavingSchubert k n).ehrhartCount t =
      (blocksSchubert [(k - 1, 1), (1, n - k - 1)]).ehrhartCount t :=
  (blocksSchubert_spBlocks_iso hk hkn).symm.ehrhartCount_eq t

theorem connected_sparsePavingSchubert {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    (sparsePavingSchubert k n).Connected := by
  rw [sparsePavingSchubert_def, schubertMatroid_def]
  exact connected_lowerSchubertMatroid_of_zero_notMem_of_last_mem (by omega)
    (by simp [mem_spSet_iff]; omega) (by simp [mem_spSet_iff]; omega)

theorem basePolytopeDim_sparsePavingSchubert {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    (sparsePavingSchubert k n).basePolytopeDim = n - 1 := by
  rw [sparsePavingSchubert_def, schubertMatroid_def]
  exact basePolytopeDim_lowerSchubertMatroid_of_zero_notMem_of_last_mem (by omega)
    (by simp [mem_spSet_iff]; omega) (by simp [mem_spSet_iff]; omega)

/-- Exact basis description of `sparsePavingSchubert k n` (`main.tex:1525, 1536`): for `1 ≤ k`
and `k + 1 ≤ n`, the bases of `Sp_{k,n}` are all `(n - k)`-subsets of `Fin n` except
`unifSet (n - k) n = {k, ..., n - 1}`. -/
theorem isBase_sparsePavingSchubert_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (B : Finset (Fin n)) :
    (sparsePavingSchubert k n).IsBase (B : Set (Fin n)) ↔
      B.card = n - k ∧ B ≠ unifSet (n - k) n := by
  rw [sparsePavingSchubert_def, schubertMatroid_isBase_iff, Finset.galeLe_iff_card_filter_le,
    spSet_card hk hkn]
  refine and_congr_right fun hBcard ↦ ⟨fun hall hEq ↦ ?_, fun hBne x ↦ ?_⟩
  · subst hEq; let x₀ : Fin n := ⟨k - 1, by omega⟩
    have h1 : 1 ≤ ((spSet k n).filter (· ≤ x₀)).card :=
      Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨mem_spSet_iff.mpr (Or.inl rfl), le_rfl⟩⟩
    have h0 : ((unifSet (n - k) n).filter (· ≤ x₀)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        rw [Finset.mem_filter, unifSet_def, Finset.mem_filter, Fin.le_iff_val_le_val] at hi
        dsimp only [x₀] at hi; omega
    have hle := hall x₀; rw [h0, Finset.card_empty] at hle; omega
  · by_cases hx1 : x.1 < k - 1
    · have hemp : (spSet k n).filter (· ≤ x) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
          rw [Finset.mem_filter, mem_spSet_iff, Fin.le_iff_val_le_val] at hi; omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · by_cases hx2 : x.1 ≤ k
      · have hsing : (spSet k n).filter (· ≤ x) = {⟨k - 1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, mem_spSet_iff, Fin.le_iff_val_le_val,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hsing, Finset.card_singleton]; by_contra hlt
        have hemp : B.filter (· ≤ x) = ∅ := Finset.card_eq_zero.mp (by omega)
        refine hBne (Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_)
          (by rw [unifSet_card (by omega), hBcard]))
        have hnot : ¬ (b ≤ x) := fun hbx ↦
          Finset.notMem_empty b (hemp ▸ Finset.mem_filter.mpr ⟨hb, hbx⟩)
        rw [Fin.le_iff_val_le_val] at hnot; rw [unifSet_def, Finset.mem_filter]
        exact ⟨Finset.mem_univ b, by omega⟩
      · let x₀ : Fin n := ⟨k - 1, by omega⟩; let x₁ : Fin n := ⟨k + 1, by omega⟩
        have hsp_flt : (spSet k n).filter (· ≤ x) = insert x₀ (Finset.Icc x₁ x) := by
          ext i; simp only [Finset.mem_filter, mem_spSet_iff, Finset.mem_insert, Finset.mem_Icc,
            Fin.le_iff_val_le_val, Fin.ext_iff, x₀, x₁]; omega
        have hx₀_not : x₀ ∉ Finset.Icc x₁ x := by
          simp only [Finset.mem_Icc, Fin.le_iff_val_le_val, x₀, x₁]; omega
        have hsp_card : ((spSet k n).filter (· ≤ x)).card = x.1 + 1 - k := by
          rw [hsp_flt, Finset.card_insert_of_notMem hx₀_not, Fin.card_Icc]; dsimp only [x₁]; omega
        have hcompl : (B.filter (fun y ↦ x < y)).card ≤ n - 1 - x.1 :=
          (Finset.card_le_card fun y hy ↦ Finset.mem_Ioi.mpr (Finset.mem_filter.mp hy).2).trans_eq
            (Fin.card_Ioi x)
        have hpart : (B.filter (· ≤ x)).card + (B.filter (fun y ↦ x < y)).card = B.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
            not_lt_of_ge h1 h2)]
          congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h ↦ h.elim And.left And.left, fun hy ↦
            (le_or_gt y x).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)⟩
        have := x.isLt; omega

private lemma isCircuit_of_forall_isBase_iff_ne {n r : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) {T₀ : Finset (Fin n)} (hr1 : 1 ≤ r) (hrn : r < n) (hT₀ : T₀.card = r)
    (hbase : ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B.card = r ∧ B ≠ T₀) :
    M.IsCircuit (T₀ : Set (Fin n)) := by
  have hnotB : ¬ M.IsBase (T₀ : Set (Fin n)) := fun h ↦ (hbase T₀).mp h |>.2 rfl
  obtain ⟨y, hy⟩ : (Finset.univ \ T₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ T₀), Finset.card_univ,
      Fintype.card_fin, hT₀]; omega
  have hyT₀ : y ∉ T₀ := (Finset.mem_sdiff.mp hy).2
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < T₀.card)
  have hmkB : ∀ {x : Fin n}, x ∈ T₀ →
      M.IsBase ((insert y (T₀.erase x) : Finset (Fin n)) : Set (Fin n)) := fun {x} hx ↦ by
    rw [hbase]; have hy_er : y ∉ T₀.erase x := fun h ↦ hyT₀ (Finset.mem_of_mem_erase h)
    exact ⟨by rw [Finset.card_insert_of_notMem hy_er, Finset.card_erase_of_mem hx]; omega,
      fun hEq ↦ hyT₀ (hEq ▸ Finset.mem_insert_self y _)⟩
  have hrank : M.rank = r := by
    rw [← (hmkB hx₀).ncard_eq_rank, Set.ncard_coe_finset]; exact ((hbase _).mp (hmkB hx₀)).1
  have hDep : M.Dep (T₀ : Set (Fin n)) := by
    rw [Matroid.dep_iff]; refine ⟨fun hI ↦ hnotB ?_, by simp [hE]⟩
    refine hI.isBase_of_eRk_ge (Finset.finite_toSet T₀) ?_
    rw [hI.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hT₀, ← M.cast_rank_eq, hrank]
  rw [Matroid.isCircuit_def]; refine ⟨hDep, fun I hID hIT ↦ ?_⟩
  by_contra hnot; obtain ⟨x, hxT, hxI⟩ := Set.not_subset.mp hnot
  refine hID.not_indep ((hmkB (Finset.mem_coe.mp hxT)).indep.subset fun z hz ↦ ?_)
  exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨fun h ↦ hxI (h ▸ hz), Finset.mem_coe.mp (hIT hz)⟩))

/-- `sparsePavingSchubert k n` is sparse paving for all `k, n : ℕ` (`main.tex:1525`). -/
theorem isSparsePaving_sparsePavingSchubert (k n : ℕ) :
    IsSparsePaving (sparsePavingSchubert k n) := by
  by_cases hmain : 1 ≤ k ∧ k + 1 ≤ n
  · obtain ⟨hk1, hkn⟩ := hmain
    rw [isSparsePaving_iff_isBase_or_circuit_hyperplane]
    intro T _ hTcard; rw [sparsePavingSchubert_rank hk1 hkn] at hTcard
    obtain ⟨Tf, rfl⟩ := (Set.toFinite T).exists_finset_coe
    rw [Set.ncard_coe_finset] at hTcard
    by_cases hne : Tf ≠ unifSet (n - k) n
    · exact Or.inl ((isBase_sparsePavingSchubert_iff hk1 hkn Tf).mpr ⟨hTcard, hne⟩)
    · rw [not_ne_iff.mp hne]
      have hC : (sparsePavingSchubert k n).IsCircuit (unifSet (n - k) n : Set (Fin n)) :=
        isCircuit_of_forall_isBase_iff_ne (sparsePavingSchubert_E k n) (by omega) (by omega)
          (unifSet_card (by omega)) (isBase_sparsePavingSchubert_iff hk1 hkn)
      have hdual_base : ∀ K : Finset (Fin n),
          (sparsePavingSchubert k n)✶.IsBase (K : Set (Fin n)) ↔
            K.card = k ∧ K ≠ Finset.univ \ unifSet (n - k) n := fun K ↦ by
        rw [Matroid.dual_isBase_iff (by simp), sparsePavingSchubert_E]
        have hcompl : (Set.univ : Set (Fin n)) \ (K : Set (Fin n)) =
            ((Finset.univ \ K : Finset (Fin n)) : Set (Fin n)) := by ext x; simp
        rw [hcompl, isBase_sparsePavingSchubert_iff hk1 hkn,
          Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
        have hK_le : K.card ≤ n := by simpa using K.card_le_univ
        refine ⟨fun ⟨hc, hne'⟩ ↦ ⟨by omega, fun hEq ↦ hne' (by rw [hEq]; ext x; simp)⟩,
          fun ⟨hc, hne'⟩ ↦ ⟨by omega, fun hEq ↦ hne' (by rw [← hEq]; ext x; simp)⟩⟩
      have hKC : (sparsePavingSchubert k n)✶.IsCircuit
          ((Finset.univ \ unifSet (n - k) n : Finset (Fin n)) : Set (Fin n)) :=
        isCircuit_of_forall_isBase_iff_ne (by simp) hk1 (by omega)
          (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, unifSet_card (by omega)]; omega) hdual_base
      have hHyp : (sparsePavingSchubert k n).IsHyperplane (unifSet (n - k) n : Set (Fin n)) := by
        rw [Matroid.isHyperplane_iff_compl_isCocircuit, sparsePavingSchubert_E,
          Matroid.isCocircuit_def]
        exact ⟨by convert hKC using 1; ext x; simp, Set.subset_univ _⟩
      exact Or.inr ⟨hC, hHyp⟩
  · let r : ℕ := if k = 0 then n else if k = n then 1 else 0
    have hr : r ≤ n := by dsimp only [r]; split_ifs <;> omega
    have hEq : spSet k n = unifSet r n := by
      ext i; simp only [mem_spSet_iff, unifSet_def, Finset.mem_filter, Finset.mem_univ, true_and, r]
      have := i.isLt; split_ifs <;> omega
    rw [sparsePavingSchubert_def, hEq, schubertMatroid_unifSet hr]
    exact isSparsePaving_unif r n

/-- Counterexample to the literal `iff` in `Proposition \ref{sps}` (`main.tex:1518-1523`):
$U_{2,4} = \mathrm{SM}_4(\{2, 3\})$ (`0`-indexed) is a connected loopless coloopless sparse paving
Schubert matroid (`0 ∉ S`, `3 ∈ S`), yet `unifSet 2 4 ≠ spSet k 4` for every `k : ℕ`. -/
theorem prop_sps_counterexample :
    IsSparsePaving (schubertMatroid (unifSet 2 4)) ∧
      (⟨4 - 1, by decide⟩ : Fin 4) ∈ unifSet 2 4 ∧
      (⟨0, by decide⟩ : Fin 4) ∉ unifSet 2 4 ∧
      ∀ k : ℕ, unifSet 2 4 ≠ spSet k 4 := by
  refine ⟨by rw [schubertMatroid_unifSet (by decide)]; exact isSparsePaving_unif 2 4,
    by simp [unifSet_def], by simp [unifSet_def], fun k hEq ↦ ?_⟩
  have hmem : ∀ i : Fin 4, 2 ≤ i.1 ↔ i.1 = k - 1 ∨ k + 1 ≤ i.1 := fun i ↦ by
    simpa [unifSet_def, mem_spSet_iff] using Finset.ext_iff.mp hEq i
  have h0 := hmem 0; have h1 := hmem 1; have h2 := hmem 2; have h3 := hmem 3
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 by rfl,
    show (3 : Fin 4).1 = 3 by rfl] at h0 h1 h2 h3
  omega

private lemma galeLe_unifSet {n : ℕ} (S : Finset (Fin n)) : S.GaleLe (unifSet S.card n) := by
  have hle : S.card ≤ n := by simpa using S.card_le_univ
  rw [← schubertMatroid_isBase_iff, schubertMatroid_unifSet hle,
    Matroid.unif_isBase_iff hle, Set.encard_coe_eq_coe_finsetCard]

/-- Complete classification of sparse paving Schubert matroids (`Proposition \ref{sps}`,
`main.tex:1518-1534`): `schubertMatroid S` is sparse paving iff `S = unifSet r n` (`r ≤ n`) or
`S = spSet k n` (`1 ≤ k`, `k + 1 ≤ n`). -/
theorem isSparsePaving_schubertMatroid_iff {n : ℕ} (S : Finset (Fin n)) :
    IsSparsePaving (schubertMatroid S) ↔
      (∃ r ≤ n, S = unifSet r n) ∨ (∃ k, 1 ≤ k ∧ k + 1 ≤ n ∧ S = spSet k n) := by
  refine ⟨fun hSP ↦ ?_, fun h ↦ h.elim (fun ⟨r, hr, hS⟩ ↦ by
    rw [hS, schubertMatroid_unifSet hr]; exact isSparsePaving_unif r n)
    (fun ⟨k, _, _, hS⟩ ↦ by
      rw [hS, ← sparsePavingSchubert_def]; exact isSparsePaving_sparsePavingSchubert k n)⟩
  set m : ℕ := S.card
  have hm_le : m ≤ n := by simpa [m] using S.card_le_univ
  by_cases hG : (unifSet m n).GaleLe S
  · exact Or.inl ⟨m, hm_le, Finset.GaleLe.antisymm (galeLe_unifSet S) hG⟩
  · have hm1 : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hm0
      have hu0 : unifSet m n = ∅ := Finset.card_eq_zero.mp (by rw [unifSet_card hm_le, hm0])
      exact hG (hS0 ▸ hu0 ▸ Finset.GaleLe.refl ∅)
    have hmn : m < n := by
      by_contra hge; have hmeq : m = n := by omega
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hmeq)
      have huu : unifSet m n = Finset.univ :=
        Finset.eq_univ_of_card (unifSet m n) (by rw [Fintype.card_fin, unifSet_card hm_le, hmeq])
      exact hG (hSu ▸ huu ▸ Finset.GaleLe.refl Finset.univ)
    let k : ℕ := n - m
    let T₀ : Finset (Fin n) := unifSet m n
    have hT₀_mem : ∀ i : Fin n, i ∈ T₀ ↔ k ≤ i.1 := fun i ↦ by
      simp only [T₀, unifSet_def, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hT₀_card : (T₀ : Set (Fin n)).ncard = (schubertMatroid S).rank := by
      rw [Set.ncard_coe_finset, unifSet_card hm_le, schubertMatroid_rank]
    obtain ⟨hC, hHyp⟩ :=
      ((isSparsePaving_iff_isBase_or_circuit_hyperplane.mp hSP) (T₀ : Set (Fin n))
        (by simp) hT₀_card).resolve_left (by rw [schubertMatroid_isBase_iff]; exact hG)
    let kFin : Fin n := ⟨k, by omega⟩
    have hkFin_mem : kFin ∈ T₀ := (hT₀_mem kFin).mpr le_rfl
    let I : Finset (Fin n) := T₀.erase kFin
    have hI_mem : ∀ i : Fin n, i ∈ I ↔ k + 1 ≤ i.1 := fun i ↦ by
      rw [Finset.mem_erase, ne_eq, Fin.ext_iff, hT₀_mem]; dsimp only [kFin]; omega
    have hI_ind : (schubertMatroid S).Indep (I : Set (Fin n)) :=
      hC.ssubset_indep (Finset.coe_ssubset.mpr (Finset.erase_ssubset hkFin_mem))
    have hI_sub_S : I ⊆ S := by
      by_cases hkn2 : k + 1 < n
      · obtain ⟨B, hBbase, hIB⟩ := hI_ind.exists_isBase_superset
        obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
        have hBf_gale : Bf.GaleLe S := (schubertMatroid_isBase_iff S Bf).mp hBbase
        let y : Fin n := ⟨k + 1, hkn2⟩
        have hI_sub_Bflt : I ⊆ Bf.filter (y ≤ ·) := fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.coe_subset.mp hIB hi,
            Fin.le_iff_val_le_val.mpr ((hI_mem i).mp hi)⟩
        have hS_flt_sub : S.filter (y ≤ ·) ⊆ I := fun i hi ↦
          (hI_mem i).mpr (Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hi).2)
        have hEq_flt : S.filter (y ≤ ·) = I :=
          Finset.eq_of_subset_of_card_le hS_flt_sub ((Finset.card_le_card hI_sub_Bflt).trans
            (((Finset.galeLe_iff_card_filter_ge Bf S).mp hBf_gale).2 y))
        exact hEq_flt ▸ Finset.filter_subset _ S
      · have hI0 : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
          have := (hI_mem i).mp hi; have := i.isLt; omega
        rw [hI0]; exact Finset.empty_subset S
    have hsdiff_card : (S \ I).card = 1 := by
      rw [Finset.card_sdiff_of_subset hI_sub_S, Finset.card_erase_of_mem hkFin_mem,
        unifSet_card hm_le]; omega
    obtain ⟨s₀, hs₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    obtain ⟨hs₀S, hs₀notI⟩ := Finset.mem_sdiff.mp (hs₀_eq ▸ Finset.mem_singleton_self s₀)
    have hS_ins : S = insert s₀ I := by
      rw [← Finset.sdiff_union_of_subset hI_sub_S, hs₀_eq, Finset.singleton_union]
    have hs₀_le_k : s₀.1 ≤ k := by have := mt (hI_mem s₀).mpr hs₀notI; omega
    have hs₀_ne_k : s₀.1 ≠ k := fun h ↦ hG (by
      have hkEq : s₀ = kFin := Fin.ext h
      have hST₀ : S = T₀ := by rw [hS_ins, hkEq, Finset.insert_erase hkFin_mem]
      exact hST₀ ▸ Finset.GaleLe.refl _)
    have hs₀_ge : k - 1 ≤ s₀.1 := by
      by_contra hlt
      let z : Fin n := ⟨k - 1, by omega⟩
      have hz_notT₀ : (z : Fin n) ∉ (T₀ : Set (Fin n)) := by
        rw [Finset.mem_coe, hT₀_mem]; dsimp only [z]; omega
      have hsp : (schubertMatroid S).Spanning (insert z (T₀ : Set (Fin n))) :=
        (Matroid.spanning_iff_closure_eq (by simp)).mpr
          (hHyp.closure_insert_eq_ground ⟨by simp, hz_notT₀⟩)
      obtain ⟨B, hBbase, hBsub⟩ := hsp.exists_isBase_subset
      obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
      have hBf_gale : Bf.GaleLe S := (schubertMatroid_isBase_iff S Bf).mp hBbase
      have hBf_emp : Bf.filter (· ≤ s₀) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
          obtain ⟨hbBf, hbs₀⟩ := Finset.mem_filter.mp hb
          rw [Fin.le_iff_val_le_val] at hbs₀
          rcases Set.mem_insert_iff.mp (hBsub (Finset.mem_coe.mpr hbBf)) with rfl | hbT₀
          · dsimp only [z] at hbs₀; omega
          · have := (hT₀_mem b).mp (Finset.mem_coe.mp hbT₀); omega
      have hpos : 1 ≤ (S.filter (· ≤ s₀)).card :=
        Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨hs₀S, le_rfl⟩⟩
      have hle_g := ((Finset.galeLe_iff_card_filter_le Bf S).mp hBf_gale).2 s₀
      rw [hBf_emp, Finset.card_empty] at hle_g; omega
    have hs₀_val : s₀.1 = k - 1 := by omega
    refine Or.inr ⟨k, by omega, by omega, ?_⟩
    ext i; rw [hS_ins, Finset.mem_insert, hI_mem, mem_spSet_iff, Fin.ext_iff, hs₀_val]

/-- Specialization of `Proposition \ref{sps}` when `⟨n - 1, _⟩ ∈ S` (`main.tex:1527`). -/
theorem isSparsePaving_schubertMatroid_of_last_mem_iff {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n)} (hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S) :
    IsSparsePaving (schubertMatroid S) ↔
      (∃ r, 1 ≤ r ∧ r ≤ n ∧ S = unifSet r n) ∨
        (∃ k, 1 ≤ k ∧ k + 2 ≤ n ∧ S = spSet k n) := by
  rw [isSparsePaving_schubertMatroid_iff]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨r, _, hr, hS⟩ ↦ Or.inl ⟨r, hr, hS⟩)
    (fun ⟨k, hk, hkn, hS⟩ ↦ Or.inr ⟨k, hk, by omega, hS⟩)⟩
  rintro (⟨r, hr, rfl⟩ | ⟨k, hk, hkn, rfl⟩)
  · simp only [unifSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hlast
    exact Or.inl ⟨r, by omega, hr, rfl⟩
  · simp only [mem_spSet_iff] at hlast
    exact Or.inr ⟨k, hk, by omega, rfl⟩

end SparsePavingSchubert

/-! ### 3. Dominance of $U_{2,n}$ by $U_{k,n}$ (`Lemma \ref{uk2}`) -/

section UniformTwoDominance

/-- Disproof of $W(1, 6, 4) \le W(2, 6, 4)$ in Case 2 of `Lemma \ref{uk2}` (`main.tex:1580`). -/
theorem not_weightedLah_one_six_four_le :
    Nat.weightedLah 1 6 4 = 130 ∧ Nat.weightedLah 2 6 4 = 85 ∧
      ¬ (Nat.weightedLah 1 6 4 ≤ Nat.weightedLah 2 6 4) := by
  have hs : Nat.stirlingFirst 6 4 = 85 ∧ Nat.stirlingFirst 5 3 = 35 := by decide
  have hw2 : Nat.weightedLah 2 6 4 = 85 := by
    rw [Nat.weightedLah_symm (by decide) (by decide), show 6 - 4 - 2 = 0 by rfl,
      Nat.weightedLah_zero_left, hs.1]
  have hadd : Nat.weightedLah 1 6 4 + 6 * Nat.stirlingFirst 5 3 =
      4 * Nat.stirlingFirst 6 4 := Nat.weightedLah_one_left_add 5 3
  rw [hs.1, hs.2] at hadd; exact ⟨by omega, hw2, by omega⟩

private lemma eulerianNumber_zero_right (m : ℕ) : m.eulerianNumber 0 = 1 := by
  cases m <;> [exact Nat.eulerianNumber_zero_zero; exact Nat.eulerianNumber_succ_zero _]

private lemma eulerianNumber_pos_of_lt {m r : ℕ} (hr : r < m) : 1 ≤ m.eulerianNumber r := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
      cases r with
      | zero => rw [Nat.eulerianNumber_succ_zero]
      | succ r =>
          rw [Nat.eulerianNumber_succ_succ]
          have := Nat.mul_pos (by omega : 0 < m - r) (ih (r := r) (by omega)); omega

private lemma eulerianNumber_one_le {m r : ℕ} (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ m) :
    m.eulerianNumber 1 ≤ m.eulerianNumber r := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
      by_cases hr_eq : r = 1
      · subst hr_eq; exact le_rfl
      · by_cases hr_top : r = m - 1
        · subst hr_top
          simpa [show m + 1 - 1 - 1 = m - 1 by omega] using
            (Nat.eulerianNumber_sub (n := m + 1) (k := 1) (by omega) (by omega)).ge
        · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
          have hih1 : m.eulerianNumber 1 ≤ m.eulerianNumber (k + 1) := ih (by omega) (by omega)
          have hih0 : m.eulerianNumber 1 ≤ m.eulerianNumber k := ih (by omega) (by omega)
          have he1_pos : 1 ≤ m.eulerianNumber 1 := eulerianNumber_pos_of_lt (by omega)
          rw [Nat.eulerianNumber_succ_succ m k, Nat.eulerianNumber_succ_succ m 0,
            show 0 + 2 = 2 by rfl, show 0 + 1 = 1 by rfl,
            Nat.sub_zero, eulerianNumber_zero_right m, mul_one]
          have hmul : m ≤ m * m.eulerianNumber 1 := by simpa using Nat.mul_le_mul_left m he1_pos
          have hsplit : (2 + m) * m.eulerianNumber 1 =
              ((k + 2) + (m - k)) * m.eulerianNumber 1 := congrArg (· * _) (by omega)
          have hstep := Nat.add_le_add (Nat.mul_le_mul_left (k + 2) hih1)
            (Nat.mul_le_mul_left (m - k) hih0)
          linarith

private lemma add_le_sum_range_of_lt (a b : ℕ) {k : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b)
    (f : ℕ → ℕ) : f a + f b ≤ ∑ j ∈ Finset.range k, f j := by
  rw [← Finset.sum_pair hab]; refine Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_range.mpr ?_
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact ha
  · rw [Finset.mem_singleton.mp hx']; exact hb

private lemma coeff_unifEhrhartPoly_eq_zero_of_le {r n m : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (hnm : n ≤ m) : (Matroid.unifEhrhartPoly r n).coeff m = 0 := by
  obtain ⟨p, hp, hdeg, _⟩ := Matroid.isEhrhartPositive_unif r n
  have hpeq : Matroid.unifEhrhartPoly r n = p := (Matroid.isEhrhartPoly_unif r n).unique hp
  have hdim : (Matroid.unif r n).basePolytopeDim ≤ n - 1 := by
    rw [← schubertMatroid_unifSet (by omega), schubertMatroid_def,
      basePolytopeDim_lowerSchubertMatroid_of_zero_notMem_of_last_mem (by omega)
        (by simp [unifSet_def]; omega) (by simp [unifSet_def]; omega)]
  rw [hpeq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma coeff_zero_unifEhrhartPoly (r n : ℕ) :
    (Matroid.unifEhrhartPoly r n).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa [Matroid.ehrhartCount_zero] using (Matroid.isEhrhartPoly_unif r n) 0

/-- **Lemma 6.3** (`Lemma \ref{uk2}`, `main.tex:1559-1562`): for `3 ≤ k` and `2 * k ≤ n`,
`Matroid.unifEhrhartPoly 2 n` is coefficient-wise bounded above by `Matroid.unifEhrhartPoly k n`. -/
theorem coeff_unifEhrhartPoly_two_le {k n : ℕ} (hk : 3 ≤ k) (hkn : 2 * k ≤ n) (m : ℕ) :
    (Matroid.unifEhrhartPoly 2 n).coeff m ≤ (Matroid.unifEhrhartPoly k n).coeff m := by
  by_cases hnm : n ≤ m
  · rw [coeff_unifEhrhartPoly_eq_zero_of_le (by omega) (by omega) hnm,
      coeff_unifEhrhartPoly_eq_zero_of_le (by omega) (by omega) hnm]
  · by_cases hm0 : m = 0
    · subst hm0; rw [coeff_zero_unifEhrhartPoly, coeff_zero_unifEhrhartPoly]
    · rw [Matroid.coeff_unifEhrhartPoly (by omega) (by omega) (by omega),
        Matroid.coeff_unifEhrhartPoly (by omega) (by omega) (by omega)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Nat.cast_sum, ← Nat.cast_sum]; refine Nat.cast_le.mpr ?_
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [show 2 - 0 - 1 = 1 by rfl, show 2 - 1 - 1 = 0 by rfl]
      by_cases hkm : k < m
      · have h1 : m.eulerianNumber 1 ≤ m.eulerianNumber (k - 1) :=
          eulerianNumber_one_le (by omega) (by omega)
        have h2 : m.eulerianNumber 0 ≤ m.eulerianNumber (k - 2) :=
          (eulerianNumber_zero_right m).trans_le (eulerianNumber_pos_of_lt (by omega))
        refine le_trans ?_ (add_le_sum_range_of_lt 0 1 (by omega) (by omega) (by decide)
          (fun j ↦ Nat.weightedLah j n (m + 1) * m.eulerianNumber (k - j - 1)))
        simp only [Nat.sub_zero, show k - 1 - 1 = k - 2 by omega]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      · by_cases hkeqm : k = m
        · subst hkeqm; by_cases hk3 : k = 3
          · subst hk3
            have he : (3 : ℕ).eulerianNumber 0 = 1 ∧ (3 : ℕ).eulerianNumber 1 = 4 ∧
              (3 : ℕ).eulerianNumber 2 = 1 := by decide
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
            simp only [show 3 - 0 - 1 = 2 by rfl, show 3 - 1 - 1 = 1 by rfl,
              show 3 - 2 - 1 = 0 by rfl, show 3 + 1 = 4 by rfl, he.1, he.2.1, he.2.2]
            have := Nat.weightedLah_zero_le (l := 1) (n := n) (m := 4) (by omega) (by omega); omega
          · have hw0 : Nat.weightedLah 0 n (k + 1) ≤ Nat.weightedLah (k - 2) n (k + 1) :=
              Nat.weightedLah_zero_le (by omega) (by omega)
            have he_pos : k.eulerianNumber 0 ≤ k.eulerianNumber (k - 2) :=
              (eulerianNumber_zero_right k).trans_le (eulerianNumber_pos_of_lt (by omega))
            refine le_trans ?_ (add_le_sum_range_of_lt (k - 2) 1 (by omega) (by omega) (by omega)
              (fun j ↦ Nat.weightedLah j n (k + 1) * k.eulerianNumber (k - j - 1)))
            rw [show k - (k - 2) - 1 = 1 by omega, show k - 1 - 1 = k - 2 by omega]
            exact Nat.add_le_add (Nat.mul_le_mul_right _ hw0) (Nat.mul_le_mul_left _ he_pos)
        · have hw0 : Nat.weightedLah 0 n (m + 1) ≤ Nat.weightedLah (k - 2) n (m + 1) :=
            Nat.weightedLah_zero_le (by omega) (by omega)
          have hw1 : Nat.weightedLah 1 n (m + 1) ≤ Nat.weightedLah (k - 1) n (m + 1) :=
            Nat.weightedLah_one_le (by omega) (by omega) (by omega)
          refine le_trans ?_ (add_le_sum_range_of_lt (k - 2) (k - 1) (by omega) (by omega)
            (by omega) (fun j ↦ Nat.weightedLah j n (m + 1) * m.eulerianNumber (k - j - 1)))
          rw [show k - (k - 2) - 1 = 1 by omega, show k - (k - 1) - 1 = 0 by omega]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ hw0) (Nat.mul_le_mul_right _ hw1)

end UniformTwoDominance

/-! ### 4. Stirling Identity (`Lemma \ref{stil}`) and $U_{2,n}$ Coefficient Formulas -/

section StirlingAndUnifTwoFormulas

/-- **Lemma 6.4** (`Lemma \ref{stil}`, `main.tex:1645-1650`):
`${n + 1 \brack m + 1} = \sum_{j = 0}^n {j \brack m} \frac{n!}{j!}`. -/
theorem stirlingFirst_succ_succ_eq_sum (n m : ℕ) :
    Nat.stirlingFirst (n + 1) (m + 1) =
      ∑ j ∈ Finset.range (n + 1), Nat.stirlingFirst j m * (n.factorial / j.factorial) := by
  induction n with
  | zero => rw [Nat.stirlingFirst_succ_succ 0 m, Finset.sum_range_one, Nat.factorial_zero]; omega
  | succ n ih =>
      rw [Nat.stirlingFirst_succ_succ (n + 1) m, ih, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [Nat.div_self (Nat.factorial_pos (n + 1)), mul_one]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hdvd := Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [← mul_assoc, mul_comm (n + 1) (Nat.stirlingFirst j m), mul_assoc,
        ← Nat.mul_div_assoc (n + 1) hdvd, ← Nat.factorial_succ]

/-- Weight-`1` weighted Lah identity `\eqref{w1}` (`main.tex:1666-1668`). -/
theorem weightedLah_one_succ {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (Nat.weightedLah 1 n (m + 1) : ℤ) =
      (m + 1 : ℤ) * Nat.stirlingFirst n (m + 1) - (n : ℤ) * Nat.stirlingFirst (n - 1) m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hadd := congrArg (Nat.cast (R := ℤ)) (Nat.weightedLah_one_left_add k m)
  simp only [Nat.add_sub_cancel]; push_cast at hadd ⊢; linarith

private lemma eulerianNumber_one_right (m : ℕ) : m.eulerianNumber 1 = 2 ^ m - m - 1 := by
  induction m with
  | zero => simp [Nat.eulerianNumber_zero_succ]
  | succ m ih =>
      rw [Nat.eulerianNumber_succ_succ m 0, show 0 + 2 = 2 by rfl, show 0 + 1 = 1 by rfl,
        Nat.sub_zero, eulerianNumber_zero_right m, mul_one, ih, pow_succ]
      have := m.lt_two_pow_self; omega

/-- Explicit Stirling formula `\eqref{mu2k}` (`main.tex:1671-1674`) for `3 ≤ n` and all `m : ℕ`. -/
theorem factorial_mul_coeff_unifEhrhartPoly_two {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ((n - 1).factorial : ℝ) * (Matroid.unifEhrhartPoly 2 n).coeff m =
      ((2 ^ m * Nat.stirlingFirst n (m + 1) : ℕ) : ℝ) -
        ((n * Nat.stirlingFirst (n - 1) m : ℕ) : ℝ) := by
  by_cases hmn : m < n
  · rw [Matroid.coeff_unifEhrhartPoly (by omega) (by omega) hmn]
    have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show 2 - 0 - 1 = 1 by rfl, show 2 - 1 - 1 = 0 by rfl,
      Nat.weightedLah_zero_left, eulerianNumber_one_right, eulerianNumber_zero_right, mul_one]
    have hpow : m + 1 ≤ 2 ^ m := by have := m.lt_two_pow_self; omega
    have hw1 := congrArg (Int.cast (R := ℝ)) (weightedLah_one_succ (n := n) (by omega) m)
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast at hw1 ⊢; linarith
  · rw [coeff_unifEhrhartPoly_eq_zero_of_le (by omega) (by omega) (by omega), mul_zero,
      Nat.stirlingFirst_eq_zero_of_lt (by omega), Nat.stirlingFirst_eq_zero_of_lt (by omega)]; simp

/-- Inductive lower bound `\eqref{newu2k}` (`main.tex:1675-1681`) for `2 ≤ n` and `1 ≤ m`. -/
theorem factorial_mul_coeff_unifEhrhartPoly_two_recurrence_le {n m : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) :
    ((n - 2 : ℕ) : ℤ) * ((2 ^ m : ℤ) * Nat.stirlingFirst (n - 1) (m + 1) -
        (n - 1 : ℤ) * Nat.stirlingFirst (n - 2) m) +
      2 * ((2 ^ (m - 1) : ℤ) * Nat.stirlingFirst (n - 1) m -
        (n - 1 : ℤ) * Nat.stirlingFirst (n - 2) (m - 1)) +
      (2 ^ m : ℤ) * Nat.stirlingFirst (n - 1) (m + 1) -
      ((n - 2 : ℕ) : ℤ) * Nat.stirlingFirst (n - 2) m ≤
      (2 ^ m : ℤ) * Nat.stirlingFirst n (m + 1) - (n : ℤ) * Nat.stirlingFirst (n - 1) m := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [show n' + 2 - 2 = n' by omega, show n' + 2 - 1 = n' + 1 by omega,
    show m' + 1 - 1 = m' by omega, show m' + 1 + 1 = m' + 2 by omega]
  rw [Nat.stirlingFirst_succ_succ (n' + 1) (m' + 1), Nat.stirlingFirst_succ_succ n' m']
  have hnn : (0 : ℤ) ≤ (n' : ℤ) * (n'.stirlingFirst m' : ℤ) := by positivity
  push_cast [pow_succ]; linarith

end StirlingAndUnifTwoFormulas

end Papers.arxiv_2110_11549

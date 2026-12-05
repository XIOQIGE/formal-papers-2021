module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dion Gijswijt, "Excluding affine
   configurations over a finite field", arXiv:2112.12620, https://arxiv.org/abs/2112.12620, DOI:
   https://doi.org/10.19086/da.91186. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12620.BalancedSystems

import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Tame Matrices, Row-Balanced Extensions, and Disjoint Maximal-Rank Subsets

This module formalizes Section 3 of Dion Gijswijt, *Excluding affine configurations over a finite
field* (`arXiv:2112.12620`), developing the theory of tame matrices, their four equivalent
characterizations, disjoint maximal-affine-rank solution subsets, single-step and five-column
`ZMod 2` tame extensions, and inductive generic-solution-preserving extensions of tame
row-balanced systems to `m' × (2m' + 1)` systems.

## Main declarations

- `Papers.arxiv_2112_12620.HasUpperRightZeroBlock`, `Papers.arxiv_2112_12620.IsTame`,
  `Papers.arxiv_2112_12620.IsTame.rank_eq`,
  `Papers.arxiv_2112_12620.IsTame.rank_eq_and_two_mul_add_one_le`: forbidden block witness,
  definition of tame matrices, and full-row-rank / column-count bounds.
- `Papers.arxiv_2112_12620.isTame_iff_colRank_bound`,
  `Papers.arxiv_2112_12620.isTame_iff_disjoint_colBases`: equivalent column-rank and disjoint
  column-basis characterizations of tameness.
- `Papers.arxiv_2112_12620.exists_colBases_union_univ_of_dropLastRow_tame`,
  `Papers.arxiv_2112_12620.exists_disjoint_subsets_affineRankRestrict_eq`: covering column bases
  after adding one row and disjoint maximal-affine-rank index subsets for solutions.
- `Papers.arxiv_2112_12620.extendTameOneStep`,
  `Papers.arxiv_2112_12620.isRowBalanced_extendTameOneStep`,
  `Papers.arxiv_2112_12620.exists_extendTameOneStep_isTame`,
  `Papers.arxiv_2112_12620.allOnesOneByFour_isTame_and_no_twoByFive_ext`,
  `Papers.arxiv_2112_12620.extendTameF2Step`,
  `Papers.arxiv_2112_12620.isRowBalanced_extendTameF2Step`,
  `Papers.arxiv_2112_12620.exists_extendTameF2Step_isTame`,
  `Papers.arxiv_2112_12620.exists_tame_extension_oddCols`,
  `Papers.arxiv_2112_12620.isTemperate_of_tame_extension`: single-step, `ZMod 2`, and full
  generic-solution-preserving tame extensions, the `1 × 4` binary obstruction witness, and
  temperateness transfer.

## Source correspondence

- Section 3, Definition (`\emph{tame}`, lines 385–387): `HasUpperRightZeroBlock`, `IsTame`,
  `IsTame.rank_eq`, `IsTame.rank_eq_and_two_mul_add_one_le`.
- Section 3, Lemma (lines 394–425): `isTame_iff_colRank_bound`,
  `isTame_iff_disjoint_colBases`.
- Section 3, Lemma (lines 431–440):
  `exists_colBases_union_univ_of_dropLastRow_tame`.
- Section 3, Proposition (lines 443–450):
  `exists_disjoint_subsets_affineRankRestrict_eq`.
- Section 3, Lemma (lines 462–499): `extendTameOneStep`,
  `isRowBalanced_extendTameOneStep`, `exists_extendTameOneStep_isTame`.
- Section 3, Remark on `[1, 1, 1, 1] ∈ \mathbb{F}_2^{1 × 4}` (line 502):
  `allOnesOneByFour_isTame_and_no_twoByFive_ext`.
- Section 3, Lemma (lines 506–536): `extendTameF2Step`,
  `isRowBalanced_extendTameF2Step`, `exists_extendTameF2Step_isTame`.
- Section 3, Proposition (lines 456–458, 546–567):
  `exists_tame_extension_oddCols`, `isTemperate_of_tame_extension`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12620

open Function
open scoped Matrix

/-! ### 1. Tame Matrices and Lemma 3.1 (`tamechar`) -/

/-- A matrix `A : Matrix (Fin m) (Fin k) F` admits an upper-right zero block of dimensions
`m' × (k - k')` (`1 ≤ m' ≤ m`, `k' ≤ 2 * m'`, `k' ≤ k`) up to invertible left multiplication and
column permutation if `(P * A).submatrix id σ` vanishes on rows `< m'` and columns `≥ k'`. -/
def HasUpperRightZeroBlock {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) : Prop :=
  ∃ (P : Matrix (Fin m) (Fin m) F) (σ : Equiv.Perm (Fin k)) (m' k' : ℕ),
    IsUnit P.det ∧ 1 ≤ m' ∧ m' ≤ m ∧ k' ≤ 2 * m' ∧ k' ≤ k ∧
    ∀ (r : Fin m) (c : Fin k), r.1 < m' → k' ≤ c.1 → (P * A) r (σ c) = 0

/-- Definitional unfolding of `HasUpperRightZeroBlock`. -/
theorem hasUpperRightZeroBlock_def {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) :
    HasUpperRightZeroBlock A =
      ∃ (P : Matrix (Fin m) (Fin m) F) (σ : Equiv.Perm (Fin k)) (m' k' : ℕ),
        IsUnit P.det ∧ 1 ≤ m' ∧ m' ≤ m ∧ k' ≤ 2 * m' ∧ k' ≤ k ∧
        ∀ (r : Fin m) (c : Fin k), r.1 < m' → k' ≤ c.1 → (P * A) r (σ c) = 0 := rfl

/-- A matrix `A : Matrix (Fin m) (Fin k) F` is tame if it cannot be brought into a form with a
nontrivial upper-right zero block where `k' ≤ 2 * m'` via invertible row operations and column
permutations. -/
def IsTame {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) : Prop :=
  ¬ HasUpperRightZeroBlock A

/-- Definitional unfolding of `IsTame`. -/
theorem isTame_def {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) :
    IsTame A = ¬ HasUpperRightZeroBlock A := rfl

/-- Characterization of `IsTame`. -/
@[simp, grind =] theorem isTame_iff {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} :
    IsTame A ↔ ¬ HasUpperRightZeroBlock A := Iff.rfl

private lemma colRank_map_emb {F : Type*} [Field F] {m k₁ k₂ : ℕ}
    (M : Matrix (Fin m) (Fin k₂) F) (emb : Fin k₁ ↪ Fin k₂) (U : Finset (Fin k₁)) :
    colRank (M.submatrix id emb) U = colRank M (U.map emb) := by
  rw [colRank_def, colRank_def, Matrix.colMatroid_rk_eq_finrank, Matrix.colMatroid_rk_eq_finrank]
  have hset : (fun j i ↦ (M.submatrix id emb) i j) '' (U : Set (Fin k₁)) =
      (fun j i ↦ M i j) '' ((U.map emb : Finset (Fin k₂)) : Set (Fin k₂)) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Matrix.submatrix_apply, id_eq]
    exact ⟨fun ⟨c, hc, hv⟩ ↦ ⟨emb c, ⟨c, hc, rfl⟩, hv⟩, fun ⟨_, ⟨c, hc, rfl⟩, hv⟩ ↦ ⟨c, hc, hv⟩⟩
  rw [hset]

private lemma colRank_perm_image {F : Type*} [Field F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin k) F) (σ : Equiv.Perm (Fin k)) (V : Finset (Fin k)) :
    colRank (B.submatrix id σ) V = colRank B (V.image σ) := by
  have hmap : V.map σ.toEmbedding = V.image σ := Finset.map_eq_image σ.toEmbedding V
  rw [← hmap]; exact colRank_map_emb B σ.toEmbedding V

private lemma card_filter_val_ge (n t : ℕ) :
    (Finset.univ.filter fun c : Fin n ↦ t ≤ c.1).card = n - t := by
  rw [Finset.card_bij (fun (c : Fin n) _ ↦ c.1)
    (fun c hc ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hc).2, c.2⟩)
    (fun _ _ _ _ heq ↦ Fin.ext heq)
    (fun s hs ↦ ⟨⟨s, (Finset.mem_Ico.mp hs).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hs).1⟩, rfl⟩),
    Nat.card_Ico]

private lemma exists_invertible_rows_in_subspace {F : Type*} [Field F] {m m' : ℕ}
    (K : Submodule F (Fin m → F)) (hK : Module.finrank F K = m') (hm' : m' ≤ m) :
    ∃ P : Matrix (Fin m) (Fin m) F, IsUnit P.det ∧ ∀ r : Fin m, r.1 < m' → P r ∈ K := by
  obtain ⟨W, hW_compl⟩ := K.exists_isCompl
  have hW_dim : Module.finrank F W = m - m' := by
    have htot := Submodule.finrank_add_eq_of_isCompl hW_compl
    rw [hK, Module.finrank_fin_fun] at htot; omega
  let bK := Module.finBasis F K
  let bW := Module.finBasis F W
  let eK : Fin m' ≃ Fin (Module.finrank F K) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hK])).symm
  let eW : Fin (m - m') ≃ Fin (Module.finrank F W) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hW_dim])).symm
  let eM : Fin (m' + (m - m')) ≃ Fin m := finCongr (by omega)
  let fP : Fin (m' + (m - m')) → (Fin m → F) :=
    Fin.addCases (fun t ↦ (bK (eK t)).1) (fun s ↦ (bW (eW s)).1)
  have hcast : ∀ t : Fin m', fP (Fin.castAdd (m - m') t) = (bK (eK t)).1 := fun t ↦ by
    dsimp [fP]; rw [Fin.addCases_left]
  have hnat : ∀ s : Fin (m - m'), fP (Fin.natAdd m' s) = (bW (eW s)).1 := fun s ↦ by
    dsimp [fP]; rw [Fin.addCases_right]
  have hfP_li : LinearIndependent F fP := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [hcast, hnat] at hg
    have hk_mem : (∑ t : Fin m', g (Fin.castAdd (m - m') t) • (bK (eK t)).1) ∈ K :=
      Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (bK (eK t)).2
    have hw_mem : (∑ s : Fin (m - m'), g (Fin.natAdd m' s) • (bW (eW s)).1) ∈ W :=
      Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (bW (eW s)).2
    have hk_in_W : (∑ t : Fin m', g (Fin.castAdd (m - m') t) • (bK (eK t)).1) ∈ W := by
      rw [eq_neg_of_add_eq_zero_left hg]; exact W.neg_mem hw_mem
    have hk0 : (∑ t : Fin m', g (Fin.castAdd (m - m') t) • (bK (eK t)).1) = 0 :=
      (Submodule.mem_bot F).mp (hW_compl.inf_eq_bot ▸ ⟨hk_mem, hk_in_W⟩)
    have hw0 : (∑ s : Fin (m - m'), g (Fin.natAdd m' s) • (bW (eW s)).1) = 0 := by
      simpa [hk0] using hg
    have hli1 := Fintype.linearIndependent_iff.mp (bK.linearIndependent.comp eK eK.injective)
      (fun t ↦ g (Fin.castAdd (m - m') t))
      (Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hk0))
    have hli2 := Fintype.linearIndependent_iff.mp (bW.linearIndependent.comp eW eW.injective)
      (fun s ↦ g (Fin.natAdd m' s))
      (Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hw0))
    exact Fin.addCases hli1 hli2
  let P : Matrix (Fin m) (Fin m) F := fun r ↦ fP (eM.symm r)
  have hP_unit : IsUnit P.det := by
    by_contra hnu
    have hdet0 : P.det = 0 := by by_contra h0; exact hnu (Ne.isUnit h0)
    obtain ⟨g, hg_ne, hg_vec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    have hcomb : ∑ r : Fin m, g r • P r = 0 := funext fun j ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct] using
        congr_fun hg_vec j
    exact hg_ne (funext (Fintype.linearIndependent_iff.mp
      (hfP_li.comp eM.symm eM.symm.injective) g hcomb))
  refine ⟨P, hP_unit, fun r hr ↦ ?_⟩
  have hr_cast : eM.symm r = Fin.castAdd (m - m') ⟨r.1, hr⟩ := Fin.ext rfl
  have hPr : P r = (bK (eK ⟨r.1, hr⟩)).1 := (congr_arg fP hr_cast).trans (hcast ⟨r.1, hr⟩)
  exact hPr ▸ (bK (eK ⟨r.1, hr⟩)).2

/-- Every tame `m × k` matrix with `1 ≤ m` has full row rank `A.rank = m` and `2 * m + 1 ≤ k`. -/
theorem IsTame.rank_eq_and_two_mul_add_one_le {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (htame : IsTame A) (hm : 1 ≤ m) :
    A.rank = m ∧ 2 * m + 1 ≤ k := by
  have hrank : A.rank = m := by
    by_contra hne
    have hlt : A.rank < m := lt_of_le_of_ne A.rank_le_height hne
    have hrn := LinearMap.finrank_range_add_finrank_ker (Aᵀ).mulVecLin
    have hrng : Module.finrank F (LinearMap.range (Aᵀ).mulVecLin) = A.rank := by
      change (Aᵀ).rank = A.rank; exact Matrix.rank_transpose A
    rw [Module.finrank_fin_fun, hrng] at hrn
    obtain ⟨P, hP, hPK⟩ := exists_invertible_rows_in_subspace (LinearMap.ker (Aᵀ).mulVecLin)
      (m' := m - A.rank) (by omega) (by omega)
    refine htame ⟨P, Equiv.refl _, m - A.rank, 0, hP, by omega, by omega, Nat.zero_le _,
      Nat.zero_le _, fun r c hr _ ↦ ?_⟩
    have heval := congr_fun (LinearMap.mem_ker.mp (hPK r hr)) c
    simpa [Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, mul_comm] using heval
  refine ⟨hrank, ?_⟩
  by_contra hlt
  exact htame ⟨1, Equiv.refl _, m, k, by simp, hm, le_rfl, by omega, le_rfl,
    fun _ c _ hc ↦ absurd c.2 (by omega)⟩

/-- Every tame `m × k` matrix over a field has full row rank `A.rank = m`. -/
theorem IsTame.rank_eq {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (htame : IsTame A) : A.rank = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.eq_zero_of_le_zero A.rank_le_height
  · exact (htame.rank_eq_and_two_mul_add_one_le hm).1

/-- Column-rank characterization of tameness: for a matrix `A : Matrix (Fin m) (Fin k) F` of rank
`m`, `A` is tame if and only if for every proper subset `U ⊂ Finset.univ` (`U ≠ Finset.univ`),
`2 * m + 1 + U.card ≤ k + 2 * colRank A U`. -/
theorem isTame_iff_colRank_bound {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hrank : A.rank = m) :
    IsTame A ↔ ∀ U : Finset (Fin k), U ≠ Finset.univ →
      2 * m + 1 + U.card ≤ k + 2 * colRank A U := by
  constructor
  · intro htame U hU_ne
    by_contra hviol
    push Not at hviol
    have hU_lt : U.card < k := lt_of_le_of_ne (by simpa using Finset.card_le_univ U) fun heq ↦
      hU_ne (Finset.eq_univ_of_card U (heq.trans (Fintype.card_fin k).symm))
    let k' := k - U.card
    let rU := colRank A U
    have hrU_le_m : rU ≤ m := (colRank_le_rank A U).trans_eq hrank
    let m' := m - rU
    have hcompl_card : (Finset.univ \ U).card = k' := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    let eCompl : Fin k' ≃ ↥(Finset.univ \ U) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
    let eU : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let σ_fun : Fin k → Fin k := fun c ↦
      if hc : c.1 < k' then (eCompl ⟨c.1, hc⟩).1 else (eU ⟨c.1 - k', by omega⟩).1
    have hσ_inj : Injective σ_fun := fun c₁ c₂ h12 ↦ by
      dsimp only [σ_fun] at h12
      split_ifs at h12 with h1 h2 h2
      · have hv := congr_arg Fin.val (eCompl.injective (Subtype.ext h12)); exact Fin.ext hv
      · exact ((Finset.mem_sdiff.mp (eCompl ⟨c₁.1, h1⟩).2).2 (h12 ▸ (eU _).2)).elim
      · exact ((Finset.mem_sdiff.mp (eCompl ⟨c₂.1, h2⟩).2).2 (h12.symm ▸ (eU _).2)).elim
      · have hv := congr_arg Fin.val (eU.injective (Subtype.ext h12)); dsimp at hv
        exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σ_fun
      ((Finite.injective_iff_bijective).mp hσ_inj)
    have hσ_mem_U : ∀ c : Fin k, k' ≤ c.1 → σ c ∈ U := fun c hc ↦ by
      have hnot : ¬ c.1 < k' := by omega
      change σ_fun c ∈ U; simp only [σ_fun, hnot, dite_false]; exact (eU _).2
    let resU : (Fin m → F) →ₗ[F] (U → F) := ((A.submatrix id ((↑) : U → Fin k))ᵀ).mulVecLin
    have hrk_resU : Module.finrank F (LinearMap.range resU) = rU := by
      rw [show rU = colRank A U from rfl, colRank_eq_submatrix_rank, ← Matrix.rank_transpose]; rfl
    have hker_dim : Module.finrank F (LinearMap.ker resU) = m' := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resU
      rw [Module.finrank_fin_fun, hrk_resU] at hrn; omega
    obtain ⟨P, hP, hPK⟩ := exists_invertible_rows_in_subspace (LinearMap.ker resU) hker_dim
      (by omega)
    refine htame ⟨P, σ, m', k', hP, by omega, by omega, by omega, by omega, fun r c hr hc ↦ ?_⟩
    have heval := congr_fun (LinearMap.mem_ker.mp (hPK r hr)) ⟨σ c, hσ_mem_U c hc⟩
    simpa [resU, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct] using heval
  · rintro hbound ⟨P, σ, m', k', hP, hm'1, hm'm, hk'2m', hk'k, hzero⟩
    let V : Finset (Fin k) := Finset.univ.filter fun c : Fin k ↦ k' ≤ c.1
    let U : Finset (Fin k) := V.image σ
    have hU_card : U.card = k - k' :=
      (Finset.card_image_of_injective V σ.injective).trans (card_filter_val_ge k k')
    have hcol_le : colRank A U ≤ m - m' := by
      rw [← colRank_mul_of_isUnit_det hP A U, ← colRank_perm_image (P * A) σ V,
        colRank_eq_submatrix_rank]
      let B := (P * A).submatrix id (σ ∘ ((↑) : V → Fin k))
      let R : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ m' ≤ r.1
      have hspan_le : Submodule.span F (Set.range B.row) ≤
          Submodule.span F (Set.range fun r : R ↦ B.row r.1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨r, rfl⟩
        by_cases hr : r.1 < m'
        · have hBr0 : B.row r = 0 := funext fun v ↦ hzero r v.1 hr (Finset.mem_filter.mp v.2).2
          rw [hBr0]; exact Submodule.zero_mem _
        · exact Submodule.subset_span
            ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, Nat.le_of_not_lt hr⟩⟩, rfl⟩
      rw [Matrix.rank_eq_finrank_span_row]
      exact (Submodule.finrank_mono hspan_le).trans ((finrank_range_le_card _).trans_eq
        ((Fintype.card_coe R).trans (card_filter_val_ge m m')))
    rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
    · have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U (by simpa using hU_card)
      have hrk_le : A.rank ≤ m - m' := by simpa [hU_univ] using hcol_le
      omega
    · have hU_ne : U ≠ Finset.univ := fun heq ↦ by
        rw [heq, Finset.card_univ, Fintype.card_fin] at hU_card; omega
      have hb := hbound U hU_ne
      omega

/-- Disjoint column-basis characterization of tameness: for a matrix `A : Matrix (Fin m) (Fin k) F`
of rank `m`, `A` is tame if and only if for every column index `i : Fin k`, `Finset.univ.erase i`
contains two disjoint column bases of `A`. -/
theorem isTame_iff_disjoint_colBases {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hrank : A.rank = m) :
    IsTame A ↔ ∀ i : Fin k, ∃ B₁ B₂ : Finset (Fin k),
      B₁ ⊆ Finset.univ.erase i ∧ B₂ ⊆ Finset.univ.erase i ∧ Disjoint B₁ B₂ ∧
      IsColBasis A B₁ ∧ IsColBasis A B₂ := by
  rw [isTame_iff_colRank_bound hrank]
  constructor
  · intro hbound i
    have hcard_erase : (Finset.univ.erase i).card = k - 1 := by simp
    refine exists_disjoint_isColBasis_subset A (Finset.univ.erase i) fun U hU ↦ ?_
    have hU_ne : U ≠ Finset.univ := fun heq ↦
      (Finset.mem_erase.mp (hU (heq ▸ Finset.mem_univ i))).1 rfl
    have hb := hbound U hU_ne
    have hUk1 : U.card ≤ k - 1 := hcard_erase ▸ Finset.card_le_card hU
    rw [hrank, hcard_erase]; omega
  · intro hbases U hU_ne
    obtain ⟨i, hi_notMem⟩ : ∃ i : Fin k, i ∉ U := by
      by_contra hall; push Not at hall; exact hU_ne (Finset.eq_univ_iff_forall.mpr hall)
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ Fin.elim0 (hk0 ▸ i)
    obtain ⟨B₁, B₂, hB₁_sub, hB₂_sub, hdisj, hB₁, hB₂⟩ := hbases i
    have hB₁_card : B₁.card = m := hB₁.1.trans (hB₁.2.trans hrank)
    have hB₂_card : B₂.card = m := hB₂.1.trans (hB₂.2.trans hrank)
    have hB₁U : (U ∩ B₁).card ≤ colRank A U := by
      have hind : A.colMatroid.Indep ((U ∩ B₁ : Finset (Fin k)) : Set (Fin k)) :=
        ((colMatroid_indep_iff_colRank A B₁).mpr hB₁.1.symm).subset (by simp)
      rw [← (colMatroid_indep_iff_colRank A (U ∩ B₁)).mp hind]
      exact colRank_mono A Finset.inter_subset_left
    have hB₂U : (U ∩ B₂).card ≤ colRank A U := by
      have hind : A.colMatroid.Indep ((U ∩ B₂ : Finset (Fin k)) : Set (Fin k)) :=
        ((colMatroid_indep_iff_colRank A B₂).mpr hB₂.1.symm).subset (by simp)
      rw [← (colMatroid_indep_iff_colRank A (U ∩ B₂)).mp hind]
      exact colRank_mono A Finset.inter_subset_left
    have hdisj_inter : Disjoint (U ∩ B₁) (U ∩ B₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion_inter : (U ∩ (B₁ ∪ B₂)).card = (U ∩ B₁).card + (U ∩ B₂).card := by
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj_inter]
    have hsdiff_sub : U \ (B₁ ∪ B₂) ⊆ (Finset.univ.erase i) \ (B₁ ∪ B₂) := fun x hx ↦ by
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_erase.mpr ⟨fun hxi ↦ hi_notMem (hxi ▸ hx.1), Finset.mem_univ x⟩, hx.2⟩
    have hsdiff_card : (U \ (B₁ ∪ B₂)).card ≤ (k - 1) - 2 * m := by
      calc (U \ (B₁ ∪ B₂)).card
        _ ≤ ((Finset.univ.erase i) \ (B₁ ∪ B₂)).card := Finset.card_le_card hsdiff_sub
        _ = (Finset.univ.erase i).card - (B₁ ∪ B₂).card :=
          Finset.card_sdiff_of_subset (Finset.union_subset hB₁_sub hB₂_sub)
        _ = (k - 1) - 2 * m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Finset.card_union_of_disjoint hdisj, hB₁_card, hB₂_card, ← Nat.two_mul]
    have hsplit : (U ∩ (B₁ ∪ B₂)).card + (U \ (B₁ ∪ B₂)).card = U.card :=
      Finset.card_inter_add_card_sdiff U (B₁ ∪ B₂)
    have h2m_le : 2 * m ≤ k - 1 := by
      have hsub := Finset.card_le_card (Finset.union_subset hB₁_sub hB₂_sub)
      rw [Finset.card_union_of_disjoint hdisj, hB₁_card, hB₂_card, ← Nat.two_mul,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hsub
      exact hsub
    omega

/-! ### 2. Covering Column Bases and Disjoint Maximal-Affine-Rank Subsets -/

private lemma colRank_castSucc_le {F : Type*} [Field F] {m m' k : ℕ}
    (f : Fin m → Fin m') (A : Matrix (Fin m') (Fin k) F) (U : Finset (Fin k)) :
    colRank (A.submatrix f id) U ≤ colRank A U := by
  rw [colRank_eq_submatrix_rank, colRank_eq_submatrix_rank]
  let B := A.submatrix id ((↑) : U → Fin k)
  change (B.submatrix f id).rank ≤ B.rank
  let proj : (Fin m' → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun v i ↦ v (f i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [(B.submatrix f id).rank_eq_finrank_span_cols, B.rank_eq_finrank_span_cols]
  have himg : Set.range (B.submatrix f id).col = proj '' Set.range B.col := by
    ext w; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨B.col u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  rw [himg, ← Submodule.map_span]
  exact Submodule.finrank_map_le proj _

/-- If `A : Matrix (Fin (m + 1)) (Fin (2 * m + 1)) F` has rank `m + 1` and the matrix obtained by
deleting the last row of `A` is tame, then `A` admits two column bases `B₁, B₂` whose union is
`Finset.univ`. -/
theorem exists_colBases_union_univ_of_dropLastRow_tame {F : Type*} [Field F] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (2 * m + 1)) F) (hrank : A.rank = m + 1)
    (htame : IsTame (A.submatrix Fin.castSucc id)) :
    ∃ B₁ B₂ : Finset (Fin (2 * m + 1)),
      IsColBasis A B₁ ∧ IsColBasis A B₂ ∧ B₁ ∪ B₂ = Finset.univ := by
  have hdrop_rank : (A.submatrix Fin.castSucc id).rank = m := htame.rank_eq
  have hbound : ∀ U : Finset (Fin (2 * m + 1)), U ⊆ Finset.univ →
      2 * m + 1 ≤ (Finset.univ : Finset (Fin (2 * m + 1))).card - U.card + 2 * colRank A U := by
    intro U _
    rw [Finset.card_univ, Fintype.card_fin]
    have h2r : U.card ≤ 2 * colRank A U := by
      by_cases hU_univ : U = Finset.univ
      · rw [hU_univ, Finset.card_univ, Fintype.card_fin, colRank_univ, hrank]; omega
      · rcases Nat.even_or_odd U.card with ⟨ℓ, hℓ⟩ | ⟨ℓ, hℓ⟩
        · rcases Nat.eq_zero_or_pos U.card with h0 | hpos
          · omega
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            have herase_ne : U.erase u ≠ Finset.univ := fun heq ↦
              (Finset.mem_erase.mp (heq ▸ Finset.mem_univ u)).1 rfl
            have ht := (isTame_iff_colRank_bound hdrop_rank).mp htame (U.erase u) herase_ne
            have hle_drop := colRank_castSucc_le Fin.castSucc A (U.erase u)
            have hle_sub := colRank_mono A (Finset.erase_subset u U)
            have hcard_er : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem hu
            omega
        · have ht := (isTame_iff_colRank_bound hdrop_rank).mp htame U hU_univ
          have hle_drop := colRank_castSucc_le Fin.castSucc A U
          omega
    omega
  obtain ⟨I₁, I₂, _, _, _, hrk₁, hrk₂, hcard⟩ :=
    exists_colIndep_subset_union_card_eq A Finset.univ hbound
  obtain ⟨B₁, hI₁B₁, hB₁⟩ := exists_isColBasis_superset_of_colRank_eq_card A hrk₁
  obtain ⟨B₂, hI₂B₂, hB₂⟩ := exists_isColBasis_superset_of_colRank_eq_card A hrk₂
  refine ⟨B₁, B₂, hB₁, hB₂, Finset.eq_univ_of_card _ ?_⟩
  rw [Fintype.card_fin]
  have hle_univ : (B₁ ∪ B₂).card ≤ 2 * m + 1 := by simpa using Finset.card_le_univ (B₁ ∪ B₂)
  have hge : (I₁ ∪ I₂).card ≤ (B₁ ∪ B₂).card :=
    Finset.card_le_card (Finset.union_subset_union hI₁B₁ hI₂B₂)
  omega

/-- If `A : Matrix (Fin m) (Fin (2 * m + 1)) F` is row-balanced, tame, and has rank `m`, and `x`
is a solution to `A` with `affineRankTuple x = r` and `r ≤ m`, then there exist disjoint index sets
`I₁, I₂ : Finset (Fin (2 * m + 1))` of cardinality `r` with `affineRankRestrict x I₁ = r` and
`affineRankRestrict x I₂ = r`. -/
theorem exists_disjoint_subsets_affineRankRestrict_eq {F : Type*} [Field F] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin (2 * m + 1)) F) (hbal : IsRowBalanced A) (htame : IsTame A)
    (hrank : A.rank = m) {x : Fin (2 * m + 1) → (Fin n → F)} (hsol : IsSolution A x)
    (hx : affineRankTuple x = r) (hr : r ≤ m) :
    ∃ I₁ I₂ : Finset (Fin (2 * m + 1)),
      Disjoint I₁ I₂ ∧ I₁.card = r ∧ I₂.card = r ∧
      affineRankRestrict x I₁ = r ∧ affineRankRestrict x I₂ = r := by
  let m' := 2 * m + 1 - r
  have hm'_eq : r + m' = 2 * m + 1 := by omega
  have hann_dim : Module.finrank F (annBal x) = m' := by
    have hrn := affineRankTuple_add_finrank_annBal x; omega
  have hrow_le : rowSpace A ≤ annBal x := (rowSpace_le_annBal_iff_isSolution hbal).mpr hsol
  let R₀ : Submodule F (annBal x) := (rowSpace A).comap (annBal x).subtype
  have hR₀_map : R₀.map (annBal x).subtype = rowSpace A :=
    Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hrow_le)
  have hR₀_dim : Module.finrank F R₀ = m := by
    have heq := (Submodule.equivMapOfInjective (annBal x).subtype
      (annBal x).injective_subtype R₀).finrank_eq
    rw [hR₀_map, finrank_rowSpace_eq_rank, hrank] at heq
    exact heq
  obtain ⟨W, hW_compl⟩ := R₀.exists_isCompl
  have hW_dim : Module.finrank F W = m' - m := by
    have htot := Submodule.finrank_add_eq_of_isCompl hW_compl
    rw [hR₀_dim, hann_dim] at htot; omega
  let bW := Module.finBasis F W
  let eW : Fin (m' - m) ≃ Fin (Module.finrank F W) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hW_dim])).symm
  let A' : Matrix (Fin m') (Fin (2 * m + 1)) F := fun i : Fin m' ↦
    if hi : i.1 < m then A ⟨i.1, hi⟩
    else ((bW (eW ⟨i.1 - m, by omega⟩)).1 : annBal x).1
  have hA'_bal : IsRowBalanced A' := fun i ↦ by
    dsimp only [A']
    split_ifs with hi
    · exact hbal ⟨i.1, hi⟩
    · exact (mem_annBal_iff.mp ((bW (eW ⟨i.1 - m, by omega⟩)).1 : annBal x).2).2
  have hA'_sol : IsSolution A' x := fun i ↦ by
    dsimp only [A']
    split_ifs with hi
    · exact hsol ⟨i.1, hi⟩
    · exact (mem_annBal_iff.mp ((bW (eW ⟨i.1 - m, by omega⟩)).1 : annBal x).2).1
  have hrowA'_eq : rowSpace A' = annBal x := by
    apply le_antisymm ((rowSpace_le_annBal_iff_isSolution hA'_bal).mpr hA'_sol)
    intro μ hμ
    have htop : (⟨μ, hμ⟩ : annBal x) ∈ R₀ ⊔ W := hW_compl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u, huR₀, w, hwW, huw⟩ := Submodule.mem_sup.mp htop
    have hu_row : (u : Fin (2 * m + 1) → F) ∈ rowSpace A := huR₀
    have hu_A' : (u : Fin (2 * m + 1) → F) ∈ rowSpace A' := by
      rw [rowSpace_def] at hu_row
      refine Submodule.span_mono ?_ hu_row
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      simp only [A', i.2, ↓reduceDIte]
    have hw_A' : ((w : annBal x) : Fin (2 * m + 1) → F) ∈ rowSpace A' := by
      have hw_repr := bW.sum_repr ⟨w, hwW⟩
      have hval : ((w : annBal x) : Fin (2 * m + 1) → F) =
          ∑ t : Fin (m' - m), (bW.repr ⟨w, hwW⟩ (eW t)) • A' ⟨t.1 + m, by omega⟩ := by
        let coeLin : W →ₗ[F] (Fin (2 * m + 1) → F) := (annBal x).subtype.comp W.subtype
        have h1 : ((w : annBal x) : Fin (2 * m + 1) → F) =
            ∑ s, (bW.repr ⟨w, hwW⟩ s) • ((bW s).1 : Fin (2 * m + 1) → F) := by
          have hc := congr_arg coeLin hw_repr.symm
          rw [map_sum] at hc
          exact hc
        rw [h1, ← eW.sum_comp]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hnot : ¬ (t.1 + m < m) := by omega
        have hsub : (⟨t.1 + m - m, by omega⟩ : Fin (m' - m)) = t := Fin.ext (by dsimp; omega)
        congr 1
        simp only [A', hnot, ↓reduceDIte, hsub]
      rw [hval]
      exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨t.1 + m, by omega⟩, rfl⟩)
    have hμ_eq : μ = (u : Fin (2 * m + 1) → F) + ((w : annBal x) : Fin (2 * m + 1) → F) := by
      simpa using (congr_arg Subtype.val huw).symm
    rw [hμ_eq]
    exact (rowSpace A').add_mem hu_A' hw_A'
  have hA'_rank : A'.rank = m' := by rw [← finrank_rowSpace_eq_rank, hrowA'_eq, hann_dim]
  have hm1_le_m' : m + 1 ≤ m' := by omega
  let emb : Fin (m + 1) → Fin m' := fun i ↦ ⟨i.1, by omega⟩
  let A'' : Matrix (Fin (m + 1)) (Fin (2 * m + 1)) F := A'.submatrix emb id
  have hA''_drop : A''.submatrix Fin.castSucc id = A := by
    ext i j
    have hrow : A' (emb i.castSucc) = A i := by
      simp only [emb, A', Fin.val_castSucc, i.2, ↓reduceDIte]
    exact congr_fun hrow j
  have hA''_rank : A''.rank = m + 1 := by
    have hli_A' : LinearIndependent F A'.row := linearIndependent_iff_card_eq_finrank_span.mpr
      ((Fintype.card_fin m').trans (hA'_rank.symm.trans A'.rank_eq_finrank_span_row))
    have hli_A'' : LinearIndependent F A''.row :=
      hli_A'.comp emb (fun _ _ hab ↦ Fin.ext (by simpa [emb] using hab))
    have hcard : Fintype.card (Fin (m + 1)) =
        Module.finrank F (Submodule.span F (Set.range A''.row)) :=
      linearIndependent_iff_card_eq_finrank_span.mp hli_A''
    rw [A''.rank_eq_finrank_span_row, ← hcard, Fintype.card_fin]
  obtain ⟨J₁, J₂, hJ₁_base, hJ₂_base, hJ_union⟩ :=
    exists_colBases_union_univ_of_dropLastRow_tame A'' hA''_rank (hA''_drop.symm ▸ htame)
  have hJ₁_ind : colRank A' J₁ = J₁.card := le_antisymm (colRank_le_card A' J₁)
    (hJ₁_base.1.trans_le (colRank_castSucc_le emb A' J₁))
  have hJ₂_ind : colRank A' J₂ = J₂.card := le_antisymm (colRank_le_card A' J₂)
    (hJ₂_base.1.trans_le (colRank_castSucc_le emb A' J₂))
  obtain ⟨B₁, hJ₁B₁, hB₁⟩ := exists_isColBasis_superset_of_colRank_eq_card A' hJ₁_ind
  obtain ⟨B₂, hJ₂B₂, hB₂⟩ := exists_isColBasis_superset_of_colRank_eq_card A' hJ₂_ind
  have hB_union : B₁ ∪ B₂ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦
    Finset.union_subset_union hJ₁B₁ hJ₂B₂ (hJ_union ▸ Finset.mem_univ j)
  have hB₁_card : B₁.card = m' := hB₁.1.trans (hB₁.2.trans hA'_rank)
  have hB₂_card : B₂.card = m' := hB₂.1.trans (hB₂.2.trans hA'_rank)
  have hdisj : Disjoint (Finset.univ \ B₁) (Finset.univ \ B₂) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact (Finset.mem_union.mp (hB_union ▸ Finset.mem_univ j)).elim
      (Finset.mem_sdiff.mp hj₁).2 (Finset.mem_sdiff.mp hj₂).2
  have hI₁_card : (Finset.univ \ B₁).card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B₁), Finset.card_univ, Fintype.card_fin,
      hB₁_card]; omega
  have hI₂_card : (Finset.univ \ B₂).card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B₂), Finset.card_univ, Fintype.card_fin,
      hB₂_card]; omega
  have hx_sub : affineRankTuple x = (2 * m + 1) - m' := by omega
  have hrk_I₁ : affineRankRestrict x (Finset.univ \ B₁) = r := by
    have h := (isColBasis_iff_affineRankRestrict_compl A' hA'_bal hA'_rank hA'_sol hx_sub
      hB₁_card).mp hB₁; omega
  have hrk_I₂ : affineRankRestrict x (Finset.univ \ B₂) = r := by
    have h := (isColBasis_iff_affineRankRestrict_compl A' hA'_bal hA'_rank hA'_sol hx_sub
      hB₂_card).mp hB₂; omega
  exact ⟨Finset.univ \ B₁, Finset.univ \ B₂, hdisj, hI₁_card, hI₂_card, hrk_I₁, hrk_I₂⟩

/-! ### 3. Extending Tame Matrices -/

private lemma one_le_colRank_singleton {F : Type*} [Field F] {m k : ℕ}
    (M : Matrix (Fin m) (Fin k) F) (r : Fin m) (u : Fin k) (hne : M r u ≠ 0) :
    1 ≤ colRank M {u} := by
  rw [colRank_def, Finset.coe_singleton, Matrix.colMatroid_rk_eq_finrank, Set.image_singleton,
    finrank_span_singleton (fun h0 ↦ hne (congr_fun h0 r))]

private lemma two_le_colRank_pair {F : Type*} [Field F] {k : ℕ}
    (M : Matrix (Fin 2) (Fin k) F) (u₀ u₁ : Fin k)
    (h00 : M 0 u₀ = 1) (h10 : M 1 u₀ = 0) (h01 : M 0 u₁ = 0) (h11 : M 1 u₁ = 1) :
    2 ≤ colRank M {u₀, u₁} := by
  rw [colRank_def, Matrix.colMatroid_rk_eq_finrank]
  have htop : Submodule.span F ((fun j i ↦ M i j) '' (({u₀, u₁} : Finset (Fin k)) : Set (Fin k))) =
      ⊤ := eq_top_iff.mpr fun w _ ↦ by
    have hw : w = w 0 • (fun i ↦ M i u₀) + w 1 • (fun i ↦ M i u₁) := by
      ext i; fin_cases i <;> simp [h00, h10, h01, h11]
    exact hw ▸ Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₀, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₁, by simp, rfl⟩))
  rw [htop, finrank_top, Module.finrank_fin_fun]

private lemma colRank_ge_add_of_zero_block {F : Type*} [Field F] {R K m₁ m₂ : ℕ}
    (M : Matrix (Fin R) (Fin K) F) (e₁ : Fin m₁ → Fin R) (e₂ : Fin m₂ → Fin R)
    (U₁ U₂ : Finset (Fin K)) (hzero : ∀ (i : Fin m₂), ∀ u ∈ U₁, M (e₂ i) u = 0) :
    colRank (M.submatrix e₁ id) U₁ + colRank (M.submatrix e₂ id) U₂ ≤ colRank M (U₁ ∪ U₂) := by
  rw [colRank_def, colRank_def, colRank_def, Matrix.colMatroid_rk_eq_finrank,
    Matrix.colMatroid_rk_eq_finrank, Matrix.colMatroid_rk_eq_finrank]
  let W : Submodule F (Fin R → F) :=
    Submodule.span F ((fun j i ↦ M i j) '' ((U₁ ∪ U₂ : Finset (Fin K)) : Set (Fin K)))
  let π₂ : W →ₗ[F] (Fin m₂ → F) :=
    { toFun := fun w i ↦ w.1 (e₂ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π₁ : LinearMap.ker π₂ →ₗ[F] (Fin m₁ → F) :=
    { toFun := fun z i ↦ z.1.1 (e₁ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hle₂ : Submodule.span F ((fun j i ↦ (M.submatrix e₂ id) i j) '' (U₂ : Set (Fin K))) ≤
      LinearMap.range π₂ := Submodule.span_le.mpr fun _ ⟨u, hu, h⟩ ↦
    h ▸ ⟨⟨fun i ↦ M i u, Submodule.subset_span
      ⟨u, Finset.mem_coe.mpr (Finset.mem_union_right U₁ (Finset.mem_coe.mp hu)), rfl⟩⟩, rfl⟩
  have hle₁ : Submodule.span F ((fun j i ↦ (M.submatrix e₁ id) i j) '' (U₁ : Set (Fin K))) ≤
      LinearMap.range π₁ := Submodule.span_le.mpr fun _ ⟨u, hu, h⟩ ↦
    h ▸ ⟨⟨⟨fun i ↦ M i u, Submodule.subset_span
      ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left U₂ (Finset.mem_coe.mp hu)), rfl⟩⟩,
      funext fun i ↦ hzero i u (Finset.mem_coe.mp hu)⟩, rfl⟩
  have hfin₂ := Submodule.finrank_mono hle₂
  have hfin₁ := Submodule.finrank_mono hle₁
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker π₁
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker π₂
  change _ ≤ Module.finrank F W
  omega

/-- Single-step `(m + 1) × (k + 1)` extension of `A : Matrix (Fin m) (Fin k) F` obtained by
appending a zero column on the first `m` rows, placing `(if c = i then α else 0) +
(if c = j then β else 0)` along the bottom row at `c.castSucc`, and placing `γ` at
`(Fin.last m, Fin.last k)`. -/
def extendTameOneStep {F : Type*} [Zero F] [Add F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (i j : Fin k) (α β γ : F) :
    Matrix (Fin (m + 1)) (Fin (k + 1)) F :=
  Matrix.of (Fin.lastCases
    (Fin.lastCases γ (fun c ↦ (if c = i then α else 0) + (if c = j then β else 0)))
    (fun r ↦ Fin.lastCases 0 (fun c ↦ A r c)))

/-- Definitional unfolding of `extendTameOneStep`. -/
theorem extendTameOneStep_def {F : Type*} [Zero F] [Add F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (i j : Fin k) (α β γ : F) :
    extendTameOneStep A i j α β γ =
      Matrix.of (Fin.lastCases
        (Fin.lastCases γ (fun c ↦ (if c = i then α else 0) + (if c = j then β else 0)))
        (fun r ↦ Fin.lastCases 0 (fun c ↦ A r c))) := rfl

/-- Top-left `(r.castSucc, c.castSucc)` entry of `extendTameOneStep`. -/
@[simp, grind =] theorem extendTameOneStep_castSucc_castSucc {F : Type*} [Zero F] [Add F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (i j : Fin k) (α β γ : F) (r : Fin m) (c : Fin k) :
    extendTameOneStep A i j α β γ r.castSucc c.castSucc = A r c := by simp [extendTameOneStep]

/-- Top-right `(r.castSucc, Fin.last k)` entry of `extendTameOneStep`. -/
@[simp, grind =] theorem extendTameOneStep_castSucc_last {F : Type*} [Zero F] [Add F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (i j : Fin k) (α β γ : F) (r : Fin m) :
    extendTameOneStep A i j α β γ r.castSucc (Fin.last k) = 0 := by simp [extendTameOneStep]

/-- Bottom-left `(Fin.last m, c.castSucc)` entry of `extendTameOneStep`. -/
@[simp, grind =] theorem extendTameOneStep_last_castSucc {F : Type*} [Zero F] [Add F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (i j : Fin k) (α β γ : F) (c : Fin k) :
    extendTameOneStep A i j α β γ (Fin.last m) c.castSucc =
      (if c = i then α else 0) + (if c = j then β else 0) := by simp [extendTameOneStep]

/-- Bottom-right `(Fin.last m, Fin.last k)` entry of `extendTameOneStep`. -/
@[simp, grind =] theorem extendTameOneStep_last_last {F : Type*} [Zero F] [Add F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (i j : Fin k) (α β γ : F) :
    extendTameOneStep A i j α β γ (Fin.last m) (Fin.last k) = γ := by simp [extendTameOneStep]

/-- `extendTameOneStep A i j α β γ` is row-balanced whenever `A` is row-balanced and
`α + β + γ = 0`. -/
theorem isRowBalanced_extendTameOneStep {F : Type*} [AddCommMonoid F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (i j : Fin k)
    {α β γ : F} (hsum : α + β + γ = 0) :
    IsRowBalanced (extendTameOneStep A i j α β γ) := by
  intro r
  refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
  · rw [Fin.sum_univ_castSucc, extendTameOneStep_last_last,
      Finset.sum_congr rfl fun c _ ↦ extendTameOneStep_last_castSucc A i j α β γ c,
      Finset.sum_add_distrib]
    simpa using hsum
  · rw [Fin.sum_univ_castSucc, extendTameOneStep_castSucc_last, add_zero]
    simpa using hbal r₀

private lemma rank_extendTameOneStep_eq {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hrank : A.rank = m) (i j : Fin k) (α β : F)
    {γ : F} (hγ : γ ≠ 0) :
    (extendTameOneStep A i j α β γ).rank = m + 1 := by
  let A' := extendTameOneStep A i j α β γ
  apply le_antisymm A'.rank_le_height
  have hsub : (A'.submatrix Fin.castSucc id).submatrix id Fin.castSuccEmb = A := by ext; simp [A']
  have hcolA : colRank (A'.submatrix Fin.castSucc id) (Finset.univ.map Fin.castSuccEmb) = m := by
    rw [← colRank_map_emb, hsub, colRank_univ, hrank]
  have hcolγ : 1 ≤ colRank (A'.submatrix (fun _ : Fin 1 ↦ Fin.last m) id) {Fin.last k} :=
    one_le_colRank_singleton _ 0 (Fin.last k) (by simpa [A'] using hγ)
  have hblock := colRank_ge_add_of_zero_block A' (fun _ : Fin 1 ↦ Fin.last m) Fin.castSucc
    {Fin.last k} (Finset.univ.map Fin.castSuccEmb) (fun _ u hu ↦ by
      rcases Finset.mem_singleton.mp hu with rfl; simp [A'])
  have hle_rk := colRank_le_rank A' ({Fin.last k} ∪ Finset.univ.map Fin.castSuccEmb)
  omega

/-- For every tame `m × k` matrix `A` with `2 * m + 2 ≤ k`, there exists a column index `i : Fin k`
with `i.1 < k - 1` such that `extendTameOneStep A i ⟨k - 1, _⟩ α β γ` is tame for all nonzero
scalars `α, β, γ`. -/
theorem exists_extendTameOneStep_isTame {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (htame : IsTame A) (hk : 2 * m + 2 ≤ k) :
    ∃ i : Fin k, i.1 < k - 1 ∧
      ∀ {α β γ : F}, α ≠ 0 → β ≠ 0 → γ ≠ 0 →
        IsTame (extendTameOneStep A i ⟨k - 1, by omega⟩ α β γ) := by
  have hrank : A.rank = m := htame.rank_eq
  have hboundA := (isTame_iff_colRank_bound hrank).mp htame
  let k_last : Fin k := ⟨k - 1, by omega⟩
  let K₀ : Finset (Fin k) := Finset.univ.erase k_last
  have hK₀_bound : ∀ U : Finset (Fin k), U ⊆ K₀ →
      2 * m + 1 + U.card ≤ k + 2 * colRank A U := fun U hU ↦
    hboundA U fun heq ↦ (Finset.mem_erase.mp (hU (heq ▸ Finset.mem_univ k_last))).1 rfl
  let tightFam : Finset (Finset (Fin k)) :=
    K₀.powerset.filter fun U ↦ k + 2 * colRank A U = 2 * m + 1 + U.card
  have hK₀_mem : K₀ ∈ tightFam := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    have h1 := hK₀_bound K₀ Finset.Subset.rfl
    have h2 : colRank A K₀ ≤ m := (colRank_le_rank A K₀).trans_eq hrank
    have hcard : K₀.card = k - 1 := by simp [K₀, Finset.card_erase_of_mem]
    exact ⟨Finset.Subset.rfl, by omega⟩
  have htight_inter : ∀ U ∈ tightFam, ∀ V ∈ tightFam, U ∩ V ∈ tightFam := fun U hU V hV ↦ by
    simp only [tightFam, Finset.mem_filter, Finset.mem_powerset] at hU hV ⊢
    have hUV_inter : U ∩ V ⊆ K₀ := Finset.inter_subset_left.trans hU.1
    have hb_inter := hK₀_bound (U ∩ V) hUV_inter
    have hb_union := hK₀_bound (U ∪ V) (Finset.union_subset hU.1 hV.1)
    have hsubm := colRank_submod A U V
    have hcards := Finset.card_union_add_card_inter U V
    exact ⟨hUV_inter, by omega⟩
  obtain ⟨I, hI_mem, hI_min⟩ := Finset.exists_min_image tightFam Finset.card ⟨K₀, hK₀_mem⟩
  have hI_sub_all : ∀ U ∈ tightFam, I ⊆ U := fun U hU ↦
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (hI_min (I ∩ U) (htight_inter I hI_mem U hU))) ▸ Finset.inter_subset_right
  have hI_nonempty : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    rw [hemp] at hI_mem
    simp only [tightFam, Finset.mem_filter, colRank_empty, Finset.card_empty] at hI_mem; omega
  obtain ⟨i, hiI⟩ := hI_nonempty
  have hi_ne_last : i ≠ k_last :=
    (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hI_mem).1) hiI)).1
  have hi_lt : i.1 < k - 1 := by
    have := i.2; have hne_val : i.1 ≠ k - 1 := fun hv ↦ hi_ne_last (Fin.ext hv); omega
  have hstrict_of_notMem : ∀ V : Finset (Fin k), V ⊆ K₀ → i ∉ V →
      2 * m + 2 + V.card ≤ k + 2 * colRank A V := fun V hVK₀ hiV ↦ by
    have hge := hK₀_bound V hVK₀
    have hne_eq : k + 2 * colRank A V ≠ 2 * m + 1 + V.card := fun heq ↦
      hiV (hI_sub_all V (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hVK₀, heq⟩) hiI)
    omega
  refine ⟨i, hi_lt, fun {α β γ} hα hβ hγ ↦ ?_⟩
  let A' := extendTameOneStep A i k_last α β γ
  have hA'_rank : A'.rank = m + 1 := rank_extendTameOneStep_eq hrank i k_last α β hγ
  rw [isTame_iff_colRank_bound hA'_rank]
  intro U hU_ne
  let U₀ : Finset (Fin k) := Finset.univ.filter fun c : Fin k ↦ c.castSucc ∈ U
  have hU₀_map : U₀.map Fin.castSuccEmb = U.erase (Fin.last k) := by
    ext x; refine Fin.lastCases (by simp) (fun c ↦ by simp [U₀, Fin.castSucc_ne_last]) x
  have hsubA : (A'.submatrix Fin.castSucc id).submatrix id Fin.castSuccEmb = A := by ext; simp [A']
  by_cases hlast : Fin.last k ∈ U
  · have hU_card : U.card = U₀.card + 1 := by
      have her := Finset.card_erase_add_one hlast
      rw [← hU₀_map, Finset.card_map] at her; omega
    have hU₀_ne : U₀ ≠ Finset.univ := fun heq ↦ hU_ne <| Finset.eq_univ_iff_forall.mpr fun x ↦
      Fin.lastCases hlast (fun c ↦ by
        have hc : c ∈ U₀ := heq ▸ Finset.mem_univ c; exact (Finset.mem_filter.mp hc).2) x
    have hb₀ := hboundA U₀ hU₀_ne
    have hcol₀ : colRank (A'.submatrix Fin.castSucc id) (U₀.map Fin.castSuccEmb) = colRank A U₀ :=
      by rw [← colRank_map_emb, hsubA]
    have hcolγ : 1 ≤ colRank (A'.submatrix (fun _ : Fin 1 ↦ Fin.last m) id) {Fin.last k} :=
      one_le_colRank_singleton _ 0 (Fin.last k) (by simpa [A'] using hγ)
    have hblock := colRank_ge_add_of_zero_block A' (fun _ : Fin 1 ↦ Fin.last m) Fin.castSucc
      {Fin.last k} (U₀.map Fin.castSuccEmb) (fun _ u hu ↦ by
        rcases Finset.mem_singleton.mp hu with rfl; simp [A'])
    have hunion_eq : {Fin.last k} ∪ U₀.map Fin.castSuccEmb = U := by
      rw [hU₀_map, Finset.singleton_union, Finset.insert_erase hlast]
    rw [hunion_eq, hcol₀] at hblock; omega
  · have hU_eq : U = U₀.map Fin.castSuccEmb := by rw [hU₀_map, Finset.erase_eq_of_notMem hlast]
    have hU_card : U.card = U₀.card := by rw [hU_eq, Finset.card_map]
    have hpivot : ∀ (V : Finset (Fin k)) (j₀ : Fin k),
        V ⊆ U₀ → j₀ ∈ U₀ → (∀ c ∈ V, c ≠ i ∧ c ≠ k_last) →
        A' (Fin.last m) j₀.castSucc ≠ 0 → colRank A V + 1 ≤ colRank A' U := by
      intro V j₀ hVU₀ hj₀U₀ hVzero hj₀_ne
      have hcolV : colRank (A'.submatrix Fin.castSucc id) (V.map Fin.castSuccEmb) = colRank A V :=
        by rw [← colRank_map_emb, hsubA]
      have hcol1 : 1 ≤ colRank (A'.submatrix (fun _ : Fin 1 ↦ Fin.last m) id) {j₀.castSucc} :=
        one_le_colRank_singleton _ 0 j₀.castSucc (by simpa using hj₀_ne)
      have hblock := colRank_ge_add_of_zero_block A' Fin.castSucc (fun _ : Fin 1 ↦ Fin.last m)
        (V.map Fin.castSuccEmb) {j₀.castSucc} (fun _ u hu ↦ by
          obtain ⟨c, hcV, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨hci, hck⟩ := hVzero c hcV; simp [A', hci, hck])
      have hsubU : V.map Fin.castSuccEmb ∪ {j₀.castSucc} ⊆ U := by
        rw [hU_eq]; refine Finset.union_subset (Finset.map_subset_map.mpr hVU₀) ?_
        exact Finset.singleton_subset_iff.mpr (Finset.mem_map_of_mem Fin.castSuccEmb hj₀U₀)
      have hmono := colRank_mono A' hsubU
      rw [hcolV] at hblock; omega
    by_cases hiU₀ : i ∈ U₀
    · by_cases hkU₀ : k_last ∈ U₀
      · let V : Finset (Fin k) := (U₀.erase i).erase k_last
        have hk_mem_er : k_last ∈ U₀.erase i := Finset.mem_erase.mpr ⟨hi_ne_last.symm, hkU₀⟩
        have h1 : V.card + 1 = (U₀.erase i).card := Finset.card_erase_add_one hk_mem_er
        have h2 : (U₀.erase i).card + 1 = U₀.card := Finset.card_erase_add_one hiU₀
        have hstrict := hstrict_of_notMem V
          (fun c hc ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hc).1, Finset.mem_univ c⟩)
          (fun hc ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 rfl)
        have hrk := hpivot V i ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hiU₀
          (fun c hc ↦ ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1,
            (Finset.mem_erase.mp hc).1⟩) (by simp [A', hi_ne_last, hα])
        omega
      · let V : Finset (Fin k) := U₀.erase i
        have hV_card : V.card + 1 = U₀.card := Finset.card_erase_add_one hiU₀
        have hbV := hboundA V fun heq ↦ (Finset.mem_erase.mp (heq ▸ Finset.mem_univ i)).1 rfl
        have hrk := hpivot V i (Finset.erase_subset i U₀) hiU₀
          (fun c hc ↦ ⟨(Finset.mem_erase.mp hc).1,
            fun hck ↦ hkU₀ (hck ▸ Finset.erase_subset _ _ hc)⟩)
          (by simp [A', hi_ne_last, hα])
        omega
    · by_cases hkU₀ : k_last ∈ U₀
      · let V : Finset (Fin k) := U₀.erase k_last
        have hV_card : V.card + 1 = U₀.card := Finset.card_erase_add_one hkU₀
        have hbV := hboundA V fun heq ↦ (Finset.mem_erase.mp (heq ▸ Finset.mem_univ k_last)).1 rfl
        have hrk := hpivot V k_last (Finset.erase_subset k_last U₀) hkU₀
          (fun c hc ↦ ⟨fun hci ↦ hiU₀ (hci ▸ Finset.erase_subset _ _ hc),
            (Finset.mem_erase.mp hc).1⟩) (by simp [A', hi_ne_last.symm, hβ])
        omega
      · have hstrict := hstrict_of_notMem U₀
          (fun c hc ↦ Finset.mem_erase.mpr ⟨fun hck ↦ hkU₀ (hck ▸ hc), Finset.mem_univ c⟩) hiU₀
        have hrk : colRank A U₀ ≤ colRank A' U := by
          rw [hU_eq, ← hsubA, colRank_map_emb]
          exact colRank_castSucc_le Fin.castSucc A' (U₀.map Fin.castSuccEmb)
        omega

/-- Over `ZMod 2`, the `1 × 4` all-ones matrix is row-balanced and tame, whereas no `2 × 5` matrix
over `ZMod 2` is simultaneously row-balanced and tame. -/
theorem allOnesOneByFour_isTame_and_no_twoByFive_ext :
    IsRowBalanced (Matrix.of fun (_ : Fin 1) (_ : Fin 4) ↦ (1 : ZMod 2)) ∧
      IsTame (Matrix.of fun (_ : Fin 1) (_ : Fin 4) ↦ (1 : ZMod 2)) ∧
      ¬ ∃ B : Matrix (Fin 2) (Fin 5) (ZMod 2), IsRowBalanced B ∧ IsTame B := by
  let A₀ : Matrix (Fin 1) (Fin 4) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have hbal₀ : IsRowBalanced A₀ := by intro i; fin_cases i; decide
  have hrank₀ : A₀.rank = 1 := le_antisymm A₀.rank_le_height
    ((one_le_colRank_singleton A₀ 0 0 one_ne_zero).trans (colRank_le_rank A₀ {0}))
  have htame₀ : IsTame A₀ := (isTame_iff_colRank_bound hrank₀).mpr fun U hU_ne ↦ by
    have hU_lt : U.card < 4 := lt_of_le_of_ne (by simpa using U.card_le_univ) fun heq ↦
      hU_ne (Finset.eq_univ_of_card U (by simpa using heq))
    rcases Finset.eq_empty_or_nonempty U with rfl | ⟨u, hu⟩
    · simp
    · have hrk := (one_le_colRank_singleton A₀ 0 u one_ne_zero).trans
        (colRank_mono A₀ (Finset.singleton_subset_iff.mpr hu))
      omega
  refine ⟨hbal₀, htame₀, ?_⟩
  rintro ⟨B, hbal, htame⟩
  have hrank : B.rank = 2 := htame.rank_eq
  have hbound := (isTame_iff_colRank_bound hrank).mp htame
  have hker_bot : LinearMap.ker (Bᵀ).mulVecLin = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Bᵀ).mulVecLin
    have hrng : Module.finrank (ZMod 2) (LinearMap.range (Bᵀ).mulVecLin) = 2 := by
      change (Bᵀ).rank = 2; rw [Matrix.rank_transpose, hrank]
    rw [Module.finrank_fin_fun, hrng] at hrn; exact Submodule.finrank_eq_zero.mp (by omega)
  have hzeros_le_two : ∀ c : Fin 2 → ZMod 2, c ≠ 0 →
      (Finset.univ.filter fun j : Fin 5 ↦ c 0 * B 0 j + c 1 * B 1 j = 0).card ≤ 2 := fun c hc ↦ by
    let Z : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 ↦ c 0 * B 0 j + c 1 * B 1 j = 0
    have hZ_ne : Z ≠ Finset.univ := fun heq ↦ hc <| (Submodule.mem_bot (ZMod 2)).mp <| by
      rw [← hker_bot, LinearMap.mem_ker]; ext j
      have hj : j ∈ Z := heq ▸ Finset.mem_univ j
      simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm] using
        (Finset.mem_filter.mp hj).2
    let res : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Z → ZMod 2) :=
      ((B.submatrix id ((↑) : Z → Fin 5))ᵀ).mulVecLin
    have hc_ker : c ∈ LinearMap.ker res := LinearMap.mem_ker.mpr <| funext fun ⟨j, hj⟩ ↦ by
      simpa [res, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm] using
        (Finset.mem_filter.mp hj).2
    have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker res) := by
      simpa [finrank_span_singleton hc] using Submodule.finrank_mono
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc_ker))
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    have hrng : Module.finrank (ZMod 2) (LinearMap.range res) = colRank B Z := by
      rw [colRank_eq_submatrix_rank, ← Matrix.rank_transpose]; rfl
    rw [Module.finrank_fin_fun, hrng] at hrn
    have hb := hbound Z hZ_ne
    change Z.card ≤ 2; omega
  have hpar : ∀ v : Fin 5 → ZMod 2, (∑ j : Fin 5, v j) = 0 →
      (Finset.univ.filter fun j : Fin 5 ↦ v j = 0).card ≤ 2 →
      (Finset.univ.filter fun j : Fin 5 ↦ v j = 0).card = 1 := by decide
  have hz0 := hpar (B 0) (hbal 0) (by simpa using hzeros_le_two ![1, 0] (by decide))
  have hz1 := hpar (B 1) (hbal 1) (by simpa using hzeros_le_two ![0, 1] (by decide))
  have hz2 : (Finset.univ.filter fun j : Fin 5 ↦ B 0 j + B 1 j = 0).card = 1 :=
    hpar (B 0 + B 1) (by simp [Finset.sum_add_distrib, hbal 0, hbal 1])
      (by simpa using hzeros_le_two ![1, 1] (by decide))
  have hcoord : ∀ a b : ZMod 2,
      1 ≤ (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) +
        (if a + b = 0 then 1 else 0) := by decide
  have hsum_ge : 5 ≤ (Finset.univ.filter fun j : Fin 5 ↦ B 0 j = 0).card +
      (Finset.univ.filter fun j : Fin 5 ↦ B 1 j = 0).card +
      (Finset.univ.filter fun j : Fin 5 ↦ B 0 j + B 1 j = 0).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord (B 0 j) (B 1 j)
  omega

/-- Five-column `(m + 3) × (k + 5)` extension of `A : Matrix (Fin m) (Fin k) (ZMod 2)` at column
indices `i, j : Fin k`, adjoining a `m × 5` zero block on the top `m` rows and the three bottom
rows `[e_i + e_j | 1 0 1 0 0]`, `[e_i | 1 1 0 1 0]`, and `[e_j | 1 1 0 0 1]`. -/
def extendTameF2Step {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) (i j : Fin k) :
    Matrix (Fin (m + 3)) (Fin (k + 5)) (ZMod 2) :=
  Matrix.of (Fin.addCases
    (fun r : Fin m ↦ Fin.addCases (A r) (fun _ : Fin 5 ↦ 0))
    (fun r : Fin 3 ↦ Fin.addCases
      (![fun c : Fin k ↦ (if c = i then (1 : ZMod 2) else 0) + (if c = j then 1 else 0),
         fun c : Fin k ↦ if c = i then (1 : ZMod 2) else 0,
         fun c : Fin k ↦ if c = j then (1 : ZMod 2) else 0] r)
      ((![![1, 0, 1, 0, 0], ![1, 1, 0, 1, 0], ![1, 1, 0, 0, 1]] :
        Fin 3 → Fin 5 → ZMod 2) r)))

/-- Definitional unfolding of `extendTameF2Step`. -/
theorem extendTameF2Step_def {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) (i j : Fin k) :
    extendTameF2Step A i j =
      Matrix.of (Fin.addCases
        (fun r : Fin m ↦ Fin.addCases (A r) (fun _ : Fin 5 ↦ 0))
        (fun r : Fin 3 ↦ Fin.addCases
          (![fun c : Fin k ↦ (if c = i then (1 : ZMod 2) else 0) + (if c = j then 1 else 0),
             fun c : Fin k ↦ if c = i then (1 : ZMod 2) else 0,
             fun c : Fin k ↦ if c = j then (1 : ZMod 2) else 0] r)
          ((![![1, 0, 1, 0, 0], ![1, 1, 0, 1, 0], ![1, 1, 0, 0, 1]] :
            Fin 3 → Fin 5 → ZMod 2) r))) := rfl

/-- Top-left `(Fin.castAdd 3 r, Fin.castAdd 5 c)` entry of `extendTameF2Step`. -/
@[simp, grind =] theorem extendTameF2Step_castAdd_castAdd {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) (ZMod 2)) (i j : Fin k) (r : Fin m) (c : Fin k) :
    extendTameF2Step A i j (Fin.castAdd 3 r) (Fin.castAdd 5 c) = A r c := by simp [extendTameF2Step]

/-- Top-right `(Fin.castAdd 3 r, Fin.natAdd k s)` entry of `extendTameF2Step`. -/
@[simp, grind =] theorem extendTameF2Step_castAdd_natAdd {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) (ZMod 2)) (i j : Fin k) (r : Fin m) (s : Fin 5) :
    extendTameF2Step A i j (Fin.castAdd 3 r) (Fin.natAdd k s) = 0 := by simp [extendTameF2Step]

/-- Bottom-left `(Fin.natAdd m r, Fin.castAdd 5 c)` entry of `extendTameF2Step`. -/
@[simp, grind =] theorem extendTameF2Step_natAdd_castAdd {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) (ZMod 2)) (i j : Fin k) (r : Fin 3) (c : Fin k) :
    extendTameF2Step A i j (Fin.natAdd m r) (Fin.castAdd 5 c) =
      (![fun c : Fin k ↦ (if c = i then (1 : ZMod 2) else 0) + (if c = j then 1 else 0),
         fun c : Fin k ↦ if c = i then (1 : ZMod 2) else 0,
         fun c : Fin k ↦ if c = j then (1 : ZMod 2) else 0] r) c := by simp [extendTameF2Step]

/-- Bottom-right `(Fin.natAdd m r, Fin.natAdd k s)` entry of `extendTameF2Step`. -/
@[simp, grind =] theorem extendTameF2Step_natAdd_natAdd {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) (ZMod 2)) (i j : Fin k) (r : Fin 3) (s : Fin 5) :
    extendTameF2Step A i j (Fin.natAdd m r) (Fin.natAdd k s) =
      (![![1, 0, 1, 0, 0], ![1, 1, 0, 1, 0], ![1, 1, 0, 0, 1]] :
        Fin 3 → Fin 5 → ZMod 2) r s := by simp [extendTameF2Step]

/-- `extendTameF2Step A i j` is row-balanced whenever `A` is row-balanced. -/
theorem isRowBalanced_extendTameF2Step {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) (ZMod 2)} (hbal : IsRowBalanced A) (i j : Fin k) :
    IsRowBalanced (extendTameF2Step A i j) := by
  have hite : ∀ a : Fin k, (∑ c : Fin k, if c = a then (1 : ZMod 2) else 0) = 1 := fun a ↦ by simp
  intro r
  refine Fin.addCases (fun r₀ ↦ ?_) (fun r₁ ↦ ?_) r
  · rw [Fin.sum_univ_add]; simp [hbal r₀]
  · rw [Fin.sum_univ_add]
    fin_cases r₁
    · simp only [Fin.zero_eta, Fin.isValue, extendTameF2Step_natAdd_castAdd, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        extendTameF2Step_natAdd_natAdd, Finset.sum_add_distrib, Fin.sum_univ_five, hite]
      decide
    · simp only [Fin.mk_one, Fin.isValue, extendTameF2Step_natAdd_castAdd, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, extendTameF2Step_natAdd_natAdd, Fin.sum_univ_five, hite]
      decide
    · simp only [Fin.reduceFinMk, Fin.isValue, extendTameF2Step_natAdd_castAdd,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val, Matrix.cons_val_one, extendTameF2Step_natAdd_natAdd, Fin.sum_univ_five,
        hite]
      decide

private lemma card_le_two_mul_colRank_zmod2_fin3 {K : ℕ}
    (B : Matrix (Fin 3) (Fin K) (ZMod 2)) (S : Finset (Fin K))
    (hcard : S.card ≤ 6) (hne : ∀ u ∈ S, (fun t : Fin 3 ↦ B t u) ≠ 0)
    (hinj : Set.InjOn (fun u : Fin K ↦ fun t : Fin 3 ↦ B t u) (S : Set (Fin K))) :
    S.card ≤ 2 * colRank B S := by
  classical
  rw [colRank_def, Matrix.colMatroid_rk_eq_finrank]
  let colf : Fin K → (Fin 3 → ZMod 2) := fun j i ↦ B i j
  let W : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
    Submodule.span (ZMod 2) (colf '' (S : Set (Fin K)))
  change S.card ≤ 2 * Module.finrank (ZMod 2) W
  have himg_card : (S.image colf).card = S.card := Finset.card_image_of_injOn hinj
  have himg_sub : S.image colf ⊆ (Finset.univ.filter (· ∈ W)).erase 0 := fun v hv ↦ by
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨hne u huS, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Submodule.subset_span ⟨u, huS, rfl⟩⟩⟩
  have hW_card : (Finset.univ.filter (· ∈ W)).card = 2 ^ Module.finrank (ZMod 2) W := by
    rw [← Fintype.card_subtype]
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
  have h0_mem : (0 : Fin 3 → ZMod 2) ∈ Finset.univ.filter (· ∈ W) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.zero_mem⟩
  have herase_add : ((Finset.univ.filter (· ∈ W)).erase 0).card + 1 =
      2 ^ Module.finrank (ZMod 2) W := (Finset.card_erase_add_one h0_mem).trans hW_card
  have hle_pow : S.card + 1 ≤ 2 ^ Module.finrank (ZMod 2) W := by
    have hc := Finset.card_le_card himg_sub; omega
  have hd_le : Module.finrank (ZMod 2) W ≤ 3 := by simpa using W.finrank_le
  rcases (show Module.finrank (ZMod 2) W = 0 ∨ Module.finrank (ZMod 2) W = 1 ∨
      Module.finrank (ZMod 2) W = 2 ∨ Module.finrank (ZMod 2) W = 3 by omega) with
    hd | hd | hd | hd
  · rw [hd] at hle_pow ⊢; norm_num at hle_pow; simp [hle_pow]
  · rw [hd] at hle_pow ⊢; norm_num at hle_pow; omega
  · rw [hd] at hle_pow ⊢; norm_num at hle_pow; omega
  · rw [hd] at hle_pow ⊢; norm_num at hle_pow; omega

/-- For every tame `m × k` matrix `A` over `ZMod 2` with `2 * m + 2 ≤ k`, there exists `i : Fin k`
with `i.1 < k - 1` such that `extendTameF2Step A i ⟨k - 1, _⟩` is tame. -/
theorem exists_extendTameF2Step_isTame {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) (ZMod 2)} (htame : IsTame A) (hk : 2 * m + 2 ≤ k) :
    ∃ i : Fin k, i.1 < k - 1 ∧ IsTame (extendTameF2Step A i ⟨k - 1, by omega⟩) := by
  obtain ⟨i, hi_lt, hi_one⟩ := exists_extendTameOneStep_isTame htame hk
  let k_last : Fin k := ⟨k - 1, by omega⟩
  have hij : i ≠ k_last := fun h ↦ by have := congr_arg Fin.val h; dsimp [k_last] at this; omega
  let A' := extendTameOneStep A i k_last 1 1 1
  let A'' := extendTameF2Step A i k_last
  have htame' : IsTame A' := hi_one one_ne_zero one_ne_zero one_ne_zero
  have hA'_rank : A'.rank = m + 1 := htame'.rank_eq
  have hbound' := (isTame_iff_colRank_bound hA'_rank).mp htame'
  let rowEmb : Fin (m + 1) → Fin (m + 3) := Fin.castLE (by omega)
  let colEmb : Fin (k + 1) ↪ Fin (k + 5) := Fin.castLEEmb (by omega)
  have hrow_cast : ∀ r : Fin m, rowEmb r.castSucc = Fin.castAdd 3 r := fun _ ↦ Fin.ext rfl
  have hrow_last : rowEmb (Fin.last m) = Fin.natAdd m 0 := Fin.ext (Nat.add_zero m).symm
  have hcol_cast : ∀ c : Fin k, colEmb c.castSucc = Fin.castAdd 5 c := fun _ ↦ Fin.ext rfl
  have hcol_last : colEmb (Fin.last k) = Fin.natAdd k 0 := Fin.ext (Nat.add_zero k).symm
  have hsubA' : (A''.submatrix rowEmb id).submatrix id colEmb = A' := by
    ext r c
    refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r <;> refine Fin.lastCases ?_ (fun c₀ ↦ ?_) c <;>
      simp [A'', A', hrow_last, hrow_cast, hcol_last, hcol_cast]
  let bot2 : Fin 2 → Fin (m + 3) := fun r ↦ Fin.natAdd m r.succ
  have hzero_last2 : ∀ (r : Fin (m + 1)), ∀ u ∈ ({Fin.natAdd k 3, Fin.natAdd k 4} : Finset _),
      A'' (rowEmb r) u = 0 := fun r u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu₄
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) r <;> simp [A'', hrow_last, hrow_cast]
    · rcases Finset.mem_singleton.mp hu₄ with rfl
      refine Fin.lastCases ?_ (fun _ ↦ ?_) r <;> simp [A'', hrow_last, hrow_cast]
  have hrk_last2 : 2 ≤ colRank (A''.submatrix bot2 id) {Fin.natAdd k 3, Fin.natAdd k 4} :=
    two_le_colRank_pair (A''.submatrix bot2 id) (Fin.natAdd k 3) (Fin.natAdd k 4)
      (by simp [A'', bot2]) (by simp [A'', bot2]) (by simp [A'', bot2]) (by simp [A'', bot2])
  have hA''_rank : A''.rank = m + 3 := by
    apply le_antisymm A''.rank_le_height
    have hcolA' : colRank (A''.submatrix rowEmb id) (Finset.univ.map colEmb) = m + 1 := by
      rw [← colRank_map_emb, hsubA', colRank_univ, hA'_rank]
    have hblock := colRank_ge_add_of_zero_block A'' bot2 rowEmb
      {Fin.natAdd k 3, Fin.natAdd k 4} (Finset.univ.map colEmb) hzero_last2
    have hle_rk := colRank_le_rank A'' ({Fin.natAdd k 3, Fin.natAdd k 4} ∪ Finset.univ.map colEmb)
    omega
  refine ⟨i, hi_lt, (isTame_iff_colRank_bound hA''_rank).mpr fun U hU_ne ↦ ?_⟩
  let f₇ : Fin 7 → Fin (k + 5) :=
    ![Fin.castAdd 5 i, Fin.castAdd 5 k_last,
      Fin.natAdd k 0, Fin.natAdd k 1, Fin.natAdd k 2, Fin.natAdd k 3, Fin.natAdd k 4]
  have hf₇_inj : Injective f₇ := fun a b hab ↦ by
    have hv := congr_arg Fin.val hab
    fin_cases a <;> fin_cases b <;> simp [f₇, k_last] at hv ⊢ <;> omega
  let S₇ : Finset (Fin (k + 5)) := Finset.univ.image f₇
  have hS₇_card : S₇.card = 7 := by
    rw [Finset.card_image_of_injective _ hf₇_inj, Finset.card_univ, Fintype.card_fin]
  let U₁ : Finset (Fin (k + 5)) := U \ S₇
  let U₂ : Finset (Fin (k + 5)) := U ∩ S₇
  have hU_union : U₁ ∪ U₂ = U := Finset.sdiff_union_inter U S₇
  have hU_card : U₁.card + U₂.card = U.card := Finset.card_sdiff_add_card_inter U S₇
  rcases le_or_gt U₂.card 6 with hU₂_le | hU₂_gt
  · have hU₁_lt_k : ∀ u ∈ U₁, u.1 < k ∧ u ≠ Fin.castAdd 5 i ∧ u ≠ Fin.castAdd 5 k_last := by
      intro u hu
      have hne_f₇ : ∀ t : Fin 7, u ≠ f₇ t := fun t heq ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, heq.symm⟩)
      refine ⟨?_, hne_f₇ 0, hne_f₇ 1⟩
      by_contra hge
      rcases (show u.1 - k = 0 ∨ u.1 - k = 1 ∨ u.1 - k = 2 ∨ u.1 - k = 3 ∨ u.1 - k = 4 by omega)
        with h0 | h1 | h2 | h3 | h4
      · exact hne_f₇ 2 (Fin.ext (by simp [f₇]; omega))
      · exact hne_f₇ 3 (Fin.ext (by simp [f₇]; omega))
      · exact hne_f₇ 4 (Fin.ext (by simp [f₇]; omega))
      · exact hne_f₇ 5 (Fin.ext (by simp [f₇]; omega))
      · exact hne_f₇ 6 (Fin.ext (by simp [f₇]; omega))
    let U₁' : Finset (Fin (k + 1)) := Finset.univ.filter fun c : Fin (k + 1) ↦ colEmb c ∈ U₁
    have hU₁'_map : U₁'.map colEmb = U₁ := by
      ext u; simp only [U₁', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hc, heq⟩ ↦ heq ▸ hc, fun hu ↦ ?_⟩
      have hlt := (hU₁_lt_k u hu).1
      exact ⟨⟨u.1, by omega⟩, by simpa [colEmb, Fin.ext_iff] using hu, Fin.ext rfl⟩
    have hU₁'_card : U₁'.card = U₁.card := by rw [← hU₁'_map, Finset.card_map]
    have hU₁'_ne : U₁' ≠ Finset.univ := fun heq ↦ by
      have hmem : Fin.last k ∈ U₁' := heq ▸ Finset.mem_univ _
      have hlt := (hU₁_lt_k (colEmb (Fin.last k)) (Finset.mem_filter.mp hmem).2).1
      simp [colEmb] at hlt
    have hb₁ := hbound' U₁' hU₁'_ne
    have hcol₁ : colRank (A''.submatrix rowEmb id) U₁ = colRank A' U₁' := by
      rw [← hU₁'_map, ← colRank_map_emb, hsubA']
    have hzero_bot3 : ∀ (t : Fin 3), ∀ u ∈ U₁, A'' (Fin.natAdd m t) u = 0 := fun t u hu ↦ by
      obtain ⟨hlt, hnei, hnek⟩ := hU₁_lt_k u hu
      let c : Fin k := ⟨u.1, hlt⟩
      have hu_eq : u = Fin.castAdd 5 c := Fin.ext rfl
      have hci : c ≠ i := fun h ↦ hnei (hu_eq.trans (congr_arg (Fin.castAdd 5) h))
      have hck : c ≠ k_last := fun h ↦ hnek (hu_eq.trans (congr_arg (Fin.castAdd 5) h))
      rw [hu_eq]; change extendTameF2Step A i k_last (Fin.natAdd m t) (Fin.castAdd 5 c) = 0
      rw [extendTameF2Step_natAdd_castAdd]; fin_cases t <;> simp [hci, hck]
    let vec₇ : Fin 7 → (Fin 3 → ZMod 2) :=
      ![![1, 1, 0], ![1, 0, 1], ![1, 1, 1], ![0, 1, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    have hvec₇_prop : (∀ r : Fin 7, vec₇ r ≠ 0) ∧ Injective vec₇ := by decide
    have hcol_f₇ : ∀ r : Fin 7, (fun t : Fin 3 ↦ A'' (Fin.natAdd m t) (f₇ r)) = vec₇ r := by
      intro r; ext t; fin_cases r <;> fin_cases t <;> simp [A'', f₇, vec₇, hij, hij.symm]
    have hU₂_ne0 : ∀ u ∈ U₂, (fun t : Fin 3 ↦ (A''.submatrix (Fin.natAdd m) id) t u) ≠ 0 := by
      intro u hu
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
      change (fun t : Fin 3 ↦ A'' (Fin.natAdd m t) (f₇ r)) ≠ 0
      rw [hcol_f₇ r]; exact hvec₇_prop.1 r
    have hU₂_inj : Set.InjOn (fun u ↦ fun t : Fin 3 ↦ (A''.submatrix (Fin.natAdd m) id) t u)
        (U₂ : Set (Fin (k + 5))) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₁).2
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₂).2
      change (fun t : Fin 3 ↦ A'' (Fin.natAdd m t) (f₇ r₁)) =
        (fun t : Fin 3 ↦ A'' (Fin.natAdd m t) (f₇ r₂)) at heq
      rw [hcol_f₇ r₁, hcol_f₇ r₂] at heq
      exact congr_arg f₇ (hvec₇_prop.2 heq)
    have hrk₂ := card_le_two_mul_colRank_zmod2_fin3 (A''.submatrix (Fin.natAdd m) id) U₂
      hU₂_le hU₂_ne0 hU₂_inj
    have hblock := colRank_ge_add_of_zero_block A'' rowEmb (Fin.natAdd m) U₁ U₂ hzero_bot3
    rw [hU_union, hcol₁] at hblock
    omega
  · have hU₂_le7 : U₂.card ≤ 7 := hS₇_card ▸ Finset.card_le_card Finset.inter_subset_right
    have hU₂_eq : U₂ = S₇ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hS₇_sub : S₇ ⊆ U := hU₂_eq ▸ Finset.inter_subset_left
    have hmem_nat : ∀ s : Fin 5, Fin.natAdd k s ∈ U := fun s ↦ by
      fin_cases s
      · exact hS₇_sub (Finset.mem_image_of_mem f₇ (Finset.mem_univ 2))
      · exact hS₇_sub (Finset.mem_image_of_mem f₇ (Finset.mem_univ 3))
      · exact hS₇_sub (Finset.mem_image_of_mem f₇ (Finset.mem_univ 4))
      · exact hS₇_sub (Finset.mem_image_of_mem f₇ (Finset.mem_univ 5))
      · exact hS₇_sub (Finset.mem_image_of_mem f₇ (Finset.mem_univ 6))
    let W₁ : Finset (Fin (k + 1)) := Finset.univ.filter fun c : Fin (k + 1) ↦ colEmb c ∈ U
    let tail4 : Finset (Fin (k + 5)) := Finset.univ.filter fun u : Fin (k + 5) ↦ k + 1 ≤ u.1
    have htail4_card : tail4.card = 4 :=
      (card_filter_val_ge (k + 5) (k + 1)).trans (by omega)
    have hW₁_tail_disj : Disjoint (W₁.map colEmb) tail4 := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hu₁
      have hge := (Finset.mem_filter.mp hu₂).2
      have hlt : (colEmb c).1 < k + 1 := c.2
      omega
    have hW₁_tail_union : W₁.map colEmb ∪ tail4 = U := by
      ext u; simp only [Finset.mem_union]
      by_cases hlt : u.1 < k + 1
      · have hnot : u ∉ tail4 := fun ht ↦ by have := (Finset.mem_filter.mp ht).2; omega
        rw [or_iff_left hnot]
        simp only [W₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hc, heq⟩ ↦ heq ▸ hc,
          fun hu ↦ ⟨⟨u.1, hlt⟩, by simpa [colEmb, Fin.ext_iff] using hu, Fin.ext rfl⟩⟩
      · have hmem_t : u ∈ tail4 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
        have hu_nat : u = Fin.natAdd k ⟨u.1 - k, by omega⟩ := Fin.ext (by simp; omega)
        exact ⟨fun _ ↦ hu_nat ▸ hmem_nat _, fun _ ↦ Or.inr hmem_t⟩
    have hU_card_W₁ : U.card = W₁.card + 4 := by
      rw [← hW₁_tail_union, Finset.card_union_of_disjoint hW₁_tail_disj, Finset.card_map,
        htail4_card]
    have hW₁_ne : W₁ ≠ Finset.univ := fun heq ↦ hU_ne <| Finset.eq_univ_iff_forall.mpr fun u ↦ by
      rw [← hW₁_tail_union, Finset.mem_union]
      by_cases hlt : u.1 < k + 1
      · exact Or.inl (Finset.mem_map.mpr ⟨⟨u.1, hlt⟩, heq ▸ Finset.mem_univ _, Fin.ext rfl⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩)
    have hbW₁ := hbound' W₁ hW₁_ne
    have hcolW₁ : colRank (A''.submatrix rowEmb id) (W₁.map colEmb) = colRank A' W₁ := by
      rw [← colRank_map_emb, hsubA']
    have hblock := colRank_ge_add_of_zero_block A'' bot2 rowEmb
      {Fin.natAdd k 3, Fin.natAdd k 4} (W₁.map colEmb) hzero_last2
    have hsub_U : {Fin.natAdd k 3, Fin.natAdd k 4} ∪ W₁.map colEmb ⊆ U := by
      refine Finset.union_subset ?_ (hW₁_tail_union ▸ Finset.subset_union_left)
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu₄
      · exact hmem_nat 3
      · rcases Finset.mem_singleton.mp hu₄ with rfl; exact hmem_nat 4
    have hmono := colRank_mono A'' hsub_U
    rw [hcolW₁] at hblock
    omega

private lemma affineRankTuple_eq_finrank_span_range {F ι : Type*} [Field F] [Fintype ι] {n : ℕ}
    (x : ι → (Fin n → F)) :
    affineRankTuple x =
      Module.finrank F (Submodule.span F (Set.range fun j : ι ↦ (x j, (1 : F)))) := by
  classical
  rw [affineRankTuple_eq_affineRank_image, Finset.affineRank_def]
  have hset : (fun v : Fin n → F ↦ (v, (1 : F))) '' ((Finset.univ.image x : Finset _) : Set _) =
      Set.range fun j : ι ↦ (x j, (1 : F)) := by ext p; simp [eq_comm]
  rw [hset]

private lemma affineRankTuple_le_castLE_add {F : Type*} [Field F] {k₁ k₂ n : ℕ}
    (hk : k₁ ≤ k₂) (x : Fin k₂ → (Fin n → F)) :
    affineRankTuple x ≤ affineRankTuple (fun j : Fin k₁ ↦ x (Fin.castLE hk j)) + (k₂ - k₁) := by
  rw [affineRankTuple_eq_finrank_span_range, affineRankTuple_eq_finrank_span_range]
  let S₁ : Submodule F ((Fin n → F) × F) :=
    Submodule.span F (Set.range fun j : Fin k₁ ↦ (x (Fin.castLE hk j), (1 : F)))
  let S₂ : Submodule F ((Fin n → F) × F) :=
    Submodule.span F (Set.range fun t : Fin (k₂ - k₁) ↦ (x ⟨k₁ + t.1, by omega⟩, (1 : F)))
  have hle : Submodule.span F (Set.range fun j : Fin k₂ ↦ (x j, (1 : F))) ≤ S₁ ⊔ S₂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.1 < k₁
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
    · have hj_eq : (⟨k₁ + (j.1 - k₁), by omega⟩ : Fin k₂) = j := Fin.ext (by dsimp; omega)
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j.1 - k₁, by omega⟩, by simp [hj_eq]⟩)
  have hmono := Submodule.finrank_mono hle
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  have hS₂_le : Module.finrank F S₂ ≤ k₂ - k₁ := by
    simpa [S₂, Set.finrank] using finrank_range_le_card (R := F)
      (fun t : Fin (k₂ - k₁) ↦ (x ⟨k₁ + t.1, by omega⟩, (1 : F)))
  change _ ≤ Module.finrank F S₁ + (k₂ - k₁)
  omega

private lemma affineRankTuple_le_castLE_of_annBal_pivots {F : Type*} [Field F] {k₁ k₂ n : ℕ}
    (hk : k₁ ≤ k₂) (x : Fin k₂ → (Fin n → F))
    (hpiv : ∀ t : Fin k₂, k₁ ≤ t.1 → ∃ μ ∈ annBal x, μ t ≠ 0 ∧
      ∀ s : Fin k₂, k₁ ≤ s.1 → s ≠ t → μ s = 0) :
    affineRankTuple x ≤ affineRankTuple (fun j : Fin k₁ ↦ x (Fin.castLE hk j)) := by
  rw [affineRankTuple_eq_finrank_span_range, affineRankTuple_eq_finrank_span_range]
  let S₁ : Submodule F ((Fin n → F) × F) :=
    Submodule.span F (Set.range fun j : Fin k₁ ↦ (x (Fin.castLE hk j), (1 : F)))
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨t, rfl⟩
  by_cases ht : t.1 < k₁
  · exact Submodule.subset_span ⟨⟨t.1, ht⟩, rfl⟩
  · obtain ⟨μ, hμ_ann, hμt, hμ0⟩ := hpiv t (Nat.le_of_not_lt ht)
    obtain ⟨hvec, hsum⟩ := mem_annBal_iff.mp hμ_ann
    have hprod_sum : ∑ s : Fin k₂, μ s • (x s, (1 : F)) = 0 :=
      Prod.ext (by simpa [Prod.fst_sum] using hvec) (by simpa [Prod.snd_sum] using hsum)
    have hsplit := (Finset.add_sum_erase Finset.univ (fun s ↦ μ s • (x s, (1 : F)))
      (Finset.mem_univ t)).trans hprod_sum
    have herase_mem : (∑ s ∈ Finset.univ.erase t, μ s • (x s, (1 : F))) ∈ S₁ := by
      refine Submodule.sum_mem S₁ fun s hs ↦ ?_
      by_cases hs_lt : s.1 < k₁
      · exact S₁.smul_mem (μ s) (Submodule.subset_span ⟨⟨s.1, hs_lt⟩, rfl⟩)
      · rw [hμ0 s (Nat.le_of_not_lt hs_lt) (Finset.mem_erase.mp hs).1, zero_smul]
        exact S₁.zero_mem
    have hsmul_mem : μ t • (x t, (1 : F)) ∈ S₁ :=
      (eq_neg_of_add_eq_zero_left hsplit) ▸ S₁.neg_mem herase_mem
    simpa [smul_smul, inv_mul_cancel₀ hμt] using S₁.smul_mem (μ t)⁻¹ hsmul_mem

private lemma exists_three_nonzero_sum_zero_or_ringEquiv_zmod2 (F : Type*) [Field F] :
    (∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ α + β + γ = 0) ∨ Nonempty (F ≃+* ZMod 2) := by
  classical
  by_cases hall : ∀ a : F, a = 0 ∨ a = 1
  · right
    have h11 : (1 : F) + 1 = 0 :=
      (hall (1 + 1)).resolve_right fun h1 ↦ one_ne_zero (add_eq_right.mp h1)
    have hzmod : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    refine ⟨{
      toFun := fun a ↦ if a = 0 then 0 else 1
      invFun := fun b ↦ if b = 0 then 0 else 1
      left_inv := fun a ↦ by rcases hall a with rfl | rfl <;> simp
      right_inv := fun b ↦ by rcases hzmod b with rfl | rfl <;> simp
      map_mul' := fun a b ↦ by
        rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;> simp
      map_add' := fun a b ↦ by
        rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
        · simp
        · simp
        · simp
        · simp only [one_ne_zero, ↓reduceIte, h11]; exact (ZMod.natCast_self 2).symm }⟩
  · left
    push Not at hall
    obtain ⟨a, ha0, ha1⟩ := hall
    exact ⟨1, a - 1, -a, one_ne_zero, sub_ne_zero.mpr ha1, neg_ne_zero.mpr ha0, by ring⟩

private lemma hasUpperRightZeroBlock_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ ≃+* F₂) {m k : ℕ} {M : Matrix (Fin m) (Fin k) F₁}
    (hM : HasUpperRightZeroBlock M) : HasUpperRightZeroBlock (M.map f) := by
  rcases hM with ⟨P, σ, m', k', hP, hm'1, hm'm, hk'2m', hk'k, hzero⟩
  have hdet : (P.map f).det = f P.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (f : F₁ →+* F₂) P).symm
  have hP_unit : IsUnit (P.map f).det := by
    rw [hdet, isUnit_iff_ne_zero, map_ne_zero]; exact isUnit_iff_ne_zero.mp hP
  refine ⟨P.map f, σ, m', k', hP_unit, hm'1, hm'm, hk'2m', hk'k, fun r c hr hc ↦ ?_⟩
  have hmul : (P.map f * M.map f) r (σ c) = f ((P * M) r (σ c)) := by
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmul, hzero r c hr hc, map_zero]

private lemma isTame_map_ringEquiv_iff {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {m k : ℕ} (A : Matrix (Fin m) (Fin k) F₁) :
    IsTame (A.map e) ↔ IsTame A := by
  have hid : (A.map e).map e.symm = A := by ext r c; exact e.symm_apply_apply (A r c)
  simp only [isTame_iff]
  exact not_congr ⟨fun h ↦ hid ▸ hasUpperRightZeroBlock_map_ringEquiv e.symm h,
    hasUpperRightZeroBlock_map_ringEquiv e⟩

private lemma isRowBalanced_map_ringEquiv_iff {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {m k : ℕ} (A : Matrix (Fin m) (Fin k) F₁) :
    IsRowBalanced (A.map e) ↔ IsRowBalanced A := by
  simp only [isRowBalanced_iff]
  refine forall_congr' fun i ↦ ?_
  have hsum : (∑ j : Fin k, (A.map e) i j) = e (∑ j : Fin k, A i j) := by rw [map_sum]; rfl
  rw [hsum, map_eq_zero]

private lemma isSolution_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ ≃+* F₂) {m k n : ℕ} {M : Matrix (Fin m) (Fin k) F₁} {y : Fin k → (Fin n → F₁)}
    (hy : IsSolution M y) : IsSolution (M.map f) (fun j c ↦ f (y j c)) := by
  intro i; ext c
  have hi := congr_fun (hy i) c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  rw [← map_zero (f : F₁ →+* F₂), ← hi, map_sum]; simp [map_mul]

private lemma isGenericSolution_map_ringEquiv_iff {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {m k n : ℕ} (A : Matrix (Fin m) (Fin k) F₁)
    (x : Fin k → (Fin n → F₁)) :
    IsGenericSolution (A.map e) (fun j c ↦ e (x j c)) ↔ IsGenericSolution A x := by
  have hann : ∀ μ : Fin k → F₂,
      μ ∈ annBal (fun j c ↦ e (x j c)) ↔ (fun j ↦ e.symm (μ j)) ∈ annBal x := fun μ ↦ by
    simp only [mem_annBal_iff, funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    refine and_congr (forall_congr' fun c ↦ ?_) ?_
    · rw [← e.injective.eq_iff, map_zero, map_sum]; simp [map_mul]
    · rw [← e.injective.eq_iff, map_zero, map_sum]; simp
  have hrow : ∀ μ : Fin k → F₂,
      μ ∈ rowSpace (A.map e) ↔ (fun j ↦ e.symm (μ j)) ∈ rowSpace A := fun μ ↦ by
    simp only [mem_rowSpace_iff_exists_vecMul, funext_iff, Matrix.vecMul, dotProduct,
      Matrix.map_apply]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ e.symm (c i), fun j ↦ by rw [← hc j, map_sum]; simp [map_mul]⟩,
      fun ⟨c, hc⟩ ↦ ⟨fun i ↦ e (c i), fun j ↦ by
        have h := congr_arg e (hc j); rw [map_sum] at h; simpa [map_mul] using h⟩⟩
  rw [isGenericSolution_iff, isGenericSolution_iff]
  refine and_congr ⟨fun h ↦ ?_, isSolution_map_ringEquiv e⟩ ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hm := isSolution_map_ringEquiv e.symm h
    have hA : (A.map e).map e.symm = A := by ext r c; exact e.symm_apply_apply _
    have hx : (fun j c ↦ e.symm (e (x j c))) = x := by ext j c; exact e.symm_apply_apply _
    rwa [hA, hx] at hm
  · ext ν; have h := SetLike.ext_iff.mp heq (fun j ↦ e (ν j))
    rw [hann, hrow] at h; simpa [e.symm_apply_apply] using h
  · ext μ; rw [hann, hrow, heq]

private lemma exists_one_step_tame_extension {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (htame : IsTame A) (hbal : IsRowBalanced A)
    (hk : 2 * m + 2 ≤ k) :
    ∃ (m₁ k₁ : ℕ) (hm_le : m ≤ m₁) (hk_le : k ≤ k₁) (A₁ : Matrix (Fin m₁) (Fin k₁) F),
      2 * m₁ + 1 ≤ k₁ ∧ k₁ - (2 * m₁ + 1) = k - (2 * m + 2) ∧ IsTame A₁ ∧ IsRowBalanced A₁ ∧
      (∀ (r : Fin m) (c : Fin k), A₁ (Fin.castLE hm_le r) (Fin.castLE hk_le c) = A r c) ∧
      (∀ (r : Fin m) (c : Fin k₁), k ≤ c.1 → A₁ (Fin.castLE hm_le r) c = 0) ∧
      (∀ {n : ℕ} (x₁ : Fin k₁ → (Fin n → F)),
        IsGenericSolution A₁ x₁ →
          IsGenericSolution A (fun j : Fin k ↦ x₁ (Fin.castLE hk_le j))) := by
  have hrank : A.rank = m := htame.rank_eq
  rcases exists_three_nonzero_sum_zero_or_ringEquiv_zmod2 F with
    ⟨α, β, γ, hα, hβ, hγ, hsum⟩ | ⟨⟨e⟩⟩
  · obtain ⟨i, _, hi_ext⟩ := exists_extendTameOneStep_isTame htame hk
    let k_last : Fin k := ⟨k - 1, by omega⟩
    let A₁ := extendTameOneStep A i k_last α β γ
    have htame₁ : IsTame A₁ := hi_ext hα hβ hγ
    have hbal₁ : IsRowBalanced A₁ := isRowBalanced_extendTameOneStep hbal i k_last hsum
    refine ⟨m + 1, k + 1, Nat.le_succ m, Nat.le_succ k, A₁, by omega, by omega,
      htame₁, hbal₁, fun r c ↦ extendTameOneStep_castSucc_castSucc A i k_last α β γ r c,
      fun r c hc ↦ ?_, fun {n} x₁ hx₁ ↦ ?_⟩
    · have hc_eq : c = Fin.last k := Fin.ext (by have := c.2; rw [Fin.val_last]; omega)
      rw [hc_eq]; exact extendTameOneStep_castSucc_last A i k_last α β γ r
    · let x : Fin k → (Fin n → F) := fun j ↦ x₁ (Fin.castLE (Nat.le_succ k) j)
      have hsol : IsSolution A x := fun r ↦ by
        have hr := hx₁.1 r.castSucc
        rw [Fin.sum_univ_castSucc] at hr
        have h0 : A₁ r.castSucc (Fin.last k) = 0 :=
          extendTameOneStep_castSucc_last A i k_last α β γ r
        rw [h0, zero_smul, add_zero] at hr
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hr
        have h1 : Fin.castLE (Nat.le_succ k) j = j.castSucc := Fin.ext rfl
        have h2 : A₁ r.castSucc j.castSucc = A r j :=
          extendTameOneStep_castSucc_castSucc A i k_last α β γ r j
        rw [← h2]; exact congr_arg (A₁ r.castSucc j.castSucc • ·) (congr_arg x₁ h1)
      have harank₁ : affineRankTuple x₁ = k - m := by
        have h := (affineRankTuple_eq_sub_iff_isGenericSolution hbal₁ htame₁.rank_eq hx₁.1).mpr hx₁
        omega
      have harank_le_x := affineRankTuple_le_sub_of_isSolution hbal hrank hsol
      have harank_ge_x : affineRankTuple x₁ ≤ affineRankTuple x :=
        affineRankTuple_le_castLE_of_annBal_pivots (Nat.le_succ k) x₁ fun t ht ↦ by
          have ht_eq : t = Fin.last k := Fin.ext (by have := t.2; rw [Fin.val_last]; omega)
          refine ⟨A₁ (Fin.last m), ⟨hx₁.1 (Fin.last m), hbal₁ (Fin.last m)⟩,
            by simpa [A₁, ht_eq] using hγ, fun s hs hst ↦ ?_⟩
          have hs_eq : s = Fin.last k := Fin.ext (by have := s.2; rw [Fin.val_last]; omega)
          exact (hst (hs_eq.trans ht_eq.symm)).elim
      exact (affineRankTuple_eq_sub_iff_isGenericSolution hbal hrank hsol).mp (by omega)
  · let A₀ : Matrix (Fin m) (Fin k) (ZMod 2) := A.map e
    have htame₀ : IsTame A₀ := (isTame_map_ringEquiv_iff e A).mpr htame
    have hbal₀ : IsRowBalanced A₀ := (isRowBalanced_map_ringEquiv_iff e A).mpr hbal
    have hrank₀ : A₀.rank = m := htame₀.rank_eq
    obtain ⟨i, _, htame₂⟩ := exists_extendTameF2Step_isTame htame₀ hk
    let k_last : Fin k := ⟨k - 1, by omega⟩
    let B₂ := extendTameF2Step A₀ i k_last
    have hbal₂ : IsRowBalanced B₂ := isRowBalanced_extendTameF2Step hbal₀ i k_last
    let A₁ : Matrix (Fin (m + 3)) (Fin (k + 5)) F := B₂.map e.symm
    have htame₁ : IsTame A₁ := (isTame_map_ringEquiv_iff e.symm B₂).mpr htame₂
    have hbal₁ : IsRowBalanced A₁ := (isRowBalanced_map_ringEquiv_iff e.symm B₂).mpr hbal₂
    have hm_le : m ≤ m + 3 := by omega
    have hk_le : k ≤ k + 5 := by omega
    refine ⟨m + 3, k + 5, hm_le, hk_le, A₁, by omega, by omega, htame₁, hbal₁,
      fun r c ↦ ?_, fun r c hc ↦ ?_, fun {n} x₁ hx₁ ↦ ?_⟩
    · have hr : Fin.castLE hm_le r = Fin.castAdd 3 r := Fin.ext rfl
      have hc' : Fin.castLE hk_le c = Fin.castAdd 5 c := Fin.ext rfl
      simp [A₁, B₂, A₀, hr, hc', e.symm_apply_apply]
    · have hr : Fin.castLE hm_le r = Fin.castAdd 3 r := Fin.ext rfl
      have hc' : c = Fin.natAdd k ⟨c.1 - k, by have := c.2; omega⟩ := Fin.ext (by simp; omega)
      rw [hr, hc']
      change e.symm (extendTameF2Step A₀ i k_last (Fin.castAdd 3 r) (Fin.natAdd k _)) = 0
      rw [extendTameF2Step_castAdd_natAdd, map_zero]
    · let y₂ : Fin (k + 5) → (Fin n → ZMod 2) := fun j c ↦ e (x₁ j c)
      have hgen₂ : IsGenericSolution B₂ y₂ := by
        have hmap : B₂ = A₁.map e := by ext r c; simp [A₁, e.apply_symm_apply]
        exact hmap ▸ (isGenericSolution_map_ringEquiv_iff e A₁ x₁).mpr hx₁
      let y : Fin k → (Fin n → ZMod 2) := fun j ↦ y₂ (Fin.castLE hk_le j)
      have hsol_y : IsSolution A₀ y := fun r ↦ by
        have hr := hgen₂.1 (Fin.castAdd 3 r)
        rw [Fin.sum_univ_add] at hr
        have h0 : (∑ s : Fin 5, B₂ (Fin.castAdd 3 r) (Fin.natAdd k s) • y₂ (Fin.natAdd k s)) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by
            change extendTameF2Step A₀ i k_last (Fin.castAdd 3 r) (Fin.natAdd k s) • _ = 0
            rw [extendTameF2Step_castAdd_natAdd, zero_smul]
        rw [h0, add_zero] at hr
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hr
        have h1 : Fin.castLE hk_le j = Fin.castAdd 5 j := Fin.ext rfl
        have h2 : B₂ (Fin.castAdd 3 r) (Fin.castAdd 5 j) = A₀ r j :=
          extendTameF2Step_castAdd_castAdd A₀ i k_last r j
        rw [← h2]; exact congr_arg (B₂ (Fin.castAdd 3 r) (Fin.castAdd 5 j) • ·) (congr_arg y₂ h1)
      have harank₂ : affineRankTuple y₂ = k - m + 2 := by
        have h := (affineRankTuple_eq_sub_iff_isGenericSolution hbal₂ htame₂.rank_eq hgen₂.1).mpr
          hgen₂
        omega
      have hk2_le : k + 2 ≤ k + 5 := by omega
      let y_mid : Fin (k + 2) → (Fin n → ZMod 2) := fun j ↦ y₂ (Fin.castLE hk2_le j)
      have harank_y₂_le_mid : affineRankTuple y₂ ≤ affineRankTuple y_mid :=
        affineRankTuple_le_castLE_of_annBal_pivots hk2_le y₂ fun t ht ↦ by
          have := t.2
          have hpiv_row : ∀ (r₀ : Fin 3) (s₀ : Fin 5), t = Fin.natAdd k s₀ →
              B₂ (Fin.natAdd m r₀) (Fin.natAdd k s₀) = 1 →
              (∀ s : Fin 5, 2 ≤ s.1 → s ≠ s₀ → B₂ (Fin.natAdd m r₀) (Fin.natAdd k s) = 0) →
              ∃ μ ∈ annBal y₂, μ t ≠ 0 ∧ ∀ s : Fin (k + 5), k + 2 ≤ s.1 → s ≠ t → μ s = 0 := by
            rintro r₀ s₀ rfl hval h0s
            refine ⟨B₂ (Fin.natAdd m r₀), ⟨hgen₂.1 _, hbal₂ _⟩,
              by rw [hval]; decide, fun s hs hst ↦ ?_⟩
            have hs_eq : s = Fin.natAdd k ⟨s.1 - k, by have := s.2; omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hs_eq]
            exact h0s _ (by dsimp; omega) fun heq ↦ hst (hs_eq.trans (congr_arg _ heq))
          rcases (show t.1 = k + 2 ∨ t.1 = k + 3 ∨ t.1 = k + 4 by omega) with ht2 | ht3 | ht4
          · exact hpiv_row 0 2 (Fin.ext (by simp [ht2])) (by simp [B₂])
              fun s hs hne ↦ by fin_cases s <;> simp [B₂] at hs hne ⊢
          · exact hpiv_row 1 3 (Fin.ext (by simp [ht3])) (by simp [B₂])
              fun s hs hne ↦ by fin_cases s <;> simp [B₂] at hs hne ⊢
          · exact hpiv_row 2 4 (Fin.ext (by simp [ht4])) (by simp [B₂])
              fun s hs hne ↦ by fin_cases s <;> simp [B₂] at hs hne ⊢
      have hk_mid : k ≤ k + 2 := by omega
      have harank_mid_le_y : affineRankTuple y_mid ≤ affineRankTuple y + 2 := by
        simpa [y_mid, y] using affineRankTuple_le_castLE_add hk_mid y_mid
      have harank_y_le := affineRankTuple_le_sub_of_isSolution hbal₀ hrank₀ hsol_y
      have hgen_y : IsGenericSolution A₀ y :=
        (affineRankTuple_eq_sub_iff_isGenericSolution hbal₀ hrank₀ hsol_y).mp (by omega)
      exact (isGenericSolution_map_ringEquiv_iff e A
        (fun j : Fin k ↦ x₁ (Fin.castLE hk_le j))).mp hgen_y

private lemma exists_tame_extension_oddCols_aux {F : Type*} [Field F] :
    ∀ (d m k : ℕ) (A : Matrix (Fin m) (Fin k) F),
      IsTame A → IsRowBalanced A → 2 * m + 1 ≤ k → k - (2 * m + 1) = d →
      ∃ (m' : ℕ) (hm_le : m ≤ m') (hk_le : k ≤ 2 * m' + 1)
        (A' : Matrix (Fin m') (Fin (2 * m' + 1)) F),
        IsTame A' ∧ IsRowBalanced A' ∧
        (∀ (r : Fin m) (c : Fin k), A' (Fin.castLE hm_le r) (Fin.castLE hk_le c) = A r c) ∧
        (∀ (r : Fin m) (c : Fin (2 * m' + 1)), k ≤ c.1 → A' (Fin.castLE hm_le r) c = 0) ∧
        (∀ {n : ℕ} (x' : Fin (2 * m' + 1) → (Fin n → F)),
          IsGenericSolution A' x' →
            IsGenericSolution A (fun j : Fin k ↦ x' (Fin.castLE hk_le j)))
  | 0, m, k, A, htame, hbal, hk, hd => by
    obtain rfl : k = 2 * m + 1 := by omega
    exact ⟨m, le_rfl, le_rfl, A, htame, hbal, fun _ _ ↦ rfl,
      fun _ c hc ↦ absurd c.2 (by omega), fun _ hx' ↦ hx'⟩
  | d + 1, m, k, A, htame, hbal, hk, hd => by
    obtain ⟨m₁, k₁, hm₁, hk₁, A₁, hk₁_lb, hk₁_diff, htame₁, hbal₁, hblk₁, hzero₁, hgen₁⟩ :=
      exists_one_step_tame_extension htame hbal (by omega)
    obtain ⟨m', hm', hk', A', htame', hbal', hblk', hzero', hgen'⟩ :=
      exists_tame_extension_oddCols_aux d m₁ k₁ A₁ htame₁ hbal₁ hk₁_lb (by omega)
    refine ⟨m', hm₁.trans hm', hk₁.trans hk', A', htame', hbal',
      fun r c ↦ (hblk' (Fin.castLE hm₁ r) (Fin.castLE hk₁ c)).trans (hblk₁ r c),
      fun r c hc ↦ ?_, fun {n} x' hx' ↦ hgen₁ _ (hgen' x' hx')⟩
    by_cases hc₁ : c.1 < k₁
    · exact (congr_arg (A' _) (Fin.ext rfl : c = Fin.castLE hk' ⟨c.1, hc₁⟩)).trans
        ((hblk' (Fin.castLE hm₁ r) ⟨c.1, hc₁⟩).trans (hzero₁ r ⟨c.1, hc₁⟩ hc))
    · exact hzero' (Fin.castLE hm₁ r) c (Nat.le_of_not_lt hc₁)

/-- Every tame, row-balanced `m × k` matrix `A` over a field `F` with `2 * m + 1 < k` extends
(with `A` in the top-left `m × k` block and `0` in the remaining top-right entries) to a tame,
row-balanced `m' × (2 * m' + 1)` matrix `A'` whose generic solutions restrict on the first `k`
coordinates to generic solutions of `A`. -/
theorem exists_tame_extension_oddCols {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (htame : IsTame A) (hbal : IsRowBalanced A)
    (hk : 2 * m + 1 < k) :
    ∃ (m' : ℕ) (hm_le : m ≤ m') (hk_le : k ≤ 2 * m' + 1)
      (A' : Matrix (Fin m') (Fin (2 * m' + 1)) F),
      IsTame A' ∧ IsRowBalanced A' ∧
      (∀ (r : Fin m) (c : Fin k), A' (Fin.castLE hm_le r) (Fin.castLE hk_le c) = A r c) ∧
      (∀ (r : Fin m) (c : Fin (2 * m' + 1)), k ≤ c.1 → A' (Fin.castLE hm_le r) c = 0) ∧
      (∀ {n : ℕ} (x' : Fin (2 * m' + 1) → (Fin n → F)),
        IsGenericSolution A' x' →
          IsGenericSolution A (fun j : Fin k ↦ x' (Fin.castLE hk_le j))) :=
  exists_tame_extension_oddCols_aux (k - (2 * m + 1)) m k A htame hbal (Nat.le_of_lt hk) rfl

/-- If every generic solution of `A'` pulls back along `emb : Fin k → Fin k'` to a generic solution
of `A`, then temperateness of `A'` over a finite field implies temperateness of `A`. -/
theorem isTemperate_of_tame_extension {F : Type*} [Field F] [Fintype F]
    {m k m' k' : ℕ} {A : Matrix (Fin m) (Fin k) F} {A' : Matrix (Fin m') (Fin k') F}
    {emb : Fin k → Fin k'}
    (hgen : ∀ {n : ℕ} (x' : Fin k' → (Fin n → F)),
      IsGenericSolution A' x' → IsGenericSolution A (fun j : Fin k ↦ x' (emb j)))
    (htemp : IsTemperate A') :
    IsTemperate A := by
  obtain ⟨δ, hδ, C, hC, n₀, hbound⟩ := htemp
  exact ⟨δ, hδ, C, hC, n₀, fun n hn S hno ↦ hbound n hn S fun ⟨x', hx'S, hx'gen⟩ ↦
    hno ⟨fun j ↦ x' (emb j), fun j ↦ hx'S (emb j), hgen x' hx'gen⟩⟩

end Papers.arxiv_2112_12620

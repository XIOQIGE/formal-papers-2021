module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gubkin, "On unique tensor rank
   decomposition of 3-tensors", arXiv:2112.13793, https://arxiv.org/abs/2112.13793. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13793.Defs

import Papers.arxiv_2112_13793.HyperplaneLemma
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Mode-`0` Alignment, Basis Coordinates, and Projector Span Equality (`arXiv:2112.13793`)

This module formalizes the first half of Gubkin's Section 2 proof
(`main.tex`, `arXiv:2112.13793v1`, lines 269–350):

1. **Step 1 (`(♡)`, mode-`0` alignment via the hyperplane lemma)**: under `IsConditionW`, any
   decomposition of `∑ a, ⨂ₜ[K] j, x a j` into `r ≤ n` pure tensors in the punctured Segre cone
   has `r = n` and, after permutation and Segre rescaling, agrees with `x` in mode `0`.
2. **Projector span-equality and linear-independence lemma**: for equal binary tensor sums
   `∑ i ∈ S, c i • (v₁ i ⊗ₜ v₂ i) = ∑ i ∈ S, c i • (u₁ i ⊗ₜ u₂ i)` with `c i ≠ 0` and linearly
   independent `u₁, u₂` on `S`, constructing the rank-drop projector `P = id - ψ ⊗ u₁ k` proves
   `span (u₁ '' S) = span (v₁ '' S)` and linear independence of `v₁` on `S`.
3. **Mode-`0` basis coordinates and support sets `J_j`**: extracting a maximal linearly
   independent subset `B ⊆ Fin n`, coordinate matrix `α`, ambient dual coordinate functionals `η`,
   and support finsets `mode0Support B α j` satisfying `|J_j ∪ J_k| ≤ n - |B| + 2`.

## Main declarations

- `Papers.arxiv_2112_13793.exists_aligned_decomp_of_isConditionW`: Step 1 (`(♡)`) mode-`0`
  alignment via `exists_perm_smul_of_dual_support_le`.
- `Papers.arxiv_2112_13793.span_eq_and_linearIndepOn_of_sum_tmul_eq`: projector span-equality
  and linear-independence lemma for equal-rank binary tensor sums.
- `Papers.arxiv_2112_13793.exists_mode0_basis_decomp`,
  `Papers.arxiv_2112_13793.mode0Support`, `Papers.arxiv_2112_13793.mode0Support_def`,
  `Papers.arxiv_2112_13793.mem_mode0Support`, `Papers.arxiv_2112_13793.mem_mode0Support_iff`,
  `Papers.arxiv_2112_13793.card_mode0Support_union_le`: mode-`0` basis extraction, dual
  coordinate functionals, and support sets `J_j`.

## Source correspondence

From `main.tex` (`arXiv:2112.13793v1`):
- Section 2, Step 1 `(♡)`, contraction identity (eq. (2)), and hyperplane condition (eq. (3))
  (lines 269–323): `exists_aligned_decomp_of_isConditionW`.
- Section 2, mode-`0` basis `B`, tensors `T_j`, supports `J_j`, and projector `P` argument
  (lines 323–350): `exists_mode0_basis_decomp`, `mode0Support`, `card_mode0Support_union_le`,
  `span_eq_and_linearIndepOn_of_sum_tmul_eq`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13793

open PiTensorProduct

section ProjectorAndBasis

private lemma exists_dual_eq_zero_and_one {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {U : Submodule K W} {w : W} (hw : w ∉ U) :
    ∃ ψ : Module.Dual K W, (∀ u ∈ U, ψ u = 0) ∧ ψ w = 1 := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K
    ((Submodule.Quotient.mk_eq_zero U).not.mpr hw)
  exact ⟨g.comp U.mkQ, fun u hu ↦ by simp [(Submodule.Quotient.mk_eq_zero U).mpr hu],
    by simpa using hg⟩

private lemma linearIndepOn_iff_finrank_span_finset {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} (u : Fin n → W) (S : Finset (Fin n)) :
    LinearIndepOn K u (S : Set (Fin n)) ↔
      Module.finrank K (Submodule.span K (u '' (S : Set (Fin n)))) = S.card := by
  rw [Set.image_eq_range, LinearIndepOn, linearIndependent_iff_card_eq_finrank_span]
  simp [Set.finrank, eq_comm]

private lemma finrank_span_image_le_finset_card {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} (u : Fin n → W) (S : Finset (Fin n)) :
    Module.finrank K (Submodule.span K (u '' (S : Set (Fin n)))) ≤ S.card := by
  classical
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

private lemma tmulRank_sum_finset_le_card {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂] {n : ℕ}
    (S : Finset (Fin n)) (c : Fin n → K) (u : Fin n → M₁) (v : Fin n → M₂) :
    TensorProduct.tmulRank K M₁ M₂ (∑ i ∈ S, c i • (u i ⊗ₜ[K] v i)) ≤ S.card := by
  classical
  let c' : Fin n → K := fun i ↦ if i ∈ S then c i else 0
  have hsum : ∑ i ∈ S, c i • (u i ⊗ₜ[K] v i) = ∑ i : Fin n, c' i • (u i ⊗ₜ[K] v i) := by
    calc ∑ i ∈ S, c i • (u i ⊗ₜ[K] v i)
        = ∑ i ∈ S, c' i • (u i ⊗ₜ[K] v i) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [c', hi]
      _ = ∑ i : Fin n, c' i • (u i ⊗ₜ[K] v i) :=
          Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [c', hi]
  have hc'_le : {i : Fin n | c' i ≠ 0}.ncard ≤ S.card := by
    have hsub : {i : Fin n | c' i ≠ 0} ⊆ (S : Set (Fin n)) := fun i hi ↦ by
      by_contra hiS
      have hc0 : c' i = 0 := by
        simp only [c', ite_eq_right_iff]
        exact fun h ↦ absurd h hiS
      exact hi hc0
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet S)).trans_eq (Set.ncard_coe_finset S)
  rw [hsum]
  exact (tmulRank_sum_le_ncard_support_coeff c' u v).trans hc'_le

/-- If `∑ i ∈ S, c i • (v₁ i ⊗ₜ[K] v₂ i) = ∑ i ∈ S, c i • (u₁ i ⊗ₜ[K] u₂ i)` with `c i ≠ 0` on
`S`, and both `u₁` and `u₂` are linearly independent on `S`, then `u₁ '' S` and `v₁ '' S` span the
same submodule and `v₁` is linearly independent on `S`. -/
theorem span_eq_and_linearIndepOn_of_sum_tmul_eq {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂] {n : ℕ}
    {S : Finset (Fin n)} {c : Fin n → K} (hc : ∀ i ∈ S, c i ≠ 0)
    {u₁ v₁ : Fin n → M₁} {u₂ v₂ : Fin n → M₂}
    (heq : ∑ i ∈ S, c i • (v₁ i ⊗ₜ[K] v₂ i) = ∑ i ∈ S, c i • (u₁ i ⊗ₜ[K] u₂ i))
    (hli1 : LinearIndepOn K u₁ (S : Set (Fin n)))
    (hli2 : LinearIndepOn K u₂ (S : Set (Fin n))) :
    Submodule.span K (u₁ '' (S : Set (Fin n))) = Submodule.span K (v₁ '' (S : Set (Fin n))) ∧
      LinearIndepOn K v₁ (S : Set (Fin n)) := by
  let T : M₁ ⊗[K] M₂ := ∑ i ∈ S, c i • (u₁ i ⊗ₜ[K] u₂ i)
  have hcard_le_rank : S.card ≤ TensorProduct.tmulRank K M₁ M₂ T := by
    obtain ⟨φ, hφ⟩ := hli1.linearIndependent.exists_dual_forall_apply_eq_ite
    let R_T := LinearMap.range (TensorProduct.dualEvalLeft K M₁ M₂ T)
    have hsub : Submodule.span K (u₂ '' (S : Set (Fin n))) ≤ R_T := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      have haS : a ∈ S := Finset.mem_coe.mp ha
      refine ⟨(c a)⁻¹ • φ ⟨a, ha⟩, ?_⟩
      simp only [T, map_smul, TensorProduct.dualEvalLeft_def, map_sum, TensorProduct.map_tmul,
        LinearMap.id_coe, id_eq, TensorProduct.lid_tmul]
      rw [← Finset.sum_coe_sort S (fun i ↦ (c i • (φ ⟨a, ha⟩ (u₁ i) • u₂ i)))]
      have hterm : ∀ i : S,
          c i.1 • (φ ⟨a, ha⟩ (u₁ i.1) • u₂ i.1) =
            if (⟨a, ha⟩ : S) = i then c a • u₂ a else 0 := fun i ↦ by
        have hi := hφ ⟨a, ha⟩ i
        by_cases hia : (⟨a, ha⟩ : S) = i
        · subst hia; simp [hi]
        · simp [hi, hia]
      simp_rw [hterm]
      simp [smul_smul, inv_mul_cancel₀ (hc a haS)]
    have hdim2 : Module.finrank K (Submodule.span K (u₂ '' (S : Set (Fin n)))) = S.card :=
      (linearIndepOn_iff_finrank_span_finset u₂ S).mp hli2
    have hfinR : FiniteDimensional K R_T := TensorProduct.finiteDimensional_range_dualEvalLeft T
    rw [TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft]
    exact hdim2 ▸ Submodule.finrank_mono hsub
  let W₁ : Submodule K M₁ := Submodule.span K (v₁ '' (S : Set (Fin n)))
  have hu₁_mem : ∀ k ∈ S, u₁ k ∈ W₁ := by
    intro k hkS
    by_contra hk_not
    obtain ⟨ψ, hψW, hψk⟩ := exists_dual_eq_zero_and_one hk_not
    let P : M₁ →ₗ[K] M₁ := LinearMap.id - LinearMap.smulRight ψ (u₁ k)
    have hPv : ∀ i ∈ S, P (v₁ i) = v₁ i := fun i hi ↦ by
      have h0 : ψ (v₁ i) = 0 := hψW (v₁ i) (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
      simp [P, h0]
    have hPk : P (u₁ k) = 0 := by simp [P, hψk]
    have hmap_lhs : TensorProduct.map P LinearMap.id T = T := by
      calc TensorProduct.map P LinearMap.id T
          = TensorProduct.map P LinearMap.id (∑ i ∈ S, c i • (v₁ i ⊗ₜ[K] v₂ i)) := by rw [heq]
        _ = ∑ i ∈ S, TensorProduct.map P LinearMap.id (c i • (v₁ i ⊗ₜ[K] v₂ i)) := map_sum _ _ _
        _ = ∑ i ∈ S, c i • (v₁ i ⊗ₜ[K] v₂ i) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [hPv i hi]
        _ = T := heq
    have hmap_rhs : TensorProduct.map P LinearMap.id T =
        ∑ i ∈ S.erase k, c i • (P (u₁ i) ⊗ₜ[K] u₂ i) := by
      change TensorProduct.map P LinearMap.id (∑ i ∈ S, c i • (u₁ i ⊗ₜ[K] u₂ i)) = _
      rw [map_sum, ← Finset.add_sum_erase S (fun i ↦ TensorProduct.map P LinearMap.id
        (c i • (u₁ i ⊗ₜ[K] u₂ i))) hkS]
      simp [hPk]
    have hrank_le : TensorProduct.tmulRank K M₁ M₂ T ≤ (S.erase k).card := by
      rw [← hmap_lhs, hmap_rhs]
      exact tmulRank_sum_finset_le_card (S.erase k) c (fun i ↦ P (u₁ i)) u₂
    rw [Finset.card_erase_of_mem hkS] at hrank_le
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨k, hkS⟩
    omega
  have hU_le_W : Submodule.span K (u₁ '' (S : Set (Fin n))) ≤ W₁ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hu₁_mem k (Finset.mem_coe.mp hk)
  have hfinW : FiniteDimensional K W₁ :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet S).image v₁)
  have hdimU : Module.finrank K (Submodule.span K (u₁ '' (S : Set (Fin n)))) = S.card :=
    (linearIndepOn_iff_finrank_span_finset u₁ S).mp hli1
  have hdimW_le : Module.finrank K W₁ ≤ S.card := finrank_span_image_le_finset_card v₁ S
  have hdim_eq : Module.finrank K W₁ = S.card :=
    le_antisymm hdimW_le (hdimU ▸ Submodule.finrank_mono hU_le_W)
  refine ⟨Submodule.eq_of_le_of_finrank_eq hU_le_W (hdimU.trans hdim_eq.symm), ?_⟩
  exact (linearIndepOn_iff_finrank_span_finset v₁ S).mpr hdim_eq

/-- Every finite family `u : Fin n → V₀` over a field `K` admits a basis index subset `B`, a
coordinate matrix `α : Fin n → Fin n → K` satisfying `u i = ∑ j ∈ B, α i j • u j` and Kronecker
delta values on `B × B`, and ambient dual functionals `η : Fin n → Module.Dual K V₀` extending the
basis coordinates `η j (u i) = α i j` for `j ∈ B`. -/
theorem exists_mode0_basis_decomp {K V₀ : Type*} [Field K] [AddCommGroup V₀] [Module K V₀]
    {n : ℕ} (u : Fin n → V₀) :
    ∃ (B : Finset (Fin n)) (α : Fin n → Fin n → K) (η : Fin n → Module.Dual K V₀),
      B.card = Module.finrank K (Submodule.span K (Set.range u)) ∧
      (∀ i, u i = ∑ j ∈ B, α i j • u j) ∧
      (∀ i ∈ B, ∀ j ∈ B, α i j = if i = j then 1 else 0) ∧
      (∀ j ∈ B, ∀ i, η j (u i) = α i j) := by
  classical
  let F : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S ↦ LinearIndepOn K u (S : Set (Fin n))
  have hmem0 : (∅ : Finset (Fin n)) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  obtain ⟨B, hBF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hmem0⟩
  have hB_li : LinearIndepOn K u (B : Set (Fin n)) := (Finset.mem_filter.mp hBF).2
  have hB_span : Submodule.span K (u '' (B : Set (Fin n))) = Submodule.span K (Set.range u) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range u _))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨b, rfl⟩
    by_contra hnot
    have hbB : b ∉ B := fun hb ↦ hnot (Submodule.subset_span ⟨b, Finset.mem_coe.mpr hb, rfl⟩)
    have hle := hmax (insert b B) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Finset.coe_insert]; exact hB_li.insert hnot⟩)
    rw [Finset.card_insert_of_notMem hbB] at hle
    omega
  have hB_card : B.card = Module.finrank K (Submodule.span K (Set.range u)) := by
    rw [← hB_span]
    exact ((linearIndepOn_iff_finrank_span_finset u B).mp hB_li).symm
  let S₀ : Submodule K V₀ := Submodule.span K (Set.range u)
  let b_vec_fun : B → S₀ := fun j ↦ ⟨u j.1, Submodule.subset_span ⟨j.1, rfl⟩⟩
  have hli_sub : LinearIndependent K b_vec_fun :=
    hB_li.linearIndependent.of_comp S₀.subtype
  have hspan_sub : ⊤ ≤ Submodule.span K (Set.range b_vec_fun) := by
    intro z _
    have hz : z.1 ∈ Submodule.span K (u '' (B : Set (Fin n))) := hB_span ▸ z.2
    have himg : u '' (B : Set (Fin n)) = S₀.subtype '' Set.range b_vec_fun := by
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨b_vec_fun ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
        exact ⟨j, hj, rfl⟩
    rw [himg, ← Submodule.map_span] at hz
    rcases hz with ⟨w, hw, hwy⟩
    exact Subtype.ext hwy ▸ hw
  let b_vec : Module.Basis B K S₀ := Module.Basis.mk hli_sub hspan_sub
  let α : Fin n → Fin n → K := fun i j ↦
    if hj : j ∈ B then b_vec.repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ ⟨j, hj⟩ else 0
  have hu_eq : ∀ i : Fin n, u i = ∑ j ∈ B, α i j • u j := fun i ↦ by
    have hsum := congrArg S₀.subtype
      (b_vec.sum_repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩)
    rw [map_sum] at hsum
    simp only [LinearMap.map_smul, Submodule.coe_subtype] at hsum
    rw [← Finset.sum_coe_sort B (fun j ↦ α i j • u j)]
    refine hsum.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [α, j.2, b_vec, b_vec_fun]
  have hα_diag : ∀ i ∈ B, ∀ j ∈ B, α i j = if i = j then 1 else 0 := fun i hi j hj ↦ by
    have hbi : (⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ : S₀) = b_vec ⟨i, hi⟩ := by
      simp [b_vec, b_vec_fun]
    simp only [α, hj, ↓reduceDIte, hbi, b_vec.repr_self_apply]
    exact if_congr (by simp [Subtype.ext_iff]) rfl rfl
  choose η_ext hη_ext using fun j : B ↦ LinearMap.exists_extend (b_vec.coord j)
  let η : Fin n → Module.Dual K V₀ := fun j ↦
    if hj : j ∈ B then η_ext ⟨j, hj⟩ else 0
  have hη_eq : ∀ j ∈ B, ∀ i : Fin n, η j (u i) = α i j := fun j hj i ↦ by
    have happ := LinearMap.congr_fun (hη_ext ⟨j, hj⟩) ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
    simpa [η, α, hj, Module.Basis.coord_apply] using happ
  exact ⟨B, α, η, hB_card, hu_eq, hα_diag, hη_eq⟩

/-- Support finset `J_j = {j} ∪ {i ∉ B | α i j ≠ 0}` associated to a mode-`0` basis index `j` and
coordinate matrix `α : Fin n → Fin n → K`. -/
noncomputable def mode0Support {K : Type*} [Zero K] {n : ℕ}
    (B : Finset (Fin n)) (α : Fin n → Fin n → K) (j : Fin n) : Finset (Fin n) :=
  ({j} ∪ {i : Fin n | i ∉ B ∧ α i j ≠ 0}).toFinite.toFinset

/-- Unfolding equation for `mode0Support`. -/
theorem mode0Support_def {K : Type*} [Zero K] {n : ℕ}
    (B : Finset (Fin n)) (α : Fin n → Fin n → K) (j : Fin n) :
    mode0Support B α j = ({j} ∪ {i : Fin n | i ∉ B ∧ α i j ≠ 0}).toFinite.toFinset := by
  rfl

@[simp]
theorem mem_mode0Support {K : Type*} [Zero K] {n : ℕ}
    (B : Finset (Fin n)) (α : Fin n → Fin n → K) (j i : Fin n) :
    i ∈ mode0Support B α j ↔ i = j ∨ i ∉ B ∧ α i j ≠ 0 := by
  rw [mode0Support_def]
  simp

/-- When `α` restricts to the Kronecker delta on `B × B` and `j ∈ B`, membership in
`mode0Support B α j` is equivalent to `α i j ≠ 0`. -/
theorem mem_mode0Support_iff {K : Type*} [Zero K] [One K] [NeZero (1 : K)]
    {n : ℕ} {B : Finset (Fin n)} {α : Fin n → Fin n → K}
    (hα_diag : ∀ i ∈ B, ∀ k ∈ B, α i k = if i = k then 1 else 0)
    {j : Fin n} (hj : j ∈ B) (i : Fin n) :
    i ∈ mode0Support B α j ↔ α i j ≠ 0 := by
  rw [mem_mode0Support]
  constructor
  · rintro (rfl | ⟨_, hne⟩)
    · simp [hα_diag _ hj _ hj]
    · exact hne
  · intro hne
    by_cases hiB : i ∈ B
    · left
      by_contra hij
      simp [hα_diag i hiB j hj, hij] at hne
    · exact Or.inr ⟨hiB, hne⟩

/-- For distinct basis indices `j, k ∈ B`, the union `mode0Support B α j ∪ mode0Support B α k`
contains at most `n - B.card + 2` indices. -/
theorem card_mode0Support_union_le {K : Type*} [Zero K] {n : ℕ}
    (B : Finset (Fin n)) (α : Fin n → Fin n → K) {j k : Fin n}
    (hj : j ∈ B) (hk : k ∈ B) (hjk : j ≠ k) :
    (mode0Support B α j ∪ mode0Support B α k).card ≤ n - B.card + 2 := by
  have hsub : mode0Support B α j ∪ mode0Support B α k ⊆ insert j (insert k Bᶜ) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hij | hik
    · rcases (mem_mode0Support B α j i).mp hij with rfl | hi'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_compl.mpr hi'.1))
    · rcases (mem_mode0Support B α k i).mp hik with rfl | hi'
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_compl.mpr hi'.1))
  have hj_not : j ∉ insert k Bᶜ := by
    simp [Finset.mem_insert, Finset.mem_compl, hjk, hj]
  have hk_not : k ∉ Bᶜ := Finset.mem_compl.not.mpr (not_not.mpr hk)
  have hcard : (insert j (insert k Bᶜ)).card = n - B.card + 2 := by
    rw [Finset.card_insert_of_notMem hj_not, Finset.card_insert_of_notMem hk_not,
      Finset.card_compl, Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans_eq hcard

end ProjectorAndBasis

section StepOneAlignment

/-- Under `IsConditionW K V x` with nonzero, pairwise non-parallel mode-`0` vectors, any
representation `∑ b : Fin r, y b = ∑ a : Fin n, ⨂ₜ[K] j, x a j` with `r ≤ n` and
`y b ∈ puncturedSegreCone K V` satisfies `r = n` and admits a permutation `π` and factor family
`w` with `w a 0 = x a 0` and `(⨂ₜ[K] j, w a j) = y (hrn ▸ π.symm a)`. -/
theorem exists_aligned_decomp_of_isConditionW {K : Type*} [Field K] {n r : ℕ}
    {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x : Fin n → ∀ j : Fin 3, V j}
    (hx0 : ∀ i, x i 0 ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span K {x j 0})
    (hW : IsConditionW K V x)
    (hr : r ≤ n) {y : Fin r → ⨂[K] j, V j}
    (hy : ∀ b, y b ∈ puncturedSegreCone K V)
    (hysum : ∑ b : Fin r, y b = ∑ a : Fin n, ⨂ₜ[K] j, x a j) :
    ∃ (hrn : r = n) (π : Equiv.Perm (Fin n)) (w : Fin n → ∀ j : Fin 3, V j),
      (∀ a, w a ∈ NonzeroFactors V) ∧
      (∀ a, w a 0 = x a 0) ∧
      (∀ a, (⨂ₜ[K] j, w a j) = y (hrn ▸ π.symm a)) ∧
      ((∑ a : Fin n, ⨂ₜ[K] j, w a j) = ∑ a : Fin n, ⨂ₜ[K] j, x a j) := by
  choose v hv_nz hv_eq using fun b ↦ mem_puncturedSegreCone_iff.mp (hy b)
  have hvsum : ∑ b : Fin r, (⨂ₜ[K] j, v b j) = ∑ a : Fin n, (⨂ₜ[K] j, x a j) := by
    simpa [hv_eq] using hysum
  have hrn : r = n := hW.card_eq_of_tprod_sum_eq hr hx0 hv_nz hvsum
  subst r
  have hspan_le :
      Submodule.span K (Set.range fun a ↦ x a 0) ≤
        Submodule.span K (Set.range fun b ↦ v b 0) :=
    hW.span_range_le_of_tprod_sum_eq hvsum
  let W₀ : Submodule K (V 0) := Submodule.span K (Set.range fun b ↦ v b 0)
  have hfinW₀ : FiniteDimensional K W₀ :=
    FiniteDimensional.span_of_finite K (Set.finite_range fun b ↦ v b 0)
  let x_sub : Fin n → W₀ := fun a ↦ ⟨x a 0, hspan_le (Submodule.subset_span ⟨a, rfl⟩)⟩
  let v_sub : Fin n → W₀ := fun b ↦ ⟨v b 0, Submodule.subset_span ⟨b, rfl⟩⟩
  have hspan_top : Submodule.span K (Set.range v_sub) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z.1 ∈ Submodule.span K (Set.range fun b ↦ v b 0) := z.2
    have himg : (Set.range fun b ↦ v b 0) = W₀.subtype '' Set.range v_sub := by
      ext u
      simp [v_sub]
    rw [himg, ← Submodule.map_span] at hz
    rcases hz with ⟨w, hw, hwz⟩
    exact Subtype.ext hwz ▸ hw
  have hx_sub0 : ∀ i, x_sub i ≠ 0 := fun i h ↦ hx0 i (congrArg Subtype.val h)
  have hx_sub_np : ∀ i j, i ≠ j → x_sub i ∉ Submodule.span K {x_sub j} := fun i j hij hmem ↦ by
    apply hx_np i j hij
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  have hd_le_W₀ : Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) ≤
      Module.finrank K W₀ := Submodule.finrank_mono hspan_le
  have hdual : ∀ f : Module.Dual K W₀, f ≠ 0 →
      {b : Fin n | f (v_sub b) ≠ 0}.ncard ≤ n - Module.finrank K W₀ + 1 →
      {a : Fin n | f (x_sub a) ≠ 0}.ncard ≤ {b : Fin n | f (v_sub b) ≠ 0}.ncard := by
    intro f _ hf_card
    obtain ⟨η, hη⟩ := LinearMap.exists_extend f
    have hset_v : {b : Fin n | η (v b 0) ≠ 0} = {b : Fin n | f (v_sub b) ≠ 0} := by
      ext b
      simpa [v_sub] using not_congr (Eq.congr (LinearMap.congr_fun hη (v_sub b)) rfl)
    have hset_x : {a : Fin n | η (x a 0) ≠ 0} = {a : Fin n | f (x_sub a) ≠ 0} := by
      ext a
      simpa [x_sub] using not_congr (Eq.congr (LinearMap.congr_fun hη (x_sub a)) rfl)
    have hsupp := hW.dual_support_le_of_tprod_sum_eq hvsum η (by rw [hset_v]; omega)
    rwa [hset_x, hset_v] at hsupp
  obtain ⟨π, c, hc_nz, hvc⟩ :=
    exists_perm_smul_of_dual_support_le rfl hspan_top hx_sub0 hx_sub_np hdual
  let w : Fin n → ∀ j : Fin 3, V j := fun a j ↦
    match j with
    | ⟨0, _⟩ => x a 0
    | ⟨1, _⟩ => c (π.symm a) • v (π.symm a) 1
    | ⟨2, _⟩ => v (π.symm a) 2
  have hw_nz : ∀ a, w a ∈ NonzeroFactors V := fun a j ↦ by
    fin_cases j
    · exact hx0 a
    · exact smul_ne_zero (hc_nz (π.symm a)) (hv_nz (π.symm a) 1)
    · exact hv_nz (π.symm a) 2
  have hw0 : ∀ a, w a 0 = x a 0 := fun _ ↦ rfl
  have hw_eq_y : ∀ a, (⨂ₜ[K] j, w a j) = y (π.symm a) := fun a ↦ by
    let b := π.symm a
    have hvb0 : v b 0 = c b • x a 0 := by
      have h0 := congrArg Subtype.val (hvc b)
      simpa [v_sub, x_sub, b] using h0
    let μ : Fin 3 → K := fun j ↦
      match j with
      | ⟨0, _⟩ => (c b)⁻¹
      | ⟨1, _⟩ => c b
      | ⟨2, _⟩ => 1
    have hsegre : SegreScaleEquiv K (w a) (v b) := by
      refine ⟨μ, ?_, fun j ↦ ?_⟩
      · rw [Fin.prod_univ_three]
        simp [μ, inv_mul_cancel₀ (hc_nz b)]
      · fin_cases j
        · simp [w, μ, hvb0, smul_smul, inv_mul_cancel₀ (hc_nz b)]
        · simp [w, μ, b]
        · simp [w, μ, b]
    exact hsegre.tprod_eq.trans (hv_eq b)
  have hw_sum : (∑ a : Fin n, ⨂ₜ[K] j, w a j) = ∑ a : Fin n, ⨂ₜ[K] j, x a j := by
    calc (∑ a : Fin n, ⨂ₜ[K] j, w a j)
        = ∑ a : Fin n, y (π.symm a) := Finset.sum_congr rfl fun a _ ↦ hw_eq_y a
      _ = ∑ b : Fin n, y b := Equiv.sum_comp π.symm y
      _ = ∑ a : Fin n, ⨂ₜ[K] j, x a j := hysum
  exact ⟨rfl, π, w, hw_nz, hw0, hw_eq_y, hw_sum⟩

end StepOneAlignment

end Papers.arxiv_2112_13793

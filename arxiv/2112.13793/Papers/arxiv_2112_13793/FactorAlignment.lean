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

public import Papers.arxiv_2112_13793.ModeZeroBasis

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Pairwise Support Intersection and Mode-`1`/`2` Factor Alignment (`arXiv:2112.13793`)

This module completes Step 2 of Gubkin's Section 2 uniqueness argument
(`main.tex`, `arXiv:2112.13793v1`, lines 347–377):

Given mode-`0`-aligned decompositions `w` and `x` (`∀ i, w i 0 = x i 0`) and a mode-`0` basis
subset `B` with support finsets `J_j = mode0Support B α j` such that `x · 1` and `x · 2` are
linearly independent on every pairwise union `J_j ∪ J_k` (`j ≠ k` in `B`):
1. For every `s ∈ Bᶜ`, intersecting `Y_j ∩ Y_b` and eliminating every `k ≠ s` via the determinant
   functional `α k j₂ • η j₁ - α k j₁ • η j₂` proves that `w s 1` is parallel to `x s 1` (and by
   symmetry `w s 2` is parallel to `x s 2`).
2. Substituting `w i 1 ⊗ₜ w i 2 = μ i • (x i 1 ⊗ₜ x i 2)` (`i ∈ Bᶜ`) into `T_j` forces `μ i = 1`
   for all `i ∈ Bᶜ` and `w j 1 ⊗ₜ w j 2 = x j 1 ⊗ₜ x j 2` for all `j ∈ B`.
3. Combining Step 1 (`exists_aligned_decomp_of_isConditionW`) with Step 2 yields unique tensor
   rank decomposition (`isUniqueTensorRankDecomp_of_mode0Decomp`).

## Main declarations

- `Papers.arxiv_2112_13793.aligned_tmul_eq_of_isConditionW`: Step 2 binary factor equality
  `w a 1 ⊗ₜ[K] w a 2 = x a 1 ⊗ₜ[K] x a 2` for all `a`.
- `Papers.arxiv_2112_13793.isUniqueTensorRankDecomp_of_mode0Decomp`: unique tensor rank
  decomposition from `IsConditionW` and pairwise `J_j ∪ J_k` linear independence in modes `1` and
  `2`.

## Source correspondence

From `main.tex` (`arXiv:2112.13793v1`):
- Section 2, union independence on `J_j ∪ J_k`, intersection `Y_j ∩ Y_k`, determinant combination
  `α_{k2} T_1 - α_{k1} T_2`, and `1 - λ_i = 0` (lines 347–377):
  `aligned_tmul_eq_of_isConditionW`, `isUniqueTensorRankDecomp_of_mode0Decomp`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13793

open PiTensorProduct

section StepTwoAlignment

private lemma linearIndepOn_iff_finrank_span_finset {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} (u : Fin n → W) (S : Finset (Fin n)) :
    LinearIndepOn K u (S : Set (Fin n)) ↔
      Module.finrank K (Submodule.span K (u '' (S : Set (Fin n)))) = S.card := by
  rw [Set.image_eq_range, LinearIndepOn, linearIndependent_iff_card_eq_finrank_span]
  simp [Set.finrank, eq_comm]

private lemma span_inter_of_linearIndepOn_union {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} {u : Fin n → W} {S₁ S₂ : Finset (Fin n)}
    (hli : LinearIndepOn K u ((S₁ ∪ S₂ : Finset (Fin n)) : Set (Fin n))) :
    Submodule.span K (u '' (S₁ : Set (Fin n))) ⊓
        Submodule.span K (u '' (S₂ : Set (Fin n))) =
      Submodule.span K (u '' ((S₁ ∩ S₂ : Finset (Fin n)) : Set (Fin n))) := by
  refine le_antisymm ?_ (le_inf
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right))))
  intro v ⟨hv1, hv2⟩
  rw [SetLike.mem_coe, Submodule.mem_span_image_finset_iff_exists_fun'] at hv1 hv2
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  obtain ⟨c₁, hc₁⟩ := hv1
  obtain ⟨c₂, hc₂⟩ := hv2
  let d : Fin n → K := fun i ↦ (if i ∈ S₁ then c₁ i else 0) - (if i ∈ S₂ then c₂ i else 0)
  have hsum_zero : ∑ i ∈ S₁ ∪ S₂, d i • u i = 0 := by
    simp_rw [d, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul]
    have h1 : ∑ i ∈ S₁ ∪ S₂, (if i ∈ S₁ then c₁ i • u i else 0) = v := by
      rw [← Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
        simp only [hi, ↓reduceIte]]
      exact (Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]).trans hc₁
    have h2 : ∑ i ∈ S₁ ∪ S₂, (if i ∈ S₂ then c₂ i • u i else 0) = v := by
      rw [← Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
        simp only [hi, ↓reduceIte]]
      exact (Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]).trans hc₂
    rw [h1, h2, sub_self]
  have hd0 : ∀ i ∈ S₁ ∪ S₂, d i = 0 :=
    linearIndepOn_iff'.mp hli (S₁ ∪ S₂) d Finset.Subset.rfl hsum_zero
  refine ⟨c₁, ?_⟩
  rw [← hc₁]
  refine Finset.sum_subset (Finset.inter_subset_left (s₁ := S₁) (s₂ := S₂))
    fun i hiS₁ hi_inter ↦ ?_
  have hiS₂ : i ∉ S₂ := fun hi2 ↦ hi_inter (Finset.mem_inter.mpr ⟨hiS₁, hi2⟩)
  have hdi := hd0 i (Finset.mem_union_left S₂ hiS₁)
  simp only [d, hiS₁, ↓reduceIte, hiS₂, sub_zero] at hdi
  simp [hdi]

private lemma contract_mode0Support_eq {K V₀ M : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [AddCommGroup M] [Module K M] {n : ℕ}
    {x0 : Fin n → V₀} {B : Finset (Fin n)} {α : Fin n → Fin n → K} {η : Fin n → Module.Dual K V₀}
    (hα_diag : ∀ i ∈ B, ∀ j ∈ B, α i j = if i = j then 1 else 0)
    (hη_eq : ∀ j ∈ B, ∀ i, η j (x0 i) = α i j)
    {z₁ z₂ : Fin n → M}
    (hcontract : ∀ ζ : Module.Dual K V₀,
      ∑ i : Fin n, ζ (x0 i) • z₁ i = ∑ i : Fin n, ζ (x0 i) • z₂ i)
    {j : Fin n} (hj : j ∈ B) :
    ∑ i ∈ mode0Support B α j, α i j • z₁ i = ∑ i ∈ mode0Support B α j, α i j • z₂ i := by
  have hsub : ∀ z : Fin n → M,
      ∑ i : Fin n, η j (x0 i) • z i = ∑ i ∈ mode0Support B α j, α i j • z i := fun z ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (mode0Support B α j)) fun i _ hi ↦ ?_]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hη_eq j hj i]
    · have h0 : α i j = 0 := by
        by_contra hne
        exact hi ((mem_mode0Support_iff hα_diag hj i).mpr hne)
      rw [hη_eq j hj i, h0, zero_smul]
  simpa [hsub] using hcontract (η j)

private lemma exists_mode0_other_nonzero {K V₀ : Type*} [Field K] {n : ℕ}
    [AddCommGroup V₀] [Module K V₀] {x0 : Fin n → V₀}
    (hx_np : ∀ i j, i ≠ j → x0 i ∉ Submodule.span K {x0 j})
    {B : Finset (Fin n)} {α : Fin n → Fin n → K}
    (hx0_eq : ∀ i, x0 i = ∑ j ∈ B, α i j • x0 j)
    {s j₁ : Fin n} (hs_notB : s ∉ B) (hj₁ : j₁ ∈ B) :
    ∃ b ∈ B, b ≠ j₁ ∧ α s b ≠ 0 := by
  by_contra! hall
  have hpar : x0 s = α s j₁ • x0 j₁ := by
    rw [hx0_eq s, ← Finset.add_sum_erase B (fun j ↦ α s j • x0 j) hj₁]
    have hrest : ∑ j ∈ B.erase j₁, α s j • x0 j = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rcases Finset.mem_erase.mp hb with ⟨hbj₁, hbB⟩
        rw [hall b hbB hbj₁, zero_smul]
    rw [hrest, add_zero]
  exact hx_np s j₁ (fun h ↦ hs_notB (h ▸ hj₁))
    (Submodule.mem_span_singleton.mpr ⟨α s j₁, hpar.symm⟩)

private lemma coeff_zero_of_mem_inter_erase {K V₀ M₁ M₂ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] {n : ℕ} {x0 : Fin n → V₀}
    (hx_np : ∀ i j, i ≠ j → x0 i ∉ Submodule.span K {x0 j})
    {B : Finset (Fin n)} {α : Fin n → Fin n → K} {η : Fin n → Module.Dual K V₀}
    (hx0_eq : ∀ i, x0 i = ∑ j ∈ B, α i j • x0 j)
    (hα_diag : ∀ i ∈ B, ∀ j ∈ B, α i j = if i = j then 1 else 0)
    (hη_eq : ∀ j ∈ B, ∀ i, η j (x0 i) = α i j)
    {u₁ v₁ : Fin n → M₁} {u₂ v₂ : Fin n → M₂}
    (hcontract : ∀ ζ : Module.Dual K V₀,
      ∑ i : Fin n, ζ (x0 i) • (v₁ i ⊗ₜ[K] v₂ i) = ∑ i : Fin n, ζ (x0 i) • (u₁ i ⊗ₜ[K] u₂ i))
    (hpair_indep : ∀ j k, j ∈ B → k ∈ B → j ≠ k →
      LinearIndepOn K u₁
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)) ∧
      LinearIndepOn K u₂
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)))
    (h_v1_union_li : ∀ j k, j ∈ B → k ∈ B → j ≠ k →
      LinearIndepOn K v₁ ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)))
    {s j₁ b : Fin n} (hj₁ : j₁ ∈ B) (hαsj₁ : α s j₁ ≠ 0)
    (hs_inter : s ∈ mode0Support B α j₁ ∩ mode0Support B α b)
    {f : Fin n → K} (hf : ∑ i ∈ mode0Support B α j₁ ∩ mode0Support B α b, f i • v₁ i = u₁ s)
    {k : Fin n} (hk_er : k ∈ (mode0Support B α j₁ ∩ mode0Support B α b).erase s) :
    f k = 0 := by
  classical
  let J := mode0Support B α
  rcases Finset.mem_erase.mp hk_er with ⟨hks, hk_inter⟩
  have hex_j₂ : ∃ j₂ ∈ B, j₂ ≠ j₁ ∧ α s j₁ * α k j₂ ≠ α k j₁ * α s j₂ := by
    by_contra! hall
    have hpar : α s j₁ • x0 k = α k j₁ • x0 s := by
      rw [hx0_eq k, hx0_eq s, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
      rw [smul_smul, smul_smul]
      by_cases hj₂1 : j₂ = j₁
      · subst hj₂1; rw [mul_comm]
      · rw [hall j₂ hj₂ hj₂1]
    have hmem : x0 k ∈ Submodule.span K {x0 s} := by
      refine Submodule.mem_span_singleton.mpr ⟨(α s j₁)⁻¹ * α k j₁, ?_⟩
      rw [mul_comm, ← smul_smul, smul_comm, ← hpar, smul_smul, inv_mul_cancel₀ hαsj₁, one_smul]
    exact hx_np k s hks hmem
  obtain ⟨j₂, hj₂, hj₂1, hdet⟩ := hex_j₂
  let ζ : Module.Dual K V₀ := α k j₂ • η j₁ - α k j₁ • η j₂
  let r_coeff : Fin n → K := fun i ↦ α k j₂ * α i j₁ - α k j₁ * α i j₂
  have hζ_eval : ∀ i : Fin n, ζ (x0 i) = r_coeff i := fun i ↦ by
    simp [ζ, r_coeff, hη_eq j₁ hj₁ i, hη_eq j₂ hj₂ i]
  let S_k : Finset (Fin n) := (J j₁ ∪ J j₂).filter fun i ↦ r_coeff i ≠ 0
  have hSk_sub : S_k ⊆ (J j₁ ∪ J j₂).erase k := fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨hiU, hi_nz⟩
    refine Finset.mem_erase.mpr ⟨fun hik ↦ ?_, hiU⟩
    subst hik
    exact hi_nz (by simp [r_coeff, mul_comm])
  have hs_mem_Sk : s ∈ S_k := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left (J j₂) (Finset.mem_inter.mp hs_inter).1, fun h0 ↦ by
      apply hdet
      dsimp only [r_coeff] at h0
      rw [mul_comm (α s j₁)]
      exact sub_eq_zero.mp h0⟩
  have hcontract_Sk : ∑ i ∈ S_k, r_coeff i • (v₁ i ⊗ₜ[K] v₂ i) =
      ∑ i ∈ S_k, r_coeff i • (u₁ i ⊗ₜ[K] u₂ i) := by
    have hsub : ∀ z : Fin n → M₁ ⊗[K] M₂,
        ∑ i : Fin n, ζ (x0 i) • z i = ∑ i ∈ S_k, r_coeff i • z i := fun z ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ S_k) fun i _ hi ↦ ?_]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hζ_eval i]
      · have h0 : r_coeff i = 0 := by
          by_contra hne
          apply hi
          refine Finset.mem_filter.mpr ⟨?_, hne⟩
          by_cases h1 : α i j₁ = 0
          · have h2 : α i j₂ ≠ 0 := fun h2 ↦ hne (by simp [r_coeff, h1, h2])
            exact Finset.mem_union_right _ ((mem_mode0Support_iff hα_diag hj₂ i).mpr h2)
          · exact Finset.mem_union_left _ ((mem_mode0Support_iff hα_diag hj₁ i).mpr h1)
        rw [hζ_eval i, h0, zero_smul]
    simpa [hsub] using hcontract ζ
  obtain ⟨hu₁_12, hu₂_12⟩ := hpair_indep j₁ j₂ hj₁ hj₂ hj₂1.symm
  have hSk_sub_set : (S_k : Set (Fin n)) ⊆ (J j₁ ∪ J j₂ : Finset (Fin n)) :=
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hspan_Sk := (span_eq_and_linearIndepOn_of_sum_tmul_eq
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) hcontract_Sk
    (hu₁_12.mono hSk_sub_set) (hu₂_12.mono hSk_sub_set)).1
  have hus_mem_erase : u₁ s ∈ Submodule.span K
      (v₁ '' (((J j₁ ∪ J j₂).erase k : Finset (Fin n)) : Set (Fin n))) := by
    have hm : u₁ s ∈ Submodule.span K (v₁ '' (S_k : Set (Fin n))) := by
      rw [← hspan_Sk]
      exact Submodule.subset_span ⟨s, Finset.mem_coe.mpr hs_mem_Sk, rfl⟩
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hSk_sub)) hm
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hus_mem_erase
  obtain ⟨g, hg⟩ := hus_mem_erase
  let f' : Fin n → K := fun i ↦ if i ∈ mode0Support B α j₁ ∩ mode0Support B α b then f i else 0
  let g' : Fin n → K := fun i ↦ if i ∈ (J j₁ ∪ J j₂).erase k then g i else 0
  have hsub1 : mode0Support B α j₁ ∩ mode0Support B α b ⊆ J j₁ ∪ J j₂ :=
    Finset.inter_subset_left.trans Finset.subset_union_left
  have hsub2 : (J j₁ ∪ J j₂).erase k ⊆ J j₁ ∪ J j₂ := Finset.erase_subset _ _
  have hdiff_zero : ∑ i ∈ J j₁ ∪ J j₂, (f' i - g' i) • v₁ i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    have hf_eq : ∑ i ∈ J j₁ ∪ J j₂, f' i • v₁ i = u₁ s := by
      rw [← Finset.sum_subset hsub1 fun i _ hi ↦ by simp only [f', hi, ↓reduceIte, zero_smul]]
      rw [← hf]
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [f', hi, ↓reduceIte]
    have hg_eq : ∑ i ∈ J j₁ ∪ J j₂, g' i • v₁ i = u₁ s := by
      rw [← Finset.sum_subset hsub2 fun i _ hi ↦ by simp only [g', hi, ↓reduceIte, zero_smul]]
      rw [← hg]
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [g', hi, ↓reduceIte]
    rw [hf_eq, hg_eq, sub_self]
  have hli_v1_12 := h_v1_union_li j₁ j₂ hj₁ hj₂ hj₂1.symm
  have hcoeff0 := linearIndepOn_iff'.mp hli_v1_12 (J j₁ ∪ J j₂) (fun i ↦ f' i - g' i)
    Finset.Subset.rfl hdiff_zero k (hsub1 hk_inter)
  have hk_not_er : k ∉ (J j₁ ∪ J j₂).erase k := Finset.notMem_erase k _
  have hfk := hcoeff0
  simp only [f', g', hk_inter, hk_not_er, ↓reduceIte, sub_zero] at hfk
  exact hfk

private lemma exists_smul_mode1_eq_of_pairIndep {K V₀ M₁ M₂ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] {n : ℕ}
    {x0 : Fin n → V₀} (hx0 : ∀ i, x0 i ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x0 i ∉ Submodule.span K {x0 j})
    {B : Finset (Fin n)} {α : Fin n → Fin n → K} {η : Fin n → Module.Dual K V₀}
    (hx0_eq : ∀ i, x0 i = ∑ j ∈ B, α i j • x0 j)
    (hα_diag : ∀ i ∈ B, ∀ j ∈ B, α i j = if i = j then 1 else 0)
    (hη_eq : ∀ j ∈ B, ∀ i, η j (x0 i) = α i j)
    {u₁ v₁ : Fin n → M₁} {u₂ v₂ : Fin n → M₂}
    (hcontract : ∀ ζ : Module.Dual K V₀,
      ∑ i : Fin n, ζ (x0 i) • (v₁ i ⊗ₜ[K] v₂ i) = ∑ i : Fin n, ζ (x0 i) • (u₁ i ⊗ₜ[K] u₂ i))
    (hpair_indep : ∀ j k, j ∈ B → k ∈ B → j ≠ k →
      LinearIndepOn K u₁
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)) ∧
      LinearIndepOn K u₂
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n))) :
    ∀ s ∈ Bᶜ, ∃ c : K, c ≠ 0 ∧ v₁ s = c • u₁ s := by
  intro s hsBc
  have hs_notB : s ∉ B := Finset.mem_compl.mp hsBc
  have hex_j₁ : ∃ j₁ ∈ B, α s j₁ ≠ 0 := by
    by_contra! hall
    have h0 : x0 s = 0 := by
      rw [hx0_eq s]
      exact Finset.sum_eq_zero fun j hj ↦ by rw [hall j hj, zero_smul]
    exact hx0 s h0
  obtain ⟨j₁, hj₁, hαsj₁⟩ := hex_j₁
  obtain ⟨b, hbB, hbj₁, hαsb⟩ := exists_mode0_other_nonzero hx_np hx0_eq hs_notB hj₁
  let J := mode0Support B α
  have hcontract_J : ∀ j ∈ B,
      ∑ i ∈ J j, α i j • (v₁ i ⊗ₜ[K] v₂ i) = ∑ i ∈ J j, α i j • (u₁ i ⊗ₜ[K] u₂ i) :=
    fun j hj ↦ contract_mode0Support_eq hα_diag hη_eq hcontract hj
  have hJ_props : ∀ j ∈ B,
      (Submodule.span K (u₁ '' (J j : Set (Fin n))) =
          Submodule.span K (v₁ '' (J j : Set (Fin n)))) ∧
        LinearIndepOn K v₁ (J j : Set (Fin n)) := by
    intro j hj
    have hex_other : ∃ k ∈ B, j ≠ k := by
      by_cases hjj₁ : j = j₁
      · exact ⟨b, hbB, hjj₁ ▸ hbj₁.symm⟩
      · exact ⟨j₁, hj₁, hjj₁⟩
    obtain ⟨k, hk, hjk⟩ := hex_other
    obtain ⟨hu₁_jk, hu₂_jk⟩ := hpair_indep j k hj hk hjk
    have hu₁_j : LinearIndepOn K u₁ (J j : Set (Fin n)) :=
      hu₁_jk.mono (Finset.coe_subset.mpr Finset.subset_union_left)
    have hu₂_j : LinearIndepOn K u₂ (J j : Set (Fin n)) :=
      hu₂_jk.mono (Finset.coe_subset.mpr Finset.subset_union_left)
    have hcoeff : ∀ i ∈ J j, α i j ≠ 0 := fun i hi ↦ (mem_mode0Support_iff hα_diag hj i).mp hi
    exact span_eq_and_linearIndepOn_of_sum_tmul_eq hcoeff (hcontract_J j hj) hu₁_j hu₂_j
  have h_v1_union_li : ∀ j k, j ∈ B → k ∈ B → j ≠ k →
      LinearIndepOn K v₁ ((J j ∪ J k : Finset (Fin n)) : Set (Fin n)) := by
    intro j k hj hk hjk
    have hu₁_jk := (hpair_indep j k hj hk hjk).1
    have hspan_eq : Submodule.span K (u₁ '' ((J j ∪ J k : Finset (Fin n)) : Set (Fin n))) =
        Submodule.span K (v₁ '' ((J j ∪ J k : Finset (Fin n)) : Set (Fin n))) := by
      simp only [Finset.coe_union, Set.image_union, Submodule.span_union,
        (hJ_props j hj).1, (hJ_props k hk).1]
    have hdim_u : Module.finrank K
        (Submodule.span K (u₁ '' ((J j ∪ J k : Finset (Fin n)) : Set (Fin n)))) =
        (J j ∪ J k).card :=
      (linearIndepOn_iff_finrank_span_finset u₁ (J j ∪ J k)).mp hu₁_jk
    exact (linearIndepOn_iff_finrank_span_finset v₁ (J j ∪ J k)).mpr (hspan_eq ▸ hdim_u)
  have hs_inter : s ∈ J j₁ ∩ J b := Finset.mem_inter.mpr
    ⟨(mem_mode0Support_iff hα_diag hj₁ s).mpr hαsj₁,
      (mem_mode0Support_iff hα_diag hbB s).mpr hαsb⟩
  have hus_mem : u₁ s ∈ Submodule.span K (v₁ '' ((J j₁ ∩ J b : Finset (Fin n)) : Set (Fin n))) := by
    have hmem1 : u₁ s ∈ Submodule.span K (v₁ '' (J j₁ : Set (Fin n))) := by
      rw [← (hJ_props j₁ hj₁).1]
      exact Submodule.subset_span ⟨s, Finset.mem_coe.mpr (Finset.mem_inter.mp hs_inter).1, rfl⟩
    have hmem2 : u₁ s ∈ Submodule.span K (v₁ '' (J b : Set (Fin n))) := by
      rw [← (hJ_props b hbB).1]
      exact Submodule.subset_span ⟨s, Finset.mem_coe.mpr (Finset.mem_inter.mp hs_inter).2, rfl⟩
    rw [← span_inter_of_linearIndepOn_union (h_v1_union_li j₁ b hj₁ hbB hbj₁.symm)]
    exact ⟨hmem1, hmem2⟩
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hus_mem
  obtain ⟨f, hf⟩ := hus_mem
  have hf_zero : ∀ k ∈ (J j₁ ∩ J b).erase s, f k = 0 := fun k hk_er ↦
    coeff_zero_of_mem_inter_erase hx_np hx0_eq hα_diag hη_eq hcontract hpair_indep
      h_v1_union_li hj₁ hαsj₁ hs_inter hf hk_er
  have hu₁_eq_smul : u₁ s = f s • v₁ s := by
    rw [← hf, ← Finset.add_sum_erase (J j₁ ∩ J b) (fun i ↦ f i • v₁ i) hs_inter]
    rw [Finset.sum_eq_zero fun k hk ↦ by rw [hf_zero k hk, zero_smul], add_zero]
  have hu₁_ne : u₁ s ≠ 0 := by
    have hu₁_j₁ := (hpair_indep j₁ b hj₁ hbB hbj₁.symm).1.mono
      (Finset.coe_subset.mpr Finset.subset_union_left)
    exact hu₁_j₁.ne_zero (Finset.mem_coe.mpr (Finset.mem_inter.mp hs_inter).1)
  have hfs_ne : f s ≠ 0 := fun h0 ↦ hu₁_ne (by rw [hu₁_eq_smul, h0, zero_smul])
  refine ⟨(f s)⁻¹, inv_ne_zero hfs_ne, ?_⟩
  rw [hu₁_eq_smul, smul_smul, inv_mul_cancel₀ hfs_ne, one_smul]

private lemma coeff_eq_one_of_aligned_tmul {K : Type*} [Field K] {n : ℕ}
    {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x w : Fin n → ∀ j : Fin 3, V j}
    (hx0 : ∀ i, x i 0 ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span K {x j 0})
    {B : Finset (Fin n)} {α : Fin n → Fin n → K}
    (hx0_eq : ∀ i, x i 0 = ∑ j ∈ B, α i j • x j 0)
    (hα_diag : ∀ i ∈ B, ∀ j ∈ B, α i j = if i = j then 1 else 0)
    (hpair_indep : ∀ j k, j ∈ B → k ∈ B → j ≠ k →
      LinearIndepOn K (fun i ↦ x i 1)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)) ∧
      LinearIndepOn K (fun i ↦ x i 2)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)))
    {μ : Fin n → K}
    (h_Tj_sub : ∀ j ∈ B,
      w j 1 ⊗ₜ[K] w j 2 = x j 1 ⊗ₜ[K] x j 2 +
        ∑ i ∈ (mode0Support B α j).erase j, ((1 - μ i) * α i j) • (x i 1 ⊗ₜ[K] x i 2)) :
    ∀ s₀ ∈ Bᶜ, μ s₀ = 1 := by
  let J := mode0Support B α
  intro s₀ hs₀Bc
  have hs₀_notB : s₀ ∉ B := Finset.mem_compl.mp hs₀Bc
  have hex_j : ∃ j ∈ B, α s₀ j ≠ 0 := by
    by_contra! hall
    have h0 : x s₀ 0 = 0 := by
      rw [hx0_eq s₀]
      exact Finset.sum_eq_zero fun j hj ↦ by rw [hall j hj, zero_smul]
    exact hx0 s₀ h0
  obtain ⟨j, hj, hαs₀j⟩ := hex_j
  obtain ⟨k, hk, hjk, _⟩ := exists_mode0_other_nonzero hx_np hx0_eq hs₀_notB hj
  obtain ⟨hu₁_jk, hu₂_jk⟩ := hpair_indep j k hj hk hjk.symm
  have hu₁_J : LinearIndepOn K (fun i ↦ x i 1) (J j : Set (Fin n)) :=
    hu₁_jk.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hu₂_J : LinearIndepOn K (fun i ↦ x i 2) (J j : Set (Fin n)) :=
    hu₂_jk.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  obtain ⟨φ, hφ⟩ := hu₁_J.linearIndependent.exists_dual_forall_apply_eq_ite
  have hs₀J : s₀ ∈ J j := (mem_mode0Support_iff hα_diag hj s₀).mpr hαs₀j
  have hjJ : j ∈ J j := (mem_mode0Support B α j j).mpr (Or.inl rfl)
  have hs₀_ne_j : s₀ ≠ j := fun h ↦ hs₀_notB (h ▸ hj)
  have h_rhs_eq := h_Tj_sub j hj
  have heval_j : TensorProduct.dualEvalLeft K (V 1) (V 2) (w j 1 ⊗ₜ[K] w j 2)
      (φ ⟨j, hjJ⟩) = x j 2 := by
    rw [h_rhs_eq, TensorProduct.dualEvalLeft_add, LinearMap.add_apply,
      TensorProduct.dualEvalLeft_tmul, TensorProduct.dualEvalLeft_def]
    have hφj : φ ⟨j, hjJ⟩ (x j 1) = 1 := by simpa using hφ ⟨j, hjJ⟩ ⟨j, hjJ⟩
    have hsum_zero : TensorProduct.lid K (V 2) (TensorProduct.map (φ ⟨j, hjJ⟩) LinearMap.id
        (∑ i ∈ (J j).erase j, ((1 - μ i) * α i j) • (x i 1 ⊗ₜ[K] x i 2))) = 0 := by
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases Finset.mem_erase.mp hi with ⟨hij, hiJ⟩
      have hφi : φ ⟨j, hjJ⟩ (x i 1) = 0 := by
        have hne : (⟨j, hjJ⟩ : J j) ≠ ⟨i, hiJ⟩ := fun h ↦ hij (congrArg Subtype.val h).symm
        simpa [hne] using hφ ⟨j, hjJ⟩ ⟨i, hiJ⟩
      simp [hφi]
    rw [hφj, one_smul, hsum_zero, add_zero]
  have heval_s₀ : TensorProduct.dualEvalLeft K (V 1) (V 2) (w j 1 ⊗ₜ[K] w j 2)
      (φ ⟨s₀, hs₀J⟩) = ((1 - μ s₀) * α s₀ j) • x s₀ 2 := by
    rw [h_rhs_eq, TensorProduct.dualEvalLeft_add, LinearMap.add_apply,
      TensorProduct.dualEvalLeft_tmul, TensorProduct.dualEvalLeft_def]
    have hφj : φ ⟨s₀, hs₀J⟩ (x j 1) = 0 := by
      have hne : (⟨s₀, hs₀J⟩ : J j) ≠ ⟨j, hjJ⟩ := fun h ↦ hs₀_ne_j (congrArg Subtype.val h)
      simpa [hne] using hφ ⟨s₀, hs₀J⟩ ⟨j, hjJ⟩
    have hsum_eval : TensorProduct.lid K (V 2) (TensorProduct.map (φ ⟨s₀, hs₀J⟩) LinearMap.id
        (∑ i ∈ (J j).erase j, ((1 - μ i) * α i j) • (x i 1 ⊗ₜ[K] x i 2))) =
        ((1 - μ s₀) * α s₀ j) • x s₀ 2 := by
      rw [map_sum, map_sum]
      have hs₀_er : s₀ ∈ (J j).erase j := Finset.mem_erase.mpr ⟨hs₀_ne_j, hs₀J⟩
      rw [Finset.sum_eq_single s₀ ?_ (fun h ↦ False.elim (h hs₀_er))]
      · have hφs₀ : φ ⟨s₀, hs₀J⟩ (x s₀ 1) = 1 := by simpa using hφ ⟨s₀, hs₀J⟩ ⟨s₀, hs₀J⟩
        simp [hφs₀]
      · intro i hi his₀
        have hiJ := (Finset.mem_erase.mp hi).2
        have hne : (⟨s₀, hs₀J⟩ : J j) ≠ ⟨i, hiJ⟩ := fun h ↦ his₀ (congrArg Subtype.val h).symm
        have hφi : φ ⟨s₀, hs₀J⟩ (x i 1) = 0 := by simpa [hne] using hφ ⟨s₀, hs₀J⟩ ⟨i, hiJ⟩
        simp [hφi]
    rw [hφj, zero_smul, zero_add, hsum_eval]
  rw [TensorProduct.dualEvalLeft_tmul] at heval_j heval_s₀
  have hφw_ne : φ ⟨j, hjJ⟩ (w j 1) ≠ 0 := fun h0 ↦ by
    have hx2_ne : x j 2 ≠ 0 := hu₂_J.ne_zero (Finset.mem_coe.mpr hjJ)
    rw [h0, zero_smul] at heval_j
    exact hx2_ne heval_j.symm
  have hwj2_eq : w j 2 = (φ ⟨j, hjJ⟩ (w j 1))⁻¹ • x j 2 := by
    rw [← heval_j, smul_smul, inv_mul_cancel₀ hφw_ne, one_smul]
  rw [hwj2_eq, smul_smul] at heval_s₀
  let c_j : K := φ ⟨s₀, hs₀J⟩ (w j 1) * (φ ⟨j, hjJ⟩ (w j 1))⁻¹
  let coeff : Fin n → K := fun i ↦
    if i = s₀ then (1 - μ s₀) * α s₀ j else if i = j then -c_j else 0
  have hlin : ∑ i ∈ ({s₀, j} : Finset (Fin n)), coeff i • x i 2 = 0 := by
    rw [Finset.sum_pair hs₀_ne_j]
    simp only [coeff, ↓reduceIte, hs₀_ne_j.symm, neg_smul]
    dsimp only [c_j]
    rw [← heval_s₀, add_neg_cancel]
  have hsub_set : (({s₀, j} : Finset (Fin n)) : Set (Fin n)) ⊆ (J j : Set (Fin n)) := by
    intro i hi
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi'
    · exact Finset.mem_coe.mpr hs₀J
    · rw [Finset.mem_singleton.mp hi']
      exact Finset.mem_coe.mpr hjJ
  have hzero := linearIndepOn_iff'.mp hu₂_J {s₀, j} coeff hsub_set hlin s₀
    (Finset.mem_insert_self _ _)
  simp only [coeff, ↓reduceIte] at hzero
  have h1sub : 1 - μ s₀ = 0 := (mul_eq_zero.mp hzero).resolve_right hαs₀j
  exact (sub_eq_zero.mp h1sub).symm

/-- Given mode-`0`-aligned families `w` and `x` (`∀ i, w i 0 = x i 0`) with equal pure-tensor sums
and a mode-`0` basis subset `B` such that `x · 1` and `x · 2` are linearly independent on every
union `mode0Support B α j ∪ mode0Support B α k` (`j ≠ k` in `B`), the binary factors satisfy
`w a 1 ⊗ₜ[K] w a 2 = x a 1 ⊗ₜ[K] x a 2` for all `a`. -/
theorem aligned_tmul_eq_of_isConditionW {K : Type*} [Field K] {n : ℕ}
    {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x w : Fin n → ∀ j : Fin 3, V j}
    (hx0 : ∀ i, x i 0 ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span K {x j 0})
    (hw0 : ∀ i, w i 0 = x i 0)
    (hwsum : (∑ a : Fin n, ⨂ₜ[K] j, w a j) = ∑ a : Fin n, ⨂ₜ[K] j, x a j)
    {B : Finset (Fin n)} {α : Fin n → Fin n → K} {η : Fin n → Module.Dual K (V 0)}
    (hx0_eq : ∀ i, x i 0 = ∑ j ∈ B, α i j • x j 0)
    (hα_diag : ∀ i ∈ B, ∀ j ∈ B, α i j = if i = j then 1 else 0)
    (hη_eq : ∀ j ∈ B, ∀ i, η j (x i 0) = α i j)
    (hpair_indep : ∀ j k, j ∈ B → k ∈ B → j ≠ k →
      LinearIndepOn K (fun i ↦ x i 1)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)) ∧
      LinearIndepOn K (fun i ↦ x i 2)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n))) :
    ∀ a : Fin n, w a 1 ⊗ₜ[K] w a 2 = x a 1 ⊗ₜ[K] x a 2 := by
  let J := mode0Support B α
  have hcontract : ∀ ζ : Module.Dual K (V 0),
      ∑ i : Fin n, ζ (x i 0) • (w i 1 ⊗ₜ[K] w i 2) =
        ∑ i : Fin n, ζ (x i 0) • (x i 1 ⊗ₜ[K] x i 2) := fun ζ ↦ by
    have hcon := congrArg (contractSlot0 ζ) hwsum
    simpa only [map_sum, contractSlot0_tprod, hw0] using hcon
  have hT_eq : ∀ j ∈ B,
      ∑ i ∈ J j, α i j • (w i 1 ⊗ₜ[K] w i 2) = ∑ i ∈ J j, α i j • (x i 1 ⊗ₜ[K] x i 2) :=
    fun j hj ↦ contract_mode0Support_eq hα_diag hη_eq hcontract hj
  by_cases hBc : Bᶜ = ∅
  · intro a
    have haB : a ∈ B := by
      by_contra ha_not
      have haBc : a ∈ Bᶜ := Finset.mem_compl.mpr ha_not
      rw [hBc] at haBc
      exact Finset.notMem_empty a haBc
    have hJa : J a = {a} := by
      ext i
      rw [show J a = mode0Support B α a from rfl, mem_mode0Support, Finset.mem_singleton]
      refine ⟨fun h ↦ h.elim id fun hi ↦ False.elim ?_, fun h ↦ Or.inl h⟩
      exact Finset.notMem_empty i (hBc ▸ Finset.mem_compl.mpr hi.1)
    have hTa := hT_eq a haB
    rw [hJa, Finset.sum_singleton, Finset.sum_singleton, hα_diag a haB a haB] at hTa
    simpa using hTa
  · have hpair1 := exists_smul_mode1_eq_of_pairIndep hx0 hx_np hx0_eq hα_diag hη_eq hcontract
      hpair_indep
    have hcontract2 : ∀ ζ : Module.Dual K (V 0),
        ∑ i : Fin n, ζ (x i 0) • (w i 2 ⊗ₜ[K] w i 1) =
          ∑ i : Fin n, ζ (x i 0) • (x i 2 ⊗ₜ[K] x i 1) := fun ζ ↦ by
      have hcomm := congrArg (TensorProduct.comm K (V 1) (V 2)) (hcontract ζ)
      simpa [map_sum] using hcomm
    have hpair2 := exists_smul_mode1_eq_of_pairIndep hx0 hx_np hx0_eq hα_diag hη_eq hcontract2
      fun j k hj hk hjk ↦ ⟨(hpair_indep j k hj hk hjk).2, (hpair_indep j k hj hk hjk).1⟩
    have hmu_exists : ∀ s ∈ Bᶜ, ∃ μ : K, w s 1 ⊗ₜ[K] w s 2 = μ • (x s 1 ⊗ₜ[K] x s 2) := by
      intro s hs
      obtain ⟨c₁, _, hc₁⟩ := hpair1 s hs
      obtain ⟨c₂, _, hc₂⟩ := hpair2 s hs
      refine ⟨c₁ * c₂, ?_⟩
      calc w s 1 ⊗ₜ[K] w s 2
          = (c₁ • x s 1) ⊗ₜ[K] (c₂ • x s 2) := by rw [hc₁, hc₂]
        _ = c₁ • (x s 1 ⊗ₜ[K] (c₂ • x s 2)) := (TensorProduct.smul_tmul' _ _ _).symm
        _ = c₁ • (c₂ • (x s 1 ⊗ₜ[K] x s 2)) := by rw [TensorProduct.tmul_smul]
        _ = (c₁ * c₂) • (x s 1 ⊗ₜ[K] x s 2) := smul_smul _ _ _
    choose μ_raw hμ_raw using hmu_exists
    let μ : Fin n → K := fun s ↦ if hs : s ∈ Bᶜ then μ_raw s hs else 1
    have hμ_eq : ∀ s ∈ Bᶜ, w s 1 ⊗ₜ[K] w s 2 = μ s • (x s 1 ⊗ₜ[K] x s 2) := fun s hs ↦ by
      simp only [μ, hs, ↓reduceDIte]
      exact hμ_raw s hs
    have h_Tj_sub : ∀ j ∈ B,
        w j 1 ⊗ₜ[K] w j 2 = x j 1 ⊗ₜ[K] x j 2 +
          ∑ i ∈ (J j).erase j, ((1 - μ i) * α i j) • (x i 1 ⊗ₜ[K] x i 2) := by
      intro j hj
      have hjJ : j ∈ J j := (mem_mode0Support B α j j).mpr (Or.inl rfl)
      have hT := hT_eq j hj
      rw [← Finset.add_sum_erase (J j) (fun i ↦ α i j • (w i 1 ⊗ₜ[K] w i 2)) hjJ,
        ← Finset.add_sum_erase (J j) (fun i ↦ α i j • (x i 1 ⊗ₜ[K] x i 2)) hjJ] at hT
      simp only [hα_diag j hj j hj, ↓reduceIte, one_smul] at hT
      have h_wsum : ∑ i ∈ (J j).erase j, α i j • (w i 1 ⊗ₜ[K] w i 2) =
          ∑ i ∈ (J j).erase j, (α i j * μ i) • (x i 1 ⊗ₜ[K] x i 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiBc : i ∈ Bᶜ := by
          rcases Finset.mem_erase.mp hi with ⟨hij, hiJ⟩
          rcases (mem_mode0Support B α j i).mp hiJ with rfl | hi'
          · exact absurd rfl hij
          · exact Finset.mem_compl.mpr hi'.1
        rw [hμ_eq i hiBc, smul_smul]
      rw [h_wsum] at hT
      have hsub := eq_sub_of_add_eq hT
      rw [hsub, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      congr 1
      ring
    have hμ_one : ∀ s₀ ∈ Bᶜ, μ s₀ = 1 :=
      coeff_eq_one_of_aligned_tmul hx0 hx_np hx0_eq hα_diag hpair_indep h_Tj_sub
    intro a
    by_cases haB : a ∈ B
    · rw [h_Tj_sub a haB]
      have hsum0 : ∑ i ∈ (J a).erase a, ((1 - μ i) * α i a) • (x i 1 ⊗ₜ[K] x i 2) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiBc : i ∈ Bᶜ := by
          rcases Finset.mem_erase.mp hi with ⟨hia, hiJ⟩
          rcases (mem_mode0Support B α a i).mp hiJ with rfl | hi'
          · exact absurd rfl hia
          · exact Finset.mem_compl.mpr hi'.1
        rw [hμ_one i hiBc, sub_self, zero_mul, zero_smul]
      rw [hsum0, add_zero]
    · have haBc : a ∈ Bᶜ := Finset.mem_compl.mpr haB
      rw [hμ_eq a haBc, hμ_one a haBc, one_smul]

/-- Under `IsConditionW K V x`, nonzero pairwise non-parallel mode-`0` vectors, and a mode-`0`
basis decomposition `(B, α, η)` such that `x · 1` and `x · 2` are linearly independent on every
union `mode0Support B α j ∪ mode0Support B α k` (`j ≠ k` in `B`), the tensor
`∑ i, ⨂ₜ[K] j, x i j` has a unique tensor rank decomposition. -/
theorem isUniqueTensorRankDecomp_of_mode0Decomp {K : Type*} [Field K]
    {n : ℕ} {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x : Fin n → ∀ j : Fin 3, V j}
    (hx0 : ∀ i, x i 0 ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span K {x j 0})
    (hW : IsConditionW K V x)
    {B : Finset (Fin n)} {α : Fin n → Fin n → K} {η : Fin n → Module.Dual K (V 0)}
    (hx0_eq : ∀ i, x i 0 = ∑ j ∈ B, α i j • x j 0)
    (hα_diag : ∀ i ∈ B, ∀ j ∈ B, α i j = if i = j then 1 else 0)
    (hη_eq : ∀ j ∈ B, ∀ i, η j (x i 0) = α i j)
    (hpair_indep : ∀ j k, j ∈ B → k ∈ B → j ≠ k →
      LinearIndepOn K (fun i ↦ x i 1)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)) ∧
      LinearIndepOn K (fun i ↦ x i 2)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n))) :
    IsUniqueTensorRankDecomp K (fun i ↦ ⨂ₜ[K] j, x i j) := by
  rw [isUniqueTensorRankDecomp_iff]
  refine ⟨fun a ↦ mem_puncturedSegreCone_iff.mpr ⟨x a, hW.nonzeroFactors_mode12 hx0 a, rfl⟩, ?_⟩
  intro r y hr hy hysum
  rw [Fintype.card_fin] at hr
  obtain ⟨hrn, π, w, _, hw0, hw_eq_y, hw_sum⟩ :=
    exists_aligned_decomp_of_isConditionW hx0 hx_np hW hr hy hysum
  subst hrn
  have htmul := aligned_tmul_eq_of_isConditionW hx0 hx_np hw0 hw_sum hx0_eq hα_diag hη_eq
    hpair_indep
  refine ⟨π, fun b ↦ ?_⟩
  have htprod : ∀ a : Fin r, (⨂ₜ[K] j, w a j) = ⨂ₜ[K] j, x a j := fun a ↦
    tprod_finThree_eq_of_slot0_eq_of_tmul_eq (hw0 a) (htmul a)
  have hb := (hw_eq_y (π b)).symm.trans (htprod (π b))
  simpa using hb

end StepTwoAlignment

end Papers.arxiv_2112_13793

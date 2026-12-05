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

import Papers.arxiv_2112_13793.FactorAlignment
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Main Uniqueness Theorem for 3-Tensors under Condition U and Condition W (`arXiv:2112.13793`)

This module proves Gubkin's main uniqueness theorem (`main.tex`,
`arXiv:2112.13793v1`, Theorem 1, lines 162–171, and Section 2, lines 265–377) for
tripartite tensor rank decompositions over an arbitrary field `K`, together with the sharp
field-size-guarded Condition W form corresponding to Section 1 Remark 2 (lines 172–174),
three-space `(X, Y, Z)` specializations, and a concrete non-degenerate `n = 4 > d = 3` witness
over `ℚ`.

## Main declarations

- `Papers.arxiv_2112_13793.triFamily`, `Papers.arxiv_2112_13793.triFamily_def`,
  `Papers.arxiv_2112_13793.triFamily_zero`, `Papers.arxiv_2112_13793.triFamily_one`,
  `Papers.arxiv_2112_13793.triFamily_two`,
  `Papers.arxiv_2112_13793.instAddCommGroupTriFamily`,
  `Papers.arxiv_2112_13793.instModuleTriFamily`: dependent three-slot module family
  `Fin 3 → Type v` assembling `(X, Y, Z)`.
- `Papers.arxiv_2112_13793.triTuple`, `Papers.arxiv_2112_13793.triTuple_def`,
  `Papers.arxiv_2112_13793.triTuple_zero`, `Papers.arxiv_2112_13793.triTuple_one`,
  `Papers.arxiv_2112_13793.triTuple_two`: dependent three-slot factor tuple into `triFamily`.
- `Papers.arxiv_2112_13793.isUniqueTensorRankDecomp_of_isConditionU`,
  `Papers.arxiv_2112_13793.tensorRank_eq_of_isConditionU`,
  `Papers.arxiv_2112_13793.exists_perm_tprod_eq_of_isConditionU`: uniqueness, tensor rank
  formula, and permutation identifiability under Condition U (Theorem 1).
- `Papers.arxiv_2112_13793.isUniqueTensorRankDecomp_of_isConditionU_three`,
  `Papers.arxiv_2112_13793.tensorRank_eq_of_isConditionU_three`,
  `Papers.arxiv_2112_13793.exists_perm_tprod_eq_of_isConditionU_three`: three-space
  specializations `(X, Y, Z)`.
- `Papers.arxiv_2112_13793.isUniqueTensorRankDecomp_of_isConditionW`,
  `Papers.arxiv_2112_13793.tensorRank_eq_of_isConditionW`,
  `Papers.arxiv_2112_13793.isUniqueTensorRankDecomp_of_isConditionW_three`: sharp
  field-size-guarded Condition W uniqueness and tensor rank formula (Section 1 Remark 2).
- `Papers.arxiv_2112_13793.exists_theorem1_witness_rat`: concrete `n = 4`, `d = 3` non-vacuity
  witness over `ℚ`.

## Source correspondence

From `main.tex` (`arXiv:2112.13793v1`):
- Section 1, Theorem 1 (lines 162–171) and Section 2 (lines 265–377):
  `isUniqueTensorRankDecomp_of_isConditionU`, `tensorRank_eq_of_isConditionU`,
  `exists_perm_tprod_eq_of_isConditionU`, `isUniqueTensorRankDecomp_of_isConditionU_three`,
  `tensorRank_eq_of_isConditionU_three`, `exists_perm_tprod_eq_of_isConditionU_three`.
- Section 1, Remark 2 (lines 172–174): `isUniqueTensorRankDecomp_of_isConditionW`,
  `tensorRank_eq_of_isConditionW`, `isUniqueTensorRankDecomp_of_isConditionW_three` (under the
  sharp field-size guard `Infinite K ∨ n - d₀ + 2 ≤ Nat.card K`; see
  `README.md#formalization-notes` and `isConditionW_not_isUnique_zmod2` in
  `FieldDependence.lean`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13793

open PiTensorProduct

section TriFamily

universe v

/-- Three-slot module family `Fin 3 → Type v` assembling `X`, `Y`, and `Z`. -/
@[expose] def triFamily (X Y Z : Type v) : Fin 3 → Type v
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y
  | ⟨2, _⟩ => Z

/-- Unfolding equation for `triFamily`. -/
theorem triFamily_def (X Y Z : Type v) :
    triFamily X Y Z = fun j : Fin 3 ↦ match j with | ⟨0, _⟩ => X | ⟨1, _⟩ => Y | ⟨2, _⟩ => Z := by
  rfl

@[simp]
theorem triFamily_zero (X Y Z : Type v) : triFamily X Y Z 0 = X := by rfl

@[simp]
theorem triFamily_one (X Y Z : Type v) : triFamily X Y Z 1 = Y := by rfl

@[simp]
theorem triFamily_two (X Y Z : Type v) : triFamily X Y Z 2 = Z := by rfl

/-- `AddCommGroup` instance on `triFamily X Y Z`. -/
instance instAddCommGroupTriFamily (X Y Z : Type v)
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] :
    ∀ j : Fin 3, AddCommGroup (triFamily X Y Z j)
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup X)
  | ⟨1, _⟩ => inferInstanceAs (AddCommGroup Y)
  | ⟨2, _⟩ => inferInstanceAs (AddCommGroup Z)

/-- `Module` instance on `triFamily X Y Z`. -/
instance instModuleTriFamily (K : Type*) [Semiring K] (X Y Z : Type v)
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] :
    ∀ j : Fin 3, Module K (triFamily X Y Z j)
  | ⟨0, _⟩ => inferInstanceAs (Module K X)
  | ⟨1, _⟩ => inferInstanceAs (Module K Y)
  | ⟨2, _⟩ => inferInstanceAs (Module K Z)

/-- Dependent three-slot factor tuple assembling `x : X`, `y : Y`, and `z : Z` into
`∀ j : Fin 3, triFamily X Y Z j`. -/
@[expose] def triTuple {X Y Z : Type v} (x : X) (y : Y) (z : Z) : ∀ j : Fin 3, triFamily X Y Z j
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

/-- Unfolding equation for `triTuple`. -/
theorem triTuple_def {X Y Z : Type v} (x : X) (y : Y) (z : Z) :
    triTuple x y z = fun j : Fin 3 ↦ match j with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z := by
  rfl

@[simp]
theorem triTuple_zero {X Y Z : Type v} (x : X) (y : Y) (z : Z) : triTuple x y z 0 = x := by rfl

@[simp]
theorem triTuple_one {X Y Z : Type v} (x : X) (y : Y) (z : Z) : triTuple x y z 1 = y := by rfl

@[simp]
theorem triTuple_two {X Y Z : Type v} (x : X) (y : Y) (z : Z) : triTuple x y z 2 = z := by rfl

end TriFamily

section MainTheorems

universe v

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

/-- If every mode-`0` factor `x i 0` is nonzero, no two distinct mode-`0` factors are parallel,
and `x` satisfies `IsConditionU`, then `∑ i, ⨂ₜ[K] j, x i j` has a unique tensor rank
decomposition. -/
theorem isUniqueTensorRankDecomp_of_isConditionU {K : Type*} [Field K] {n : ℕ}
    {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x : Fin n → ∀ j : Fin 3, V j}
    (hx0 : ∀ i, x i 0 ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span K {x j 0})
    (hU : IsConditionU K V x) :
    IsUniqueTensorRankDecomp K (fun i ↦ ⨂ₜ[K] j, x i j) := by
  obtain ⟨B, α, η, hB_card, hx0_eq, hα_diag, hη_eq⟩ :=
    exists_mode0_basis_decomp (K := K) (fun a ↦ x a 0)
  have hpair_indep : ∀ j k, j ∈ B → k ∈ B → j ≠ k →
      LinearIndepOn K (fun i ↦ x i 1)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)) ∧
      LinearIndepOn K (fun i ↦ x i 2)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)) := by
    intro j k hj hk hjk
    have hcard : (mode0Support B α j ∪ mode0Support B α k).card ≤
        n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2 := by
      rw [← hB_card]
      exact card_mode0Support_union_le B α hj hk hjk
    exact ⟨hU.linearIndepOn_mode1_of_card_le hcard, hU.linearIndepOn_mode2_of_card_le hcard⟩
  exact isUniqueTensorRankDecomp_of_mode0Decomp hx0 hx_np hU.isConditionW hx0_eq hα_diag hη_eq
    hpair_indep

/-- If every mode-`0` factor `x i 0` is nonzero, no two distinct mode-`0` factors are parallel,
and `x` satisfies `IsConditionU`, then the tensor rank of `∑ i, ⨂ₜ[K] j, x i j` equals `n`. -/
theorem tensorRank_eq_of_isConditionU {K : Type*} [Field K] {n : ℕ}
    {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x : Fin n → ∀ j : Fin 3, V j}
    (hx0 : ∀ i, x i 0 ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span K {x j 0})
    (hU : IsConditionU K V x) :
    tensorRank K V (∑ i : Fin n, ⨂ₜ[K] j, x i j) = n := by
  simpa using (isUniqueTensorRankDecomp_of_isConditionU hx0 hx_np hU).tensorRank_eq_card

/-- If `∑ i, ⨂ₜ[K] j, v i j = ∑ i, ⨂ₜ[K] j, x i j` for two `n`-term decompositions where `x` has
nonzero, pairwise non-parallel mode-`0` factors and satisfies `IsConditionU`, then the pure
tensors `⨂ₜ[K] j, v i j` are a permutation of `⨂ₜ[K] j, x i j`. -/
theorem exists_perm_tprod_eq_of_isConditionU {K : Type*} [Field K] {n : ℕ}
    {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x v : Fin n → ∀ j : Fin 3, V j}
    (hx0 : ∀ i, x i 0 ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span K {x j 0})
    (hU : IsConditionU K V x)
    (hsum : ∑ i : Fin n, (⨂ₜ[K] j, v i j) = ∑ i : Fin n, (⨂ₜ[K] j, x i j)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (⨂ₜ[K] j, v i j) = ⨂ₜ[K] j, x (σ i) j := by
  have huniq := isUniqueTensorRankDecomp_of_isConditionU hx0 hx_np hU
  have hrank : tensorRank K V (∑ i : Fin n, ⨂ₜ[K] j, x i j) = n := by
    simpa using huniq.tensorRank_eq_card
  have hv_mem : ∀ i : Fin n, (⨂ₜ[K] j, v i j) ∈ puncturedSegreCone K V :=
    fun i ↦ mem_puncturedSegreCone_of_tensorRank_eq hrank hsum i
  exact (isUniqueTensorRankDecomp_iff.mp huniq).2 n (fun i ↦ ⨂ₜ[K] j, v i j) (by simp) hv_mem hsum

/-- Three-space specialization of `isUniqueTensorRankDecomp_of_isConditionU` to explicit `K`-vector
spaces `X, Y, Z : Type v` assembled via `triFamily`. -/
theorem isUniqueTensorRankDecomp_of_isConditionU_three {K : Type*} [Field K] {n : ℕ}
    {X Y Z : Type v} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {x : Fin n → X} {y : Fin n → Y} {z : Fin n → Z}
    (hx0 : ∀ i, x i ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i ∉ Submodule.span K {x j})
    (hU : ∀ α : Fin n → K,
      min {a : Fin n | α a ≠ 0}.ncard
        (n - Module.finrank K (Submodule.span K (Set.range x)) + 2) ≤
        TensorProduct.tmulRank K Y Z (∑ a : Fin n, α a • (y a ⊗ₜ[K] z a))) :
    IsUniqueTensorRankDecomp K (V := triFamily X Y Z)
      (fun i ↦ ⨂ₜ[K] j, triTuple (x i) (y i) (z i) j) :=
  isUniqueTensorRankDecomp_of_isConditionU (V := triFamily X Y Z)
    (x := fun i ↦ triTuple (x i) (y i) (z i)) hx0 hx_np (isConditionU_iff.mpr hU)

/-- Three-space specialization of `tensorRank_eq_of_isConditionU` to explicit `K`-vector spaces
`X, Y, Z : Type v` assembled via `triFamily`. -/
theorem tensorRank_eq_of_isConditionU_three {K : Type*} [Field K] {n : ℕ}
    {X Y Z : Type v} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {x : Fin n → X} {y : Fin n → Y} {z : Fin n → Z}
    (hx0 : ∀ i, x i ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i ∉ Submodule.span K {x j})
    (hU : ∀ α : Fin n → K,
      min {a : Fin n | α a ≠ 0}.ncard
        (n - Module.finrank K (Submodule.span K (Set.range x)) + 2) ≤
        TensorProduct.tmulRank K Y Z (∑ a : Fin n, α a • (y a ⊗ₜ[K] z a))) :
    tensorRank K (triFamily X Y Z) (∑ i : Fin n, ⨂ₜ[K] j, triTuple (x i) (y i) (z i) j) = n :=
  tensorRank_eq_of_isConditionU (V := triFamily X Y Z)
    (x := fun i ↦ triTuple (x i) (y i) (z i)) hx0 hx_np (isConditionU_iff.mpr hU)

/-- Three-space specialization of `exists_perm_tprod_eq_of_isConditionU` to explicit `K`-vector
spaces `X, Y, Z : Type v` assembled via `triFamily`. -/
theorem exists_perm_tprod_eq_of_isConditionU_three {K : Type*} [Field K] {n : ℕ}
    {X Y Z : Type v} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {x v : Fin n → X} {y u : Fin n → Y} {z w : Fin n → Z}
    (hx0 : ∀ i, x i ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i ∉ Submodule.span K {x j})
    (hU : ∀ α : Fin n → K,
      min {a : Fin n | α a ≠ 0}.ncard
        (n - Module.finrank K (Submodule.span K (Set.range x)) + 2) ≤
        TensorProduct.tmulRank K Y Z (∑ a : Fin n, α a • (y a ⊗ₜ[K] z a)))
    (hsum : ∑ i : Fin n, (⨂ₜ[K] j, triTuple (v i) (u i) (w i) j) =
      ∑ i : Fin n, (⨂ₜ[K] j, triTuple (x i) (y i) (z i) j)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      (⨂ₜ[K] j, triTuple (v i) (u i) (w i) j) =
        ⨂ₜ[K] j, triTuple (x (σ i)) (y (σ i)) (z (σ i)) j :=
  exists_perm_tprod_eq_of_isConditionU (V := triFamily X Y Z)
    (x := fun i ↦ triTuple (x i) (y i) (z i)) (v := fun i ↦ triTuple (v i) (u i) (w i))
    hx0 hx_np (isConditionU_iff.mpr hU) hsum

/-- If every mode-`0` factor `x i 0` is nonzero, no two distinct mode-`0` factors are parallel,
`x` satisfies `IsConditionW`, and `K` is either infinite or has cardinality at least `n - d₀ + 2`,
then `∑ i, ⨂ₜ[K] j, x i j` has a unique tensor rank decomposition. -/
theorem isUniqueTensorRankDecomp_of_isConditionW {K : Type*} [Field K] {n : ℕ}
    {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x : Fin n → ∀ j : Fin 3, V j}
    (hx0 : ∀ i, x i 0 ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span K {x j 0})
    (hW : IsConditionW K V x)
    (hcard : Infinite K ∨
      n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2 ≤ Nat.card K) :
    IsUniqueTensorRankDecomp K (fun i ↦ ⨂ₜ[K] j, x i j) := by
  classical
  obtain ⟨B, α, η, hB_card, hx0_eq, hα_diag, hη_eq⟩ :=
    exists_mode0_basis_decomp (K := K) (fun a ↦ x a 0)
  have hpair_indep : ∀ j k, j ∈ B → k ∈ B → j ≠ k →
      LinearIndepOn K (fun i ↦ x i 1)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)) ∧
      LinearIndepOn K (fun i ↦ x i 2)
        ((mode0Support B α j ∪ mode0Support B α k : Finset (Fin n)) : Set (Fin n)) := by
    intro j k hj hk hjk
    let Bad : Finset K :=
      insert (0 : K) ((Bᶜ.filter fun i ↦ α i k ≠ 0).image fun i ↦ -(α i j / α i k))
    have hBad_card : Bad.card ≤ n - B.card + 1 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have himg_le : ((Bᶜ.filter fun i ↦ α i k ≠ 0).image fun i ↦ -(α i j / α i k)).card ≤
          Bᶜ.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
      rw [Finset.card_compl, Fintype.card_fin] at himg_le
      omega
    have hex_b : ∃ b : K, b ∉ Bad := by
      rcases hcard with hinf | hnat
      · exact Infinite.exists_notMem_finset Bad
      · by_cases hinf : Infinite K
        · exact Infinite.exists_notMem_finset Bad
        · have hfin : Finite K := not_infinite_iff_finite.mp hinf
          have hft : Fintype K := Fintype.ofFinite K
          rw [Nat.card_eq_fintype_card, ← hB_card] at hnat
          have hlt : Bad.card < (Finset.univ : Finset K).card := by
            rw [Finset.card_univ]
            omega
          obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨b, hb⟩
    obtain ⟨b, hb_not⟩ := hex_b
    have hb0 : b ≠ 0 := fun h ↦ hb_not (h ▸ Finset.mem_insert_self _ _)
    let ζ : Module.Dual K (V 0) := η j + b • η k
    let S : Finset (Fin n) := mode0Support B α j ∪ mode0Support B α k
    have hsupp_eq : {a : Fin n | ζ (x a 0) ≠ 0} = (S : Set (Fin n)) := by
      ext a
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_union,
        mem_mode0Support_iff hα_diag hj, mem_mode0Support_iff hα_diag hk, ζ,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hη_eq j hj a, hη_eq k hk a]
      constructor
      · intro hne
        by_contra! hall
        exact hne (by rw [hall.1, hall.2, mul_zero, add_zero])
      · intro hor h0
        by_cases ha_k : α a k = 0
        · have ha_j : α a j ≠ 0 := hor.resolve_right (not_not.mpr ha_k)
          rw [ha_k, mul_zero, add_zero] at h0
          exact ha_j h0
        · by_cases haB : a ∈ B
          · have hak : a = k := by
              by_contra hne
              simp [hα_diag a haB k hk, hne] at ha_k
            have hk0 : α k j + b * α k k = 0 := hak ▸ h0
            rw [hα_diag k hk j hj, hα_diag k hk k hk] at hk0
            simp only [hjk.symm, ↓reduceIte, mul_one, zero_add] at hk0
            exact hb0 hk0
          · have hb_bad : b = -(α a j / α a k) := by
              field_simp [ha_k]
              linear_combination h0
            apply hb_not
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
              ⟨Finset.mem_compl.mpr haB, ha_k⟩, hb_bad.symm⟩)
    have hS_le :
        S.card ≤ n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2 := by
      rw [← hB_card]
      exact card_mode0Support_union_le B α hj hk hjk
    have hWζ := isConditionW_iff.mp hW ζ
    rw [hsupp_eq, Set.ncard_coe_finset, min_eq_left hS_le] at hWζ
    have hsupp_mem : ∀ a, ζ (x a 0) ≠ 0 → a ∈ S := fun a ha ↦ by
      have ha' : a ∈ {i : Fin n | ζ (x i 0) ≠ 0} := ha
      rwa [hsupp_eq, Finset.mem_coe] at ha'
    have hhi1 := tmulRank_sum_le_finrank_span_left (fun a ↦ x a 1) (fun a ↦ x a 2)
      (fun a ↦ ζ (x a 0)) S hsupp_mem
    have hhi2 := tmulRank_sum_le_finrank_span_right (fun a ↦ x a 1) (fun a ↦ x a 2)
      (fun a ↦ ζ (x a 0)) S hsupp_mem
    have hle1 := finrank_span_image_le_finset_card (K := K) (fun a ↦ x a 1) S
    have hle2 := finrank_span_image_le_finset_card (K := K) (fun a ↦ x a 2) S
    refine ⟨(linearIndepOn_iff_finrank_span_finset (fun a ↦ x a 1) S).mpr (by omega),
      (linearIndepOn_iff_finrank_span_finset (fun a ↦ x a 2) S).mpr (by omega)⟩
  exact isUniqueTensorRankDecomp_of_mode0Decomp hx0 hx_np hW hx0_eq hα_diag hη_eq hpair_indep

/-- Under the hypotheses of `isUniqueTensorRankDecomp_of_isConditionW`, the tensor rank of
`∑ i, ⨂ₜ[K] j, x i j` equals `n`. -/
theorem tensorRank_eq_of_isConditionW {K : Type*} [Field K] {n : ℕ}
    {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x : Fin n → ∀ j : Fin 3, V j}
    (hx0 : ∀ i, x i 0 ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span K {x j 0})
    (hW : IsConditionW K V x)
    (hcard : Infinite K ∨
      n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2 ≤ Nat.card K) :
    tensorRank K V (∑ i : Fin n, ⨂ₜ[K] j, x i j) = n := by
  simpa using (isUniqueTensorRankDecomp_of_isConditionW hx0 hx_np hW hcard).tensorRank_eq_card

/-- Three-space specialization of `isUniqueTensorRankDecomp_of_isConditionW` to explicit `K`-vector
spaces `X, Y, Z : Type v` assembled via `triFamily`. -/
theorem isUniqueTensorRankDecomp_of_isConditionW_three {K : Type*} [Field K] {n : ℕ}
    {X Y Z : Type v} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {x : Fin n → X} {y : Fin n → Y} {z : Fin n → Z}
    (hx0 : ∀ i, x i ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i ∉ Submodule.span K {x j})
    (hW : ∀ η : Module.Dual K X,
      min {a : Fin n | η (x a) ≠ 0}.ncard
        (n - Module.finrank K (Submodule.span K (Set.range x)) + 2) ≤
        TensorProduct.tmulRank K Y Z (∑ a : Fin n, η (x a) • (y a ⊗ₜ[K] z a)))
    (hcard : Infinite K ∨
      n - Module.finrank K (Submodule.span K (Set.range x)) + 2 ≤ Nat.card K) :
    IsUniqueTensorRankDecomp K (V := triFamily X Y Z)
      (fun i ↦ ⨂ₜ[K] j, triTuple (x i) (y i) (z i) j) :=
  isUniqueTensorRankDecomp_of_isConditionW (V := triFamily X Y Z)
    (x := fun i ↦ triTuple (x i) (y i) (z i)) hx0 hx_np (isConditionW_iff.mpr hW) hcard

end MainTheorems

section Witnesses

/-- Concrete non-vacuity witness (`n = 4 > d = 3` over `ℚ`): the family in
`triFamily (Fin 3 → ℚ) (Fin 4 → ℚ) (Fin 4 → ℚ)` with mode-`0` vectors
`e₀, e₁, e₂, e₀ + e₁ + e₂` and standard basis vectors in modes `1` and `2` satisfies mode-`0`
nonvanishing, pairwise non-parallelism, `finrank = 3`, `IsConditionU`, unique tensor rank
decomposition, and `tensorRank = 4`. -/
theorem exists_theorem1_witness_rat :
    ∃ (x : Fin 4 → Fin 3 → ℚ) (y z : Fin 4 → Fin 4 → ℚ),
      (∀ i, x i ≠ 0) ∧
      (∀ i j, i ≠ j → x i ∉ Submodule.span ℚ {x j}) ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range x)) = 3 ∧
      IsConditionU ℚ (triFamily (Fin 3 → ℚ) (Fin 4 → ℚ) (Fin 4 → ℚ))
        (fun i ↦ triTuple (x i) (y i) (z i)) ∧
      IsUniqueTensorRankDecomp ℚ (V := triFamily (Fin 3 → ℚ) (Fin 4 → ℚ) (Fin 4 → ℚ))
        (fun i ↦ ⨂ₜ[ℚ] j, triTuple (x i) (y i) (z i) j) ∧
      tensorRank ℚ (triFamily (Fin 3 → ℚ) (Fin 4 → ℚ) (Fin 4 → ℚ))
        (∑ i : Fin 4, ⨂ₜ[ℚ] j, triTuple (x i) (y i) (z i) j) = 4 := by
  let e₃ : Fin 3 → Fin 3 → ℚ := fun j ↦ Pi.single j (1 : ℚ)
  let e₄ : Fin 4 → Fin 4 → ℚ := fun j ↦ Pi.single j (1 : ℚ)
  let x : Fin 4 → Fin 3 → ℚ := fun i ↦
    match i with
    | ⟨0, _⟩ => e₃ 0
    | ⟨1, _⟩ => e₃ 1
    | ⟨2, _⟩ => e₃ 2
    | ⟨3, _⟩ => fun _ ↦ 1
  have he₄_li : LinearIndependent ℚ e₄ := by
    convert (Pi.basisFun ℚ (Fin 4)).linearIndependent using 1
    ext i j
    simp [e₄, Pi.basisFun_apply]
  have hx0 : ∀ i : Fin 4, x i ≠ 0 := fun i h ↦ by
    fin_cases i
    · have := congrFun h 0; simp [x, e₃] at this
    · have := congrFun h 1; simp [x, e₃] at this
    · have := congrFun h 2; simp [x, e₃] at this
    · have := congrFun h 0; simp [x] at this
  have hx_np : ∀ i j : Fin 4, i ≠ j → x i ∉ Submodule.span ℚ {x j} := fun i j hij hmem ↦ by
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    fin_cases j <;> fin_cases i
    · exact absurd rfl hij
    · have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [x, e₃] at h0 h1
    · have h0 := congrFun hc 0; have h2 := congrFun hc 2; simp [x, e₃] at h0 h2
    · have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [x, e₃] at h0 h1
    · have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [x, e₃] at h0 h1
    · exact absurd rfl hij
    · have h1 := congrFun hc 1; have h2 := congrFun hc 2; simp [x, e₃] at h1 h2
    · have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [x, e₃] at h0 h1
    · have h0 := congrFun hc 0; have h2 := congrFun hc 2; simp [x, e₃] at h0 h2
    · have h1 := congrFun hc 1; have h2 := congrFun hc 2; simp [x, e₃] at h1 h2
    · exact absurd rfl hij
    · have h0 := congrFun hc 0; have h2 := congrFun hc 2; simp [x, e₃] at h0 h2
    · have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [x, e₃] at h0 h1; linarith
    · have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [x, e₃] at h0 h1; linarith
    · have h0 := congrFun hc 0; have h2 := congrFun hc 2; simp [x, e₃] at h0 h2; linarith
    · exact absurd rfl hij
  have hspan_top : Submodule.span ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hbasis : Submodule.span ℚ (Set.range e₃) = ⊤ := by
      have h1 := (Pi.basisFun ℚ (Fin 3)).span_eq
      have he_eq : ⇑(Pi.basisFun ℚ (Fin 3)) = e₃ := funext fun j ↦ Pi.basisFun_apply ℚ (Fin 3) j
      rwa [he_eq] at h1
    have hle : Submodule.span ℚ (Set.range e₃) ≤ Submodule.span ℚ (Set.range x) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
    rw [hbasis] at hle
    exact hle Submodule.mem_top
  have hdim0 : Module.finrank ℚ (Submodule.span ℚ (Set.range x)) = 3 := by
    rw [hspan_top]
    simp
  have hU_raw : ∀ α : Fin 4 → ℚ,
      min {a : Fin 4 | α a ≠ 0}.ncard
        (4 - Module.finrank ℚ (Submodule.span ℚ (Set.range x)) + 2) ≤
        TensorProduct.tmulRank ℚ (Fin 4 → ℚ) (Fin 4 → ℚ)
          (∑ a : Fin 4, α a • (e₄ a ⊗ₜ[ℚ] e₄ a)) := by
    intro α
    have hsylv := TensorProduct.finrank_span_add_finrank_span_le_card_add_tmulRank
      (K := ℚ) e₄ e₄ α
    dsimp only at hsylv
    set S : Set (Fin 4) := {a : Fin 4 | α a ≠ 0}
    have hdim : Module.finrank ℚ (Submodule.span ℚ (e₄ '' S)) = S.ncard := by
      have hli_sub : LinearIndependent ℚ (fun i : S ↦ e₄ i.1) :=
        he₄_li.comp (fun i : S ↦ i.1) Subtype.val_injective
      rw [Set.image_eq_range, finrank_span_eq_card hli_sub, Set.ncard_eq_toFinset_card']
      simp [S]
    rw [hdim] at hsylv
    exact (min_le_left _ _).trans (by omega)
  have hU : IsConditionU ℚ (triFamily (Fin 3 → ℚ) (Fin 4 → ℚ) (Fin 4 → ℚ))
      (fun i ↦ triTuple (x i) (e₄ i) (e₄ i)) :=
    isConditionU_iff.mpr hU_raw
  exact ⟨x, e₄, e₄, hx0, hx_np, hdim0, hU,
    isUniqueTensorRankDecomp_of_isConditionU_three hx0 hx_np hU_raw,
    tensorRank_eq_of_isConditionU_three hx0 hx_np hU_raw⟩

end Witnesses

end Papers.arxiv_2112_13793

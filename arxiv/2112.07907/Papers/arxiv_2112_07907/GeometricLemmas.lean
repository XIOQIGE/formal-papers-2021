module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas F. Holmsen, "On a transversal theorem of Montejano and Karasev" (published as "Some New
Results on Geometric Transversals", Discrete & Computational Geometry, 2023), arXiv:2112.07907,
https://arxiv.org/abs/2112.07907, DOI https://doi.org/10.1007/s00454-023-00573-2. Original
paper copyright (c) 2021-2023 Andreas F. Holmsen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Papers.arxiv_2112_07907.Defs

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Two Geometric Lemmas: Radon-Type Transversal Criterion and Acyclic Half-Space Separation

This module formalizes the two geometric lemmas in Section 3 of Andreas F. Holmsen, *On a
transversal theorem of Montejano and Karasev* (published as *Some New Results on Geometric
Transversals*, `arXiv:2112.07907`):

1. The Goodman--Pollack Radon-type characterization of $k$-dimensional affine transversals to
   $k + 2$ convex sets in $\mathbb{R}^d$.
2. The acyclic half-space separation lemma showing that vectors strictly separated by parallel
   half-spaces of opposite orientations cannot contain the origin in their convex hull.

## Main declarations

- `Papers.arxiv_2112_07907.exists_points_mem_convexHull_of_mem_convexHull_biUnion`: convex-hull
  selector picking one representative point per convex set in a finite union.
- `Papers.arxiv_2112_07907.exists_submodule_le_finrank_eq`: extending a submodule of dimension at
  most `k` to one of exact dimension `k` in a finite-dimensional real vector space.
- `Papers.arxiv_2112_07907.hasAffineTransversal_iff_exists_partition_convexHull`: indexed
  Goodman--Pollack transversal criterion for `k + 2` nonempty convex sets.
- `Papers.arxiv_2112_07907.hasAffineTransversalSet_iff_exists_partition_convexHull`:
  `Finset (Set E)` set-family version of the Goodman--Pollack transversal criterion.
- `Papers.arxiv_2112_07907.exists_inner_pos_of_lt_inner`: extracting a vector having strictly
  positive inner product with each `v i` from opposite strict half-space witnesses.
- `Papers.arxiv_2112_07907.zero_notMem_convexHull_of_exists_inner_pos`: if a single vector has
  strictly positive inner product with all elements of `s`, then `0 ∉ convexHull ℝ s`.
- `Papers.arxiv_2112_07907.zero_notMem_convexHull_of_lt_inner`: acyclic half-space separation
  lemma on `Fin n`, showing `0 ∉ convexHull ℝ (Set.range v)`.
- `Papers.arxiv_2112_07907.zero_notMem_convexHull_of_lt_inner_finset`: `Finset`-indexed variant
  showing `0 ∉ convexHull ℝ (v '' (S : Set ι))`.

## Source correspondence

Source: `main.tex`, Section 3 (`\section{Two geometric lemmas}`,
lines 154--192):

- Lemma  (lines 164--175):
  `Papers.arxiv_2112_07907.hasAffineTransversal_iff_exists_partition_convexHull`,
  `Papers.arxiv_2112_07907.hasAffineTransversalSet_iff_exists_partition_convexHull`.
- Lemma  (lines 179--192):
  `Papers.arxiv_2112_07907.exists_inner_pos_of_lt_inner`,
  `Papers.arxiv_2112_07907.zero_notMem_convexHull_of_exists_inner_pos`,
  `Papers.arxiv_2112_07907.zero_notMem_convexHull_of_lt_inner`,
  `Papers.arxiv_2112_07907.zero_notMem_convexHull_of_lt_inner_finset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_07907

/-! ### Goodman--Pollack transversal criterion -/

/-- If `q` lies in the convex hull of the union `⋃ i ∈ S, C i` of convex sets `C i` that are
nonempty on `S`, then we can pick one representative `p i ∈ C i` for each `i ∈ S` such that `q`
already lies in the convex hull of `p '' (S : Set ι)`. -/
theorem exists_points_mem_convexHull_of_mem_convexHull_biUnion
    {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Finset ι} {C : ι → Set E}
    (hconv : ∀ i ∈ S, Convex ℝ (C i)) (hne : ∀ i ∈ S, (C i).Nonempty)
    {q : E} (hq : q ∈ convexHull ℝ (⋃ i ∈ S, C i)) :
    ∃ p : ι → E, (∀ i ∈ S, p i ∈ C i) ∧ q ∈ convexHull ℝ (p '' (S : Set ι)) := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hq
  obtain ⟨κ, _, w, z, hw₀, hw₁, hz, hq_eq⟩ := hq
  have hz' : ∀ j : κ, ∃ i ∈ S, z j ∈ C i := fun j ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using hz j
  choose idx hidx_mem hidx_in using hz'
  let J : ι → Finset κ := fun i ↦ Finset.univ.filter (fun j ↦ idx j = i)
  let W : ι → ℝ := fun i ↦ ∑ j ∈ J i, w j
  let p : ι → E := fun i ↦
    if hi : i ∈ S then
      if 0 < W i then (J i).centerMass w z else (hne i hi).some
    else 0
  have hW_nonneg : ∀ i, 0 ≤ W i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hw₀ j
  have hW_sum : ∑ i ∈ S, W i = 1 := by
    calc
      ∑ i ∈ S, W i = ∑ i ∈ S, ∑ j ∈ Finset.univ with idx j = i, w j := rfl
      _ = ∑ j : κ, w j := Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hidx_mem j) w
      _ = 1 := hw₁
  have hp_mem : ∀ i ∈ S, p i ∈ C i := by
    intro i hi
    by_cases hWi : 0 < W i
    · dsimp only [p]
      rw [dite_eq_left hi, ite_eq_left hWi]
      refine (hconv i hi).centerMass_mem (fun j _ ↦ hw₀ j) hWi fun j hj ↦ ?_
      have hj_eq : idx j = i := (Finset.mem_filter.mp hj).2
      exact hj_eq ▸ hidx_in j
    · dsimp only [p]
      rw [dite_eq_left hi, ite_eq_right hWi]
      exact (hne i hi).some_mem
  have hW_smul : ∀ i ∈ S, W i • p i = ∑ j ∈ J i, w j • z j := by
    intro i hi
    by_cases hWi : 0 < W i
    · dsimp only [p]
      rw [dite_eq_left hi, ite_eq_left hWi, Finset.centerMass, smul_smul,
        mul_inv_cancel₀ hWi.ne', one_smul]
    · have hW0 : W i = 0 := le_antisymm (not_lt.mp hWi) (hW_nonneg i)
      have hwj0 : ∀ j ∈ J i, w j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw₀ j).mp hW0
      dsimp only [p]
      rw [dite_eq_left hi, ite_eq_right hWi, hW0, zero_smul]
      symm
      exact Finset.sum_eq_zero fun j hj ↦ by simp [hwj0 j hj]
  refine ⟨p, hp_mem, ?_⟩
  have hq_mem : S.centerMass W p ∈ convexHull ℝ (p '' (S : Set ι)) :=
    S.centerMass_mem_convexHull (fun i _ ↦ hW_nonneg i) (hW_sum.symm ▸ zero_lt_one)
      fun i hi ↦ Set.mem_image_of_mem p hi
  have hq_center : S.centerMass W p = q := by
    rw [S.centerMass_eq_of_sum_1 p hW_sum]
    calc
      ∑ i ∈ S, W i • p i = ∑ i ∈ S, ∑ j ∈ J i, w j • z j := Finset.sum_congr rfl hW_smul
      _ = ∑ j : κ, w j • z j :=
        Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hidx_mem j) (fun j ↦ w j • z j)
      _ = q := hq_eq
  exact hq_center ▸ hq_mem

/-- In a finite-dimensional real vector space `E`, any submodule `W` of dimension at most `k`
(with `k ≤ Module.finrank ℝ E`) can be enlarged to a submodule `W'` of exact dimension `k`. -/
theorem exists_submodule_le_finrank_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (W : Submodule ℝ E) (hW : Module.finrank ℝ W ≤ k) (hk : k ≤ Module.finrank ℝ E) :
    ∃ W' : Submodule ℝ E, W ≤ W' ∧ Module.finrank ℝ W' = k := by
  generalize hd : k - Module.finrank ℝ W = d
  induction d generalizing W with
  | zero =>
    exact ⟨W, le_rfl, by omega⟩
  | succ n ih =>
    have hW_lt : Module.finrank ℝ W < Module.finrank ℝ E := by omega
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hW_lt
      exact lt_irrefl _ hW_lt
    have hv_ex : ∃ v : E, v ∉ W := by
      by_contra hv
      push Not at hv
      exact hW_ne_top (Submodule.eq_top_iff'.mpr hv)
    obtain ⟨v, hv⟩ := hv_ex
    let W₁ : Submodule ℝ E := W ⊔ Submodule.span ℝ {v}
    have hW₁_dim : Module.finrank ℝ W₁ = Module.finrank ℝ W + 1 :=
      Submodule.finrank_sup_span_singleton hv
    obtain ⟨W', hW₁W', hW'dim⟩ := ih W₁ (by omega) (by omega)
    exact ⟨W', le_sup_left.trans hW₁W', hW'dim⟩

/-- Goodman--Pollack transversal criterion (indexed version): a family `C : Fin (k + 2) → Set E`
of nonempty convex sets in a finite-dimensional real vector space `E` of dimension at least `k`
admits a `k`-dimensional affine transversal if and only if there is a nontrivial bipartition
`(A, Aᶜ)` of `Fin (k + 2)` such that the convex hulls of `⋃ i ∈ A, C i` and `⋃ j ∈ Aᶜ, C j`
intersect. -/
theorem hasAffineTransversal_iff_exists_partition_convexHull
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (hkd : k ≤ Module.finrank ℝ E) {C : Fin (k + 2) → Set E}
    (hconv : ∀ i, Convex ℝ (C i)) (hne : ∀ i, (C i).Nonempty) :
    HasAffineTransversal k C ↔
      ∃ A : Finset (Fin (k + 2)), A.Nonempty ∧ A ≠ Finset.univ ∧
        (convexHull ℝ (⋃ i ∈ A, C i) ∩ convexHull ℝ (⋃ j ∈ Aᶜ, C j)).Nonempty := by
  classical
  constructor
  · intro hT
    obtain ⟨γ, _, hdim, hinter⟩ := hasAffineTransversal_iff_finrank.mp hT
    let p : Fin (k + 2) → E := fun i ↦ (hinter i).some
    have hpγ : ∀ i, p i ∈ γ := fun i ↦ Set.mem_of_mem_inter_left (hinter i).some_mem
    have hpC : ∀ i, p i ∈ C i := fun i ↦ Set.mem_of_mem_inter_right (hinter i).some_mem
    have hspan_le : vectorSpan ℝ (Set.range p) ≤ γ.direction := by
      rw [AffineSubspace.direction_eq_vectorSpan]
      exact vectorSpan_mono ℝ (Set.range_subset_iff.mpr hpγ)
    have hnot_ind : ¬ AffineIndependent ℝ p := by
      rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ p (Fintype.card_fin (k + 2))]
      exact (Submodule.finrank_mono hspan_le).trans_eq hdim
    obtain ⟨I, q, hqI, hqIc⟩ := Convex.radon_partition hnot_ind
    let A : Finset (Fin (k + 2)) := Finset.univ.filter (· ∈ I)
    have hA_coe : (A : Set (Fin (k + 2))) = I := by
      ext i
      simp [A]
    have hAc_coe : (Aᶜ : Set (Fin (k + 2))) = Iᶜ := by
      ext i
      simp [A]
    have hAne : A.Nonempty := by
      by_contra hAe
      rw [Finset.not_nonempty_iff_eq_empty] at hAe
      have hIe : I = ∅ := by simpa [hAe] using hA_coe.symm
      simp [hIe] at hqI
    have hAne_univ : A ≠ Finset.univ := by
      intro hAu
      have hIu : I = Set.univ := by simpa [hAu] using hA_coe.symm
      simp [hIu] at hqIc
    refine ⟨A, hAne, hAne_univ, q, ?_, ?_⟩
    · refine convexHull_mono (fun x hx ↦ ?_) hqI
      obtain ⟨i, hiI, rfl⟩ := hx
      exact Set.mem_biUnion (by simpa [A] using hiI) (hpC i)
    · refine convexHull_mono (fun x hx ↦ ?_) hqIc
      obtain ⟨j, hjIc, rfl⟩ := hx
      exact Set.mem_biUnion (by simpa [A] using hjIc) (hpC j)
  · rintro ⟨A, hAne, hAne_univ, q, hqA, hqAc⟩
    have hAc_ne : Aᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hAc
      exact hAne_univ (by simpa using congrArg (·ᶜ) hAc)
    obtain ⟨pA, hpA_mem, hq_pA⟩ := exists_points_mem_convexHull_of_mem_convexHull_biUnion
      (fun i _ ↦ hconv i) (fun i _ ↦ hne i) hqA
    obtain ⟨pAc, hpAc_mem, hq_pAc⟩ := exists_points_mem_convexHull_of_mem_convexHull_biUnion
      (fun j _ ↦ hconv j) (fun j _ ↦ hne j) hqAc
    let p : Fin (k + 2) → E := fun i ↦ if i ∈ A then pA i else pAc i
    have hp_mem : ∀ i, p i ∈ C i := fun i ↦ by
      by_cases hi : i ∈ A
      · simp [p, hi, hpA_mem i hi]
      · simp [p, hi, hpAc_mem i (by simpa using hi)]
    have hpA_img : p '' (A : Set (Fin (k + 2))) = pA '' (A : Set (Fin (k + 2))) := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, by simp [p, hi]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, by simp [p, hi]⟩
    have hpAc_img :
        p '' ((Aᶜ : Finset (Fin (k + 2))) : Set (Fin (k + 2))) =
          pAc '' ((Aᶜ : Finset (Fin (k + 2))) : Set (Fin (k + 2))) := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_compl]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, by dsimp only [p]; rw [ite_eq_right hj]⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, by dsimp only [p]; rw [ite_eq_right hj]⟩
    have hq_spanA : q ∈ affineSpan ℝ (p '' (A : Set (Fin (k + 2)))) := by
      rw [hpA_img]
      exact convexHull_subset_affineSpan _ hq_pA
    have hq_spanAc :
        q ∈ affineSpan ℝ (p '' ((Aᶜ : Finset (Fin (k + 2))) : Set (Fin (k + 2)))) := by
      rw [hpAc_img]
      exact convexHull_subset_affineSpan _ hq_pAc
    let WA : Submodule ℝ E := vectorSpan ℝ (p '' (A : Set (Fin (k + 2))))
    let WAc : Submodule ℝ E :=
      vectorSpan ℝ (p '' ((Aᶜ : Finset (Fin (k + 2))) : Set (Fin (k + 2))))
    let W : Submodule ℝ E := WA ⊔ WAc
    have hfin_img : ∀ (S : Finset (Fin (k + 2))), S.Nonempty →
        Module.finrank ℝ (vectorSpan ℝ (p '' (S : Set (Fin (k + 2))))) ≤ S.card - 1 := by
      intro S hSne
      have hcard : Fintype.card S = (S.card - 1) + 1 := by
        rw [Fintype.card_coe]
        exact (Nat.sub_add_cancel hSne.card_pos).symm
      rw [Set.image_eq_range]
      exact finrank_vectorSpan_range_le ℝ (fun i : S ↦ p i) hcard
    have hWA_le : Module.finrank ℝ WA ≤ A.card - 1 := hfin_img A hAne
    have hWAc_le : Module.finrank ℝ WAc ≤ Aᶜ.card - 1 := hfin_img Aᶜ hAc_ne
    have hW_le : Module.finrank ℝ W ≤ k := by
      have hsup : Module.finrank ℝ W ≤ Module.finrank ℝ WA + Module.finrank ℝ WAc :=
        Submodule.finrank_add_le_finrank_add_finrank WA WAc
      have hsum_card : A.card + Aᶜ.card = k + 2 := by
        simp [Fintype.card_fin]
      have hA_pos : 1 ≤ A.card := hAne.card_pos
      have hAc_pos : 1 ≤ Aᶜ.card := hAc_ne.card_pos
      omega
    obtain ⟨W', hWW', hW'dim⟩ := exists_submodule_le_finrank_eq W hW_le hkd
    let γ : AffineSubspace ℝ E := AffineSubspace.mk' q W'
    refine hasAffineTransversal_iff_finrank.mpr ⟨γ, AffineSubspace.mk'_nonempty q W', ?_, ?_⟩
    · rw [AffineSubspace.direction_mk', hW'dim]
    · intro i
      refine ⟨p i, ?_, hp_mem i⟩
      change p i ∈ AffineSubspace.mk' q W'
      rw [AffineSubspace.mem_mk']
      by_cases hi : i ∈ A
      · have hpi : p i ∈ affineSpan ℝ (p '' (A : Set (Fin (k + 2)))) :=
          subset_affineSpan ℝ _ (Set.mem_image_of_mem p hi)
        have hdir : p i -ᵥ q ∈ WA := by
          dsimp only [WA]
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction hpi hq_spanA
        exact hWW' ((le_sup_left : WA ≤ W) hdir)
      · have hi' : i ∈ (Aᶜ : Finset (Fin (k + 2))) := by simpa using hi
        have hpi :
            p i ∈ affineSpan ℝ (p '' ((Aᶜ : Finset (Fin (k + 2))) : Set (Fin (k + 2)))) :=
          subset_affineSpan ℝ _ (Set.mem_image_of_mem p hi')
        have hdir : p i -ᵥ q ∈ WAc := by
          dsimp only [WAc]
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction hpi hq_spanAc
        exact hWW' ((le_sup_right : WAc ≤ W) hdir)

/-- Goodman--Pollack transversal criterion (set-family version): a finite family
`F : Finset (Set E)` of `k + 2` nonempty convex sets in a finite-dimensional real vector space `E`
of dimension at least `k` admits a `k`-dimensional affine transversal if and only if there is a
nonempty proper subfamily `A ⊂ F` such that the convex hulls of `⋃ S ∈ A, S` and
`⋃ S ∈ (F : Set (Set E)) \ A, S` intersect. -/
theorem hasAffineTransversalSet_iff_exists_partition_convexHull
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (hkd : k ≤ Module.finrank ℝ E) {F : Finset (Set E)} (hcard : F.card = k + 2)
    (hconv : ∀ S ∈ F, Convex ℝ S) (hne : ∀ S ∈ F, S.Nonempty) :
    HasAffineTransversalSet k (F : Set (Set E)) ↔
      ∃ A : Finset (Set E), A ⊆ F ∧ A.Nonempty ∧ A ≠ F ∧
        (convexHull ℝ (⋃ S ∈ A, S) ∩
          convexHull ℝ (⋃ S ∈ (F : Set (Set E)) \ A, S)).Nonempty := by
  classical
  let e : Fin (k + 2) ≃ F := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let C : Fin (k + 2) → Set E := fun i ↦ (e i : Set E)
  have hC_inj : Function.Injective C := Subtype.coe_injective.comp e.injective
  have hC_range : Set.range C = (F : Set (Set E)) := by
    ext S
    simp only [Set.mem_range, Finset.mem_coe, C]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hS
      refine ⟨e.symm ⟨S, hS⟩, ?_⟩
      simp
  have hT_iff : HasAffineTransversalSet k (F : Set (Set E)) ↔ HasAffineTransversal k C := by
    rw [← hC_range, hasAffineTransversal_iff_set]
  rw [hT_iff, hasAffineTransversal_iff_exists_partition_convexHull hkd
    (fun i ↦ hconv _ (e i).2) (fun i ↦ hne _ (e i).2)]
  constructor
  · rintro ⟨A₀, hA₀ne, hA₀nu, hinter⟩
    let A : Finset (Set E) := A₀.image C
    have hAF : A ⊆ F := by
      intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact (e i).2
    have hAne : A.Nonempty := hA₀ne.image C
    have hAneF : A ≠ F := by
      intro hEq
      have hex : ∃ j : Fin (k + 2), j ∉ A₀ := by
        by_contra hfa
        push Not at hfa
        exact hA₀nu (Finset.eq_univ_iff_forall.mpr hfa)
      obtain ⟨j, hj⟩ := hex
      have hjF : C j ∈ F := (e j).2
      rw [← hEq] at hjF
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hjF
      exact hj (hC_inj hij ▸ hi)
    have hU1 : (⋃ S ∈ A, S) = ⋃ i ∈ A₀, C i := by
      ext x
      simp [A]
    have hU2 : (⋃ S ∈ (F : Set (Set E)) \ A, S) = ⋃ j ∈ A₀ᶜ, C j := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_sdiff, Finset.mem_coe, exists_prop, Finset.mem_compl, A,
        Finset.mem_image]
      constructor
      · rintro ⟨S, ⟨hSF, hSA⟩, hxS⟩
        refine ⟨e.symm ⟨S, hSF⟩, ?_, ?_⟩
        · intro hmem
          exact hSA ⟨e.symm ⟨S, hSF⟩, hmem, by simp [C]⟩
        · simpa [C] using hxS
      · rintro ⟨j, hj, hxj⟩
        refine ⟨C j, ⟨(e j).2, ?_⟩, hxj⟩
        rintro ⟨i, hi, hij⟩
        exact hj (hC_inj hij ▸ hi)
    refine ⟨A, hAF, hAne, hAneF, ?_⟩
    rw [hU1, hU2]
    exact hinter
  · rintro ⟨A, hAF, hAne, hAneF, hinter⟩
    let A₀ : Finset (Fin (k + 2)) := Finset.univ.filter (fun i ↦ C i ∈ A)
    have hA₀ne : A₀.Nonempty := by
      obtain ⟨S, hSA⟩ := hAne
      refine ⟨e.symm ⟨S, hAF hSA⟩, ?_⟩
      simp [A₀, C, hSA]
    have hA₀nu : A₀ ≠ Finset.univ := by
      have hss : A ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hAF, hAneF⟩
      obtain ⟨S, hSF, hSA⟩ := Finset.exists_of_ssubset hss
      intro hAu
      have hmem : e.symm ⟨S, hSF⟩ ∈ A₀ := by simp [hAu]
      simp [A₀, C, hSA] at hmem
    have hU1 : (⋃ i ∈ A₀, C i) = ⋃ S ∈ A, S := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, A₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hiA, hxi⟩
        exact ⟨C i, hiA, hxi⟩
      · rintro ⟨S, hSA, hxS⟩
        exact ⟨e.symm ⟨S, hAF hSA⟩, by simpa [C] using hSA, by simpa [C] using hxS⟩
    have hU2 : (⋃ j ∈ A₀ᶜ, C j) = ⋃ S ∈ (F : Set (Set E)) \ A, S := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_compl, A₀, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_prop, Set.mem_sdiff, Finset.mem_coe]
      constructor
      · rintro ⟨j, hjA, hxj⟩
        exact ⟨C j, ⟨(e j).2, hjA⟩, hxj⟩
      · rintro ⟨S, ⟨hSF, hSA⟩, hxS⟩
        exact ⟨e.symm ⟨S, hSF⟩, by simpa [C] using hSA, by simpa [C] using hxS⟩
    refine ⟨A₀, hA₀ne, hA₀nu, ?_⟩
    rw [hU1, hU2]
    exact hinter

/-! ### Acyclic half-space separation lemma -/

/-- Half-space separation helper: if vectors `u, w : E` satisfy `inner ℝ w (v i) < b i` and
`b i < inner ℝ u (v i)` for all `i : Fin n`, then `y = u - w` satisfies `0 < inner ℝ y (v i)`
for all `i`. -/
theorem exists_inner_pos_of_lt_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (v : Fin n → E) (b : Fin n → ℝ)
    (h : ∃ u w : E, ∀ i, inner ℝ w (v i) < b i ∧ b i < inner ℝ u (v i)) :
    ∃ y : E, ∀ i, 0 < inner ℝ y (v i) := by
  obtain ⟨u, w, huw⟩ := h
  refine ⟨u - w, fun i ↦ ?_⟩
  rw [inner_sub_left]
  linarith [huw i]

/-- If there exists `y : E` having strictly positive inner product with every element of `s`, then
`0 ∉ convexHull ℝ s`. -/
theorem zero_notMem_convexHull_of_exists_inner_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} (h : ∃ y : E, ∀ x ∈ s, 0 < inner ℝ y x) :
    (0 : E) ∉ convexHull ℝ s := by
  obtain ⟨y, hy⟩ := h
  intro h0
  have hconv : Convex ℝ {x : E | 0 < inner ℝ y x} :=
    convex_halfSpace_gt (innerₗ E y).isLinear 0
  have hsub : convexHull ℝ s ⊆ {x : E | 0 < inner ℝ y x} := convexHull_min hy hconv
  have hpos : 0 < inner ℝ y 0 := hsub h0
  simp at hpos

/-- Acyclic half-space separation lemma: if `u, w : E` satisfy
`inner ℝ w (v i) < b i < inner ℝ u (v i)` for all `i : Fin n`, then
`0 ∉ convexHull ℝ (Set.range v)`. -/
theorem zero_notMem_convexHull_of_lt_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (v : Fin n → E) (b : Fin n → ℝ)
    (h : ∃ u w : E, ∀ i, inner ℝ w (v i) < b i ∧ b i < inner ℝ u (v i)) :
    (0 : E) ∉ convexHull ℝ (Set.range v) := by
  obtain ⟨y, hy⟩ := exists_inner_pos_of_lt_inner v b h
  exact zero_notMem_convexHull_of_exists_inner_pos ⟨y, Set.forall_mem_range.mpr hy⟩

/-- `Finset`-indexed acyclic half-space separation lemma: if `S : Finset ι` and `u, w : E` satisfy
`inner ℝ w (v i) < b i < inner ℝ u (v i)` for all `i ∈ S`, then
`0 ∉ convexHull ℝ (v '' (S : Set ι))`. -/
theorem zero_notMem_convexHull_of_lt_inner_finset {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Finset ι) (v : ι → E) (b : ι → ℝ)
    (h : ∃ u w : E, ∀ i ∈ S, inner ℝ w (v i) < b i ∧ b i < inner ℝ u (v i)) :
    (0 : E) ∉ convexHull ℝ (v '' (S : Set ι)) := by
  obtain ⟨u, w, huw⟩ := h
  refine zero_notMem_convexHull_of_exists_inner_pos ⟨u - w, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  rw [inner_sub_left]
  linarith [huw i hi]

end Papers.arxiv_2112_07907

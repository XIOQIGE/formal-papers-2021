module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.AmplyEquivalentCones
public import Papers.arxiv_2102_02686.InstabilityStrata
public import Papers.arxiv_2102_02686.ToricAmpleAndCox

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The Hilbert–Mumford Bad Locus for Projective Toric Varieties

This module formalizes under standard Lean axioms Proposition 4.8 (`\label{bad_locus_ample}`) and
the primitive-collection destabilizing one-parameter subgroup
(`\label{non_simplicial_primitive_relation}`) from Section 4.3 of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Main declarations

- **Conic Carathéodory decomposition**: `exists_linearIndependent_ratCoeff_mem_cone`.
- **Primitive-collection destabilizing 1-PS**: `primDestabCone`, `primDestabCone_maximal`,
  `primDestabCone_mem`, `sum_rayGenerator_mem_primDestabCone`, `primDestabScale`,
  `primDestabScale_pos`, `primDestabRayCoeff`, `primDestabRayCoeff_eq_neg_scale_of_mem_not_le`,
  `primDestabRayCoeff_eq_zero_of_notMem_not_le`, `primDestabRayCoeff_nonpos_of_not_le`,
  `primDestabRayCoeff_nonneg_of_notMem`, `primDestabRayCoeff_lt_zero_exists`,
  `rayRelationMap_primDestabRayCoeff`, `primDestabCochar`, `primDestabCochar_apply_primeDivisor`,
  `oneParamToRayDivisor_primDestabCochar`, `primDestabCochar_ne_zero`.
- **Destabilization and Proposition 4.8**: `primDestabCochar_mem_limitCocharSet`,
  `coxPairing_primDestabCochar_neg`, `picardRealFunctional_primDestabCochar_neg`,
  `mem_limitCocharSet_pairing_nonneg_of_notMem_coxIrrelevantLocus`, `diagSemistableLocus_toric_eq`,
  `bad_locus_ample`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 4.3, Proposition 4.8 (`\label{bad_locus_ample}`, lines 834–908) and
  `\label{non_simplicial_primitive_relation}` (lines 880–891, 908):
  `exists_linearIndependent_ratCoeff_mem_cone`, `primDestabRayCoeff`, `primDestabCochar`,
  `primDestabCochar_mem_limitCocharSet`, `coxPairing_primDestabCochar_neg`,
  `picardRealFunctional_primDestabCochar_neg`,
  `mem_limitCocharSet_pairing_nonneg_of_notMem_coxIrrelevantLocus`, `diagSemistableLocus_toric_eq`,
  `bad_locus_ample`.

## Formalization notes

None.
-/

public section

open Set TauCeti TauCeti.Toric
open scoped Pointwise TensorProduct

namespace Papers.arxiv_2102_02686

section ToricBadLocus

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-! ### 1. Conic Carathéodory Decomposition in a Rational Polyhedral Cone -/

private noncomputable def ratTensorRealEquiv (Φ : Fan i) : (ℝ ⊗[ℚ] (ℚ ⊗[ℤ] N)) ≃ₗ[ℝ] V :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ N).trans Φ.lattice.isBaseChange.equiv

private noncomputable def ratTensorToReal (Φ : Fan i) : (ℚ ⊗[ℤ] N) →+ V :=
  (ratTensorRealEquiv Φ).toAddEquiv.toAddMonoidHom.comp
    (TensorProduct.mk ℚ ℝ (ℚ ⊗[ℤ] N) 1).toAddMonoidHom

private theorem ratTensorToReal_smul (Φ : Fan i) (q : ℚ) (x : ℚ ⊗[ℤ] N) :
    ratTensorToReal Φ (q • x) = (q : ℝ) • ratTensorToReal Φ x := by
  change ratTensorRealEquiv Φ ((1 : ℝ) ⊗ₜ[ℚ] (q • x)) =
    (q : ℝ) • ratTensorRealEquiv Φ ((1 : ℝ) ⊗ₜ[ℚ] x)
  rw [← TensorProduct.smul_tmul, Rat.smul_one_eq_cast,
    show (q : ℝ) ⊗ₜ[ℚ] x = (q : ℝ) • ((1 : ℝ) ⊗ₜ[ℚ] x) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]

private theorem ratTensorToReal_tmul_one (Φ : Fan i) (n : N) :
    ratTensorToReal Φ ((1 : ℚ) ⊗ₜ[ℤ] n) = i n := by
  change Φ.lattice.isBaseChange.equiv
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ N)
      ((1 : ℝ) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] n))) = i n
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
    Φ.lattice.isBaseChange.equiv_tmul, one_smul]; rfl

private theorem mem_hull_erase_of_coeff_zero {α : Type*} [DecidableEq α] (f : α → V)
    (S : Finset α) (a : S → ℝ) (ha_nn : ∀ x : S, 0 ≤ a x) (x₀ : S) (hx₀ : a x₀ = 0) :
    (∑ x : S, a x • f x.1) ∈ PointedCone.hull ℝ (Set.range fun x : S.erase x₀.1 ↦ f x.1) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun x ↦ ⟨a ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
    ha_nn ⟨x.1, Finset.mem_of_mem_erase x.2⟩⟩, ?_⟩
  change (∑ x : S.erase x₀.1, a ⟨x.1, Finset.mem_of_mem_erase x.2⟩ • f x.1) = _
  let g : α → V := fun y ↦ (if h : y ∈ S then a ⟨y, h⟩ else 0) • f y
  rw [show (∑ x : S.erase x₀.1, a ⟨x.1, Finset.mem_of_mem_erase x.2⟩ • f x.1) =
      ∑ y ∈ S.erase x₀.1, g y by
        rw [← Finset.sum_coe_sort (S.erase x₀.1) g]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [g, Finset.mem_of_mem_erase x.2],
    show (∑ x : S, a x • f x.1) = ∑ y ∈ S, g y by
        rw [← Finset.sum_coe_sort S g]; exact Finset.sum_congr rfl fun x _ ↦ by simp [g, x.2]]
  refine Finset.sum_subset (Finset.erase_subset x₀.1 S) fun y hyS hyE ↦ ?_
  have hy_eq : y = x₀.1 := by by_contra hne; exact hyE (Finset.mem_erase.mpr ⟨hne, hyS⟩)
  subst hy_eq; simp [g, hyS, hx₀]

/-- **Conic Carathéodory decomposition** (`[CLS11]`, Proposition 11.1.7): every lattice vector
`u : N` whose image `i u` lies in a cone `σ ∈ Φ.cones` belongs to a simplicial subcone generated by
an `ℝ`-linearly independent subset `S` of rays of `σ`, with nonnegative rational coefficients
supported on `S`. -/
theorem exists_linearIndependent_ratCoeff_mem_cone (Φ : Fan i) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) {u : N} (hu : i u ∈ σ) :
    ∃ (S : Finset Φ.Ray) (b : Φ.Ray → ℚ),
      (∀ ρ ∈ S, ρ.toCone.1 ≤ σ) ∧
      LinearIndependent ℝ (fun ρ : S ↦ i (Φ.rayGenerator ρ.1)) ∧
      (∀ ρ : Φ.Ray, 0 ≤ b ρ) ∧
      (∀ ρ : Φ.Ray, ρ ∉ S → b ρ = 0) ∧
      (1 : ℚ) ⊗ₜ[ℤ] u = ∑ ρ : Φ.Ray, b ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) := by
  classical
  let P : Finset Φ.Ray → Prop := fun S ↦ (∀ ρ ∈ S, ρ.toCone.1 ≤ σ) ∧
    i u ∈ PointedCone.hull ℝ (Set.range fun ρ : S ↦ i (Φ.rayGenerator ρ.1))
  have hP_ex : ∃ n : ℕ, ∃ S : Finset Φ.Ray, S.card = n ∧ P S := by
    let Rσ : Finset Φ.Ray := Finset.univ.filter fun ρ : Φ.Ray ↦ ρ.toCone.1 ≤ σ
    refine ⟨Rσ.card, Rσ, rfl, fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2, ?_⟩
    have hrange : (Set.range fun ρ : Rσ ↦ i (Φ.rayGenerator ρ.1)) =
        (i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩} := by
      ext v; constructor
      · rintro ⟨⟨ρ, hρ⟩, rfl⟩; exact ⟨ρ, (Finset.mem_filter.mp hρ).2, rfl⟩
      · rintro ⟨ρ, hρ, rfl⟩; exact ⟨⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hρ⟩⟩, rfl⟩
    rw [hrange, Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]; exact hu
  obtain ⟨S, hScard, hSsub, hShull⟩ := Nat.find_spec hP_ex
  have hSmin : ∀ S' : Finset Φ.Ray, P S' → S.card ≤ S'.card := fun S' hS' ↦ by
    rw [hScard]; exact Nat.find_min' hP_ex ⟨S', rfl, hS'⟩
  obtain ⟨a, ha_sum⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hShull
  have ha_sumR : ∑ ρ : S, (a ρ : ℝ) • i (Φ.rayGenerator ρ.1) = i u := ha_sum
  have ha_pos : ∀ ρ : S, 0 < (a ρ : ℝ) := fun ρ₀ ↦ lt_of_le_of_ne (a ρ₀).2 fun h0 ↦
    (not_lt.mpr (hSmin _ ⟨fun ρ hρ ↦ hSsub ρ (Finset.mem_of_mem_erase hρ),
      ha_sumR ▸ mem_hull_erase_of_coeff_zero (fun ρ ↦ i (Φ.rayGenerator ρ))
        S (fun ρ ↦ (a ρ : ℝ)) (fun ρ ↦ (a ρ).2) ρ₀ h0.symm⟩))
      (Finset.card_erase_lt_of_mem ρ₀.2)
  have hli : LinearIndependent ℝ (fun ρ : S ↦ i (Φ.rayGenerator ρ.1)) := by
    by_contra hdep
    obtain ⟨c, hcsum, ρ₁, hc₁⟩ := Fintype.not_linearIndependent_iff.mp hdep
    obtain ⟨c', hc'sum, ρ₁, hc'₁⟩ : ∃ c' : S → ℝ,
        (∑ ρ : S, c' ρ • i (Φ.rayGenerator ρ.1) = 0) ∧ ∃ ρ : S, 0 < c' ρ := by
      rcases lt_or_gt_of_ne hc₁ with hlt | hgt
      · refine ⟨-c, ?_, ρ₁, neg_pos.mpr hlt⟩
        have hneg : (∑ ρ : S, (-c) ρ • i (Φ.rayGenerator ρ.1)) =
            -∑ ρ : S, c ρ • i (Φ.rayGenerator ρ.1) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
        rw [hneg, hcsum, neg_zero]
      · exact ⟨c, hcsum, ρ₁, hgt⟩
    let T : Finset S := Finset.univ.filter fun ρ : S ↦ 0 < c' ρ
    obtain ⟨ρ₀, hρ₀T, hρ₀min⟩ := Finset.exists_min_image T (fun ρ ↦ (a ρ : ℝ) / c' ρ)
      ⟨ρ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ ρ₁, hc'₁⟩⟩
    have hc'₀_pos : 0 < c' ρ₀ := (Finset.mem_filter.mp hρ₀T).2
    let t : ℝ := (a ρ₀ : ℝ) / c' ρ₀
    let a' : S → ℝ := fun ρ ↦ (a ρ : ℝ) - t * c' ρ
    have ha'_nn : ∀ ρ : S, 0 ≤ a' ρ := fun ρ ↦ by
      dsimp only [a']; by_cases hc : 0 < c' ρ
      · linarith [(le_div_iff₀ hc).mp (hρ₀min ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hc⟩))]
      · linarith [mul_nonpos_of_nonneg_of_nonpos
          (div_pos (ha_pos ρ₀) hc'₀_pos).le (not_lt.mp hc), (a ρ).2]
    have ha'_sum : ∑ ρ : S, a' ρ • i (Φ.rayGenerator ρ.1) = i u := by
      have hlin : (∑ ρ : S, a' ρ • i (Φ.rayGenerator ρ.1)) =
          (∑ ρ : S, (a ρ : ℝ) • i (Φ.rayGenerator ρ.1)) -
            t • ∑ ρ : S, c' ρ • i (Φ.rayGenerator ρ.1) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [a']; rw [sub_smul, mul_smul]
      rw [hlin, hc'sum, smul_zero, sub_zero, ha_sumR]
    exact (not_lt.mpr (hSmin _ ⟨fun ρ hρ ↦ hSsub ρ (Finset.mem_of_mem_erase hρ),
      ha'_sum ▸ mem_hull_erase_of_coeff_zero (fun ρ ↦ i (Φ.rayGenerator ρ)) S a' ha'_nn ρ₀
        (by dsimp only [a', t]; rw [div_mul_cancel₀ _ hc'₀_pos.ne', sub_self])⟩))
      (Finset.card_erase_lt_of_mem ρ₀.2)
  let w : S → (ℚ ⊗[ℤ] N) := fun ρ ↦ (1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ.1
  have hli_Q : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]; intro g hg ρ
    have hgV : ∑ ν : S, (g ν : ℝ) • i (Φ.rayGenerator ν.1) = 0 := by
      have hmap := congrArg (ratTensorToReal Φ) hg
      rw [map_sum, map_zero] at hmap
      simpa only [ratTensorToReal_smul, w, ratTensorToReal_tmul_one] using hmap
    exact Rat.cast_injective (α := ℝ) <| by
      rw [Rat.cast_zero]; exact Fintype.linearIndependent_iff.mp hli (fun ν ↦ (g ν : ℝ)) hgV ρ
  have hli_range : LinearIndepOn ℚ id (Set.range w) :=
    (linearIndepOn_id_range_iff hli_Q.injective).mpr hli_Q
  let B : Module.Basis (hli_range.extend (Set.subset_univ _)) ℚ (ℚ ⊗[ℤ] N) :=
    Module.Basis.extend hli_range
  let BR : Module.Basis (hli_range.extend (Set.subset_univ _)) ℝ V :=
    ((TensorProduct.isBaseChange ℚ (ℚ ⊗[ℤ] N) ℝ).basis B).map (ratTensorRealEquiv Φ)
  have hBR_apply : ∀ k, BR k = ratTensorToReal Φ (B k) := fun k ↦ by
    change ratTensorRealEquiv Φ (((TensorProduct.isBaseChange ℚ (ℚ ⊗[ℤ] N) ℝ).basis B) k) =
      ratTensorRealEquiv Φ ((1 : ℝ) ⊗ₜ[ℚ] B k)
    rw [IsBaseChange.basis_apply]; rfl
  let idx : S → hli_range.extend (Set.subset_univ _) := fun ρ ↦
    ⟨w ρ, hli_range.subset_extend (Set.subset_univ _) ⟨ρ, rfl⟩⟩
  have hidx_inj : Function.Injective idx := fun _ _ h ↦ hli_Q.injective (congrArg Subtype.val h)
  have hB_idx : ∀ ρ : S, B (idx ρ) = w ρ := fun _ ↦ Module.Basis.extend_apply_self _ _
  let uQ : ℚ ⊗[ℤ] N := (1 : ℚ) ⊗ₜ[ℤ] u
  have hu_repr : ∀ k, BR.repr (i u) k = (B.repr uQ k : ℝ) := fun k ↦ by
    have hsumV : i u = ∑ j ∈ (B.repr uQ).support, (B.repr uQ j : ℝ) • BR j := by
      calc i u = ratTensorToReal Φ uQ := (ratTensorToReal_tmul_one Φ u).symm
        _ = ratTensorToReal Φ (∑ j ∈ (B.repr uQ).support, B.repr uQ j • B j) := by
            congr 1; simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
              (B.linearCombination_repr uQ).symm
        _ = ∑ j ∈ (B.repr uQ).support, (B.repr uQ j : ℝ) • BR j := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [ratTensorToReal_smul, hBR_apply]
    have hcoord := congrArg (BR.coord k) hsumV
    rw [map_sum] at hcoord
    simp only [Module.Basis.coord_apply, map_smul, smul_eq_mul, BR.repr_self, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero] at hcoord
    by_cases hk : B.repr uQ k = 0
    · simpa [hk] using hcoord
    · simpa [hk] using hcoord
  have hu_repr_a : ∀ k, BR.repr (i u) k = ∑ ρ : S, if idx ρ = k then (a ρ : ℝ) else 0 := fun k ↦ by
    have hsumV : i u = ∑ ρ : S, (a ρ : ℝ) • BR (idx ρ) := by
      rw [← ha_sumR]
      exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hBR_apply, hB_idx, ratTensorToReal_tmul_one]
    have hcoord := congrArg (BR.coord k) hsumV
    rw [map_sum] at hcoord
    simpa only [Module.Basis.coord_apply, map_smul, smul_eq_mul, BR.repr_self, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero] using hcoord
  have hB_idx_eq : ∀ ρ : S, (B.repr uQ (idx ρ) : ℝ) = (a ρ : ℝ) := fun ρ ↦ by
    rw [← hu_repr, hu_repr_a, Finset.sum_eq_single ρ]
    · simp
    · intro _ _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (hidx_inj h) hne
    · intro h; exact absurd (Finset.mem_univ ρ) h
  have hB_not_range : ∀ k, k ∉ Set.range idx → B.repr uQ k = 0 := fun k hk ↦
    Rat.cast_injective (α := ℝ) <| by
      rw [Rat.cast_zero, ← hu_repr, hu_repr_a]
      exact Finset.sum_eq_zero fun ρ _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨ρ, heq⟩ hk
  let b : Φ.Ray → ℚ := fun ρ ↦ if h : ρ ∈ S then B.repr uQ (idx ⟨ρ, h⟩) else 0
  refine ⟨S, b, hSsub, hli, fun ρ ↦ ?_, fun ρ hρ ↦ by simp [b, hρ], ?_⟩
  · dsimp only [b]; split_ifs with h
    · exact_mod_cast (hB_idx_eq ⟨ρ, h⟩).symm ▸ (a ⟨ρ, h⟩).2
    · exact le_rfl
  · have hsupp_sub : (B.repr uQ).support ⊆ Finset.univ.image idx := fun k hk ↦ by
      have hmem : k ∈ Set.range idx := by
        by_contra hnot; exact Finsupp.mem_support_iff.mp hk (hB_not_range k hnot)
      obtain ⟨ρ, rfl⟩ := hmem; exact Finset.mem_image.mpr ⟨ρ, Finset.mem_univ ρ, rfl⟩
    calc uQ = ∑ k ∈ (B.repr uQ).support, B.repr uQ k • B k := by
          simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
            (B.linearCombination_repr uQ).symm
      _ = ∑ k ∈ Finset.univ.image idx, B.repr uQ k • B k :=
          Finset.sum_subset hsupp_sub fun k _ hk ↦ by
            rw [Finsupp.notMem_support_iff.mp hk, zero_smul]
      _ = ∑ ρ : S, B.repr uQ (idx ρ) • B (idx ρ) :=
          Finset.sum_image fun _ _ _ _ h ↦ hidx_inj h
      _ = ∑ ρ ∈ S, b ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) := by
          rw [← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hB_idx]; simp [b, w, ρ.2]
      _ = ∑ ρ : Φ.Ray, b ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) :=
          Finset.sum_subset (Finset.subset_univ S) fun ρ _ hρ ↦ by simp [b, hρ]

/-! ### 2. Primitive-Collection Destabilizing One-Parameter Subgroup -/

private theorem exists_primDestabData {Φ : Fan i} (hΦ : Φ.IsComplete)
    {C : Finset Φ.Ray} (hC : Φ.IsPrimitiveCollection C) :
    ∃ (σ : PointedCone ℝ V) (K : ℕ) (n : Φ.Ray → ℕ),
      Maximal (· ∈ Φ.cones) σ ∧ i (∑ ρ ∈ C, Φ.rayGenerator ρ) ∈ σ ∧
      (∃ ρ ∈ C, ¬ ρ.toCone.1 ≤ σ) ∧ 0 < K ∧
      (∀ ρ : Φ.Ray, ¬ ρ.toCone.1 ≤ σ → n ρ = 0) ∧
      (K : ℤ) • (∑ ρ ∈ C, Φ.rayGenerator ρ) = ∑ ρ : Φ.Ray, (n ρ : ℤ) • Φ.rayGenerator ρ := by
  let uC : N := ∑ ρ ∈ C, Φ.rayGenerator ρ
  obtain ⟨ω, hω, huω⟩ := (Fan.isComplete_iff Φ).mp hΦ (i uC)
  obtain ⟨σ, hωσ, hσmax⟩ := Φ.finite_cones.exists_le_maximal hω
  have huσ : i uC ∈ σ := hωσ huω
  have hex_out : ∃ ρ ∈ C, ¬ ρ.toCone.1 ≤ σ := by
    by_contra! hall; exact ((Φ.isPrimitiveCollection_def C).mp hC).1 ⟨σ, hσmax.prop, hall⟩
  obtain ⟨S, b, hSsub, _, hb_nn, hb_zero, hb_eq⟩ :=
    exists_linearIndependent_ratCoeff_mem_cone Φ hσmax.prop huσ
  let K : ℕ := ∏ ρ : Φ.Ray, (b ρ).den
  let n : Φ.Ray → ℕ := fun ρ ↦ (b ρ).num.toNat * (K / (b ρ).den)
  have hn_cast : ∀ ρ : Φ.Ray, ((n ρ : ℕ) : ℚ) = (K : ℚ) * b ρ := fun ρ ↦ by
    dsimp only [n]
    rw [Nat.cast_mul, Nat.cast_div
        (Finset.dvd_prod_of_mem (fun ν : Φ.Ray ↦ (b ν).den) (Finset.mem_univ ρ))
        (Nat.cast_ne_zero.mpr (Rat.den_pos (b ρ)).ne'),
      ← Int.cast_natCast (b ρ).num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hb_nn ρ))]
    calc ((b ρ).num : ℚ) * ((K : ℚ) / ((b ρ).den : ℚ))
      _ = (K : ℚ) * (((b ρ).num : ℚ) / ((b ρ).den : ℚ)) := by ring
      _ = (K : ℚ) * b ρ := by rw [Rat.num_div_den]
  have hrel : (K : ℤ) • uC = ∑ ρ : Φ.Ray, (n ρ : ℤ) • Φ.rayGenerator ρ := by
    apply Φ.lattice.injective
    have hV := congrArg (ratTensorToReal Φ) (by
      rw [hb_eq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ρ _ ↦ by rw [smul_smul, hn_cast ρ]
        : (K : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] uC) =
            ∑ ρ : Φ.Ray, ((n ρ : ℕ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ))
    rw [ratTensorToReal_smul, map_sum, ratTensorToReal_tmul_one, Rat.cast_natCast] at hV
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, hV, map_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by
      rw [ratTensorToReal_smul, ratTensorToReal_tmul_one, Rat.cast_natCast,
        map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  exact ⟨σ, K, n, hσmax, huσ, hex_out, Finset.prod_pos fun ρ _ ↦ Rat.den_pos (b ρ),
    fun ρ hρ ↦ by simp [n, hb_zero ρ fun h ↦ hρ (hSsub ρ h)], hrel⟩

/-- Maximal cone `σ ∈ Φ.cones` chosen for the destabilizing 1-PS of a primitive collection `C`,
containing `i (∑ ρ ∈ C, Φ.rayGenerator ρ)`. -/
noncomputable def primDestabCone (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) : PointedCone ℝ V :=
  (exists_primDestabData hΦ hC).choose

/-- Positive integer scaling factor `K > 0` clearing the rational coefficients for `C`. -/
noncomputable def primDestabScale (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) : ℕ :=
  (exists_primDestabData hΦ hC).choose_spec.choose

private noncomputable def primDestabNum (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) : Φ.Ray → ℕ :=
  (exists_primDestabData hΦ hC).choose_spec.choose_spec.choose

/-- `primDestabCone Φ hΦ C hC` is a maximal cone of `Φ`. -/
theorem primDestabCone_maximal (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) :
    Maximal (· ∈ Φ.cones) (primDestabCone Φ hΦ C hC) :=
  (exists_primDestabData hΦ hC).choose_spec.choose_spec.choose_spec.1

/-- `primDestabCone Φ hΦ C hC` belongs to `Φ.cones`. -/
theorem primDestabCone_mem (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) :
    primDestabCone Φ hΦ C hC ∈ Φ.cones :=
  (primDestabCone_maximal Φ hΦ C hC).prop

/-- The sum `i (∑ ρ ∈ C, Φ.rayGenerator ρ)` lies in `primDestabCone Φ hΦ C hC`. -/
theorem sum_rayGenerator_mem_primDestabCone (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) :
    i (∑ ρ ∈ C, Φ.rayGenerator ρ) ∈ primDestabCone Φ hΦ C hC :=
  (exists_primDestabData hΦ hC).choose_spec.choose_spec.choose_spec.2.1

/-- The scaling factor `primDestabScale Φ hΦ C hC` is strictly positive. -/
theorem primDestabScale_pos (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) :
    0 < primDestabScale Φ hΦ C hC :=
  (exists_primDestabData hΦ hC).choose_spec.choose_spec.choose_spec.2.2.2.1

private theorem primDestabNum_eq_zero_of_not_le (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) {ρ : Φ.Ray}
    (hρ : ¬ ρ.toCone.1 ≤ primDestabCone Φ hΦ C hC) : primDestabNum Φ hΦ C hC ρ = 0 :=
  (exists_primDestabData hΦ hC).choose_spec.choose_spec.choose_spec.2.2.2.2.1 ρ hρ

private theorem primDestabScale_smul_sum (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) :
    (primDestabScale Φ hΦ C hC : ℤ) • (∑ ρ ∈ C, Φ.rayGenerator ρ) =
      ∑ ρ : Φ.Ray, (primDestabNum Φ hΦ C hC ρ : ℤ) • Φ.rayGenerator ρ :=
  (exists_primDestabData hΦ hC).choose_spec.choose_spec.choose_spec.2.2.2.2.2

/-- Integer ray coefficients `c_ρ` of the primitive-collection destabilizing 1-PS
(`\label{non_simplicial_primitive_relation}`): `-K` on `C \ σ(1)`, `n_ρ - K` on `C ∩ σ(1)`,
`n_ρ` on `σ(1) \ C`, and `0` otherwise. -/
noncomputable def primDestabRayCoeff (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) (ρ : Φ.Ray) : ℤ := by
  classical
  exact if ρ ∈ C then
    if ρ.toCone.1 ≤ primDestabCone Φ hΦ C hC then
      (primDestabNum Φ hΦ C hC ρ : ℤ) - (primDestabScale Φ hΦ C hC : ℤ)
    else -(primDestabScale Φ hΦ C hC : ℤ)
  else
    if ρ.toCone.1 ≤ primDestabCone Φ hΦ C hC then (primDestabNum Φ hΦ C hC ρ : ℤ) else 0

private theorem primDestabRayCoeff_eq_sub (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) (ρ : Φ.Ray) :
    primDestabRayCoeff Φ hΦ C hC ρ = (primDestabNum Φ hΦ C hC ρ : ℤ) -
      (if ρ ∈ C then (primDestabScale Φ hΦ C hC : ℤ) else 0) := by
  classical
  dsimp only [primDestabRayCoeff]
  split_ifs with _ hσρ hσρ'
  · rfl
  · rw [primDestabNum_eq_zero_of_not_le Φ hΦ C hC hσρ, Nat.cast_zero, zero_sub]
  · rw [sub_zero]
  · rw [primDestabNum_eq_zero_of_not_le Φ hΦ C hC hσρ', Nat.cast_zero, sub_zero]

/-- For `ρ ∈ C` outside `primDestabCone Φ hΦ C hC`, `c_ρ = -K`. -/
theorem primDestabRayCoeff_eq_neg_scale_of_mem_not_le (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) {ρ : Φ.Ray}
    (hρC : ρ ∈ C) (hρσ : ¬ ρ.toCone.1 ≤ primDestabCone Φ hΦ C hC) :
    primDestabRayCoeff Φ hΦ C hC ρ = -(primDestabScale Φ hΦ C hC : ℤ) := by
  rw [primDestabRayCoeff_eq_sub, primDestabNum_eq_zero_of_not_le Φ hΦ C hC hρσ,
    Nat.cast_zero, zero_sub, ite_eq_left_iff.mpr fun h ↦ absurd hρC h]

/-- For `ρ ∉ C` outside `primDestabCone Φ hΦ C hC`, `c_ρ = 0`. -/
theorem primDestabRayCoeff_eq_zero_of_notMem_not_le (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) {ρ : Φ.Ray}
    (hρC : ρ ∉ C) (hρσ : ¬ ρ.toCone.1 ≤ primDestabCone Φ hΦ C hC) :
    primDestabRayCoeff Φ hΦ C hC ρ = 0 := by
  rw [primDestabRayCoeff_eq_sub, primDestabNum_eq_zero_of_not_le Φ hΦ C hC hρσ,
    Nat.cast_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hρC, sub_self]

/-- For every ray `ρ` outside `primDestabCone Φ hΦ C hC`, `c_ρ ≤ 0`. -/
theorem primDestabRayCoeff_nonpos_of_not_le (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) {ρ : Φ.Ray}
    (hρσ : ¬ ρ.toCone.1 ≤ primDestabCone Φ hΦ C hC) :
    primDestabRayCoeff Φ hΦ C hC ρ ≤ 0 := by
  by_cases hρC : ρ ∈ C
  · rw [primDestabRayCoeff_eq_neg_scale_of_mem_not_le Φ hΦ C hC hρC hρσ]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · rw [primDestabRayCoeff_eq_zero_of_notMem_not_le Φ hΦ C hC hρC hρσ]

/-- For every ray `ρ ∉ C`, the destabilizing coefficient `c_ρ` is nonnegative. -/
theorem primDestabRayCoeff_nonneg_of_notMem (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) {ρ : Φ.Ray} (hρC : ρ ∉ C) :
    0 ≤ primDestabRayCoeff Φ hΦ C hC ρ := by
  rw [primDestabRayCoeff_eq_sub, ite_eq_right_iff.mpr fun h ↦ absurd h hρC, sub_zero]
  exact Nat.cast_nonneg _

/-- There exists a ray `ρ ∈ C` outside `primDestabCone Φ hΦ C hC` with `c_ρ < 0`. -/
theorem primDestabRayCoeff_lt_zero_exists (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) :
    ∃ ρ ∈ C, ¬ ρ.toCone.1 ≤ primDestabCone Φ hΦ C hC ∧
      primDestabRayCoeff Φ hΦ C hC ρ < 0 := by
  obtain ⟨ρ, hρC, hρσ⟩ := (exists_primDestabData hΦ hC).choose_spec.choose_spec.choose_spec.2.2.1
  refine ⟨ρ, hρC, hρσ, ?_⟩
  rw [primDestabRayCoeff_eq_neg_scale_of_mem_not_le Φ hΦ C hC hρC hρσ]
  exact neg_lt_zero.mpr (Nat.cast_pos.mpr (primDestabScale_pos Φ hΦ C hC))

/-- The ray coefficients `primDestabRayCoeff Φ hΦ C hC` satisfy `∑ ρ, c_ρ • u_ρ = 0`. -/
theorem rayRelationMap_primDestabRayCoeff (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) :
    rayRelationMap Φ (Finsupp.equivFunOnFinite.symm (primDestabRayCoeff Φ hΦ C hC)) = 0 := by
  rw [rayRelationMap_apply_fintype]
  have hsub : (∑ ρ : Φ.Ray, primDestabRayCoeff Φ hΦ C hC ρ • Φ.rayGenerator ρ) =
      (∑ ρ : Φ.Ray, (primDestabNum Φ hΦ C hC ρ : ℤ) • Φ.rayGenerator ρ) -
        ∑ ρ : Φ.Ray, (if ρ ∈ C then (primDestabScale Φ hΦ C hC : ℤ) else 0) •
          Φ.rayGenerator ρ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by
      rw [primDestabRayCoeff_eq_sub, sub_zsmul, sub_eq_add_neg]
  have hCsum : (∑ ρ : Φ.Ray, (if ρ ∈ C then (primDestabScale Φ hΦ C hC : ℤ) else 0) •
      Φ.rayGenerator ρ) = (primDestabScale Φ hΦ C hC : ℤ) • ∑ ρ ∈ C, Φ.rayGenerator ρ := by
    rw [Finset.smul_sum]; symm
    exact (Finset.sum_congr rfl fun ρ hρ ↦ by simp [hρ]).trans
      (Finset.sum_subset (Finset.subset_univ C) fun ρ _ hρ ↦ by simp [hρ])
  exact (by rw [hsub, hCsum, primDestabScale_smul_sum Φ hΦ C hC, sub_self] :
    (∑ ρ : Φ.Ray, primDestabRayCoeff Φ hΦ C hC ρ • Φ.rayGenerator ρ) = 0)

/-- The destabilizing one-parameter subgroup `λ_C : OneParamSubgroup Φ` attached to a primitive
collection `C` of a complete fan `Φ` (`\label{non_simplicial_primitive_relation}`). It depends
only on `(Φ, hΦ, C, hC)` and is independent of any ample divisor `D`. -/
noncomputable def primDestabCochar (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) : OneParamSubgroup Φ :=
  (oneParamEquivRayRelations Φ).symm
    ⟨Finsupp.equivFunOnFinite.symm (primDestabRayCoeff Φ hΦ C hC),
      rayRelationMap_primDestabRayCoeff Φ hΦ C hC⟩

/-- Ray-coordinate specification of `primDestabCochar Φ hΦ C hC`. -/
@[grind =]
theorem oneParamToRayDivisor_primDestabCochar (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) (ρ : Φ.Ray) :
    oneParamToRayDivisor Φ (primDestabCochar Φ hΦ C hC) ρ = primDestabRayCoeff Φ hΦ C hC ρ :=
  congrArg (fun b : (rayRelationMap Φ).ker ↦ (b : Φ.Ray →₀ ℤ) ρ)
    ((oneParamEquivRayRelations Φ).apply_symm_apply
      ⟨Finsupp.equivFunOnFinite.symm (primDestabRayCoeff Φ hΦ C hC),
        rayRelationMap_primDestabRayCoeff Φ hΦ C hC⟩)

/-- Value of `primDestabCochar Φ hΦ C hC` on the prime divisor class `[D_ρ]`. -/
@[simp, grind =]
theorem primDestabCochar_apply_primeDivisor (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) (ρ : Φ.Ray) :
    primDestabCochar Φ hΦ C hC (Φ.toToricClassGroup (Φ.primeDivisor ρ)) =
      primDestabRayCoeff Φ hΦ C hC ρ := by
  rw [← oneParamToRayDivisor_apply, oneParamToRayDivisor_primDestabCochar]

/-- `primDestabCochar Φ hΦ C hC` is nonzero. -/
theorem primDestabCochar_ne_zero (Φ : Fan i) (hΦ : Φ.IsComplete)
    (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C) :
    primDestabCochar Φ hΦ C hC ≠ 0 := fun h0 ↦ by
  obtain ⟨ρ, _, _, hlt⟩ := primDestabRayCoeff_lt_zero_exists Φ hΦ C hC
  have hval := oneParamToRayDivisor_primDestabCochar Φ hΦ C hC ρ
  rw [h0, map_zero, Finsupp.zero_apply] at hval; omega

/-! ### 3. Destabilization and Proposition 4.8 (`bad_locus_ample`) -/

private theorem coxPairing_eq_sum_add_character (Φ : Fan i) (ψ : Φ.SupportFunction)
    (m : N →+ ℤ) (lam : OneParamSubgroup Φ) :
    coxPairing Φ (Φ.picardToClassGroupHom (Φ.toToricPicardGroup ψ)) lam =
      ∑ ρ : Φ.Ray, (Φ.divisorOfSupportFunction ψ ρ + m (Φ.rayGenerator ρ)) *
        oneParamToRayDivisor Φ lam ρ := by
  rw [Φ.picardToClassGroupHom_toToricPicardGroup, coxPairing_toToricClassGroup]
  have hm0 : ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) * oneParamToRayDivisor Φ lam ρ = 0 := by
    have h0 : m (rayRelationMap Φ (oneParamToRayDivisor Φ lam)) = 0 := by
      rw [(exact_oneParamToRayDivisor_rayRelationMap Φ _).mpr ⟨lam, rfl⟩, map_zero]
    rw [rayRelationMap_apply_fintype, map_sum] at h0
    exact (Finset.sum_congr rfl fun ρ _ ↦ by rw [map_zsmul, smul_eq_mul, mul_comm]).trans h0
  rw [← add_zero (∑ ρ : Φ.Ray, _), ← hm0, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ (add_mul _ _ _).symm

/-- For every `x ∈ primitiveCollectionLocus Φ C`, `primDestabCochar Φ hΦ C hC ∈ C_x`. -/
theorem primDestabCochar_mem_limitCocharSet {Φ : Fan i} (hΦ : Φ.IsComplete)
    {C : Finset Φ.Ray} (hC : Φ.IsPrimitiveCollection C)
    {x : Φ.Ray → ℂ} (hx : x ∈ primitiveCollectionLocus Φ C) :
    primDestabCochar Φ hΦ C hC ∈ limitCocharSet Φ.coxRayWeight x := by
  rw [mem_limitCocharSet_iff]; intro ρ hρx
  rw [diagPairing_apply, Φ.coxRayWeight_apply, primDestabCochar_apply_primeDivisor]
  exact primDestabRayCoeff_nonneg_of_notMem Φ hΦ C hC fun hmem ↦
    hρx ((mem_primitiveCollectionLocus_iff Φ C x).mp hx ρ hmem)

/-- The primitive-collection destabilizing 1-PS pairs strictly negatively with every ample Picard
class `p`. -/
theorem coxPairing_primDestabCochar_neg {Φ : Fan i} (hΦ : Φ.IsComplete)
    {C : Finset Φ.Ray} (hC : Φ.IsPrimitiveCollection C)
    {p : Φ.ToricPicardGroup} (hp : IsAmplePicardClass Φ p) :
    coxPairing Φ (Φ.picardToClassGroupHom p) (primDestabCochar Φ hΦ C hC) < 0 := by
  obtain ⟨ψ, rfl⟩ := Φ.toToricPicardGroup_surjective p
  have hamp := (isAmplePicardClass_iff_forall_maximal_of_isComplete hΦ ψ).mp hp
  let σ := primDestabCone Φ hΦ C hC
  have hσmax := primDestabCone_maximal Φ hΦ C hC
  let m := coneCharacterHom Φ hσmax.prop (isComplete_span_eq_top_of_maximal hΦ hσmax) ψ
  have hm_ray : ∀ ν : Φ.Ray, ν.toCone.1 ≤ σ →
      m (Φ.rayGenerator ν) = -Φ.divisorOfSupportFunction ψ ν :=
    fun ν hν ↦ coneCharacterHom_rayGenerator Φ hσmax.prop _ ψ hν
  rw [coxPairing_eq_sum_add_character Φ ψ m]
  have hterm_le : ∀ ρ ∈ (Finset.univ : Finset Φ.Ray),
      (Φ.divisorOfSupportFunction ψ ρ + m (Φ.rayGenerator ρ)) *
        oneParamToRayDivisor Φ (primDestabCochar Φ hΦ C hC) ρ ≤ 0 := fun ρ _ ↦ by
    rw [oneParamToRayDivisor_primDestabCochar]
    by_cases hρσ : ρ.toCone.1 ≤ σ
    · rw [show Φ.divisorOfSupportFunction ψ ρ + m (Φ.rayGenerator ρ) = 0 by
        linarith [hm_ray ρ hρσ], zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hamp σ hσmax m hm_ray ρ hρσ])
        (primDestabRayCoeff_nonpos_of_not_le Φ hΦ C hC hρσ)
  obtain ⟨ρ₀, _, hρ₀σ, hρ₀_lt⟩ := primDestabRayCoeff_lt_zero_exists Φ hΦ C hC
  have hlt₀ : (Φ.divisorOfSupportFunction ψ ρ₀ + m (Φ.rayGenerator ρ₀)) *
      oneParamToRayDivisor Φ (primDestabCochar Φ hΦ C hC) ρ₀ < 0 := by
    rw [oneParamToRayDivisor_primDestabCochar]
    exact mul_neg_of_pos_of_neg (by linarith [hamp σ hσmax m hm_ray ρ₀ hρ₀σ]) hρ₀_lt
  simpa using Finset.sum_lt_sum hterm_le ⟨ρ₀, Finset.mem_univ ρ₀, hlt₀⟩

/-- On a projective toric fan `Φ`, the real pairing functional `⟨χ_D, λ_C⟩` is strictly negative for
every real ample class `D ∈ ampleCone Φ` and every primitive collection `C`. -/
theorem picardRealFunctional_primDestabCochar_neg {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {C : Finset Φ.Ray} (hC : Φ.IsPrimitiveCollection C)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) :
    picardRealFunctional Φ D (oneParamToEuclidean Φ (primDestabCochar Φ hproj.isComplete C hC)) <
      0 := by
  let v := oneParamToEuclidean Φ (primDestabCochar Φ hproj.isComplete C hC)
  let K : ConvexCone ℝ (PicardReal Φ) :=
    { carrier := {x : PicardReal Φ | picardRealFunctional Φ x v < 0}
      smul_mem' := fun c hc x hx ↦ by
        change picardRealFunctional Φ (c • x) v < 0
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg hc hx
      add_mem' := fun x hx y hy ↦ by
        change picardRealFunctional Φ (x + y) v < 0
        rw [map_add, LinearMap.add_apply]; exact add_neg hx hy }
  rw [ampleCone_eq_convexConeHull_ample hproj] at hD
  refine ConvexCone.hull_min ?_ (C := K) hD
  rintro _ ⟨p, hp, rfl⟩
  change picardRealFunctional Φ (picardToReal Φ p) v < 0
  rw [picardRealFunctional_apply, picardToReal_apply, picardToClassReal_tmul,
    classRealFunctional_tmul_oneParamToEuclidean, one_mul]
  exact_mod_cast coxPairing_primDestabCochar_neg hproj.isComplete hC hp

/-- Every point `x ∉ Z(Φ)` satisfies `0 ≤ ⟨χ_p, λ⟩` for every ample Picard class `p` and every
`λ ∈ C_x`. -/
theorem mem_limitCocharSet_pairing_nonneg_of_notMem_coxIrrelevantLocus {Φ : Fan i}
    (hΦ : Φ.IsComplete) {p : Φ.ToricPicardGroup} (hp : IsAmplePicardClass Φ p)
    {x : Φ.Ray → ℂ} (hx : x ∉ coxIrrelevantLocus Φ)
    {lam : OneParamSubgroup Φ} (hlam : lam ∈ limitCocharSet Φ.coxRayWeight x) :
    0 ≤ coxPairing Φ (Φ.picardToClassGroupHom p) lam := by
  obtain ⟨ψ, rfl⟩ := Φ.toToricPicardGroup_surjective p
  have hamp := (isAmplePicardClass_iff_forall_maximal_of_isComplete hΦ ψ).mp hp
  obtain ⟨τ, hτ⟩ := (notMem_coxIrrelevantLocus_iff Φ x).mp hx
  obtain ⟨σ, hτσ, hσmax⟩ := Φ.finite_cones.exists_le_maximal τ.2
  let m := coneCharacterHom Φ hσmax.prop (isComplete_span_eq_top_of_maximal hΦ hσmax) ψ
  have hm_ray : ∀ ν : Φ.Ray, ν.toCone.1 ≤ σ →
      m (Φ.rayGenerator ν) = -Φ.divisorOfSupportFunction ψ ν :=
    fun ν hν ↦ coneCharacterHom_rayGenerator Φ hσmax.prop _ ψ hν
  rw [coxPairing_eq_sum_add_character Φ ψ m lam]
  refine Finset.sum_nonneg fun ρ _ ↦ ?_
  by_cases hρσ : ρ.toCone.1 ≤ σ
  · rw [show Φ.divisorOfSupportFunction ψ ρ + m (Φ.rayGenerator ρ) = 0 by
      linarith [hm_ray ρ hρσ], zero_mul]
  · have hxρ : x ρ ≠ 0 := hτ ρ fun hle ↦ hρσ (le_trans (Subtype.coe_le_coe.mpr hle) hτσ)
    have hlam_nn : 0 ≤ oneParamToRayDivisor Φ lam ρ := by
      simpa only [diagPairing_apply, Φ.coxRayWeight_apply, oneParamToRayDivisor_apply] using
        (mem_limitCocharSet_iff.mp hlam) ρ hxρ
    exact mul_nonneg (by linarith [hamp σ hσmax m hm_ray ρ hρσ]) hlam_nn

/-- **Proposition 4.8 (`\label{bad_locus_ample}`, semistable locus)**: for a projective toric fan
`Φ` and an ample Picard class `p`, the GIT semistable locus equals `(coxIrrelevantLocus Φ)ᶜ`. -/
theorem diagSemistableLocus_toric_eq {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {p : Φ.ToricPicardGroup} (hp : IsAmplePicardClass Φ p) :
    diagSemistableLocus Φ.coxRayWeight (Φ.picardToClassGroupHom p) = (coxIrrelevantLocus Φ)ᶜ := by
  have : Module.Finite ℤ (Φ.Ray →₀ ℤ) := Module.Finite.of_basis Finsupp.basisSingleOne
  have : Module.Finite ℤ Φ.ToricClassGroup :=
    Module.Finite.of_surjective Φ.toToricClassGroup.toIntLinearMap Φ.toToricClassGroup_surjective
  ext x
  rw [Set.mem_compl_iff, hilbertMumford_affine_diag]
  constructor
  · intro hss hxZ
    rw [coxIrrelevantLocus_eq_iUnion_primitiveCollection] at hxZ
    obtain ⟨C, hC, hxC⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hxZ
    exact not_lt.mpr
      (hss (primDestabCochar Φ hproj.isComplete C hC)
        (primDestabCochar_mem_limitCocharSet hproj.isComplete hC hxC))
      (coxPairing_primDestabCochar_neg hproj.isComplete hC hp)
  · intro hx lam hlam
    exact mem_limitCocharSet_pairing_nonneg_of_notMem_coxIrrelevantLocus
      hproj.isComplete hp hx hlam

/-- **Proposition 4.8 (`\label{bad_locus_ample}`, unstable / bad locus)**: for a projective toric
fan `Φ` and an ample Picard class `p`, the GIT unstable locus equals `coxIrrelevantLocus Φ`. -/
theorem bad_locus_ample {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {p : Φ.ToricPicardGroup} (hp : IsAmplePicardClass Φ p) :
    diagUnstableLocus Φ.coxRayWeight (Φ.picardToClassGroupHom p) = coxIrrelevantLocus Φ := by
  rw [diagUnstableLocus_def, diagSemistableLocus_toric_eq hproj hp, compl_compl]

end ToricBadLocus

end Papers.arxiv_2102_02686

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Boffo, P. Schupp, "A gravitational
   action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras",
   arXiv:2106.09601 (v1), https://arxiv.org/abs/2106.09601, DOI:
   https://doi.org/10.1007/JHEP12(2021)143. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09601.Defs
public import Papers.arxiv_2106_09601.GradedPoisson

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Generalized Metric Generating Function and Canonical Odd Rotation

This module formalizes the Remark in Section 2.1 (lines 94–106 of
`gradedPA_non-geom-fluxes2.tex`) of `arXiv:2106.09601v1` (E. Boffo and P. Schupp), proved under
standard Lean axioms:

1. **Type-1 Grassmann generating function**: `genMetricGeneratingFn`
   `F(θ̃, θ) = θ g θ̃ + 1/2 θ̃ B θ̃ - 1/2 θ B θ`, its antisymmetry `genMetricGeneratingFn_swap`
   for symmetric `g`, and its left odd derivatives `contractLeft_inr_genMetricGeneratingFn`
   and `neg_contractLeft_inl_genMetricGeneratingFn`.
2. **Conjugate coordinates and `O(d, d)` canonical invariance**: equivalence
   `genMetric_conjugate_iff` between `χ = g θ̃ - B θ`, `χ̃ = g θ - B θ̃` and
   `(χ̃, θ̃) = (χ, θ) ℋ`, together with `oddFiberBracket_genMetricTransformedCoord` proving that
   `genMetricTransformedCoord` preserves all canonical Grassmann Poisson brackets.

## Main declarations

- `Papers.arxiv_2106_09601.genMetricGeneratingFn`,
  `Papers.arxiv_2106_09601.genMetricGeneratingFn_swap`.
- `Papers.arxiv_2106_09601.contractLeft_inr_genMetricGeneratingFn`,
  `Papers.arxiv_2106_09601.neg_contractLeft_inl_genMetricGeneratingFn`,
  `Papers.arxiv_2106_09601.genMetric_conjugate_iff`.
- `Papers.arxiv_2106_09601.genMetricTransformedCoord`,
  `Papers.arxiv_2106_09601.oddFiberBracket_genMetricTransformedCoord`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 2.1 Remark (lines 94–106).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Matrix Superalgebra TauCeti
open scoped Matrix

private lemma contractLeft_ι_ext {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : Module.Dual R M) (m : M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ (ExteriorAlgebra.ι R m) =
      algebraMap R (ExteriorAlgebra R M) (φ m) :=
  CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R M) φ m

private lemma contractLeft_quad_zero {d : ℕ} {M' : Type*} [AddCommGroup M'] [Module ℝ M']
    (φ : Module.Dual ℝ M') (u : Fin d → M') (hφ : ∀ i, φ (u i) = 0)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ M')) φ
      (∑ i : Fin d, ∑ j : Fin d,
        B i j • (ExteriorAlgebra.ι ℝ (u i) * ExteriorAlgebra.ι ℝ (u j))) = 0 := by
  simp only [map_sum, LinearMap.map_smul, CliffordAlgebra.contractLeft_mul,
    CliffordAlgebra.contractLeft_ι, hφ, map_zero, zero_mul, mul_zero, add_zero, smul_zero,
    Finset.sum_const_zero]

private lemma contractLeft_quad_skew {d : ℕ} {M' : Type*} [AddCommGroup M'] [Module ℝ M']
    (φ : Module.Dual ℝ M') (u : Fin d → M') (k : Fin d)
    (hφ : ∀ i, φ (u i) = if i = k then 1 else 0) {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = -B) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ M')) φ
      (∑ i : Fin d, ∑ j : Fin d,
        B i j • (ExteriorAlgebra.ι ℝ (u i) * ExteriorAlgebra.ι ℝ (u j))) =
      (2 : ℝ) • ∑ j : Fin d, B k j • ExteriorAlgebra.ι ℝ (u j) := by
  have hterm : ∀ i j : Fin d, CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ M')) φ
      (B i j • (ExteriorAlgebra.ι ℝ (u i) * ExteriorAlgebra.ι ℝ (u j))) =
      (if i = k then B i j • ExteriorAlgebra.ι ℝ (u j) else 0) -
      (if j = k then B i j • ExteriorAlgebra.ι ℝ (u i) else 0) := fun i j ↦ by
    have hι : ∀ m : M', CliffordAlgebra.ι (0 : QuadraticForm ℝ M') m =
        ExteriorAlgebra.ι ℝ m := fun _ ↦ rfl
    rw [LinearMap.map_smul, CliffordAlgebra.contractLeft_mul, CliffordAlgebra.involute_ι,
      contractLeft_ι_ext, contractLeft_ι_ext, neg_mul, hι, hι, hφ i, hφ j,
      ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def]
    by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp [hik, hjk, sub_eq_add_neg]
  simp only [map_sum, hterm, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, if i = k then B i j • ExteriorAlgebra.ι ℝ (u j) else 0) =
      ∑ j : Fin d, B k j • ExteriorAlgebra.ι ℝ (u j) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h2 : (∑ i : Fin d, ∑ j : Fin d, if j = k then B i j • ExteriorAlgebra.ι ℝ (u i) else 0) =
      ∑ i : Fin d, B i k • ExteriorAlgebra.ι ℝ (u i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [h1, h2]
  have hskew : (∑ i : Fin d, B i k • ExteriorAlgebra.ι ℝ (u i)) =
      -∑ j : Fin d, B k j • ExteriorAlgebra.ι ℝ (u j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBj : B j k = -B k j := by simpa [transpose_apply] using congr_fun (congr_fun hB k) j
    rw [hBj, neg_smul]
  rw [hskew, sub_neg_eq_add, two_smul]

/-- Type-1 degree-2 Grassmann generating function `F(θ̃, θ) = θ g θ̃ + 1/2 θ̃ B θ̃ - 1/2 θ B θ`. -/
def genMetricGeneratingFn {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ)
    (θtilde θ : Fin d → ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)) :
    ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ) :=
  ∑ i : Fin d, ∑ j : Fin d, g i j • (θ i * θtilde j) +
    (2⁻¹ : ℝ) • ∑ i : Fin d, ∑ j : Fin d, B i j • (θtilde i * θtilde j) -
    (2⁻¹ : ℝ) • ∑ i : Fin d, ∑ j : Fin d, B i j • (θ i * θ j)

/-- Definitional unfolding of `genMetricGeneratingFn`. -/
theorem genMetricGeneratingFn_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ)
    (θtilde θ : Fin d → ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)) :
    genMetricGeneratingFn g B θtilde θ =
      ∑ i : Fin d, ∑ j : Fin d, g i j • (θ i * θtilde j) +
        (2⁻¹ : ℝ) • ∑ i : Fin d, ∑ j : Fin d, B i j • (θtilde i * θtilde j) -
        (2⁻¹ : ℝ) • ∑ i : Fin d, ∑ j : Fin d, B i j • (θ i * θ j) := by rfl

/-- Antisymmetry `F(θ, θ̃) = -F(θ̃, θ)` of `genMetricGeneratingFn` on odd Grassmann coordinates
whenever `g` is symmetric. -/
theorem genMetricGeneratingFn_swap {d : ℕ} {g : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (B : Matrix (Fin d) (Fin d) ℝ)
    {θtilde θ : Fin d → ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)}
    (hθt : ∀ i, θtilde i ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)) 1)
    (hθ : ∀ i, θ i ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)) 1) :
    genMetricGeneratingFn g B θ θtilde = -genMetricGeneratingFn g B θtilde θ := by
  rw [genMetricGeneratingFn_def, genMetricGeneratingFn_def]
  have hswap : (∑ i : Fin d, ∑ j : Fin d, g i j • (θtilde i * θ j)) =
      -∑ i : Fin d, ∑ j : Fin d, g i j • (θ i * θtilde j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Superalgebra.odd_mul_odd_comm (hθt i) (hθ j), smul_neg, hg.apply i j]
  rw [hswap]; abel

/-- Left odd derivative `∂F / ∂θ^k = g_{kj} θ̃^j - B_{kj} θ^j` of `genMetricGeneratingFn`. -/
theorem contractLeft_inr_genMetricGeneratingFn {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hB : Bᵀ = -B) (k : Fin d) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)))
      (LinearMap.proj (Sum.inr k))
      (genMetricGeneratingFn g B
        (fun i ↦ oddCoord (Sum.inl i)) (fun i ↦ oddCoord (Sum.inr i))) =
      ∑ j : Fin d, g k j • oddCoord (Sum.inl j) -
        ∑ j : Fin d, B k j • oddCoord (Sum.inr j) := by
  rw [genMetricGeneratingFn_def, map_sub, map_add, map_smul, map_smul]
  have h1 := contractLeft_quad_zero (M' := Fin d ⊕ Fin d → ℝ) (LinearMap.proj (Sum.inr k))
    (fun i ↦ Pi.single (Sum.inl i) 1) (fun _ ↦ by simp) B
  have h2 := contractLeft_quad_skew (M' := Fin d ⊕ Fin d → ℝ) (LinearMap.proj (Sum.inr k))
    (fun i ↦ Pi.single (Sum.inr i) 1) k (fun i ↦ by simp [Pi.single_apply, eq_comm]) hB
  have hterm : ∀ i j : Fin d,
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)))
        (LinearMap.proj (Sum.inr k))
        (g i j • (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr i) 1) *
          ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl j) 1))) =
      if i = k then g i j • ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl j) 1) else 0 := by
    intro i j
    rw [LinearMap.map_smul, CliffordAlgebra.contractLeft_mul, contractLeft_ι_ext,
      contractLeft_ι_ext]
    simp only [LinearMap.proj_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte, map_zero,
      mul_zero, add_zero]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  have hg_sum :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)))
        (LinearMap.proj (Sum.inr k))
        (∑ i : Fin d, ∑ j : Fin d, g i j •
          (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr i) 1) *
            ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl j) 1))) =
      ∑ j : Fin d, g k j • ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl j) 1) := by
    simp only [map_sum, hterm]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp only [oddCoord_def] at h1 h2 ⊢
  rw [h1, h2, smul_zero, add_zero, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, hg_sum]

/-- Negated left odd derivative `-∂F / ∂θ̃^k = g_{kj} θ^j - B_{kj} θ̃^j` of
`genMetricGeneratingFn`. -/
theorem neg_contractLeft_inl_genMetricGeneratingFn {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (k : Fin d) :
    -CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)))
      (LinearMap.proj (Sum.inl k))
      (genMetricGeneratingFn g B
        (fun i ↦ oddCoord (Sum.inl i)) (fun i ↦ oddCoord (Sum.inr i))) =
      ∑ j : Fin d, g k j • oddCoord (Sum.inr j) -
        ∑ j : Fin d, B k j • oddCoord (Sum.inl j) := by
  rw [genMetricGeneratingFn_def, map_sub, map_add, map_smul, map_smul]
  have h1 := contractLeft_quad_skew (M' := Fin d ⊕ Fin d → ℝ) (LinearMap.proj (Sum.inl k))
    (fun i ↦ Pi.single (Sum.inl i) 1) k (fun i ↦ by simp [Pi.single_apply, eq_comm]) hB
  have h2 := contractLeft_quad_zero (M' := Fin d ⊕ Fin d → ℝ) (LinearMap.proj (Sum.inl k))
    (fun i ↦ Pi.single (Sum.inr i) 1) (fun _ ↦ by simp) B
  have hg_term : ∀ i j : Fin d,
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)))
        (LinearMap.proj (Sum.inl k))
        (g i j • (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr i) 1) *
          ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl j) 1))) =
      -(if j = k then g i j • ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr i) 1) else 0) := by
    intro i j
    have hι : CliffordAlgebra.ι (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ))
        (Pi.single (Sum.inr i) 1) = ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr i) 1) := rfl
    rw [LinearMap.map_smul, CliffordAlgebra.contractLeft_mul, CliffordAlgebra.involute_ι,
      contractLeft_ι_ext, contractLeft_ι_ext, hι]
    simp only [LinearMap.proj_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte, map_zero,
      zero_mul, zero_add]
    by_cases hjk : j = k
    · subst hjk; simp [smul_neg]
    · simp [hjk, Ne.symm hjk]
  have hg_sum :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)))
        (LinearMap.proj (Sum.inl k))
        (∑ i : Fin d, ∑ j : Fin d, g i j •
          (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr i) 1) *
            ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl j) 1))) =
      -∑ j : Fin d, g k j • ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr j) 1) := by
    simp only [map_sum, hg_term, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hg.apply i k]
  simp only [oddCoord_def] at h1 h2 ⊢
  rw [h1, h2, smul_zero, sub_zero, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, hg_sum]
  abel

/-- Equivalence between the generating-function conjugate relations
`χ = g θ̃ - B θ`, `χ̃ = g θ - B θ̃` and `(χ̃, θ̃) = (χ, θ) ℋ` (in column form via `ℋᵀ`). -/
theorem genMetric_conjugate_iff {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg_symm : g.IsSymm) (hg : IsUnit g.det) (hB : Bᵀ = -B)
    (χ θ χtilde θtilde : Fin d → ℝ) :
    (χ = g *ᵥ θtilde - B *ᵥ θ ∧ χtilde = g *ᵥ θ - B *ᵥ θtilde) ↔
      Sum.elim χtilde θtilde = (generalizedMetricMatrix g B)ᵀ *ᵥ Sum.elim χ θ := by
  have hginv_tr : (g⁻¹)ᵀ = g⁻¹ := by rw [transpose_nonsing_inv, hg_symm.eq]
  have htr11 : (g⁻¹ * B)ᵀ = -B * g⁻¹ := by rw [transpose_mul, hB, hginv_tr, neg_mul]
  have htr12 : (-B * g⁻¹)ᵀ = g⁻¹ * B := by
    rw [transpose_mul, transpose_neg, hB, neg_neg, hginv_tr]
  have htr21 : (g - B * g⁻¹ * B)ᵀ = g - B * g⁻¹ * B := by
    simp only [transpose_sub, transpose_mul, hg_symm.eq, hB, hginv_tr, neg_mul, mul_neg, neg_neg,
      mul_assoc]
  rw [generalizedMetricMatrix_def, fromBlocks_transpose, htr11, hginv_tr, htr21, htr12,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hsum_eq :
      (Sum.elim χtilde θtilde =
        Sum.elim ((-B * g⁻¹) *ᵥ χ + (g - B * g⁻¹ * B) *ᵥ θ) (g⁻¹ *ᵥ χ + (g⁻¹ * B) *ᵥ θ)) ↔
        χtilde = (-B * g⁻¹) *ᵥ χ + (g - B * g⁻¹ * B) *ᵥ θ ∧
          θtilde = g⁻¹ *ᵥ χ + (g⁻¹ * B) *ᵥ θ :=
    ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun i ↦ congr_fun h (Sum.inr i)⟩,
      fun ⟨h1, h2⟩ ↦ by ext (i | i); exacts [congr_fun h1 i, congr_fun h2 i]⟩
  rw [hsum_eq]
  have hcalc : (-B * g⁻¹) *ᵥ (g *ᵥ θtilde - B *ᵥ θ) + (g - B * g⁻¹ * B) *ᵥ θ =
      g *ᵥ θ - B *ᵥ θtilde := by
    have hBg : (-B * g⁻¹) * g = -B := by
      rw [neg_mul, neg_mul, mul_assoc, nonsing_inv_mul g hg, mul_one]
    have hBB : (-B * g⁻¹) * B = -(B * g⁻¹ * B) := by rw [neg_mul, neg_mul, mul_assoc]
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hBg, hBB, neg_mulVec, neg_mulVec, sub_mulVec]
    abel
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨hcalc.symm, ?_⟩
    rw [mulVec_sub, mulVec_mulVec, nonsing_inv_mul g hg, one_mulVec, ← mulVec_mulVec]; abel
  · rintro ⟨hχt, hθt⟩
    have hχ : χ = g *ᵥ θtilde - B *ᵥ θ := by
      rw [hθt, mulVec_add, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv g hg, one_mulVec,
        ← mul_assoc g g⁻¹ B, mul_nonsing_inv g hg, one_mul]; abel
    exact ⟨hχ, by rw [hχt, hχ, hcalc]⟩

/-- Transformed degree-1 coordinates `(χ̃, θ̃) = (χ, θ) ℋ`. -/
def genMetricTransformedCoord {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) (α : Fin d ⊕ Fin d) :
    ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ) :=
  ∑ β : Fin d ⊕ Fin d, generalizedMetricMatrix g B β α • oddCoord β

/-- Definitional unfolding of `genMetricTransformedCoord`. -/
theorem genMetricTransformedCoord_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ)
    (α : Fin d ⊕ Fin d) :
    genMetricTransformedCoord g B α =
      ∑ β : Fin d ⊕ Fin d, generalizedMetricMatrix g B β α • oddCoord β := by rfl

/-- The generalized metric transformation `(χ̃, θ̃) = (χ, θ) ℋ` preserves all canonical Grassmann
Poisson brackets `{ξ̃_α, ξ̃_β} = η_{αβ}`. -/
theorem oddFiberBracket_genMetricTransformedCoord {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg_symm : g.IsSymm) (hg : IsUnit g.det) (hB : Bᵀ = -B) (α β : Fin d ⊕ Fin d) :
    oddFiberBracket (splitPairingMatrix d)
      (genMetricTransformedCoord g B α) (genMetricTransformedCoord g B β) =
      algebraMap ℝ _ (splitPairingMatrix d α β) := by
  have hι : ∀ γ : Fin d ⊕ Fin d, genMetricTransformedCoord g B γ =
      ExteriorAlgebra.ι ℝ (fun δ ↦ generalizedMetricMatrix g B δ γ) := fun γ ↦ by
    simp only [genMetricTransformedCoord_def, oddCoord_def, ← LinearMap.map_smul, ← map_sum]
    refine congrArg (ExteriorAlgebra.ι ℝ) (funext fun δ ↦ ?_)
    simp [Finset.sum_apply, Pi.single_apply]
  have hinv := generalizedMetricMatrix_mul_self (B := B) hg
  have hp := generalizedMetricMatrix_preserves_splitPairing hg_symm hg hB
  have hη := splitPairingMatrix_mul_self d
  have hHtr : (generalizedMetricMatrix g B)ᵀ =
      splitPairingMatrix d * generalizedMetricMatrix g B * splitPairingMatrix d := by
    calc (generalizedMetricMatrix g B)ᵀ
        = (splitPairingMatrix d * (generalizedMetricMatrix g B * generalizedMetricMatrix g B) *
            splitPairingMatrix d) * (generalizedMetricMatrix g B)ᵀ := by
          rw [hinv, mul_one, hη, one_mul]
      _ = splitPairingMatrix d * generalizedMetricMatrix g B *
            (generalizedMetricMatrix g B * splitPairingMatrix d *
              (generalizedMetricMatrix g B)ᵀ) := by noncomm_ring
      _ = splitPairingMatrix d * generalizedMetricMatrix g B * splitPairingMatrix d := by rw [hp]
  have hpres : (generalizedMetricMatrix g B)ᵀ * splitPairingMatrix d *
      generalizedMetricMatrix g B = splitPairingMatrix d := by
    calc (generalizedMetricMatrix g B)ᵀ * splitPairingMatrix d * generalizedMetricMatrix g B
        = (splitPairingMatrix d * generalizedMetricMatrix g B * splitPairingMatrix d) *
            splitPairingMatrix d * generalizedMetricMatrix g B := by rw [hHtr]
      _ = splitPairingMatrix d * (generalizedMetricMatrix g B *
            (splitPairingMatrix d * splitPairingMatrix d) * generalizedMetricMatrix g B) := by
          noncomm_ring
      _ = splitPairingMatrix d := by rw [hη, mul_one, hinv, mul_one]
  rw [hι α, hι β, oddFiberBracket_ι]
  congr 1
  calc (fun δ ↦ generalizedMetricMatrix g B δ α) ⬝ᵥ
        (splitPairingMatrix d *ᵥ fun δ ↦ generalizedMetricMatrix g B δ β)
      = ((generalizedMetricMatrix g B)ᵀ * splitPairingMatrix d *
          generalizedMetricMatrix g B) α β := by
        simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
          Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = splitPairingMatrix d α β := by rw [hpres]

end Papers.arxiv_2106_09601

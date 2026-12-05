module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, David P. Woodruff,
   "The Product of Gaussian Matrices is Close to Gaussian", arXiv:2108.09887 (v1, 2021),
   https://arxiv.org/abs/2108.09887. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09887.HaarSubmatrixDensity
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds

import PaperLib.Analysis.Matrix.MinimalCholesky
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total Variation Data Processing, Minimal LQ Reduction, and Cholesky–Haar Independence

Distributional building blocks used for the upper bound (Section 3, `upperbound.tex`) and the
rank-$p$ reduction in the coupled variance recurrence (Section 4.2, `lowerbound.tex`):

1. **Total variation data processing and product inequalities**:
   - `etvDist_map_le`, `tvDistHalf_map_le`: pushforward monotonicity for `etvDist` and
     `tvDistHalf`.
   - `tvDistHalf_prod_right_le`, `tvDistHalf_prod_left_le`: product-measure TV bounds.
   - `map_prod_mul_assoc`: associativity of independent matrix-product pushforwards.
2. **Minimal LQ / rank-$p$ factorization (`exists_square_factor_mul_orthogonal`)**:
   Every $p \times d$ matrix $A$ with $p \le d$ factors as $A = B Q$ with $Q \in O(d)$ and columns
   $p, \dots, d-1$ of $B$ zero, giving $A M = B_0 M_{[0..p)}$ (`topRows_mul_topLeftBlock_eq`).
3. **Cholesky–Haar independence and Gaussian decompositions**:
   - `cholesky_inv_mul_indep_cholesky_stdGaussianMatrix`: for $q \le d$, $(L(H H^\top)^{-1} H,
     L(H H^\top))$ has product law $\mathcal{O}_{q,d} \otimes \mathrm{law}(L)$ under
     $H \sim \mathcal{G}_{q, d}$.
   - `exists_measure_mul_haar_eq_scaledStdGaussianMatrix`: $G \sim s \cdot \mathcal{G}_{p, d}$
     ($p \le d$) factors as $B U$ with $U \sim \mathcal{O}_{p, d}$ independent of $B$.
   - `map_haar_mul_scaledStdGaussian`, `mul_left_invariant_scaledStdGaussianMatrix`, and
     `map_submatrix_finCongr_scaledStdGaussianMatrix`.

## Main declarations

- `etvDist_map_le`, `tvDistHalf_map_le`, `tvDistHalf_prod_right_le`, `tvDistHalf_prod_left_le`
- `map_prod_mul_assoc`, `coe_inv_orthogonalGroup`
- `exists_square_factor_mul_orthogonal`, `topRows_mul_topLeftBlock_eq`
- `cholesky_inv_mul_indep_cholesky_stdGaussianMatrix`
- `exists_measure_mul_haar_eq_scaledStdGaussianMatrix`, `map_haar_mul_scaledStdGaussian`
- `mul_left_invariant_scaledStdGaussianMatrix`, `map_submatrix_finCongr_scaledStdGaussianMatrix`

## Source correspondence

- `upperbound.tex` (Section 3, SVD/LQ reduction and Haar
  factorization of Gaussian matrices).
- `lowerbound.tex` (Section 4.2 Step 3, rank-$p$ reduction).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Total Variation Data Processing and Product Inequalities -/

section TVDataProcessing

/-- Data processing inequality for `etvDist` between finite measures of equal total mass. -/
theorem etvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] (hμν : μ univ = ν univ) {f : α → β}
    (hf : Measurable f) :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  have hν_fin : IsFiniteMeasure ν := ⟨hμν ▸ measure_lt_top μ univ⟩
  have hmap_eq : (μ.map f) univ = (ν.map f) univ := by
    rw [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hf MeasurableSet.univ,
      Set.preimage_univ, hμν]
  have hmap_fin : IsFiniteMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]; exact measure_lt_top μ _⟩
  let c : ℝ≥0∞ := ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A
  have hetv : etvDist μ ν = 2 * c := etvDist_eq_two_mul_iSup_sub hμν
  have hle : ∀ B : Set β, MeasurableSet B → (μ.map f) B ≤ (ν.map f) B + c := by
    intro B hB
    rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
    have hc : μ (f ⁻¹' B) - ν (f ⁻¹' B) ≤ c :=
      le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ μ A - ν A) (f ⁻¹' B) (hf hB)
    exact tsub_le_iff_left.mp hc
  rw [hetv]
  exact (etvDist_le_two_mul_iff hmap_eq).mpr hle

/-- Data processing inequality for `tvDistHalf`:
`tvDistHalf (μ.map f) (ν.map f) ≤ tvDistHalf μ ν`. -/
theorem tvDistHalf_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → β}
    (hf : Measurable f) :
    tvDistHalf (μ.map f) (ν.map f) ≤ tvDistHalf μ ν := by
  have hmap1 : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hmap2 : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hetv : etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν :=
    etvDist_map_le (by simp) hf
  rw [tvDistHalf_def, tvDistHalf_def, tvDist, tvDist]
  have htoReal : (etvDist (μ.map f) (ν.map f)).toReal ≤ (etvDist μ ν).toReal :=
    ENNReal.toReal_mono (etvDist_ne_top μ ν) hetv
  linarith

/-- Product total variation with a common right factor:
`tvDistHalf (μ.prod ρ) (ν.prod ρ) ≤ tvDistHalf μ ν`. -/
theorem tvDistHalf_prod_right_le {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ ν : Measure α) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    tvDistHalf (μ.prod ρ) (ν.prod ρ) ≤ tvDistHalf μ ν := by
  let c : ℝ≥0∞ := ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A
  have hetv : etvDist μ ν = 2 * c := etvDist_eq_two_mul_iSup_sub (by simp)
  have hle_base : ∀ A : Set α, MeasurableSet A → μ A ≤ ν A + c := fun A hA ↦
    tsub_le_iff_left.mp (le_iSup₂ (f := fun (S : Set α) (_ : MeasurableSet S) ↦ μ S - ν S) A hA)
  have hle_prod : ∀ E : Set (α × γ), MeasurableSet E →
      (μ.prod ρ) E ≤ (ν.prod ρ) E + c := by
    intro E hE
    rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hE]
    have hpt (y : γ) :
        μ ((fun x ↦ (x, y)) ⁻¹' E) ≤ ν ((fun x ↦ (x, y)) ⁻¹' E) + c :=
      hle_base _ (measurable_prodMk_right hE)
    calc ∫⁻ y, μ ((fun x ↦ (x, y)) ⁻¹' E) ∂ρ
        ≤ ∫⁻ y, (ν ((fun x ↦ (x, y)) ⁻¹' E) + c) ∂ρ := lintegral_mono hpt
      _ = (∫⁻ y, ν ((fun x ↦ (x, y)) ⁻¹' E) ∂ρ) + ∫⁻ _ : γ, c ∂ρ :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ y, ν ((fun x ↦ (x, y)) ⁻¹' E) ∂ρ) + c := by
          simp [lintegral_const]
  have hetv_prod : etvDist (μ.prod ρ) (ν.prod ρ) ≤ 2 * c :=
    (etvDist_le_two_mul_iff (by simp)).mpr hle_prod
  rw [tvDistHalf_def, tvDistHalf_def, tvDist, tvDist]
  have htoReal : (etvDist (μ.prod ρ) (ν.prod ρ)).toReal ≤ (etvDist μ ν).toReal :=
    ENNReal.toReal_mono (etvDist_ne_top μ ν) (hetv_prod.trans_eq hetv.symm)
  linarith

/-- Product total variation with a common left factor:
`tvDistHalf (ρ.prod μ) (ρ.prod ν) ≤ tvDistHalf μ ν`. -/
theorem tvDistHalf_prod_left_le {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (ρ : Measure γ) (μ ν : Measure α)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistHalf (ρ.prod μ) (ρ.prod ν) ≤ tvDistHalf μ ν := by
  have h1 : (ρ.prod μ).map Prod.swap = μ.prod ρ := Measure.prod_swap
  have h2 : (ρ.prod ν).map Prod.swap = ν.prod ρ := Measure.prod_swap
  have hswap : tvDistHalf (ρ.prod μ) (ρ.prod ν) = tvDistHalf (μ.prod ρ) (ν.prod ρ) := by
    have hle1 : tvDistHalf ((ρ.prod μ).map Prod.swap) ((ρ.prod ν).map Prod.swap) ≤
        tvDistHalf (ρ.prod μ) (ρ.prod ν) := tvDistHalf_map_le (ρ.prod μ) (ρ.prod ν) measurable_swap
    have hle2 : tvDistHalf ((μ.prod ρ).map Prod.swap) ((ν.prod ρ).map Prod.swap) ≤
        tvDistHalf (μ.prod ρ) (ν.prod ρ) := tvDistHalf_map_le (μ.prod ρ) (ν.prod ρ) measurable_swap
    rw [h1, h2] at hle1
    have h1' : (μ.prod ρ).map Prod.swap = ρ.prod μ := Measure.prod_swap
    have h2' : (ν.prod ρ).map Prod.swap = ρ.prod ν := Measure.prod_swap
    rw [h1', h2'] at hle2
    exact le_antisymm hle2 hle1
  rw [hswap]
  exact tvDistHalf_prod_right_le μ ν ρ

/-- Associativity for pushforwards of three-factor independent matrix products. -/
theorem map_prod_mul_assoc {α β γ : ℕ}
    (μA : Measure (Matrix (Fin α) (Fin β) ℝ)) (μB : Measure (Matrix (Fin β) (Fin γ) ℝ))
    {δ : ℕ} (μC : Measure (Matrix (Fin γ) (Fin δ) ℝ))
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] [IsProbabilityMeasure μC] :
    (((μA.prod μB).map (fun x : Matrix (Fin α) (Fin β) ℝ × Matrix (Fin β) (Fin γ) ℝ ↦
        x.1 * x.2)).prod μC).map
      (fun x : Matrix (Fin α) (Fin γ) ℝ × Matrix (Fin γ) (Fin δ) ℝ ↦ x.1 * x.2) =
    (μA.prod ((μB.prod μC).map (fun x : Matrix (Fin β) (Fin γ) ℝ × Matrix (Fin γ) (Fin δ) ℝ ↦
        x.1 * x.2))).map
      (fun x : Matrix (Fin α) (Fin β) ℝ × Matrix (Fin β) (Fin δ) ℝ ↦ x.1 * x.2) := by
  have hmAB : Measurable (fun x : Matrix (Fin α) (Fin β) ℝ × Matrix (Fin β) (Fin γ) ℝ ↦
      x.1 * x.2) := (continuous_fst.matrix_mul continuous_snd).measurable
  have hmBC : Measurable (fun x : Matrix (Fin β) (Fin γ) ℝ × Matrix (Fin γ) (Fin δ) ℝ ↦
      x.1 * x.2) := (continuous_fst.matrix_mul continuous_snd).measurable
  have hmAC : Measurable (fun x : Matrix (Fin α) (Fin γ) ℝ × Matrix (Fin γ) (Fin δ) ℝ ↦
      x.1 * x.2) := (continuous_fst.matrix_mul continuous_snd).measurable
  have hmAD : Measurable (fun x : Matrix (Fin α) (Fin β) ℝ × Matrix (Fin β) (Fin δ) ℝ ↦
      x.1 * x.2) := (continuous_fst.matrix_mul continuous_snd).measurable
  have h1 : (((μA.prod μB).map (fun x ↦ x.1 * x.2)).prod μC).map (fun x ↦ x.1 * x.2) =
      ((μA.prod μB).prod μC).map (fun x ↦ (x.1.1 * x.1.2) * x.2) := by
    have hprod1 : ((μA.prod μB).map (fun x ↦ x.1 * x.2)).prod μC =
        ((μA.prod μB).prod μC).map (Prod.map (fun x ↦ x.1 * x.2) id) := by
      rw [← Measure.map_id (μ := μC),
        Measure.map_prod_map (μA.prod μB) μC hmAB measurable_id]
      simp [Measure.map_id]
    rw [hprod1, Measure.map_map hmAC (hmAB.prodMap measurable_id)]
    rfl
  have h2 : (μA.prod ((μB.prod μC).map (fun x ↦ x.1 * x.2))).map (fun x ↦ x.1 * x.2) =
      (μA.prod (μB.prod μC)).map (fun x ↦ x.1 * (x.2.1 * x.2.2)) := by
    have hprod2 : μA.prod ((μB.prod μC).map (fun x ↦ x.1 * x.2)) =
        (μA.prod (μB.prod μC)).map (Prod.map id (fun x ↦ x.1 * x.2)) := by
      rw [← Measure.map_id (μ := μA),
        Measure.map_prod_map μA (μB.prod μC) measurable_id hmBC]
      simp [Measure.map_id]
    rw [hprod2, Measure.map_map hmAD (measurable_id.prodMap hmBC)]
    rfl
  have hm_rhs : Measurable (fun x : Matrix (Fin α) (Fin β) ℝ × (Matrix (Fin β) (Fin γ) ℝ ×
      Matrix (Fin γ) (Fin δ) ℝ) ↦ x.1 * (x.2.1 * x.2.2)) :=
    (continuous_fst.matrix_mul
      ((continuous_fst.comp continuous_snd).matrix_mul
        (continuous_snd.comp continuous_snd))).measurable
  have hcomp : (fun x : Matrix (Fin α) (Fin β) ℝ × (Matrix (Fin β) (Fin γ) ℝ ×
        Matrix (Fin γ) (Fin δ) ℝ) ↦ x.1 * (x.2.1 * x.2.2)) ∘ MeasurableEquiv.prodAssoc =
      fun x : (Matrix (Fin α) (Fin β) ℝ × Matrix (Fin β) (Fin γ) ℝ) ×
        Matrix (Fin γ) (Fin δ) ℝ ↦ (x.1.1 * x.1.2) * x.2 := by
    funext ⟨⟨A, B⟩, C⟩
    simp [MeasurableEquiv.prodAssoc, Matrix.mul_assoc]
  rw [h1, h2, ← Measure.prodAssoc_prod,
    Measure.map_map hm_rhs MeasurableEquiv.prodAssoc.measurable, hcomp]

/-- Inverse of a matrix in `Matrix.orthogonalGroup (Fin d) ℝ` equals its transpose. -/
theorem coe_inv_orthogonalGroup {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  have h1 : (Q : Matrix (Fin d) (Fin d) ℝ) *
      ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by simp
  have h2 : (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2
  calc ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
      = ((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * (Q : Matrix (Fin d) (Fin d) ℝ)) *
          ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
        rw [h2, Matrix.one_mul]
    _ = (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * ((Q : Matrix (Fin d) (Fin d) ℝ) *
          ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [Matrix.mul_assoc]
    _ = (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ := by rw [h1, Matrix.mul_one]

end TVDataProcessing

/-! ### 2. Minimal LQ Factorization and Rank-$p$ Reduction -/

section MinimalLQReduction

/-- Any real $p \times d$ matrix `A` with $p \le d$ factors via minimal LQ decomposition as
$A = B Q$ with $Q \in O(d)$ and columns $p, \dots, d - 1$ of `B` identically zero. -/
theorem exists_square_factor_mul_orthogonal {p d : ℕ} (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) :
    ∃ (B : Matrix (Fin p) (Fin d) ℝ) (Q : Matrix.orthogonalGroup (Fin d) ℝ),
      A = B * (Q : Matrix (Fin d) (Fin d) ℝ) ∧
        ∀ i : Fin p, ∀ j : Fin d, p ≤ j.1 → B i j = 0 := by
  let Apad : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ if h : i.1 < p then A ⟨i.1, h⟩ j else 0
  obtain ⟨L, Q, hL, hQ, hAQ⟩ := Matrix.exists_isMinimalLowerTriangular_mul_orthogonal Apad
  refine ⟨topRows hp L, ⟨Q, hQ⟩, ?_, ?_⟩
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M (Fin.castLE hp i) j) hAQ
    have hlt : (Fin.castLE hp i).1 < p := i.2
    have hi' : (⟨(Fin.castLE hp i).1, hlt⟩ : Fin p) = i := Fin.ext rfl
    simpa only [Apad, Matrix.of_apply, hlt, dite_true, hi', topRows_apply,
      Matrix.mul_apply] using hij
  · intro i j hpj
    rw [topRows_apply]
    have hij : (Fin.castLE hp i : Fin d) < j := by
      change i.1 < j.1
      omega
    exact hL.isLowerTriangular hij

/-- If columns $p, \dots, d - 1$ of `B` vanish ($p \le d$), then `B * M` depends only on the
top-left $p \times p$ block of `B` and the top $p$ rows of `M`. -/
theorem topRows_mul_topLeftBlock_eq {p q d : ℕ} (hp : p ≤ d)
    (B : Matrix (Fin p) (Fin d) ℝ) (hB : ∀ i : Fin p, ∀ j : Fin d, p ≤ j.1 → B i j = 0)
    (M : Matrix (Fin d) (Fin q) ℝ) :
    B * M = topLeftBlock le_rfl hp B * topLeftBlock hp le_rfl M := by
  ext i j
  simp only [Matrix.mul_apply, topLeftBlock_apply, Fin.castLE_rfl, id_eq]
  calc ∑ k : Fin d, B i k * M k j
      = ∑ k : Fin d, if k.1 < p then B i k * M k j else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hk
          · rfl
          · have hle : p ≤ k.1 := Nat.le_of_not_lt hk
            rw [hB i k hle, zero_mul]
    _ = ∑ k : Fin p, B i (Fin.castLE hp k) * M (Fin.castLE hp k) j := by
          have h1 : (∑ k : Fin d, if k.1 < p then B i k * M k j else 0) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < p), B i k * M k j :=
            (Finset.sum_filter (fun k : Fin d ↦ k.1 < p) (fun k ↦ B i k * M k j)).symm
          rw [h1]
          refine (Finset.sum_bij (fun k _ ↦ Fin.castLE hp k)
            (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
            (fun k1 k2 _ _ h ↦ Fin.castLE_injective hp h)
            (fun k hk ↦ by
              rw [Finset.mem_filter] at hk
              exact ⟨⟨k.1, hk.2⟩, Finset.mem_univ _, by ext; rfl⟩)
            (fun k _ ↦ rfl)).symm

end MinimalLQReduction

/-! ### 3. Cholesky–Haar Independence and Gaussian Decompositions -/

section CholeskyHaarIndependence

/-- Independence of the Haar orthonormal row factor $L(H H^\top)^{-1} H$ and the Cholesky factor
$L(H H^\top)$ for $H \sim \mathcal{G}_{q, d}$ ($q \le d$). -/
theorem cholesky_inv_mul_indep_cholesky_stdGaussianMatrix {q d : ℕ} (hq : q ≤ d) :
    ((stdGaussianMatrix q d).map (fun H : Matrix (Fin q) (Fin d) ℝ ↦
        ((choleskyMatOrOne (gramSym H))⁻¹ * H, choleskyMatOrOne (gramSym H)))) =
      (haarOrthonormalRowsMeasure hq).prod
        ((stdGaussianMatrix q d).map (fun H : Matrix (Fin q) (Fin d) ℝ ↦
          choleskyMatOrOne (gramSym H))) := by
  let Ufn : Matrix (Fin q) (Fin d) ℝ → Matrix (Fin q) (Fin d) ℝ :=
    fun H ↦ (choleskyMatOrOne (gramSym H))⁻¹ * H
  let Lfn : Matrix (Fin q) (Fin d) ℝ → Matrix (Fin q) (Fin q) ℝ :=
    fun H ↦ choleskyMatOrOne (gramSym H)
  have hmU : Measurable Ufn :=
    measurable_matMul_choleskyInv (measurable_gramSym q d) measurable_id
  have hmL : Measurable Lfn := (measurable_choleskyMatOrOne q).comp (measurable_gramSym q d)
  have hmUL : Measurable (fun H ↦ (Ufn H, Lfn H)) := hmU.prodMk hmL
  let νL : Measure (Matrix (Fin q) (Fin q) ℝ) := (stdGaussianMatrix q d).map Lfn
  have hνL_prob : IsProbabilityMeasure νL :=
    (Measure.isProbabilityMeasure_map_iff hmL.aemeasurable).mpr inferInstance
  let μUL : Measure (Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ) :=
    (stdGaussianMatrix q d).map (fun H ↦ (Ufn H, Lfn H))
  have hμUL_prob : IsProbabilityMeasure μUL :=
    (Measure.isProbabilityMeasure_map_iff hmUL.aemeasurable).mpr inferInstance
  let γ := MeasureTheory.orthogonalHaarProbMeasure d
  have hact_inv (R : Matrix.orthogonalGroup (Fin d) ℝ) :
      μUL.map (fun p : Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ ↦
          (p.1 * (R : Matrix (Fin d) (Fin d) ℝ), p.2)) = μUL := by
    have hm_act : Measurable (fun p : Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ ↦
        (p.1 * (R : Matrix (Fin d) (Fin d) ℝ), p.2)) :=
      (continuous_fst.matrix_mul continuous_const).measurable.prodMk measurable_snd
    have hRorth : (R : Matrix (Fin d) (Fin d) ℝ)ᵀ * (R : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2
    have hRorth' : (R : Matrix (Fin d) (Fin d) ℝ) * (R : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).mp R.2
    have hmpR := measurePreserving_mul_right_stdGaussianMatrix (m := q) hRorth
    have hcomp : (fun p : Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ ↦
          (p.1 * (R : Matrix (Fin d) (Fin d) ℝ), p.2)) ∘ (fun H ↦ (Ufn H, Lfn H)) =
        (fun H ↦ (Ufn H, Lfn H)) ∘ (fun H ↦ H * (R : Matrix (Fin d) (Fin d) ℝ)) := by
      funext H
      have hgram : gramSym (H * (R : Matrix (Fin d) (Fin d) ℝ)) = gramSym H := by
        refine Subtype.ext ?_
        simp only [coe_gramSym, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R : Matrix (Fin d) (Fin d) ℝ), hRorth', Matrix.one_mul]
      simp only [Function.comp_apply, Ufn, Lfn, hgram, Matrix.mul_assoc]
    dsimp only [μUL]
    rw [Measure.map_map hm_act hmUL, hcomp, ← Measure.map_map hmUL hmpR.measurable, hmpR.map_eq]
  have hU_supp : ∀ᵐ p ∂μUL, p.1 * p.1ᵀ = (1 : Matrix (Fin q) (Fin q) ℝ) := by
    have hset : MeasurableSet {p : Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ |
        p.1 * p.1ᵀ = (1 : Matrix (Fin q) (Fin q) ℝ)} :=
      (isClosed_singleton.preimage
        (continuous_fst.matrix_mul continuous_fst.matrix_transpose)).measurableSet
    dsimp only [μUL]
    rw [ae_map_iff hmUL.aemeasurable hset]
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hq] with H hH
    have hH' : ((gramSym H : SymMat q) : Matrix (Fin q) (Fin q) ℝ).PosDef := by
      simpa [coe_gramSym] using hH
    have hL : Lfn H * (Lfn H)ᵀ = H * Hᵀ := by
      simpa [Lfn, coe_gramSym] using choleskyMatOrOne_mul_transpose (W := gramSym H) hH'
    have hdet_pos : 0 < (Lfn H).det := det_choleskyMatOrOne_pos (W := gramSym H) hH'
    have hunit : IsUnit (Lfn H).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    change Ufn H * (Ufn H)ᵀ = (1 : Matrix (Fin q) (Fin q) ℝ)
    dsimp only [Ufn]
    calc (Lfn H)⁻¹ * H * ((Lfn H)⁻¹ * H)ᵀ
        = (Lfn H)⁻¹ * (H * Hᵀ) * ((Lfn H)⁻¹)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Lfn H)⁻¹ * (Lfn H * (Lfn H)ᵀ) * ((Lfn H)ᵀ)⁻¹ := by
          rw [hL, Matrix.transpose_nonsing_inv]
      _ = ((Lfn H)⁻¹ * Lfn H) * ((Lfn H)ᵀ * ((Lfn H)ᵀ)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ (by simpa using hunit),
            Matrix.mul_one]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  let g : Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ → ℝ≥0∞ :=
    (s ×ˢ t).indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator (hs.prod ht)
  have hmul_meas : Measurable (fun x : (Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ) ×
      Matrix.orthogonalGroup (Fin d) ℝ ↦ (x.1.1 * (x.2 : Matrix (Fin d) (Fin d) ℝ), x.1.2)) := by
    have hm1 : Measurable (fun x : (Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ) ×
        Matrix.orthogonalGroup (Fin d) ℝ ↦ x.1.1 * (x.2 : Matrix (Fin d) (Fin d) ℝ)) := by
      change Measurable (Matrix.ofMeasurableEquiv (Fin q) (Fin d) ℝ ∘
        fun x : (Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ) ×
            Matrix.orthogonalGroup (Fin d) ℝ ↦
          fun i j ↦ ∑ k : Fin d, x.1.1 i k * (x.2 : Matrix (Fin d) (Fin d) ℝ) k j)
      refine (Matrix.ofMeasurableEquiv (Fin q) (Fin d) ℝ).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      exact ((Matrix.measurable_apply.comp measurable_fst).comp measurable_fst).mul
        ((Matrix.measurable_apply.comp measurable_subtype_coe).comp measurable_snd)
    exact hm1.prodMk (measurable_snd.comp measurable_fst)
  let f : (Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ) ×
      Matrix.orthogonalGroup (Fin d) ℝ → ℝ≥0∞ :=
    fun x ↦ g (x.1.1 * (x.2 : Matrix (Fin d) (Fin d) ℝ), x.1.2)
  have hf : Measurable f := hg.comp hmul_meas
  have hLHS : ∫⁻ R, ∫⁻ p, f (p, R) ∂μUL ∂γ = μUL (s ×ˢ t) := by
    have hinner (R : Matrix.orthogonalGroup (Fin d) ℝ) : ∫⁻ p, f (p, R) ∂μUL = μUL (s ×ˢ t) := by
      have hmR : Measurable (fun p : Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ ↦
          (p.1 * (R : Matrix (Fin d) (Fin d) ℝ), p.2)) :=
        (continuous_fst.matrix_mul continuous_const).measurable.prodMk measurable_snd
      change ∫⁻ p, g (p.1 * (R : Matrix (Fin d) (Fin d) ℝ), p.2) ∂μUL = μUL (s ×ˢ t)
      rw [← lintegral_map hg hmR, hact_inv R]
      exact lintegral_indicator_one (hs.prod ht)
    simp_rw [hinner]
    simp [γ]
  have hRHS : ∫⁻ p, ∫⁻ R, f (p, R) ∂γ ∂μUL = haarOrthonormalRowsMeasure hq s * νL t := by
    have hU_exists {U : Matrix (Fin q) (Fin d) ℝ} (hU : U * Uᵀ = 1) :
        ∃ Q : Matrix.orthogonalGroup (Fin d) ℝ,
          topRows hq (Q : Matrix (Fin d) (Fin d) ℝ) = U := by
      obtain ⟨Q, hQ, hsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq U
        (Fin.castLE_injective hq) (by simpa using hU)
      exact ⟨⟨Q, (Matrix.mem_orthogonalGroup_iff _ _).mpr (by simpa using hQ)⟩, hsub⟩
    have hinner : (fun p : Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ ↦
          ∫⁻ R, f (p, R) ∂γ) =ᵐ[μUL]
        fun p ↦ t.indicator (fun _ ↦ haarOrthonormalRowsMeasure hq s) p.2 := by
      filter_upwards [hU_supp] with p hp
      obtain ⟨Q, hQ_eq⟩ := hU_exists hp
      have htop_mul (R : Matrix.orthogonalGroup (Fin d) ℝ) :
          p.1 * (R : Matrix (Fin d) (Fin d) ℝ) =
            topRows hq ((Q * R : Matrix.orthogonalGroup (Fin d) ℝ) :
              Matrix (Fin d) (Fin d) ℝ) := by
        rw [← hQ_eq]
        ext i j; simp [topRows_apply, Matrix.mul_apply]
      change ∫⁻ R, g (p.1 * (R : Matrix (Fin d) (Fin d) ℝ), p.2) ∂γ = _
      simp_rw [htop_mul]
      rw [lintegral_mul_left_eq_self (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
          g (topRows hq (R : Matrix (Fin d) (Fin d) ℝ), p.2)) Q]
      by_cases hp2 : p.2 ∈ t
      · rw [Set.indicator_of_mem hp2]
        have hfn : (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
            g (topRows hq (R : Matrix (Fin d) (Fin d) ℝ), p.2)) =
            fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
              s.indicator (fun _ ↦ (1 : ℝ≥0∞))
                (topRows hq (R : Matrix (Fin d) (Fin d) ℝ)) := by
          funext R
          by_cases hR : topRows hq (R : Matrix (Fin d) (Fin d) ℝ) ∈ s <;> simp [g, hR, hp2]
        have hmtop : Measurable (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
            topRows hq (R : Matrix (Fin d) (Fin d) ℝ)) :=
          (measurable_topRows hq).comp measurable_subtype_coe
        rw [hfn, ← lintegral_map (measurable_const.indicator hs) hmtop,
          ← haarOrthonormalRowsMeasure_def, lintegral_indicator hs, setLIntegral_one]
      · rw [Set.indicator_of_notMem hp2]
        have hfn : (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
            g (topRows hq (R : Matrix (Fin d) (Fin d) ℝ), p.2)) = fun _ ↦ 0 := by
          funext R
          simp [g, hp2]
        rw [hfn, lintegral_zero]
    rw [lintegral_congr_ae hinner]
    have hproj : μUL.map Prod.snd = νL := by
      dsimp only [μUL, νL]
      rw [Measure.map_map measurable_snd hmUL]
      rfl
    have hset_ind : (fun p : Matrix (Fin q) (Fin d) ℝ × Matrix (Fin q) (Fin q) ℝ ↦
          t.indicator (fun _ ↦ haarOrthonormalRowsMeasure hq s) p.2) =
        fun p ↦ haarOrthonormalRowsMeasure hq s *
          ((t.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∘ Prod.snd) p := by
      funext p
      by_cases hp2 : p.2 ∈ t <;> simp [hp2]
    rw [hset_ind, lintegral_const_mul _ ((measurable_const.indicator ht).comp measurable_snd)]
    change haarOrthonormalRowsMeasure hq s *
      ∫⁻ p, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 ∂μUL = _
    rw [← lintegral_map (measurable_const.indicator ht) measurable_snd, hproj,
      lintegral_indicator ht, setLIntegral_one]
  have hfub := (lintegral_prod_symm (μ := μUL) (ν := γ) f hf.aemeasurable).symm.trans
    (lintegral_prod (μ := μUL) (ν := γ) f hf.aemeasurable)
  rw [hLHS, hRHS] at hfub
  exact hfub

/-- **Left-Cholesky decomposition of a wide Gaussian matrix**: for $p \le d$ and any scale factor
$s \in \mathbb{R}$, there exists a probability measure `νB` on `Matrix (Fin p) (Fin p) ℝ` such
that pushing `νB.prod (haarOrthonormalRowsMeasure hp)` forward by `(B, U) ↦ B * U` equals
`scaledStdGaussianMatrix p d s`. -/
theorem exists_measure_mul_haar_eq_scaledStdGaussianMatrix {p d : ℕ}
    (hp : p ≤ d) (s : ℝ) :
    ∃ (νB : Measure (Matrix (Fin p) (Fin p) ℝ)), IsProbabilityMeasure νB ∧
      (νB.prod (haarOrthonormalRowsMeasure hp)).map
        (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin d) ℝ ↦ x.1 * x.2) =
      scaledStdGaussianMatrix p d s := by
  let Lfn : Matrix (Fin p) (Fin d) ℝ → Matrix (Fin p) (Fin p) ℝ :=
    fun G ↦ choleskyMatOrOne (gramSym G)
  let Ufn : Matrix (Fin p) (Fin d) ℝ → Matrix (Fin p) (Fin d) ℝ :=
    fun G ↦ (Lfn G)⁻¹ * G
  have hmL : Measurable Lfn := (measurable_choleskyMatOrOne p).comp (measurable_gramSym p d)
  have hmB : Measurable (fun L : Matrix (Fin p) (Fin p) ℝ ↦ s • L) :=
    (continuous_const_smul s).measurable
  let νL : Measure (Matrix (Fin p) (Fin p) ℝ) := (stdGaussianMatrix p d).map Lfn
  have hνL_prob : IsProbabilityMeasure νL :=
    (Measure.isProbabilityMeasure_map_iff hmL.aemeasurable).mpr inferInstance
  let νB : Measure (Matrix (Fin p) (Fin p) ℝ) := νL.map (fun L ↦ s • L)
  have hνB_prob : IsProbabilityMeasure νB :=
    (Measure.isProbabilityMeasure_map_iff hmB.aemeasurable).mpr inferInstance
  refine ⟨νB, hνB_prob, ?_⟩
  have hswap1 : νB.prod (haarOrthonormalRowsMeasure hp) =
      ((haarOrthonormalRowsMeasure hp).prod νL).map
        (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin p) (Fin p) ℝ ↦ (s • x.2, x.1)) := by
    have h1 : (haarOrthonormalRowsMeasure hp).prod νB =
        ((haarOrthonormalRowsMeasure hp).prod νL).map (Prod.map id (fun L ↦ s • L)) := by
      rw [← Measure.map_id (μ := haarOrthonormalRowsMeasure hp),
        Measure.map_prod_map (haarOrthonormalRowsMeasure hp) νL measurable_id hmB]
      simp [Measure.map_id]
    have h2 : νB.prod (haarOrthonormalRowsMeasure hp) =
        ((haarOrthonormalRowsMeasure hp).prod νB).map Prod.swap :=
      (Measure.prod_swap).symm
    rw [h2, h1, Measure.map_map measurable_swap (measurable_id.prodMap hmB)]
    rfl
  have hm_mul : Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin d) ℝ ↦
      x.1 * x.2) := (continuous_fst.matrix_mul continuous_snd).measurable
  have hm_x : Measurable (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin p) (Fin p) ℝ ↦
      (s • x.2, x.1)) := (hmB.comp measurable_snd).prodMk measurable_fst
  have hm_UL : Measurable (fun G : Matrix (Fin p) (Fin d) ℝ ↦ (Ufn G, Lfn G)) :=
    (measurable_matMul_choleskyInv (measurable_gramSym p d) measurable_id).prodMk hmL
  rw [hswap1, Measure.map_map hm_mul hm_x,
    ← cholesky_inv_mul_indep_cholesky_stdGaussianMatrix hp,
    Measure.map_map (hm_mul.comp hm_x) hm_UL]
  have hae_eq : (fun G : Matrix (Fin p) (Fin d) ℝ ↦ (s • Lfn G) * Ufn G) =ᵐ[stdGaussianMatrix p d]
      fun G ↦ s • G := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hp] with G hG
    have hG' : ((gramSym G : SymMat p) : Matrix (Fin p) (Fin p) ℝ).PosDef := by
      simpa [coe_gramSym] using hG
    have hdet_pos : 0 < (Lfn G).det := det_choleskyMatOrOne_pos (W := gramSym G) hG'
    have hunit : IsUnit (Lfn G).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    dsimp only [Ufn]
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  change (stdGaussianMatrix p d).map (fun G ↦ (s • Lfn G) * Ufn G) =
    scaledStdGaussianMatrix p d s
  rw [Measure.map_congr hae_eq, scaledStdGaussianMatrix_def, scaledGaussianMatrix_def]

/-- Multiplying a Haar orthonormal row matrix $U \sim \mathcal{O}_{p, d}$ ($p \le d$) on the right
by an independent scaled Gaussian matrix $G \sim s \cdot \mathcal{G}_{d, d'}$ gives
$s \cdot \mathcal{G}_{p, d'}$. -/
theorem map_haar_mul_scaledStdGaussian {p d d' : ℕ} (hp : p ≤ d) (s : ℝ) :
    ((haarOrthonormalRowsMeasure hp).prod (scaledStdGaussianMatrix d d' s)).map
      (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin d) (Fin d') ℝ ↦ x.1 * x.2) =
      scaledStdGaussianMatrix p d' s := by
  let μU := haarOrthonormalRowsMeasure hp
  let μG := stdGaussianMatrix d d'
  have hm_mul : Measurable (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin d) (Fin d') ℝ ↦
      x.1 * x.2) := (continuous_fst.matrix_mul continuous_snd).measurable
  have hprod_map : μU.prod (scaledStdGaussianMatrix d d' s) =
      (μU.prod μG).map (Prod.map id (fun G ↦ s • G)) := by
    rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def, ← Measure.map_id (μ := μU),
      Measure.map_prod_map μU μG measurable_id (continuous_const_smul s).measurable]
    simp [Measure.map_id]
  have hcond (U : Matrix (Fin p) (Fin d) ℝ) (hU : U * Uᵀ = 1) :
      μG.map (fun G : Matrix (Fin d) (Fin d') ℝ ↦ U * (s • G)) =
        scaledStdGaussianMatrix p d' s := by
    have hUorth : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa using hU
    have hmp := measurePreserving_transpose_mul_stdGaussianMatrix (n := d') hUorth
    have hm1 : Measurable (fun G : Matrix (Fin d) (Fin d') ℝ ↦ U * G) :=
      (continuous_const.matrix_mul continuous_id).measurable
    have hm2 : Measurable (fun G : Matrix (Fin p) (Fin d') ℝ ↦ s • G) :=
      (continuous_const_smul s).measurable
    have hcomp_s : (fun G : Matrix (Fin d) (Fin d') ℝ ↦ U * (s • G)) =
        (fun G : Matrix (Fin p) (Fin d') ℝ ↦ s • G) ∘ (fun G ↦ U * G) := by
      funext G; simp [Matrix.mul_smul]
    have hmp_U : μG.map (fun G ↦ U * G) = stdGaussianMatrix p d' := by
      simpa using hmp.map_eq
    rw [hcomp_s, ← Measure.map_map hm2 hm1, hmp_U, scaledStdGaussianMatrix_def,
      scaledGaussianMatrix_def]
  ext B hB
  rw [hprod_map,
    Measure.map_map hm_mul (measurable_id.prodMap (continuous_const_smul s).measurable)]
  have hm_f : Measurable (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin d) (Fin d') ℝ ↦
      x.1 * (s • x.2)) :=
    (continuous_fst.matrix_mul ((continuous_const_smul s).comp continuous_snd)).measurable
  have hcomp_f : (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin d) (Fin d') ℝ ↦ x.1 * x.2) ∘
      Prod.map id (fun G ↦ s • G) = fun x ↦ x.1 * (s • x.2) := rfl
  rw [hcomp_f, Measure.map_apply hm_f hB, Measure.prod_apply (hm_f hB)]
  have hpre (U : Matrix (Fin p) (Fin d) ℝ) :
      Prod.mk U ⁻¹' ((fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin d) (Fin d') ℝ ↦
        x.1 * (s • x.2)) ⁻¹' B) =
      (fun G : Matrix (Fin d) (Fin d') ℝ ↦ U * (s • G)) ⁻¹' B := rfl
  simp_rw [hpre]
  have hinner : (fun U : Matrix (Fin p) (Fin d) ℝ ↦
        μG ((fun G ↦ U * (s • G)) ⁻¹' B)) =ᵐ[μU]
      fun _ ↦ scaledStdGaussianMatrix p d' s B := by
    filter_upwards [ae_mul_transpose_eq_one_haarOrthonormalRowsMeasure hp] with U hU
    have hmG : Measurable (fun G : Matrix (Fin d) (Fin d') ℝ ↦ U * (s • G)) :=
      (continuous_const.matrix_mul (continuous_const_smul s)).measurable
    change μG ((fun G ↦ U * (s • G)) ⁻¹' B) = scaledStdGaussianMatrix p d' s B
    rw [← Measure.map_apply hmG hB, hcond U hU]
  rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]

/-- Left-$O(m)$-invariance of `scaledStdGaussianMatrix m n s`. -/
theorem mul_left_invariant_scaledStdGaussianMatrix (m n : ℕ) (s : ℝ)
    (Q : Matrix.orthogonalGroup (Fin m) ℝ) :
    (scaledStdGaussianMatrix m n s).map
      (fun G : Matrix (Fin m) (Fin n) ℝ ↦ (Q : Matrix (Fin m) (Fin m) ℝ) * G) =
      scaledStdGaussianMatrix m n s := by
  have hQorth : (Q : Matrix (Fin m) (Fin m) ℝ)ᵀ * (Q : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2
  have hmp := measurePreserving_mul_left_stdGaussianMatrix (n := n) hQorth
  have hmQ : Measurable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      (Q : Matrix (Fin m) (Fin m) ℝ) * G) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hms : Measurable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ s • G) :=
    (continuous_const_smul s).measurable
  have hcomp : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ (Q : Matrix (Fin m) (Fin m) ℝ) * G) ∘
      (fun G ↦ s • G) = (fun G ↦ s • G) ∘ (fun G ↦ (Q : Matrix (Fin m) (Fin m) ℝ) * G) := by
    funext G; simp [Matrix.mul_smul]
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def, Measure.map_map hmQ hms, hcomp,
    ← Measure.map_map hms hmp.measurable, hmp.map_eq]

/-- Reindexing the row index along `finCongr h.symm` (`h : m = m'`) preserves
`scaledStdGaussianMatrix`. -/
theorem map_submatrix_finCongr_scaledStdGaussianMatrix {m m' n : ℕ} (h : m = m') (s : ℝ) :
    (scaledStdGaussianMatrix m n s).map
      (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.submatrix (finCongr h.symm) id) =
      scaledStdGaussianMatrix m' n s := by
  subst h
  simp

end CholeskyHaarIndependence

end Papers.arxiv_2108_09887

end

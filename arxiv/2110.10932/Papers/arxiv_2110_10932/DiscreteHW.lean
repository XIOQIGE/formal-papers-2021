module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import PaperLib.Analysis.Matrix.KroneckerGradient
public import Papers.arxiv_2110_10932.HadamardWasserstein
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete Hadamard–Wasserstein Tensor Product and Gradient

Formalization of Appendix D (`appendix.tex:550-626`) of
*Subspace Detours Meet Gromov-Wasserstein* (`arXiv:2110.10932v1`), covering:

* Discrete probability measures, discrete coupling matrices, and the equivalence with measure
  couplings for distinct support points.
* The discrete Hadamard–Wasserstein 4-tensor `discreteHWTensor`, tensor-matrix contraction
  `discreteHWTensorProd` (`\mathcal{L} \otimes \gamma`), and energy `discreteHWEnergy`.
* Proposition 7 (`appendix.tex:571-612`): tensor-product factorization
  `discreteHW_tensor_product_eq`.
* Degenerated cost remark (`appendix.tex:618-620`): `discreteHW_degenerated_remark` and
  `discreteHW_degenerated_eq_rescaled`.
* Frobenius Fréchet derivative and gradient (`appendix.tex:622-625`):
  `hasFDerivAt_discreteHWEnergy`, `hasGradientAt_discreteHWEnergy`, `gradient_discreteHWEnergy`.

## Main declarations

* `Papers.arxiv_2110_10932.discreteProbMeasure`
* `Papers.arxiv_2110_10932.IsDiscreteCoupling`
* `Papers.arxiv_2110_10932.discreteCouplingMeasure`
* `Papers.arxiv_2110_10932.discreteHWTensor`
* `Papers.arxiv_2110_10932.discreteHWTensorProd`
* `Papers.arxiv_2110_10932.discreteHWEnergy`
* `Papers.arxiv_2110_10932.hadamardWassersteinDistortion_discreteCouplingMeasure_eq`
* `Papers.arxiv_2110_10932.discreteHW_tensor_product_eq`
* `Papers.arxiv_2110_10932.discreteHW_degenerated_remark`
* `Papers.arxiv_2110_10932.hasGradientAt_discreteHWEnergy`

## Source correspondence

* `appendix.tex:554-570`: `discreteProbMeasure`, `IsDiscreteCoupling`, `discreteCouplingMeasure`,
  `discreteHWTensor`, `discreteHWTensorProd`, `discreteHWEnergy`,
  `hadamardWassersteinDistortion_discreteCouplingMeasure_eq`.
* `appendix.tex:571-612` (Proposition 7): `hwProdNormSq`, `hwSliceMatrix`,
  `discreteHW_tensor_product_eq`.
* `appendix.tex:618-620`: `weightedDiscreteHWTensor`, `weightedHwProdNormSq`,
  `weightedHwSliceMatrix`, `discreteHW_degenerated_remark`.
* `appendix.tex:622-625`: `hasFDerivAt_discreteHWEnergy`, `hasGradientAt_discreteHWEnergy`,
  `gradient_discreteHWEnergy`.
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open MeasureTheory Matrix Set TauCeti
open scoped ENNReal InnerProductSpace

/-! ### 1. Discrete probability measures and couplings -/

section DiscreteMeasures

/-- Discrete measure `∑ i, α i • δ_{x i}` supported on `x : Fin n → ℝ^d`. -/
def discreteProbMeasure {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (α : Fin n → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin n, ENNReal.ofReal (α i) • Measure.dirac (x i)

lemma discreteProbMeasure_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (α : Fin n → ℝ) :
    discreteProbMeasure x α = ∑ i : Fin n, ENNReal.ofReal (α i) • Measure.dirac (x i) := by rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

lemma discreteProbMeasure_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (α : Fin n → ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    discreteProbMeasure x α s = ∑ i : Fin n, ENNReal.ofReal (α i) * Measure.dirac (x i) s := by
  rw [discreteProbMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul]

lemma isProbabilityMeasure_discreteProbMeasure {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {α : Fin n → ℝ}
    (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin n, α i = 1) :
    IsProbabilityMeasure (discreteProbMeasure x α) := by
  refine ⟨?_⟩
  rw [discreteProbMeasure_apply]
  simp_rw [measure_univ, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hα_nn i),
    hα_sum, ENNReal.ofReal_one]

lemma isFiniteMeasure_discreteProbMeasure {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (α : Fin n → ℝ) :
    IsFiniteMeasure (discreteProbMeasure x α) := by
  refine ⟨?_⟩
  rw [discreteProbMeasure_apply]
  simp_rw [measure_univ, mul_one]
  exact ENNReal.sum_lt_top.2 fun i _ ↦ ENNReal.ofReal_lt_top

/-- Predicate for a discrete transport matrix `γ ∈ Π(α, β)` with `γ ≥ 0`, `γ 1_m = α`, and
`γᵀ 1_n = β` (`appendix.tex:572`). -/
def IsDiscreteCoupling {n m : ℕ} (α : Fin n → ℝ) (β : Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ γ i j) ∧ γ *ᵥ (fun _ ↦ 1) = α ∧ γᵀ *ᵥ (fun _ ↦ 1) = β

lemma isDiscreteCoupling_def {n m : ℕ} (α : Fin n → ℝ) (β : Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    IsDiscreteCoupling α β γ =
      ((∀ i j, 0 ≤ γ i j) ∧ γ *ᵥ (fun _ ↦ 1) = α ∧ γᵀ *ᵥ (fun _ ↦ 1) = β) := by rfl

@[simp]
lemma isDiscreteCoupling_iff {n m : ℕ} (α : Fin n → ℝ) (β : Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    IsDiscreteCoupling α β γ ↔
      (∀ i j, 0 ≤ γ i j) ∧ γ *ᵥ (fun _ ↦ 1) = α ∧ γᵀ *ᵥ (fun _ ↦ 1) = β := by rfl

lemma IsDiscreteCoupling.row_sum {n m : ℕ} {α : Fin n → ℝ} {β : Fin m → ℝ}
    {γ : Matrix (Fin n) (Fin m) ℝ} (hγ : IsDiscreteCoupling α β γ) (i : Fin n) :
    ∑ j : Fin m, γ i j = α i := by
  simpa [Matrix.mulVec, dotProduct] using congrFun hγ.2.1 i

lemma IsDiscreteCoupling.col_sum {n m : ℕ} {α : Fin n → ℝ} {β : Fin m → ℝ}
    {γ : Matrix (Fin n) (Fin m) ℝ} (hγ : IsDiscreteCoupling α β γ) (j : Fin m) :
    ∑ i : Fin n, γ i j = β j := by
  simpa [Matrix.mulVec, dotProduct] using congrFun hγ.2.2 j

/-- Joint discrete measure `∑ i j, γ_{i,j} δ_{(x_i, y_j)}` associated to a coupling matrix `γ`. -/
def discreteCouplingMeasure {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin n, ∑ j : Fin m, ENNReal.ofReal (γ i j) • Measure.dirac (x i, y j)

lemma discreteCouplingMeasure_def {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    discreteCouplingMeasure x y γ =
      ∑ i : Fin n, ∑ j : Fin m, ENNReal.ofReal (γ i j) • Measure.dirac (x i, y j) := by rfl

lemma discreteCouplingMeasure_apply {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (γ : Matrix (Fin n) (Fin m) ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    discreteCouplingMeasure x y γ s =
      ∑ i : Fin n, ∑ j : Fin m, ENNReal.ofReal (γ i j) * Measure.dirac (x i, y j) s := by
  rw [discreteCouplingMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul]

lemma isFiniteMeasure_discreteCouplingMeasure {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    IsFiniteMeasure (discreteCouplingMeasure x y γ) := by
  refine ⟨?_⟩
  rw [discreteCouplingMeasure_apply]
  simp_rw [measure_univ, mul_one]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top

lemma isCoupling_discreteCouplingMeasure {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    {α : Fin n → ℝ} {β : Fin m → ℝ} {γ : Matrix (Fin n) (Fin m) ℝ}
    (hγ : IsDiscreteCoupling α β γ) :
    IsCoupling (discreteCouplingMeasure x y γ)
      (discreteProbMeasure x α) (discreteProbMeasure y β) := by
  refine ⟨?_, ?_⟩
  · ext s hs
    rw [Measure.fst_apply hs, discreteCouplingMeasure_apply, discreteProbMeasure_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdir : ∀ j : Fin m, Measure.dirac (x i, y j) (Prod.fst ⁻¹' s) = Measure.dirac (x i) s := by
      intro j
      rw [Measure.dirac_apply' _ (hs.preimage measurable_fst), Measure.dirac_apply' _ hs]
      rfl
    simp_rw [hdir, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hγ.1 i j), hγ.row_sum i]
  · ext s hs
    rw [Measure.snd_apply hs, discreteCouplingMeasure_apply, discreteProbMeasure_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdir : ∀ i : Fin n, Measure.dirac (x i, y j) (Prod.snd ⁻¹' s) = Measure.dirac (y j) s := by
      intro i
      rw [Measure.dirac_apply' _ (hs.preimage measurable_snd), Measure.dirac_apply' _ hs]
      rfl
    simp_rw [hdir, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hγ.1 i j), hγ.col_sum j]

lemma exists_isDiscreteCoupling_of_isCoupling {n m d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin m → EuclideanSpace ℝ (Fin d)}
    (hx : Function.Injective x) (hy : Function.Injective y)
    {α : Fin n → ℝ} {β : Fin m → ℝ}
    (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin n, α i = 1)
    (hβ_nn : ∀ j, 0 ≤ β j) (hβ_sum : ∑ j : Fin m, β j = 1)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π (discreteProbMeasure x α) (discreteProbMeasure y β)) :
    ∃ γ : Matrix (Fin n) (Fin m) ℝ,
      IsDiscreteCoupling α β γ ∧ π = discreteCouplingMeasure x y γ := by
  have : IsProbabilityMeasure (discreteProbMeasure x α) :=
    isProbabilityMeasure_discreteProbMeasure x hα_nn hα_sum
  have : IsProbabilityMeasure (discreteProbMeasure y β) :=
    isProbabilityMeasure_discreteProbMeasure y hβ_nn hβ_sum
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let sx : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image x
  let sy : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image y
  have hae : ∀ᵐ z ∂π, z ∈ sx ×ˢ sy := by
    rw [ae_iff]
    have hsub : ((sx ×ˢ sy : Finset _) : Set _)ᶜ ⊆
        ((↑sx : Set (EuclideanSpace ℝ (Fin d)))ᶜ ×ˢ Set.univ) ∪
          (Set.univ ×ˢ (↑sy : Set (EuclideanSpace ℝ (Fin d)))ᶜ) := by
      rintro ⟨u, v⟩ huv
      simp only [Finset.coe_product, Set.mem_compl_iff, Set.mem_prod, Finset.mem_coe, not_and,
        Set.mem_union, Set.mem_univ, and_true, true_and] at huv ⊢
      exact (em (u ∈ sx)).elim (fun hu ↦ .inr (huv hu)) .inl
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [hπ.measure_prod_univ (Finset.measurableSet sx).compl, discreteProbMeasure_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [sx]), mul_zero]
    · rw [hπ.measure_univ_prod (Finset.measurableSet sy).compl, discreteProbMeasure_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [sy]), mul_zero]
  have hsum_pi := (Measure.ae_mem_finset_iff (μ := π) (s := sx ×ˢ sy)).1 hae
  rw [Finset.sum_product, Finset.sum_image (fun i _ i' _ h ↦ hx h)] at hsum_pi
  have hsum_pi' : π = ∑ i : Fin n, ∑ j : Fin m, π {(x i, y j)} • Measure.dirac (x i, y j) := by
    conv_lhs => rw [hsum_pi]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_image (fun j _ j' _ h ↦ hy h)
  let γ : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ (π {(x i, y j)}).toReal
  refine ⟨γ, ⟨fun _ _ ↦ ENNReal.toReal_nonneg, ?_, ?_⟩, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, mul_one, γ, Matrix.of_apply]
    have hsingle : (discreteProbMeasure x α) {x i} = ENNReal.ofReal (α i) := by
      rw [discreteProbMeasure_apply]
      have hne : ∀ i' : Fin n, i' ≠ i →
          ENNReal.ofReal (α i') * Measure.dirac (x i') {x i} = 0 := fun i' hi' ↦ by
        rw [Measure.dirac_apply,
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 (hx.ne hi')), mul_zero]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ hne i' hi') (by simp),
        Measure.dirac_apply_of_mem rfl, mul_one]
    have hrow : π ({x i} ×ˢ Set.univ) = ∑ j : Fin m, π {(x i, y j)} := by
      conv_lhs => rw [hsum_pi', finset_sum_measure_apply]
      have hzero : ∀ i' : Fin n, i' ≠ i →
          (∑ j : Fin m, π {(x i', y j)} • Measure.dirac (x i', y j)) ({x i} ×ˢ Set.univ) = 0 :=
        fun i' hi' ↦ by
        rw [finset_sum_measure_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
          Set.indicator_of_notMem (fun h ↦ hx.ne hi' (Set.mem_prod.1 h).1), mul_zero]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ hzero i' hi') (by simp), finset_sum_measure_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_prod.2 ⟨rfl, trivial⟩),
        mul_one]
    have hrow_eq : ∑ j : Fin m, π {(x i, y j)} = ENNReal.ofReal (α i) := by
      rw [← hrow, hπ.measure_prod_univ (measurableSet_singleton _), hsingle]
    have hsum_toReal : ∑ j : Fin m, (π {(x i, y j)}).toReal =
        (∑ j : Fin m, π {(x i, y j)}).toReal :=
      (ENNReal.toReal_sum fun j _ ↦ measure_ne_top π _).symm
    rw [hsum_toReal, hrow_eq, ENNReal.toReal_ofReal (hα_nn i)]
  · ext j
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply, γ, Matrix.of_apply]
    have hsingle : (discreteProbMeasure y β) {y j} = ENNReal.ofReal (β j) := by
      rw [discreteProbMeasure_apply]
      have hne : ∀ j' : Fin m, j' ≠ j →
          ENNReal.ofReal (β j') * Measure.dirac (y j') {y j} = 0 := fun j' hj' ↦ by
        rw [Measure.dirac_apply,
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 (hy.ne hj')), mul_zero]
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ hne j' hj') (by simp),
        Measure.dirac_apply_of_mem rfl, mul_one]
    have hcol : π (Set.univ ×ˢ {y j}) = ∑ i : Fin n, π {(x i, y j)} := by
      conv_lhs => rw [hsum_pi', finset_sum_measure_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [finset_sum_measure_apply]
      have hzero : ∀ j' : Fin m, j' ≠ j →
          (π {(x i, y j')} • Measure.dirac (x i, y j')) (Set.univ ×ˢ {y j}) = 0 :=
        fun j' hj' ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
          Set.indicator_of_notMem (fun h ↦ hy.ne hj' (Set.mem_prod.1 h).2), mul_zero]
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ hzero j' hj') (by simp), smul_apply,
        smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_prod.2 ⟨trivial, rfl⟩), mul_one]
    have hcol_eq : ∑ i : Fin n, π {(x i, y j)} = ENNReal.ofReal (β j) := by
      rw [← hcol, hπ.measure_univ_prod (measurableSet_singleton _), hsingle]
    have hsum_toReal : ∑ i : Fin n, (π {(x i, y j)}).toReal =
        (∑ i : Fin n, π {(x i, y j)}).toReal :=
      (ENNReal.toReal_sum fun i _ ↦ measure_ne_top π _).symm
    rw [hsum_toReal, hcol_eq, ENNReal.toReal_ofReal (hβ_nn j)]
  · rw [discreteCouplingMeasure_def]
    conv_lhs => rw [hsum_pi']
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [γ, Matrix.of_apply, ENNReal.ofReal_toReal (measure_ne_top π _)]

end DiscreteMeasures

/-! ### 2. Discrete Hadamard 4-tensor, tensor product, and energy -/

section DiscreteTensor

/-- Discrete Hadamard–Wasserstein 4-tensor
`L_{i,j,k,l} = ‖x_i ⊙ x_k - y_j ⊙ y_l‖₂²` (`appendix.tex:562`). -/
def discreteHWTensor {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) : ℝ :=
  hadamardLoss (x i) (x k) (y j) (y l)

lemma discreteHWTensor_def {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :
    discreteHWTensor x y i j k l = hadamardLoss (x i) (x k) (y j) (y l) := by rfl

@[simp]
lemma discreteHWTensor_apply {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :
    discreteHWTensor x y i j k l = ‖hadamardMul (x i) (x k) - hadamardMul (y j) (y l)‖ ^ 2 := by
  rw [discreteHWTensor_def, hadamardLoss_def]

lemma discreteHWTensor_symm {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :
    discreteHWTensor x y i j k l = discreteHWTensor x y k l i j := by
  simp only [discreteHWTensor_apply, hadamardMul_comm]

/-- Tensor-matrix contraction `(L ⊗ γ)_{i,j} = ∑ k l, L_{i,j,k,l} γ_{k,l}` (`appendix.tex:568`). -/
def discreteHWTensorProd {n m : ℕ} (L : Fin n → Fin m → Fin n → Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin n, ∑ l : Fin m, L i j k l * γ k l

lemma discreteHWTensorProd_def {n m : ℕ} (L : Fin n → Fin m → Fin n → Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    discreteHWTensorProd L γ =
      Matrix.of fun i j ↦ ∑ k : Fin n, ∑ l : Fin m, L i j k l * γ k l := by rfl

@[simp]
lemma discreteHWTensorProd_apply {n m : ℕ} (L : Fin n → Fin m → Fin n → Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    discreteHWTensorProd L γ i j = ∑ k : Fin n, ∑ l : Fin m, L i j k l * γ k l := by rfl

/-- Quadratic energy `E(γ) = ⟨L ⊗ γ, γ⟩` (`appendix.tex:561,564`). -/
def discreteHWEnergy {n m : ℕ} (L : Fin n → Fin m → Fin n → Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, discreteHWTensorProd L γ i j * γ i j

lemma discreteHWEnergy_def {n m : ℕ} (L : Fin n → Fin m → Fin n → Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    discreteHWEnergy L γ = ∑ i : Fin n, ∑ j : Fin m, discreteHWTensorProd L γ i j * γ i j := by
  rfl

lemma discreteHWEnergy_eq_sum {n m : ℕ} (L : Fin n → Fin m → Fin n → Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    discreteHWEnergy L γ =
      ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, L i j k l * γ i j * γ k l := by
  rw [discreteHWEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [discreteHWTensorProd_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

section FrobeniusInner
open scoped Matrix.Norms.Frobenius

lemma discreteHWEnergy_eq_frobenius_inner {n m : ℕ} (L : Fin n → Fin m → Fin n → Fin m → ℝ)
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    discreteHWEnergy L γ = ⟪discreteHWTensorProd L γ, γ⟫_ℝ := by
  rw [discreteHWEnergy_def, Matrix.frobenius_real_inner_eq_sum_mul]

end FrobeniusInner

private lemma lintegral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ a, f a ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma lintegral_discreteCouplingMeasure_prod {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (γ : Matrix (Fin n) (Fin m) ℝ)
    (f : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ q, f q ∂((discreteCouplingMeasure x y γ).prod (discreteCouplingMeasure x y γ)) =
      ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
        ENNReal.ofReal (γ i j) * ENNReal.ofReal (γ k l) * f ((x i, y j), (x k, y l)) := by
  have : IsFiniteMeasure (discreteCouplingMeasure x y γ) :=
    isFiniteMeasure_discreteCouplingMeasure x y γ
  have hd : ∀ a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ∫⁻ b, f (a, b) ∂(discreteCouplingMeasure x y γ) =
        ∑ k : Fin n, ∑ l : Fin m, ENNReal.ofReal (γ k l) * f (a, (x k, y l)) := by
    intro a
    rw [discreteCouplingMeasure_def, lintegral_finset_sum_measure']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_finset_sum_measure']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    change ENNReal.ofReal (γ k l) * ∫⁻ b, (f ∘ Prod.mk a) b ∂Measure.dirac (x k, y l) = _
    rw [lintegral_dirac' _ (hf.comp measurable_prodMk_left)]
    rfl
  rw [lintegral_prod _ hf.aemeasurable]
  simp_rw [hd]
  rw [discreteCouplingMeasure_def, lintegral_finset_sum_measure']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_finset_sum_measure']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- The squared Hadamard–Wasserstein distortion of `discreteCouplingMeasure x y γ` equals
`ENNReal.ofReal (discreteHWEnergy (discreteHWTensor x y) γ)` (`appendix.tex:557-561`). -/
theorem hadamardWassersteinDistortion_discreteCouplingMeasure_eq {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    {γ : Matrix (Fin n) (Fin m) ℝ} (hγ : ∀ i j, 0 ≤ γ i j) :
    hadamardWassersteinDistortion d (discreteCouplingMeasure x y γ) ^ (2 : ℝ) =
      ENNReal.ofReal (discreteHWEnergy (discreteHWTensor x y) γ) := by
  have hm : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (hadamardLoss q.1.1 q.2.1 q.1.2 q.2.2)) := by
    have hfn : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal (hadamardLoss q.1.1 q.2.1 q.1.2 q.2.2)) =
        fun q ↦ ENNReal.ofReal (‖hadamardMul q.1.1 q.2.1 - hadamardMul q.1.2 q.2.2‖ ^ 2) := by
      funext q; rw [hadamardLoss_def]
    rw [hfn]
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    refine (Continuous.pow ?_ 2).measurable
    exact ((continuous_hadamardMul.comp (continuous_fst.fst.prodMk continuous_snd.fst)).sub
      (continuous_hadamardMul.comp (continuous_fst.snd.prodMk continuous_snd.snd))).norm
  have hnn : ∀ i j k l, 0 ≤ discreteHWTensor x y i j k l * γ i j * γ k l := fun i j k l ↦ by
    rw [discreteHWTensor_def]
    exact mul_nonneg (mul_nonneg (hadamardLoss_nonneg _ _ _ _) (hγ i j)) (hγ k l)
  rw [hadamardWassersteinDistortion_sq_eq_lintegral,
    lintegral_discreteCouplingMeasure_prod x y γ _ hm, discreteHWEnergy_eq_sum]
  simp_rw [← discreteHWTensor_def]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hnn i j k l)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun l _ ↦ hnn i j k l)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hnn i j k l)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hnn i j k l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hLnn : 0 ≤ discreteHWTensor x y i j k l := by
    rw [discreteHWTensor_def]; exact hadamardLoss_nonneg _ _ _ _
  rw [ENNReal.ofReal_mul (mul_nonneg hLnn (hγ i j)), ENNReal.ofReal_mul hLnn]
  ring

/-- Every discrete coupling matrix `γ` gives an upper bound on `hadamardWassersteinSq`. -/
theorem hadamardWassersteinSq_discrete_le {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    {α : Fin n → ℝ} {β : Fin m → ℝ} {γ : Matrix (Fin n) (Fin m) ℝ}
    (hγ : IsDiscreteCoupling α β γ) :
    hadamardWassersteinSq d (discreteProbMeasure x α) (discreteProbMeasure y β) ≤
      ENNReal.ofReal (discreteHWEnergy (discreteHWTensor x y) γ) := by
  have : IsFiniteMeasure (discreteProbMeasure x α) := isFiniteMeasure_discreteProbMeasure x α
  have hcoupl := isCoupling_discreteCouplingMeasure x y hγ
  have hle := ENNReal.rpow_le_rpow
    (gromovWassersteinEDist_le hcoupl 2 (fun p ↦ hadamardMul p.1 p.2)
      (fun p ↦ hadamardMul p.1 p.2)) (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← hadamardWassersteinSq_def, ← hadamardWassersteinDistortion_def,
    hadamardWassersteinDistortion_discreteCouplingMeasure_eq x y hγ.1] at hle
  exact hle

/-- Exact discrete reformulation of `\mathcal{HW}²` (`appendix.tex:557-558`) when support points
`x` and `y` are pairwise distinct. -/
theorem hadamardWassersteinSq_discrete_eq_iInf {n m d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin m → EuclideanSpace ℝ (Fin d)}
    (hx : Function.Injective x) (hy : Function.Injective y)
    {α : Fin n → ℝ} {β : Fin m → ℝ}
    (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin n, α i = 1)
    (hβ_nn : ∀ j, 0 ≤ β j) (hβ_sum : ∑ j : Fin m, β j = 1) :
    hadamardWassersteinSq d (discreteProbMeasure x α) (discreteProbMeasure y β) =
      ⨅ (γ : Matrix (Fin n) (Fin m) ℝ) (_ : IsDiscreteCoupling α β γ),
        ENNReal.ofReal (discreteHWEnergy (discreteHWTensor x y) γ) := by
  have : IsFiniteMeasure (discreteProbMeasure x α) := isFiniteMeasure_discreteProbMeasure x α
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun γ hγ ↦ hadamardWassersteinSq_discrete_le x y hγ
  · rw [hadamardWassersteinSq_eq_iInf]
    refine le_iInf₂ fun π hπ ↦ ?_
    obtain ⟨γ, hγ, rfl⟩ :=
      exists_isDiscreteCoupling_of_isCoupling hx hy hα_nn hα_sum hβ_nn hβ_sum hπ
    rw [← hadamardWassersteinDistortion_sq_eq_lintegral,
      hadamardWassersteinDistortion_discreteCouplingMeasure_eq x y hγ.1]
    exact iInf₂_le γ hγ

end DiscreteTensor

/-! ### 3. Proposition 7 (Appendix D) and degenerated remark -/

section FormulaHW

/-- Squared-norm matrix `X^{(2)}_{i,k} = ‖x_i ⊙ x_k‖₂²` (`appendix.tex:572`). -/
def hwProdNormSq {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ ‖hadamardMul (x i) (x k)‖ ^ 2

lemma hwProdNormSq_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    hwProdNormSq x = Matrix.of fun i k ↦ ‖hadamardMul (x i) (x k)‖ ^ 2 := by rfl

@[simp]
lemma hwProdNormSq_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (i k : Fin n) :
    hwProdNormSq x i k = ‖hadamardMul (x i) (x k)‖ ^ 2 := by rfl

lemma hwProdNormSq_transpose {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (hwProdNormSq x)ᵀ = hwProdNormSq x := by
  ext i k; simp [hadamardMul_comm]

/-- Coordinate slice matrix `(X_t)_{i,k} = x_{i,t} x_{k,t}` (`appendix.tex:572`). -/
def hwSliceMatrix {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ x i t * x k t

lemma hwSliceMatrix_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    hwSliceMatrix x t = Matrix.of fun i k ↦ x i t * x k t := by rfl

@[simp]
lemma hwSliceMatrix_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin d)
    (i k : Fin n) :
    hwSliceMatrix x t i k = x i t * x k t := by rfl

lemma hwSliceMatrix_transpose {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    (hwSliceMatrix x t)ᵀ = hwSliceMatrix x t := by
  ext i k; simp [mul_comm]

/-- **Proposition 7 (Entrywise form, `appendix.tex:571-612`)**. -/
theorem discreteHW_tensor_product_apply {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    {α : Fin n → ℝ} {β : Fin m → ℝ} {γ : Matrix (Fin n) (Fin m) ℝ}
    (hγ : IsDiscreteCoupling α β γ) (i : Fin n) (j : Fin m) :
    discreteHWTensorProd (discreteHWTensor x y) γ i j =
      (hwProdNormSq x *ᵥ α) i + (hwProdNormSq y *ᵥ β) j -
        2 * ∑ t : Fin d, (hwSliceMatrix x t * γ * (hwSliceMatrix y t)ᵀ) i j := by
  rw [discreteHWTensorProd_apply]
  have hL : ∀ k l, discreteHWTensor x y i j k l =
      hwProdNormSq x i k + hwProdNormSq y j l -
        2 * ∑ t : Fin d, (x i t * x k t) * (y j t * y l t) := by
    intro k l
    simp only [discreteHWTensor_apply, hwProdNormSq_apply]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, hadamardMul_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow, mul_assoc,
      ← Finset.mul_sum]
    ring
  simp_rw [hL, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : ∑ k : Fin n, ∑ l : Fin m, hwProdNormSq x i k * γ k l = (hwProdNormSq x *ᵥ α) i := by
    simp_rw [← Finset.mul_sum, hγ.row_sum]
    rfl
  have hB : ∑ k : Fin n, ∑ l : Fin m, hwProdNormSq y j l * γ k l = (hwProdNormSq y *ᵥ β) j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hγ.col_sum]
    rfl
  have hC : ∑ k : Fin n, ∑ l : Fin m, (2 * ∑ t : Fin d, x i t * x k t * (y j t * y l t)) * γ k l =
      2 * ∑ t : Fin d, (hwSliceMatrix x t * γ * (hwSliceMatrix y t)ᵀ) i j := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext l
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, hwSliceMatrix_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hA, hB, hC]

/-- **Proposition 7 (`appendix.tex:574`)**: matrix tensor-product formula
`L ⊗ γ = X^{(2)} α 1_mᵀ + 1_n βᵀ (Y^{(2)})ᵀ - 2 ∑_t X_t γ Y_tᵀ`. -/
theorem discreteHW_tensor_product_eq {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    {α : Fin n → ℝ} {β : Fin m → ℝ} {γ : Matrix (Fin n) (Fin m) ℝ}
    (hγ : IsDiscreteCoupling α β γ) :
    discreteHWTensorProd (discreteHWTensor x y) γ =
      Matrix.replicateCol (Fin 1) (hwProdNormSq x *ᵥ α) *
          Matrix.replicateRow (Fin 1) (fun _ : Fin m ↦ (1 : ℝ)) +
        Matrix.replicateCol (Fin 1) (fun _ : Fin n ↦ (1 : ℝ)) *
          (Matrix.replicateRow (Fin 1) β * (hwProdNormSq y)ᵀ) -
        (2 : ℝ) • ∑ t : Fin d, hwSliceMatrix x t * γ * (hwSliceMatrix y t)ᵀ := by
  ext i j
  rw [discreteHW_tensor_product_apply x y hγ i j]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    Matrix.mul_apply]
  simp_rw [Matrix.replicateRow_apply, Matrix.transpose_apply]
  have hY : ∑ l : Fin m, β l * hwProdNormSq y j l = (hwProdNormSq y *ᵥ β) j := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [mul_one, one_mul, hY]

/-- Degenerated weighted 4-tensor `L_{w;i,j,k,l} = ∑_t w_t (x_{i,t} x_{k,t} - y_{j,t} y_{l,t})^2`
(`appendix.tex:618-620`). -/
def weightedDiscreteHWTensor {n m d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) : ℝ :=
  degeneratedHadamardCost w (x i) (x k) (y j) (y l)

lemma weightedDiscreteHWTensor_def {n m d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :
    weightedDiscreteHWTensor w x y i j k l =
      degeneratedHadamardCost w (x i) (x k) (y j) (y l) := by rfl

@[simp]
lemma weightedDiscreteHWTensor_apply {n m d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :
    weightedDiscreteHWTensor w x y i j k l =
      ∑ t : Fin d, w t * (x i t * x k t - y j t * y l t) ^ 2 := by
  rw [weightedDiscreteHWTensor_def, degeneratedHadamardCost_def]

lemma weightedDiscreteHWTensor_symm {n m d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :
    weightedDiscreteHWTensor w x y i j k l = weightedDiscreteHWTensor w x y k l i j := by
  simp only [weightedDiscreteHWTensor_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_comm (x i t), mul_comm (y j t)]

/-- Weighted squared-norm matrix `(X̃^{(2)})_{i,k} = ‖degeneratedHadamardMul w x_i x_k‖₂²`. -/
def weightedHwProdNormSq {n d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ ‖degeneratedHadamardMul w (x i) (x k)‖ ^ 2

lemma weightedHwProdNormSq_def {n d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    weightedHwProdNormSq w x =
      Matrix.of fun i k ↦ ‖degeneratedHadamardMul w (x i) (x k)‖ ^ 2 := by rfl

@[simp]
lemma weightedHwProdNormSq_apply {n d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i k : Fin n) :
    weightedHwProdNormSq w x i k = ‖degeneratedHadamardMul w (x i) (x k)‖ ^ 2 := by rfl

/-- Rescaled coordinate slice `X̃_t = √(w_t) X_t` (`appendix.tex:619`). -/
def weightedHwSliceMatrix {n d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin d) : Matrix (Fin n) (Fin n) ℝ :=
  Real.sqrt (w t) • hwSliceMatrix x t

lemma weightedHwSliceMatrix_def {n d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    weightedHwSliceMatrix w x t = Real.sqrt (w t) • hwSliceMatrix x t := by rfl

@[simp]
lemma weightedHwSliceMatrix_apply {n d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin d) (i k : Fin n) :
    weightedHwSliceMatrix w x t i k = Real.sqrt (w t) * (x i t * x k t) := by rfl

/-- **Degenerated Cost Remark** (`appendix.tex:618-620`): for nonnegative weights `w`, replacing
`X, Y` by `X̃_t = √(w_t) X_t`, `Ỹ_t = √(w_t) Y_t` yields the same matrix formula for
`discreteHWTensorProd (weightedDiscreteHWTensor w x y) γ`. -/
theorem discreteHW_degenerated_remark {n m d : ℕ} {w : Fin d → ℝ} (hw : ∀ t, 0 ≤ w t)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    {α : Fin n → ℝ} {β : Fin m → ℝ} {γ : Matrix (Fin n) (Fin m) ℝ}
    (hγ : IsDiscreteCoupling α β γ) :
    discreteHWTensorProd (weightedDiscreteHWTensor w x y) γ =
      Matrix.replicateCol (Fin 1) (weightedHwProdNormSq w x *ᵥ α) *
          Matrix.replicateRow (Fin 1) (fun _ : Fin m ↦ (1 : ℝ)) +
        Matrix.replicateCol (Fin 1) (fun _ : Fin n ↦ (1 : ℝ)) *
          (Matrix.replicateRow (Fin 1) β * (weightedHwProdNormSq w y)ᵀ) -
        (2 : ℝ) • ∑ t : Fin d,
          weightedHwSliceMatrix w x t * γ * (weightedHwSliceMatrix w y t)ᵀ := by
  let x' : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ WithLp.toLp 2 fun t ↦ (w t) ^ (1 / 4 : ℝ) * x i t
  let y' : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ WithLp.toLp 2 fun t ↦ (w t) ^ (1 / 4 : ℝ) * y j t
  have hpow : ∀ t : Fin d, ((w t) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (w t) := fun t ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_mul (hw t)]
    norm_num
  have hsq : ∀ t : Fin d, (Real.sqrt (w t)) ^ 2 = w t := fun t ↦ Real.sq_sqrt (hw t)
  have hx' : ∀ i t, x' i t = (w t) ^ (1 / 4 : ℝ) * x i t := fun _ _ ↦ rfl
  have hy' : ∀ j t, y' j t = (w t) ^ (1 / 4 : ℝ) * y j t := fun _ _ ↦ rfl
  have hT : weightedDiscreteHWTensor w x y = discreteHWTensor x' y' := by
    ext i j k l
    simp only [weightedDiscreteHWTensor_apply, discreteHWTensor_apply, EuclideanSpace.norm_sq_eq,
      PiLp.sub_apply, hadamardMul_apply, Real.norm_eq_abs, sq_abs, hx', hy']
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hmul : ((w t) ^ (1 / 4 : ℝ) * x i t) * ((w t) ^ (1 / 4 : ℝ) * x k t) -
        ((w t) ^ (1 / 4 : ℝ) * y j t) * ((w t) ^ (1 / 4 : ℝ) * y l t) =
        Real.sqrt (w t) * (x i t * x k t - y j t * y l t) := by
      calc
        ((w t) ^ (1 / 4 : ℝ) * x i t) * ((w t) ^ (1 / 4 : ℝ) * x k t) -
            ((w t) ^ (1 / 4 : ℝ) * y j t) * ((w t) ^ (1 / 4 : ℝ) * y l t)
            = ((w t) ^ (1 / 4 : ℝ)) ^ 2 * (x i t * x k t - y j t * y l t) := by ring
        _ = Real.sqrt (w t) * (x i t * x k t - y j t * y l t) := by rw [hpow t]
    rw [hmul, mul_pow, hsq t]
  have hX2 : hwProdNormSq x' = weightedHwProdNormSq w x := by
    ext i k
    simp only [hwProdNormSq_apply, weightedHwProdNormSq_apply, EuclideanSpace.norm_sq_eq,
      hadamardMul_apply, degeneratedHadamardMul_apply, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : x' i t * x' k t = Real.sqrt (w t) * (x i t * x k t) := by
      rw [hx', hx']
      calc
        ((w t) ^ (1 / 4 : ℝ) * x i t) * ((w t) ^ (1 / 4 : ℝ) * x k t)
            = ((w t) ^ (1 / 4 : ℝ)) ^ 2 * (x i t * x k t) := by ring
        _ = Real.sqrt (w t) * (x i t * x k t) := by rw [hpow t]
    rw [h1]
  have hY2 : hwProdNormSq y' = weightedHwProdNormSq w y := by
    ext j l
    simp only [hwProdNormSq_apply, weightedHwProdNormSq_apply, EuclideanSpace.norm_sq_eq,
      hadamardMul_apply, degeneratedHadamardMul_apply, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : y' j t * y' l t = Real.sqrt (w t) * (y j t * y l t) := by
      rw [hy', hy']
      calc
        ((w t) ^ (1 / 4 : ℝ) * y j t) * ((w t) ^ (1 / 4 : ℝ) * y l t)
            = ((w t) ^ (1 / 4 : ℝ)) ^ 2 * (y j t * y l t) := by ring
        _ = Real.sqrt (w t) * (y j t * y l t) := by rw [hpow t]
    rw [h1]
  have hXt : ∀ t, hwSliceMatrix x' t = weightedHwSliceMatrix w x t := fun t ↦ by
    ext i k
    simp only [hwSliceMatrix_apply, weightedHwSliceMatrix_apply, hx']
    calc
      ((w t) ^ (1 / 4 : ℝ) * x i t) * ((w t) ^ (1 / 4 : ℝ) * x k t)
          = ((w t) ^ (1 / 4 : ℝ)) ^ 2 * (x i t * x k t) := by ring
      _ = Real.sqrt (w t) * (x i t * x k t) := by rw [hpow t]
  have hYt : ∀ t, hwSliceMatrix y' t = weightedHwSliceMatrix w y t := fun t ↦ by
    ext j l
    simp only [hwSliceMatrix_apply, weightedHwSliceMatrix_apply, hy']
    calc
      ((w t) ^ (1 / 4 : ℝ) * y j t) * ((w t) ^ (1 / 4 : ℝ) * y l t)
          = ((w t) ^ (1 / 4 : ℝ)) ^ 2 * (y j t * y l t) := by ring
      _ = Real.sqrt (w t) * (y j t * y l t) := by rw [hpow t]
  rw [hT, discreteHW_tensor_product_eq x' y' hγ, hX2, hY2]
  simp_rw [hXt, hYt]

end FormulaHW

/-! ### 4. Fréchet derivative and Frobenius gradient (`appendix.tex:622-625`) -/

section Gradient

open scoped Matrix.Norms.Frobenius

private lemma sum_quad_swap {n m : ℕ} (f : Fin n → Fin m → Fin n → Fin m → ℝ) :
    (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, f i j k l) =
      ∑ k : Fin n, ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin m, f i j k l := by
  calc
    (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, f i j k l)
        = ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m, f p.1 p.2 q.1 q.2 := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ q : Fin n × Fin m, ∑ p : Fin n × Fin m, f p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ k : Fin n, ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin m, f i j k l := by
          simp only [Fintype.sum_prod_type]

private lemma abs_entry_le_frobenius_norm {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) : |H i j| ≤ ‖H‖ := by
  have hsq : |H i j| ^ 2 ≤ ‖H‖ ^ 2 := by
    rw [sq_abs, sq, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hinner : H i j * H i j ≤ ∑ b : Fin m, H i b * H i b :=
      Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (H i b)) (Finset.mem_univ j)
    exact hinner.trans (Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (H a b)) (Finset.mem_univ i))
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg H))

private lemma hasGradientAt_discreteHWEnergy_bilinear {n m : ℕ}
    (L : Fin n → Fin m → Fin n → Fin m → ℝ) (γ : Matrix (Fin n) (Fin m) ℝ) :
    HasGradientAt (discreteHWEnergy L)
      (Matrix.of fun i j ↦ ∑ k : Fin n, ∑ l : Fin m, (L i j k l + L k l i j) * γ k l) γ := by
  let G : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun i j ↦ ∑ k : Fin n, ∑ l : Fin m, (L i j k l + L k l i j) * γ k l
  rw [hasGradientAt_iff_isLittleO]
  have hrem : ∀ H : Matrix (Fin n) (Fin m) ℝ,
      discreteHWEnergy L (γ + H) - discreteHWEnergy L γ - ⟪G, H⟫_ℝ =
        discreteHWEnergy L H := by
    intro H
    rw [discreteHWEnergy_eq_sum, discreteHWEnergy_eq_sum, discreteHWEnergy_eq_sum,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hG : (∑ i : Fin n, ∑ j : Fin m, G i j * H i j) =
        ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
          (L i j k l * γ k l * H i j + L k l i j * γ k l * H i j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [G, Matrix.of_apply, Finset.sum_mul, add_mul]
    have hcross : (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
        L i j k l * γ i j * H k l) =
        ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
          L k l i j * γ k l * H i j := by
      rw [sum_quad_swap]
    have hcross' : (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
        L i j k l * H i j * γ k l) =
        ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
          L i j k l * γ k l * H i j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hG]
    simp_rw [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    linarith [hcross, hcross']
  have hbound : ∀ H : Matrix (Fin n) (Fin m) ℝ,
      ‖discreteHWEnergy L H‖ ≤
        (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, |L i j k l|) * ‖H‖ * ‖H‖ := by
    intro H
    rw [discreteHWEnergy_eq_sum, Real.norm_eq_abs]
    calc
      |∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, L i j k l * H i j * H k l|
          ≤ ∑ i : Fin n, |∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, L i j k l * H i j * H k l| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m, |∑ k : Fin n, ∑ l : Fin m, L i j k l * H i j * H k l| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, |∑ l : Fin m, L i j k l * H i j * H k l| :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, |L i j k l * H i j * H k l| :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, |L i j k l| * (‖H‖ * ‖H‖) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul, abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (abs_entry_le_frobenius_norm H i j)
                (abs_entry_le_frobenius_norm H k l) (abs_nonneg _) (norm_nonneg H))
              (abs_nonneg _)
      _ = (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, |L i j k l|) * ‖H‖ * ‖H‖ := by
            simp_rw [← Finset.sum_mul, mul_assoc]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set C := ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, |L i j k l|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine Filter.eventually_iff_exists_mem.2
    ⟨Metric.closedBall γ (c / (C + 1)),
      Metric.closedBall_mem_nhds γ (div_pos hc (add_pos_of_nonneg_of_pos hC zero_lt_one)),
      fun γ' hγ' ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hγ'
  set H : Matrix (Fin n) (Fin m) ℝ := γ' - γ
  have hγ'_eq : γ' = γ + H := by simp [H]
  rw [hγ'_eq]
  change ‖discreteHWEnergy L (γ + H) - discreteHWEnergy L γ - ⟪G, H⟫_ℝ‖ ≤ c * ‖H‖
  rw [hrem H]
  calc
    ‖discreteHWEnergy L H‖ ≤ C * ‖H‖ * ‖H‖ := hbound H
    _ = (C * ‖H‖) * ‖H‖ := rfl
    _ ≤ (C * (c / (C + 1))) * ‖H‖ := by
          gcongr
    _ ≤ c * ‖H‖ := by
          have h1 : C * (c / (C + 1)) ≤ c := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg H)

/-- Fréchet derivative of `discreteHWEnergy L` for any symmetric 4-tensor `L`
(`appendix.tex:622-625`): `D E(γ) H = ⟨2 (L ⊗ γ), H⟩_F`. -/
theorem hasFDerivAt_discreteHWEnergy {n m : ℕ} {L : Fin n → Fin m → Fin n → Fin m → ℝ}
    (hL : ∀ i j k l, L i j k l = L k l i j) (γ : Matrix (Fin n) (Fin m) ℝ) :
    HasFDerivAt (discreteHWEnergy L)
      (Matrix.frobeniusInnerCLM ((2 : ℝ) • discreteHWTensorProd L γ)) γ := by
  have hmat : (Matrix.of fun i j ↦
      ∑ k : Fin n, ∑ l : Fin m, (L i j k l + L k l i j) * γ k l) =
      (2 : ℝ) • discreteHWTensorProd L γ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, discreteHWTensorProd_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hL i j k l]
    ring
  exact Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.1
    (hmat ▸ hasGradientAt_discreteHWEnergy_bilinear L γ)

/-- Frobenius gradient of `discreteHWEnergy L` (`appendix.tex:624`):
`∇ E(γ) = 2 (L ⊗ γ)`. -/
theorem hasGradientAt_discreteHWEnergy {n m : ℕ} {L : Fin n → Fin m → Fin n → Fin m → ℝ}
    (hL : ∀ i j k l, L i j k l = L k l i j) (γ : Matrix (Fin n) (Fin m) ℝ) :
    HasGradientAt (discreteHWEnergy L) ((2 : ℝ) • discreteHWTensorProd L γ) γ :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.2 (hasFDerivAt_discreteHWEnergy hL γ)

/-- Value of `gradient (discreteHWEnergy L) γ = 2 (L ⊗ γ)` for any symmetric 4-tensor `L`. -/
theorem gradient_discreteHWEnergy {n m : ℕ} {L : Fin n → Fin m → Fin n → Fin m → ℝ}
    (hL : ∀ i j k l, L i j k l = L k l i j) (γ : Matrix (Fin n) (Fin m) ℝ) :
    gradient (discreteHWEnergy L) γ = (2 : ℝ) • discreteHWTensorProd L γ :=
  (hasGradientAt_discreteHWEnergy hL γ).gradient

/-- Frobenius gradient of the discrete Hadamard–Wasserstein energy (`appendix.tex:624`). -/
theorem hasGradientAt_discreteHWEnergy_hw {n m d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    HasGradientAt (discreteHWEnergy (discreteHWTensor x y))
      ((2 : ℝ) • discreteHWTensorProd (discreteHWTensor x y) γ) γ :=
  hasGradientAt_discreteHWEnergy (discreteHWTensor_symm x y) γ

/-- Frobenius gradient of the degenerated discrete Hadamard–Wasserstein energy
(`appendix.tex:618-625`). -/
theorem hasGradientAt_discreteHWEnergy_degenerated {n m d : ℕ} (w : Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (γ : Matrix (Fin n) (Fin m) ℝ) :
    HasGradientAt (discreteHWEnergy (weightedDiscreteHWTensor w x y))
      ((2 : ℝ) • discreteHWTensorProd (weightedDiscreteHWTensor w x y) γ) γ :=
  hasGradientAt_discreteHWEnergy (weightedDiscreteHWTensor_symm w x y) γ

end Gradient

end Papers.arxiv_2110_10932

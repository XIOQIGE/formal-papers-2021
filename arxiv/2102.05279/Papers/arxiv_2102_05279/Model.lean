module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import PaperLib.Probability.MarkovProcess.ProductPerturbation
public import PaperLib.Probability.StatisticalMechanics.IsingGlauber

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Ising Model and Glauber Dynamics on Complete Multipartite Graphs

This module formalizes the complete multipartite graph, its zero-field Ising model, the
discrete-time single-site heat-bath Glauber dynamics, block magnetizations, mean-fields,
block Hamming distances, one-step magnetization drift, global spin-flip and within-block
permutation symmetries, and zero-mean equilibrium magnetizations from Heejune Kim, *Cutoff
phenomenon of the Glauber dynamics for the Ising model on complete multipartite graphs in the
high temperature regime* (`arXiv:2102.05279`).

## Main declarations

- **Graph, Gibbs measure, and Glauber dynamics**:
  `MultipartiteVertex`, `totalVertices`, `partProp`, `completeMultipartiteGraph`,
  `multipartiteCoupling`, `multipartiteCoupling_apply_adj`, `Config`, `gibbsVec`, `gibbsMeasure`,
  `glauberMatrix`, `glauberMaxTvDist`, `glauberMixingTime`, `glauberRowStochastic`, `glauberKernel`,
  `isProbDist_gibbsVec`, `isStochasticMatrix_glauberMatrix`,
  `isReversibleMeasure_glauberMatrix`, `isStationaryMeasure_glauberMatrix`,
  `isPrimitive_glauberMatrix`.
- **Heat-bath rates, magnetizations, and drift**:
  `rPlus`, `rMinus`, `blockMag`, `meanField`, `blockHammingDist`,
  `isingHamiltonian_multipartite`, `isingGlauberFlipRate_multipartite`,
  `vecExpect_glauberMatrix`, `vecExpect_glauberMatrix_blockMag_sub`.
- **Symmetries and zero-mean equilibrium**:
  `gibbsVec_flipConfig`, `glauberMatrix_flipConfig`, `pow_glauberMatrix_flipConfig`,
  `blockPermEquiv`, `blockPermConfig`, `blockPermConfigEquiv`, `gibbsVec_blockPermConfig`,
  `glauberMatrix_blockPermConfig`, `pow_glauberMatrix_blockPermConfig`,
  `vecExpect_gibbsVec_isingSpin_eq_zero`, `vecExpect_gibbsVec_blockMag_eq_zero`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Section `\label{subsection1.1}` & `\eqref{r+}`: `completeMultipartiteGraph`,
  `multipartiteCoupling`, `gibbsVec`, `gibbsMeasure`, `glauberMatrix`, `rPlus`, `rMinus`,
  `isingHamiltonian_multipartite`, `isingGlauberFlipRate_multipartite`.
- Section `\label{subsection 1.2}`: `glauberMaxTvDist`, `glauberMixingTime`,
  `glauberMaxTvDist_antitone`, `glauberMaxTvDist_nonneg`, `glauberMaxTvDist_le_one`.
- Section 1.4: `MultipartiteVertex`, `totalVertices`, `partProp`, `blockMag`, `meanField`.
- Section `\label{section2}` (Hamming distance definition): `blockHammingDist`,
  `sum_blockHammingDist_eq_hammingDist`, `blockMag_sub_eq_of_le`, `rPlus_sub_rPlus_le_tanh`.
- `\thlabel{zerospin}`: `vecExpect_gibbsVec_isingSpin_eq_zero`,
  `vecExpect_gibbsVec_blockMag_eq_zero`.
- `\eqref{dynamics}`: `vecExpect_glauberMatrix_blockMag_sub`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05279

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Complete multipartite graph, Ising model, and Glauber dynamics -/

section ModelSetup

/-- Vertex set $V = \bigsqcup_{i=1}^m J_i$ of the complete $m$-partite graph with part sizes
`sizes i`. -/
abbrev MultipartiteVertex {m : ℕ} (sizes : Fin m → ℕ) := Σ i : Fin m, Fin (sizes i)

/-- Total number of vertices $n = \sum_{i=1}^m |J_i|$ of the complete multipartite graph. -/
def totalVertices {m : ℕ} (sizes : Fin m → ℕ) : ℕ := ∑ i : Fin m, sizes i

theorem totalVertices_def {m : ℕ} (sizes : Fin m → ℕ) :
    totalVertices sizes = ∑ i : Fin m, sizes i := rfl

theorem card_multipartiteVertex {m : ℕ} (sizes : Fin m → ℕ) :
    Fintype.card (MultipartiteVertex sizes) = totalVertices sizes := by simp [totalVertices_def]

theorem totalVertices_pos_of_part_pos {m : ℕ} {sizes : Fin m → ℕ} {i : Fin m}
    (hi : 0 < sizes i) : 0 < totalVertices sizes :=
  lt_of_lt_of_le hi (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

/-- If `0 < m` and every part has positive size, then `totalVertices sizes` is positive. -/
theorem totalVertices_pos {m : ℕ} {sizes : Fin m → ℕ} (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) :
    0 < totalVertices sizes := totalVertices_pos_of_part_pos (hpos ⟨0, hm⟩)

/-- Relative proportion $p_i = |J_i| / n$ of part $i$ in the complete multipartite graph. -/
noncomputable def partProp {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) : ℝ :=
  (sizes i : ℝ) / (totalVertices sizes : ℝ)

theorem partProp_def {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) :
    partProp sizes i = (sizes i : ℝ) / (totalVertices sizes : ℝ) := rfl

theorem partProp_nonneg {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) : 0 ≤ partProp sizes i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem partProp_le_one {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) : partProp sizes i ≤ 1 := by
  rw [partProp_def]
  by_cases hn : totalVertices sizes = 0
  · simp [hn]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

theorem partProp_pos {m : ℕ} {sizes : Fin m → ℕ} {i : Fin m} (hi : 0 < sizes i) :
    0 < partProp sizes i :=
  div_pos (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr (totalVertices_pos_of_part_pos hi))

theorem sum_partProp_eq_one {m : ℕ} {sizes : Fin m → ℕ} (hn : 0 < totalVertices sizes) :
    ∑ i : Fin m, partProp sizes i = 1 := by
  simp only [partProp_def, ← Finset.sum_div, ← Nat.cast_sum, ← totalVertices_def]
  exact div_self (Nat.cast_pos.mpr hn).ne'

theorem totalVertices_mul_partProp {m : ℕ} {sizes : Fin m → ℕ} (hn : 0 < totalVertices sizes)
    (i : Fin m) : (totalVertices sizes : ℝ) * partProp sizes i = (sizes i : ℝ) := by
  rw [partProp_def, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']

/-- Complete $m$-partite simple graph on `MultipartiteVertex sizes`, reusing
`SimpleGraph.completeMultipartiteGraphFin`. -/
abbrev completeMultipartiteGraph {m : ℕ} (sizes : Fin m → ℕ) :
    SimpleGraph (MultipartiteVertex sizes) :=
  SimpleGraph.completeMultipartiteGraphFin sizes

theorem completeMultipartiteGraph_adj {m : ℕ} (sizes : Fin m → ℕ)
    (u v : MultipartiteVertex sizes) : (completeMultipartiteGraph sizes).Adj u v ↔ u.1 ≠ v.1 :=
  Iff.rfl

/-- Isotropic complete multipartite Ising coupling matrix
$J_{u,v} = n^{-1}\mathbf{1}_{(u, v) \in E(K_{n_1,\dots,n_m})}$. -/
noncomputable def multipartiteCoupling {m : ℕ} (sizes : Fin m → ℕ) :
    Matrix (MultipartiteVertex sizes) (MultipartiteVertex sizes) ℝ :=
  Matrix.of fun u v ↦
    if (completeMultipartiteGraph sizes).Adj u v then 1 / (totalVertices sizes : ℝ) else 0

theorem multipartiteCoupling_def {m : ℕ} (sizes : Fin m → ℕ) :
    multipartiteCoupling sizes =
      Matrix.of fun u v ↦
        if (completeMultipartiteGraph sizes).Adj u v then 1 / (totalVertices sizes : ℝ) else 0 :=
  rfl

theorem multipartiteCoupling_apply_adj {m : ℕ} (sizes : Fin m → ℕ)
    (u v : MultipartiteVertex sizes) :
    multipartiteCoupling sizes u v =
      if (completeMultipartiteGraph sizes).Adj u v then 1 / (totalVertices sizes : ℝ) else 0 :=
  rfl

@[simp, grind =]
theorem multipartiteCoupling_apply {m : ℕ} (sizes : Fin m → ℕ)
    (u v : MultipartiteVertex sizes) :
    multipartiteCoupling sizes u v = if u.1 ≠ v.1 then 1 / (totalVertices sizes : ℝ) else 0 :=
  rfl

theorem isFerromagnetic_multipartiteCoupling {m : ℕ} (sizes : Fin m → ℕ) :
    IsFerromagnetic (multipartiteCoupling sizes) := by
  intro u v _; simp only [multipartiteCoupling_apply]
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

theorem multipartiteCoupling_symm {m : ℕ} (sizes : Fin m → ℕ) :
    (multipartiteCoupling sizes).IsSymm := by ext u v; simp [ne_comm]

/-- Spin configuration space $\Omega = \mathrm{Bool}^V$ on the complete multipartite graph. -/
abbrev Config {m : ℕ} (sizes : Fin m → ℕ) := MultipartiteVertex sizes → Bool

/-- Zero-field Ising Gibbs probability vector on `Config sizes` at inverse temperature $\beta$. -/
noncomputable def gibbsVec {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) : Config sizes → ℝ :=
  isingGibbsVec β (multipartiteCoupling sizes) 0

theorem gibbsVec_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    gibbsVec sizes β = isingGibbsVec β (multipartiteCoupling sizes) 0 := rfl

/-- Zero-field Ising Gibbs probability measure on `Config sizes` at inverse temperature $\beta$. -/
noncomputable def gibbsMeasure {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) : Measure (Config sizes) :=
  isingGibbsMeasure β (multipartiteCoupling sizes) 0

theorem gibbsMeasure_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    gibbsMeasure sizes β = isingGibbsMeasure β (multipartiteCoupling sizes) 0 := rfl

/-- `gibbsMeasure sizes β` is a probability measure. -/
instance instIsProbabilityMeasureGibbsMeasure {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    IsProbabilityMeasure (gibbsMeasure sizes β) :=
  instIsProbabilityMeasureIsingGibbsMeasure β (multipartiteCoupling sizes) 0

/-- Discrete-time single-site heat-bath Glauber transition matrix $P = I + n^{-1} Q$ on
`Config sizes`. -/
noncomputable def glauberMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    Matrix (Config sizes) (Config sizes) ℝ :=
  Matrix.uniformizedChain (isingGlauberGenerator β (multipartiteCoupling sizes) 0)
    (totalVertices sizes : ℝ)

theorem glauberMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    glauberMatrix sizes β =
      Matrix.uniformizedChain (isingGlauberGenerator β (multipartiteCoupling sizes) 0)
        (totalVertices sizes : ℝ) := rfl

/-- Worst-case total-variation distance $d(t)$ at step $t$ for the multipartite Glauber chain. -/
noncomputable def glauberMaxTvDist {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (t : ℕ) : ℝ :=
  (glauberMatrix sizes β).maxTvDist (gibbsVec sizes β) t

theorem glauberMaxTvDist_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (t : ℕ) :
    glauberMaxTvDist sizes β t = (glauberMatrix sizes β).maxTvDist (gibbsVec sizes β) t := rfl

/-- Discrete-time total-variation mixing time $t_{\mathrm{mix}}(\varepsilon)$ for the multipartite
Glauber chain. -/
noncomputable def glauberMixingTime {m : ℕ} (sizes : Fin m → ℕ) (β ε : ℝ) : ℕ :=
  (glauberMatrix sizes β).mixingTime (gibbsVec sizes β) ε

theorem glauberMixingTime_def {m : ℕ} (sizes : Fin m → ℕ) (β ε : ℝ) :
    glauberMixingTime sizes β ε = (glauberMatrix sizes β).mixingTime (gibbsVec sizes β) ε := rfl

theorem isProbDist_gibbsVec {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    IsProbDist (gibbsVec sizes β) := isProbDist_isingGibbsVec β (multipartiteCoupling sizes) 0

theorem gibbsVec_pos {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (σ : Config sizes) :
    0 < gibbsVec sizes β σ := isingGibbsVec_pos β (multipartiteCoupling sizes) 0 σ

theorem isStochasticMatrix_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsStochasticMatrix (glauberMatrix sizes β) :=
  isStochasticMatrix_uniformizedChain_isingGlauberGenerator β (multipartiteCoupling sizes) 0
    (Nat.cast_pos.mpr hn) (by rw [card_multipartiteVertex])

theorem isReversibleMeasure_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    IsReversibleMeasure (glauberMatrix sizes β) (gibbsVec sizes β) :=
  isReversibleMeasure_uniformizedChain_isingGlauberGenerator β (multipartiteCoupling sizes) 0
    (Nat.cast_pos.mpr hn).ne'

theorem isStationaryMeasure_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    IsStationaryMeasure (glauberMatrix sizes β) (gibbsVec sizes β) :=
  isStationaryMeasure_uniformizedChain_isingGlauberGenerator β (multipartiteCoupling sizes) 0
    (Nat.cast_pos.mpr hn).ne'

theorem isPrimitive_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : (glauberMatrix sizes β).IsPrimitive :=
  isPrimitive_uniformizedChain_isingGlauberGenerator β (multipartiteCoupling sizes) 0
    (Nat.cast_pos.mpr hn) (by rw [card_multipartiteVertex])

theorem glauberMaxTvDist_antitone {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : Antitone (glauberMaxTvDist sizes β) :=
  Matrix.maxTvDist_antitone (isStochasticMatrix_glauberMatrix hn β)
    (isStationaryMeasure_glauberMatrix hn β)

theorem glauberMaxTvDist_nonneg {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (t : ℕ) :
    0 ≤ glauberMaxTvDist sizes β t := Matrix.maxTvDist_nonneg _ _ t

theorem glauberMaxTvDist_le_one {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t : ℕ) : glauberMaxTvDist sizes β t ≤ 1 :=
  Matrix.maxTvDist_le_of_forall zero_le_one fun _ hν ↦
    tvDistVec_le_one (((isStochasticMatrix_glauberMatrix hn β).pow t).vecMul_isProbDist hν)
      (isProbDist_gibbsVec sizes β)

/-- Membership helper converting any real row-stochastic matrix into `Matrix.rowStochastic ℝ≥0 S`.
-/
theorem mem_rowStochastic_toNNReal {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    Matrix.of (fun x y ↦ Real.toNNReal (P x y)) ∈ Matrix.rowStochastic ℝ≥0 S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ bot_le, fun x ↦ ?_⟩
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum, Matrix.of_apply, Real.coe_toNNReal _ (hP.nonneg x _),
    NNReal.coe_one, hP.row_sum x]

/-- The `ℝ≥0`-valued row-stochastic matrix associated with `glauberMatrix sizes β` when
`0 < totalVertices sizes`. -/
noncomputable def glauberRowStochastic {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : Matrix.rowStochastic ℝ≥0 (Config sizes) :=
  ⟨Matrix.of fun σ τ ↦ Real.toNNReal (glauberMatrix sizes β σ τ),
    mem_rowStochastic_toNNReal (isStochasticMatrix_glauberMatrix hn β)⟩

@[simp, grind =]
theorem glauberRowStochastic_val_coe {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ τ : Config sizes) :
    ((glauberRowStochastic hn β).val σ τ : ℝ) = glauberMatrix sizes β σ τ :=
  Real.coe_toNNReal _ ((isStochasticMatrix_glauberMatrix hn β).nonneg σ τ)

/-- The Markov transition kernel on `Config sizes` induced by `glauberRowStochastic`. -/
noncomputable def glauberKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : Kernel (Config sizes) (Config sizes) :=
  Matrix.rowStochastic.toKernel (glauberRowStochastic hn β)

theorem glauberKernel_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    glauberKernel hn β = Matrix.rowStochastic.toKernel (glauberRowStochastic hn β) := rfl

/-- `glauberKernel hn β` is a Markov kernel. -/
instance instIsMarkovKernelGlauberKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsMarkovKernel (glauberKernel hn β) := by
  rw [glauberKernel_def]; infer_instance

@[simp, grind =]
theorem glauberKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ τ : Config sizes) :
    glauberKernel hn β σ {τ} = ENNReal.ofReal (glauberMatrix sizes β σ τ) := by
  rw [glauberKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal ((isStochasticMatrix_glauberMatrix hn β).nonneg σ τ)]
  congr 1; apply NNReal.coe_injective; simp

end ModelSetup

/-! ### 2. Heat-bath functions, block magnetizations, Hamming distance, and drift -/

section HeatBathFunctions

/-- Heat-bath probability $r_+(\beta, x) = (1 + \tanh(\beta x))/2$ of updating a spin to $+1$. -/
noncomputable def rPlus (β x : ℝ) : ℝ := (1 + Real.tanh (β * x)) / 2

theorem rPlus_def (β x : ℝ) : rPlus β x = (1 + Real.tanh (β * x)) / 2 := rfl

/-- Heat-bath probability $r_-(\beta, x) = (1 - \tanh(\beta x))/2$ of updating a spin to $-1$. -/
noncomputable def rMinus (β x : ℝ) : ℝ := (1 - Real.tanh (β * x)) / 2

theorem rMinus_def (β x : ℝ) : rMinus β x = (1 - Real.tanh (β * x)) / 2 := rfl

theorem rPlus_eq_exp_div (β x : ℝ) :
    rPlus β x = Real.exp (β * x) / (Real.exp (β * x) + Real.exp (-(β * x))) := by
  rw [rPlus_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (β * x) + Real.exp (-(β * x)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  field_simp [hpos.ne']; ring

theorem rMinus_eq_exp_div (β x : ℝ) :
    rMinus β x = Real.exp (-(β * x)) / (Real.exp (β * x) + Real.exp (-(β * x))) := by
  rw [rMinus_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (β * x) + Real.exp (-(β * x)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  field_simp [hpos.ne']; ring

@[simp, grind =]
theorem rPlus_add_rMinus (β x : ℝ) : rPlus β x + rMinus β x = 1 := by
  rw [rPlus_def, rMinus_def]; ring

@[simp, grind =]
theorem rPlus_neg (β x : ℝ) : rPlus β (-x) = rMinus β x := by
  rw [rPlus_eq_exp_div, rMinus_eq_exp_div, mul_neg, neg_neg, add_comm]

@[simp, grind =]
theorem rMinus_neg (β x : ℝ) : rMinus β (-x) = rPlus β x := by
  rw [rMinus_eq_exp_div, rPlus_eq_exp_div, mul_neg, neg_neg, add_comm]

theorem rPlus_pos (β x : ℝ) : 0 < rPlus β x := by
  rw [rPlus_eq_exp_div]; exact div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

theorem rMinus_pos (β x : ℝ) : 0 < rMinus β x := by
  rw [rMinus_eq_exp_div]; exact div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

theorem rPlus_lt_one (β x : ℝ) : rPlus β x < 1 := by
  linarith [rPlus_add_rMinus β x, rMinus_pos β x]

theorem rMinus_lt_one (β x : ℝ) : rMinus β x < 1 := by
  linarith [rPlus_add_rMinus β x, rPlus_pos β x]

@[simp, grind =]
theorem rPlus_zero (β : ℝ) : rPlus β 0 = 1 / 2 := by rw [rPlus_eq_exp_div]; norm_num

@[simp, grind =]
theorem rMinus_zero (β : ℝ) : rMinus β 0 = 1 / 2 := by rw [rMinus_eq_exp_div]; norm_num

theorem rPlus_mono {β : ℝ} (hβ : 0 ≤ β) : Monotone (rPlus β) := by
  intro x y hxy; rw [rPlus_eq_exp_div, rPlus_eq_exp_div]
  have hinv (z : ℝ) : Real.exp (β * z) / (Real.exp (β * z) + Real.exp (-(β * z))) =
      (1 + Real.exp (-2 * (β * z)))⁻¹ := by
    have hmul : Real.exp (β * z) * Real.exp (-2 * (β * z)) = Real.exp (-(β * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hden : 0 < 1 + Real.exp (-2 * (β * z)) := add_pos zero_lt_one (Real.exp_pos _)
    rw [div_eq_iff (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne', inv_mul_eq_div,
      eq_div_iff hden.ne']
    linarith [show Real.exp (β * z) * (1 + Real.exp (-2 * (β * z))) =
      Real.exp (β * z) + Real.exp (-(β * z)) by rw [mul_add, mul_one, hmul]]
  rw [hinv x, hinv y]
  refine inv_anti₀ (add_pos zero_lt_one (Real.exp_pos _)) (add_le_add_right ?_ 1)
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Sharp increment bound $r_+(\beta, y) - r_+(\beta, x) \le \tanh(\beta (y - x) / 2)$ for
$\beta \ge 0$ and $x \le y$. -/
theorem rPlus_sub_rPlus_le_tanh {β x y : ℝ} (hβ : 0 ≤ β) (hxy : x ≤ y) :
    rPlus β y - rPlus β x ≤ Real.tanh (β * (y - x) / 2) := by
  rw [rPlus_eq_exp_div, rPlus_eq_exp_div, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set a : ℝ := Real.exp (β * x)
  set b : ℝ := Real.exp (β * (y - x) / 2)
  have ha : 0 < a := Real.exp_pos _
  have hb : 1 ≤ b := Real.one_le_exp (by nlinarith)
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hexp_y : Real.exp (β * y) = a * b ^ 2 := by
    dsimp only [a, b]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_ny : Real.exp (-(β * y)) = (a * b ^ 2)⁻¹ := by rw [Real.exp_neg, hexp_y]
  have hexp_nx : Real.exp (-(β * x)) = a⁻¹ := Real.exp_neg _
  have hexp_nb : Real.exp (-(β * (y - x) / 2)) = b⁻¹ := Real.exp_neg _
  rw [hexp_y, hexp_ny, hexp_nx, hexp_nb]
  have h1 : a * b ^ 2 / (a * b ^ 2 + (a * b ^ 2)⁻¹) - a / (a + a⁻¹) =
      (b ^ 4 - 1) / (b ^ 4 + 1 + a ^ 2 * b ^ 4 + a⁻¹ ^ 2) := by
    have hd1 : a * b ^ 2 + (a * b ^ 2)⁻¹ ≠ 0 := (add_pos (by positivity) (by positivity)).ne'
    have hd2 : a + a⁻¹ ≠ 0 := (add_pos ha (inv_pos.mpr ha)).ne'
    have hd3 : b ^ 4 + 1 + a ^ 2 * b ^ 4 + a⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp [ha.ne', hb_pos.ne', hd1, hd2, hd3]; ring
  have h2 : (b - b⁻¹) / 2 / ((b + b⁻¹) / 2) = (b ^ 2 - 1) / (b ^ 2 + 1) := by
    have hd1 : b + b⁻¹ ≠ 0 := (add_pos hb_pos (inv_pos.mpr hb_pos)).ne'
    have hd2 : b ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hb_pos.ne', hd1, hd2]
  rw [h1, h2]
  have hamgm : 2 * b ^ 2 ≤ a ^ 2 * b ^ 4 + a⁻¹ ^ 2 := by
    have hsq : 0 ≤ (a * b ^ 2 - a⁻¹) ^ 2 := sq_nonneg _
    have hid : (a * b ^ 2 - a⁻¹) ^ 2 = a ^ 2 * b ^ 4 + a⁻¹ ^ 2 - 2 * b ^ 2 := by
      field_simp [ha.ne']; ring
    linarith
  have hden1 : 0 < b ^ 4 + 1 + a ^ 2 * b ^ 4 + a⁻¹ ^ 2 := by positivity
  have hden2 : 0 < b ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hdiff : (b ^ 2 - 1) * (b ^ 4 + 1 + a ^ 2 * b ^ 4 + a⁻¹ ^ 2) - (b ^ 4 - 1) * (b ^ 2 + 1) =
      (b ^ 2 - 1) * (a ^ 2 * b ^ 4 + a⁻¹ ^ 2 - 2 * b ^ 2) := by ring
  have hnonneg : 0 ≤ (b ^ 2 - 1) * (a ^ 2 * b ^ 4 + a⁻¹ ^ 2 - 2 * b ^ 2) :=
    mul_nonneg (by nlinarith) (sub_nonneg.mpr hamgm)
  linarith

private lemma tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : 0 < Real.cosh u := Real.cosh_pos u
  rw [div_le_iff₀ hcosh]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun s ↦ s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := fun t _ ↦ by
    have hmul := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have hsub := hmul.sub (Real.hasDerivAt_sinh t)
    have hfn : (fun s : ℝ ↦ s * Real.cosh s - Real.sinh s) = id * Real.cosh - Real.sinh := rfl
    rw [hfn]; convert hsub using 1; simp
  have hmono : MonotoneOn (fun s ↦ s * Real.cosh s - Real.sinh s) (Set.Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg (interior_subset ht).1
        (Real.sinh_nonneg_iff.mpr (interior_subset ht).1))
  have hval := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  dsimp only at hval; simp only [zero_mul, Real.sinh_zero, sub_zero] at hval; linarith

/-- Lipschitz bound $|r_+(\beta, x) - r_+(\beta, y)| \le \frac{|\beta|}{2}|x - y|$ for all
$\beta, x, y \in \mathbb{R}$. -/
theorem abs_rPlus_sub_rPlus_le (β x y : ℝ) :
    |rPlus β x - rPlus β y| ≤ (|β| / 2) * |x - y| := by
  wlog hβ : 0 ≤ β generalizing β x y
  · have hneg := this (-β) (-x) (-y) (by linarith)
    have hr (z : ℝ) : rPlus (-β) (-z) = rPlus β z := by
      rw [rPlus_def, rPlus_def, neg_mul_neg]
    rw [hr x, hr y, abs_neg, show -x - -y = -(x - y) by ring, abs_neg] at hneg; exact hneg
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm (rPlus β x), abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr (rPlus_mono hβ hxy)), abs_of_nonneg hβ,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  refine (rPlus_sub_rPlus_le_tanh hβ hxy).trans ?_
  have hle := tanh_le_self_of_nonneg (show 0 ≤ β * (x - y) / 2 by nlinarith)
  linarith

end HeatBathFunctions

section BlockMagAndMeanField

/-- Block magnetization $S^{(i)}(\sigma) = \frac{1}{n} \sum_{v \in J_i} s(\sigma(i, v))$ on part
$i$. -/
noncomputable def blockMag {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) : ℝ :=
  (∑ v : Fin (sizes i), isingSpin (σ ⟨i, v⟩)) / (totalVertices sizes : ℝ)

theorem blockMag_def {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    blockMag sizes σ i = (∑ v : Fin (sizes i), isingSpin (σ ⟨i, v⟩)) / (totalVertices sizes : ℝ) :=
  rfl

@[simp, grind =]
theorem blockMag_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    blockMag sizes (flipConfig σ) i = -blockMag sizes σ i := by
  simp [blockMag_def, Finset.sum_neg_distrib, neg_div]

theorem abs_blockMag_le_partProp {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    |blockMag sizes σ i| ≤ partProp sizes i := by
  rw [blockMag_def, partProp_def, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc |∑ v : Fin (sizes i), isingSpin (σ ⟨i, v⟩)|
      ≤ ∑ v : Fin (sizes i), |isingSpin (σ ⟨i, v⟩)| := Finset.abs_sum_le_sum_abs _ _
    _ = (sizes i : ℝ) := by simp [abs_isingSpin]

theorem blockMag_update_eq {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m)
    (v : Fin (sizes i)) (b : Bool) :
    blockMag sizes (Function.update σ ⟨i, v⟩ b) i =
      blockMag sizes σ i + (isingSpin b - isingSpin (σ ⟨i, v⟩)) / (totalVertices sizes : ℝ) := by
  rw [blockMag_def, blockMag_def, ← add_div]; congr 1
  have hsum : ∑ w : Fin (sizes i), isingSpin (Function.update σ ⟨i, v⟩ b ⟨i, w⟩) =
      isingSpin b + ∑ w ∈ Finset.univ.erase v, isingSpin (σ ⟨i, w⟩) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), Function.update_self]; congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hne : (⟨i, w⟩ : MultipartiteVertex sizes) ≠ ⟨i, v⟩ := fun h ↦
      (Finset.ne_of_mem_erase hw) (by simpa using h)
    rw [Function.update_of_ne hne]
  have hsum0 : ∑ w : Fin (sizes i), isingSpin (σ ⟨i, w⟩) =
      isingSpin (σ ⟨i, v⟩) + ∑ w ∈ Finset.univ.erase v, isingSpin (σ ⟨i, w⟩) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  linarith

theorem blockMag_update_ne {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) {i j : Fin m}
    (hij : j ≠ i) (v : Fin (sizes i)) (b : Bool) :
    blockMag sizes (Function.update σ ⟨i, v⟩ b) j = blockMag sizes σ j := by
  rw [blockMag_def, blockMag_def]; congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Function.update_of_ne (fun h ↦ hij (congrArg Sigma.fst h))]

theorem blockMag_isingFlipSite_eq {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m)
    (v : Fin (sizes i)) :
    blockMag sizes (isingFlipSite σ ⟨i, v⟩) i =
      blockMag sizes σ i - 2 * isingSpin (σ ⟨i, v⟩) / (totalVertices sizes : ℝ) := by
  rw [isingFlipSite_def, blockMag_update_eq, isingSpin_not]; ring

theorem blockMag_isingFlipSite_ne {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) {i j : Fin m}
    (hij : j ≠ i) (v : Fin (sizes i)) :
    blockMag sizes (isingFlipSite σ ⟨i, v⟩) j = blockMag sizes σ j :=
  blockMag_update_ne sizes σ hij v _

/-- Mean-field $h^{(i)}(\sigma) = \sum_{j \ne i} S^{(j)}(\sigma)$ experienced by sites in part $i$.
-/
noncomputable def meanField {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, blockMag sizes σ j

theorem meanField_def {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    meanField sizes σ i = ∑ j ∈ Finset.univ.erase i, blockMag sizes σ j := rfl

@[simp, grind =]
theorem meanField_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    meanField sizes (flipConfig σ) i = -meanField sizes σ i := by
  simp [meanField_def, Finset.sum_neg_distrib]

theorem abs_meanField_le {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    |meanField sizes σ i| ≤ ∑ j ∈ Finset.univ.erase i, partProp sizes j := by
  rw [meanField_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ abs_blockMag_le_partProp sizes σ j)

theorem meanField_eq_sum_isingSpin {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m)
    (v : Fin (sizes i)) :
    meanField sizes σ i =
      ∑ u : MultipartiteVertex sizes, multipartiteCoupling sizes ⟨i, v⟩ u * isingSpin (σ u) := by
  rw [Fintype.sum_sigma, meanField_def]
  have hzero : (∑ w : Fin (sizes i),
      multipartiteCoupling sizes ⟨i, v⟩ ⟨i, w⟩ * isingSpin (σ ⟨i, w⟩)) = 0 := by
    simp [multipartiteCoupling_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp only [blockMag_def, multipartiteCoupling_apply, hne, ne_eq, not_false_eq_true, ↓reduceIte,
    ← Finset.mul_sum, div_eq_inv_mul]; ring

theorem meanField_update_eq {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m)
    (v : Fin (sizes i)) (b : Bool) :
    meanField sizes (Function.update σ ⟨i, v⟩ b) i = meanField sizes σ i := by
  rw [meanField_def, meanField_def]
  exact Finset.sum_congr rfl fun j hj ↦ blockMag_update_ne sizes σ (Finset.ne_of_mem_erase hj) v b

theorem meanField_isingFlipSite_eq {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m)
    (v : Fin (sizes i)) :
    meanField sizes (isingFlipSite σ ⟨i, v⟩) i = meanField sizes σ i :=
  meanField_update_eq sizes σ i v _

/-- Block Hamming distance $\mathrm{dist}_i(\sigma, \sigma')$ counting disagreements on part $i$. -/
def blockHammingDist {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) (σ σ' : Config sizes) : ℕ :=
  (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ ≠ σ' ⟨i, v⟩).card

theorem blockHammingDist_def {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) (σ σ' : Config sizes) :
    blockHammingDist sizes i σ σ' =
      (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ ≠ σ' ⟨i, v⟩).card := rfl

@[simp, grind =]
theorem blockHammingDist_self {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) (σ : Config sizes) :
    blockHammingDist sizes i σ σ = 0 := by simp [blockHammingDist_def]

theorem blockHammingDist_comm {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) (σ σ' : Config sizes) :
    blockHammingDist sizes i σ σ' = blockHammingDist sizes i σ' σ := by
  simp only [blockHammingDist_def, ne_comm]

theorem blockHammingDist_triangle {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m)
    (σ τ ρ : Config sizes) :
    blockHammingDist sizes i σ ρ ≤
      blockHammingDist sizes i σ τ + blockHammingDist sizes i τ ρ := by
  rw [blockHammingDist_def, blockHammingDist_def, blockHammingDist_def]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
  by_contra h; push Not at h; exact hv (h.1.trans h.2)

theorem blockHammingDist_le {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) (σ σ' : Config sizes) :
    blockHammingDist sizes i σ σ' ≤ sizes i := by
  rw [blockHammingDist_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem sum_blockHammingDist_eq_hammingDist {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    ∑ i : Fin m, blockHammingDist sizes i σ σ' = hammingDist σ σ' := by
  simp only [blockHammingDist_def, hammingDist, Finset.card_filter, Fintype.sum_sigma]

theorem blockMag_sub_eq_of_le {m : ℕ} (sizes : Fin m → ℕ) {σ σ' : Config sizes} (h : σ ≤ σ')
    (i : Fin m) :
    blockMag sizes σ' i - blockMag sizes σ i =
      2 * (blockHammingDist sizes i σ σ' : ℝ) / (totalVertices sizes : ℝ) := by
  rw [blockMag_def, blockMag_def, ← sub_div, ← Finset.sum_sub_distrib, blockHammingDist_def]
  congr 1
  have hterm (v : Fin (sizes i)) :
      isingSpin (σ' ⟨i, v⟩) - isingSpin (σ ⟨i, v⟩) =
        if σ ⟨i, v⟩ ≠ σ' ⟨i, v⟩ then (2 : ℝ) else 0 := by
    have hv := h ⟨i, v⟩
    cases h1 : σ ⟨i, v⟩ <;> cases h2 : σ' ⟨i, v⟩
    · simp
    · norm_num
    · rw [h1, h2] at hv; exact Bool.noConfusion (hv rfl)
    · simp
  simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  rw [mul_comm]

/-- Complete multipartite Ising Hamiltonian formula:
$H(\sigma) = -\frac{n}{2}\bigl((\sum_i S^{(i)}(\sigma))^2 - \sum_i S^{(i)}(\sigma)^2\bigr)$. -/
theorem isingHamiltonian_multipartite {m : ℕ} {sizes : Fin m → ℕ} (hn : 0 < totalVertices sizes)
    (σ : Config sizes) :
    isingHamiltonian (multipartiteCoupling sizes) 0 σ =
      -(totalVertices sizes : ℝ) / 2 *
        ((∑ i : Fin m, blockMag sizes σ i) ^ 2 - ∑ i : Fin m, blockMag sizes σ i ^ 2) := by
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have hquad :
      ∑ u : MultipartiteVertex sizes, ∑ v : MultipartiteVertex sizes,
          multipartiteCoupling sizes u v * isingSpin (σ u) * isingSpin (σ v) =
        (totalVertices sizes : ℝ) *
          ((∑ i : Fin m, blockMag sizes σ i) ^ 2 - ∑ i : Fin m, blockMag sizes σ i ^ 2) := by
    have hblock (i : Fin m) : ∑ v : Fin (sizes i), isingSpin (σ ⟨i, v⟩) =
        (totalVertices sizes : ℝ) * blockMag sizes σ i := by
      rw [blockMag_def, mul_div_cancel₀ _ hn0]
    calc ∑ u : MultipartiteVertex sizes, ∑ v : MultipartiteVertex sizes,
            multipartiteCoupling sizes u v * isingSpin (σ u) * isingSpin (σ v)
        = ∑ i : Fin m, ∑ v : Fin (sizes i), (∑ u : MultipartiteVertex sizes,
              multipartiteCoupling sizes ⟨i, v⟩ u * isingSpin (σ u)) * isingSpin (σ ⟨i, v⟩) := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ∑ i : Fin m, ∑ v : Fin (sizes i), meanField sizes σ i * isingSpin (σ ⟨i, v⟩) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [meanField_eq_sum_isingSpin sizes σ i v]
      _ = ∑ i : Fin m, meanField sizes σ i * ((totalVertices sizes : ℝ) * blockMag sizes σ i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hblock i]
      _ = (totalVertices sizes : ℝ) * ∑ i : Fin m, meanField sizes σ i * blockMag sizes σ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (totalVertices sizes : ℝ) *
            ((∑ i : Fin m, blockMag sizes σ i) ^ 2 - ∑ i : Fin m, blockMag sizes σ i ^ 2) := by
          congr 1
          have hmf (i : Fin m) :
              meanField sizes σ i = (∑ j : Fin m, blockMag sizes σ j) - blockMag sizes σ i := by
            rw [meanField_def, eq_sub_iff_add_eq, add_comm]
            exact Finset.add_sum_erase _ _ (Finset.mem_univ i)
          simp_rw [hmf, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sq]
  rw [hquad]; ring

/-- Energy change under flipping a single site $(i, v)$ equals
$2\,s(\sigma(i, v))\,h^{(i)}(\sigma)$. -/
theorem isingHamiltonian_isingFlipSite_sub {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes)
    (i : Fin m) (v : Fin (sizes i)) :
    isingHamiltonian (multipartiteCoupling sizes) 0 (isingFlipSite σ ⟨i, v⟩) -
        isingHamiltonian (multipartiteCoupling sizes) 0 σ =
      2 * isingSpin (σ ⟨i, v⟩) * meanField sizes σ i := by
  have hn : 0 < totalVertices sizes := totalVertices_pos_of_part_pos (Fin.pos v)
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [isingHamiltonian_multipartite hn, isingHamiltonian_multipartite hn]
  set δ : ℝ := 2 * isingSpin (σ ⟨i, v⟩) / (totalVertices sizes : ℝ)
  have hsum_flip : ∑ j : Fin m, blockMag sizes (isingFlipSite σ ⟨i, v⟩) j =
      (∑ j : Fin m, blockMag sizes σ j) - δ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (blockMag sizes σ) (Finset.mem_univ i), blockMag_isingFlipSite_eq]
    have hrest : ∑ j ∈ Finset.univ.erase i, blockMag sizes (isingFlipSite σ ⟨i, v⟩) j =
        ∑ j ∈ Finset.univ.erase i, blockMag sizes σ j := Finset.sum_congr rfl fun j hj ↦
      blockMag_isingFlipSite_ne sizes σ (Finset.ne_of_mem_erase hj) v
    rw [hrest]; dsimp only [δ]; ring
  have hsq_flip : ∑ j : Fin m, blockMag sizes (isingFlipSite σ ⟨i, v⟩) j ^ 2 =
      (∑ j : Fin m, blockMag sizes σ j ^ 2) - 2 * blockMag sizes σ i * δ + δ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ blockMag sizes σ j ^ 2) (Finset.mem_univ i),
      blockMag_isingFlipSite_eq]
    have hrest : ∑ j ∈ Finset.univ.erase i, blockMag sizes (isingFlipSite σ ⟨i, v⟩) j ^ 2 =
        ∑ j ∈ Finset.univ.erase i, blockMag sizes σ j ^ 2 := Finset.sum_congr rfl fun j hj ↦ by
      rw [blockMag_isingFlipSite_ne sizes σ (Finset.ne_of_mem_erase hj) v]
    rw [hrest]; dsimp only [δ]; ring
  have hmf : (∑ j : Fin m, blockMag sizes σ j) - blockMag sizes σ i = meanField sizes σ i := by
    rw [meanField_def, sub_eq_iff_eq_add, add_comm]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hsum_flip, hsq_flip]
  have hnd : (totalVertices sizes : ℝ) * δ = 2 * isingSpin (σ ⟨i, v⟩) := by
    dsimp only [δ]; exact mul_div_cancel₀ _ hn0
  calc -(totalVertices sizes : ℝ) / 2 *
          (((∑ j : Fin m, blockMag sizes σ j) - δ) ^ 2 -
            ((∑ j : Fin m, blockMag sizes σ j ^ 2) - 2 * blockMag sizes σ i * δ + δ ^ 2)) -
        -(totalVertices sizes : ℝ) / 2 *
          ((∑ j : Fin m, blockMag sizes σ j) ^ 2 - ∑ j : Fin m, blockMag sizes σ j ^ 2)
      = ((totalVertices sizes : ℝ) * δ) *
          ((∑ j : Fin m, blockMag sizes σ j) - blockMag sizes σ i) := by ring
    _ = 2 * isingSpin (σ ⟨i, v⟩) * meanField sizes σ i := by rw [hnd, hmf]

/-- Explicit heat-bath Glauber flip rate on the complete multipartite graph:
flipping $(i, v)$ occurs at rate $r_-(\beta, h^{(i)}(\sigma))$ when $\sigma(i, v) = \mathrm{true}$
and at rate $r_+(\beta, h^{(i)}(\sigma))$ when $\sigma(i, v) = \mathrm{false}$. -/
theorem isingGlauberFlipRate_multipartite {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (σ : Config sizes)
    (i : Fin m) (v : Fin (sizes i)) :
    isingGlauberFlipRate β (multipartiteCoupling sizes) 0 σ ⟨i, v⟩ =
      if σ ⟨i, v⟩ then rMinus β (meanField sizes σ i) else rPlus β (meanField sizes σ i) := by
  rw [isingGlauberFlipRate_def, isingBoltzmannWeight_def, isingBoltzmannWeight_def]
  have hdiff := isingHamiltonian_isingFlipSite_sub sizes σ i v
  have hH : isingHamiltonian (multipartiteCoupling sizes) 0 (isingFlipSite σ ⟨i, v⟩) =
      isingHamiltonian (multipartiteCoupling sizes) 0 σ +
        2 * isingSpin (σ ⟨i, v⟩) * meanField sizes σ i := by linarith
  set H0 : ℝ := isingHamiltonian (multipartiteCoupling sizes) 0 σ
  set S : ℝ := meanField sizes σ i
  rw [hH]
  have hpos0 : 0 < Real.exp (-β * H0) := Real.exp_pos _
  have h3 : Real.exp (-(β * S)) = (Real.exp (β * S))⁻¹ := Real.exp_neg _
  have he : Real.exp (β * S) ≠ 0 := (Real.exp_pos _).ne'
  have hd2 : Real.exp (β * S) + (Real.exp (β * S))⁻¹ ≠ 0 :=
    (add_pos (Real.exp_pos _) (inv_pos.mpr (Real.exp_pos _))).ne'
  cases hσ : σ ⟨i, v⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, isingSpin_false, rPlus_eq_exp_div]
    have h1 : Real.exp (-β * (H0 + 2 * -1 * S)) = Real.exp (-β * H0) * Real.exp (2 * (β * S)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * (β * S)) = Real.exp (β * S) * Real.exp (β * S) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2, h3]
    have hd1 : Real.exp (-β * H0) +
        Real.exp (-β * H0) * (Real.exp (β * S) * Real.exp (β * S)) ≠ 0 :=
      (add_pos hpos0 (by positivity)).ne'
    field_simp [hpos0.ne', he, hd1, hd2]; ring
  · simp only [↓reduceIte, isingSpin_true, rMinus_eq_exp_div]
    have h1 : Real.exp (-β * (H0 + 2 * 1 * S)) = Real.exp (-β * H0) * Real.exp (-2 * (β * S)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-2 * (β * S)) = Real.exp (-(β * S)) * Real.exp (-(β * S)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2, h3]
    have hd1 : Real.exp (-β * H0) +
        Real.exp (-β * H0) * ((Real.exp (β * S))⁻¹ * (Real.exp (β * S))⁻¹) ≠ 0 :=
      (add_pos hpos0 (by positivity)).ne'
    field_simp [hpos0.ne', he, hd1, hd2]

/-- One-step expectation formula for any observable $f$ under the multipartite Glauber chain:
$\mathbb{E}_\sigma[f(\sigma_1)] = f(\sigma) + \frac{1}{n}\sum_{u \in V} c(\sigma, u)
(f(\sigma^u) - f(\sigma))$. -/
theorem vecExpect_glauberMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (σ : Config sizes)
    (f : Config sizes → ℝ) :
    vecExpect (glauberMatrix sizes β σ) f =
      f σ + (totalVertices sizes : ℝ)⁻¹ *
        ∑ u : MultipartiteVertex sizes,
          isingGlauberFlipRate β (multipartiteCoupling sizes) 0 σ u *
            (f (isingFlipSite σ u) - f σ) := by
  rw [vecExpect_apply, glauberMatrix_def]
  simp only [Matrix.uniformizedChain_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ τ : Config sizes, (1 : Matrix (Config sizes) (Config sizes) ℝ) σ τ * f τ = f σ := by
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne; simp [Matrix.one_apply_ne hne.symm]
    · intro h; exact (h (Finset.mem_univ σ)).elim
  have h2 :
      ∑ τ : Config sizes,
          (totalVertices sizes : ℝ)⁻¹ *
            isingGlauberGenerator β (multipartiteCoupling sizes) 0 σ τ * f τ =
        (totalVertices sizes : ℝ)⁻¹ *
          ∑ u : MultipartiteVertex sizes,
            isingGlauberFlipRate β (multipartiteCoupling sizes) 0 σ u *
              (f (isingFlipSite σ u) - f σ) := by
    have hmul :
        ∑ τ : Config sizes,
            (totalVertices sizes : ℝ)⁻¹ *
              isingGlauberGenerator β (multipartiteCoupling sizes) 0 σ τ * f τ =
          (totalVertices sizes : ℝ)⁻¹ *
            ∑ τ : Config sizes,
              isingGlauberGenerator β (multipartiteCoupling sizes) 0 σ τ * f τ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]; congr 1
    simp only [isingGlauberGenerator_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsplit (τ : Config sizes) :
        isingSingleSiteGenerator β (multipartiteCoupling sizes) 0 u σ τ * f τ =
          (if τ = isingFlipSite σ u then
            isingGlauberFlipRate β (multipartiteCoupling sizes) 0 σ u * f τ else 0) +
          (if τ = σ then
            -isingGlauberFlipRate β (multipartiteCoupling sizes) 0 σ u * f τ else 0) := by
      rw [isingSingleSiteGenerator_apply]
      by_cases h1 : τ = isingFlipSite σ u
      · subst h1; simp [isingFlipSite_ne_self σ u]
      · by_cases h2 : τ = σ
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]; ring
  rw [h1, h2]

/-- **One-step magnetization drift formula** (`\eqref{dynamics}` in `arXiv:2102.05279`):
$$\mathbb{E}_\sigma[S^{(i)}(\sigma_1) - S^{(i)}(\sigma)] =
  \frac{1}{n}\Bigl(-S^{(i)}(\sigma) + p_i \tanh\bigl(\beta h^{(i)}(\sigma)\bigr)\Bigr).$$ -/
theorem vecExpect_glauberMatrix_blockMag_sub {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ : Config sizes) (i : Fin m) :
    vecExpect (glauberMatrix sizes β σ) (fun τ ↦ blockMag sizes τ i - blockMag sizes σ i) =
      (1 / (totalVertices sizes : ℝ)) *
        (-blockMag sizes σ i + partProp sizes i * Real.tanh (β * meanField sizes σ i)) := by
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [vecExpect_glauberMatrix]
  simp only [sub_self, zero_add, sub_zero, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · have hterm (v : Fin (sizes i)) :
        isingGlauberFlipRate β (multipartiteCoupling sizes) 0 σ ⟨i, v⟩ *
            (blockMag sizes (isingFlipSite σ ⟨i, v⟩) i - blockMag sizes σ i) =
          (Real.tanh (β * meanField sizes σ i) - isingSpin (σ ⟨i, v⟩)) /
            (totalVertices sizes : ℝ) := by
      rw [isingGlauberFlipRate_multipartite, blockMag_isingFlipSite_eq]
      cases hσ : σ ⟨i, v⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, isingSpin_false, rPlus_def]; ring
      · simp only [↓reduceIte, isingSpin_true, rMinus_def]; ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [blockMag_def, partProp_def]; field_simp [hn0]; ring
  · intro j _ hji
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [blockMag_isingFlipSite_ne sizes σ hji.symm v, sub_self, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

end BlockMagAndMeanField

/-! ### 3. Spin-flip and within-block permutation symmetries, and Lemma `zerospin` -/

section Symmetries

/-- Global spin-flip on configurations is injective. -/
theorem flipConfig_injective {ι : Type*} : Function.Injective (flipConfig (ι := ι)) :=
  Function.Involutive.injective flipConfig_flipConfig

@[simp, grind =]
theorem gibbsVec_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (σ : Config sizes) :
    gibbsVec sizes β (flipConfig σ) = gibbsVec sizes β σ := by
  rw [gibbsVec_def, isingGibbsVec_def, isingGibbsVec_def, isingBoltzmannWeight_zero_flipConfig]

private lemma flipConfig_isingFlipSite {V : Type*} [DecidableEq V] (σ : V → Bool) (v : V) :
    flipConfig (isingFlipSite σ v) = isingFlipSite (flipConfig σ) v := by
  ext u; by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

@[simp, grind =]
theorem glauberMatrix_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (σ τ : Config sizes) :
    glauberMatrix sizes β (flipConfig σ) (flipConfig τ) = glauberMatrix sizes β σ τ := by
  rw [glauberMatrix_def, Matrix.uniformizedChain_apply, Matrix.uniformizedChain_apply]
  have h1 : (1 : Matrix (Config sizes) (Config sizes) ℝ) (flipConfig σ) (flipConfig τ) =
      (1 : Matrix (Config sizes) (Config sizes) ℝ) σ τ := by
    by_cases hst : σ = τ
    · subst hst; simp
    · have hne : flipConfig σ ≠ flipConfig τ := fun h ↦ hst (flipConfig_injective h)
      simp [Matrix.one_apply_ne hst, Matrix.one_apply_ne hne]
  have hrate (u : MultipartiteVertex sizes) :
      isingGlauberFlipRate β (multipartiteCoupling sizes) 0 (flipConfig σ) u =
        isingGlauberFlipRate β (multipartiteCoupling sizes) 0 σ u := by
    rw [isingGlauberFlipRate_def, isingGlauberFlipRate_def, ← flipConfig_isingFlipSite,
      isingBoltzmannWeight_zero_flipConfig, isingBoltzmannWeight_zero_flipConfig]
  have hgen :
      isingGlauberGenerator β (multipartiteCoupling sizes) 0 (flipConfig σ) (flipConfig τ) =
        isingGlauberGenerator β (multipartiteCoupling sizes) 0 σ τ := by
    simp only [isingGlauberGenerator_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [isingSingleSiteGenerator_apply, hrate u, ← flipConfig_isingFlipSite,
      flipConfig_injective.eq_iff]
  rw [h1, hgen]

@[simp, grind =]
theorem pow_glauberMatrix_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (t : ℕ)
    (σ τ : Config sizes) :
    (glauberMatrix sizes β ^ t) (flipConfig σ) (flipConfig τ) =
      (glauberMatrix sizes β ^ t) σ τ := by
  induction t generalizing σ τ with
  | zero =>
    rw [pow_zero]
    by_cases hst : σ = τ
    · subst hst; simp
    · have hne : flipConfig σ ≠ flipConfig τ := fun h ↦ hst (flipConfig_injective h)
      simp [Matrix.one_apply_ne hst, Matrix.one_apply_ne hne]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    let e : Config sizes ≃ Config sizes :=
      ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]; rw [ih σ η, glauberMatrix_flipConfig]

/-- Vertex permutation of `MultipartiteVertex sizes` acting independently within each part $J_i$.
-/
def blockPermEquiv {m : ℕ} {sizes : Fin m → ℕ} (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) :
    Equiv.Perm (MultipartiteVertex sizes) where
  toFun u := ⟨u.1, π u.1 u.2⟩
  invFun u := ⟨u.1, (π u.1).symm u.2⟩
  left_inv u := by cases u; simp
  right_inv u := by cases u; simp

@[simp, grind =]
theorem blockPermEquiv_apply {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (i : Fin m) (v : Fin (sizes i)) :
    blockPermEquiv π ⟨i, v⟩ = ⟨i, π i v⟩ := rfl

@[simp, grind =]
theorem blockPermEquiv_symm_apply {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (i : Fin m) (v : Fin (sizes i)) :
    (blockPermEquiv π).symm ⟨i, v⟩ = ⟨i, (π i).symm v⟩ := rfl

/-- Action of a within-block vertex permutation $\pi$ on spin configurations via precomposition. -/
def blockPermConfig {m : ℕ} {sizes : Fin m → ℕ} (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i)))
    (σ : Config sizes) : Config sizes := fun u ↦ σ (blockPermEquiv π u)

theorem blockPermConfig_def {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) :
    blockPermConfig π σ = fun u ↦ σ (blockPermEquiv π u) := rfl

@[simp, grind =]
theorem blockPermConfig_apply {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) (i : Fin m)
    (v : Fin (sizes i)) : blockPermConfig π σ ⟨i, v⟩ = σ ⟨i, π i v⟩ := rfl

/-- Bundled bijection on `Config sizes` induced by a within-block permutation $\pi$. -/
def blockPermConfigEquiv {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) : Config sizes ≃ Config sizes where
  toFun := blockPermConfig π
  invFun := blockPermConfig fun i ↦ (π i).symm
  left_inv σ := by ext ⟨i, v⟩; simp
  right_inv σ := by ext ⟨i, v⟩; simp

@[simp, grind =]
theorem blockPermConfigEquiv_apply {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) :
    blockPermConfigEquiv π σ = blockPermConfig π σ := rfl

@[simp, grind =]
theorem blockPermConfigEquiv_symm_apply {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) :
    (blockPermConfigEquiv π).symm σ = blockPermConfig (fun i ↦ (π i).symm) σ := rfl

theorem blockPermConfig_injective {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) : Function.Injective (blockPermConfig π) :=
  (blockPermConfigEquiv π).injective

@[simp, grind =]
theorem blockMag_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) (i : Fin m) :
    blockMag sizes (blockPermConfig π σ) i = blockMag sizes σ i := by
  rw [blockMag_def, blockMag_def]; congr 1
  simpa only [blockPermConfig_apply] using
    Equiv.sum_comp (π i) (fun v : Fin (sizes i) ↦ isingSpin (σ ⟨i, v⟩))

@[simp, grind =]
theorem meanField_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) (i : Fin m) :
    meanField sizes (blockPermConfig π σ) i = meanField sizes σ i := by simp [meanField_def]

@[simp, grind =]
theorem isingHamiltonian_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) :
    isingHamiltonian (multipartiteCoupling sizes) 0 (blockPermConfig π σ) =
      isingHamiltonian (multipartiteCoupling sizes) 0 σ := by
  by_cases hn : 0 < totalVertices sizes
  · simp [isingHamiltonian_multipartite hn]
  · have hzero : totalVertices sizes = 0 := Nat.eq_zero_of_not_pos hn
    have hE : IsEmpty (MultipartiteVertex sizes) :=
      Fintype.card_eq_zero_iff.mp (by rw [card_multipartiteVertex, hzero])
    simp [isingHamiltonian_def]

@[simp, grind =]
theorem gibbsVec_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (β : ℝ) (σ : Config sizes) :
    gibbsVec sizes β (blockPermConfig π σ) = gibbsVec sizes β σ := by
  rw [gibbsVec_def, isingGibbsVec_def, isingGibbsVec_def, isingBoltzmannWeight_def,
    isingBoltzmannWeight_def, isingHamiltonian_blockPermConfig]

private lemma blockPermConfig_isingFlipSite {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes)
    (u : MultipartiteVertex sizes) :
    blockPermConfig π (isingFlipSite σ (blockPermEquiv π u)) =
      isingFlipSite (blockPermConfig π σ) u := by
  ext w; by_cases hwu : w = u
  · subst hwu; simp [blockPermConfig_def]
  · have hne : blockPermEquiv π w ≠ blockPermEquiv π u :=
      fun h ↦ hwu ((blockPermEquiv π).injective h)
    simp [blockPermConfig_def, hwu, hne]

@[simp, grind =]
theorem glauberMatrix_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (β : ℝ) (σ τ : Config sizes) :
    glauberMatrix sizes β (blockPermConfig π σ) (blockPermConfig π τ) =
      glauberMatrix sizes β σ τ := by
  rw [glauberMatrix_def, Matrix.uniformizedChain_apply, Matrix.uniformizedChain_apply]
  have h1 : (1 : Matrix (Config sizes) (Config sizes) ℝ) (blockPermConfig π σ)
        (blockPermConfig π τ) = (1 : Matrix (Config sizes) (Config sizes) ℝ) σ τ := by
    by_cases hst : σ = τ
    · subst hst; simp
    · have hne : blockPermConfig π σ ≠ blockPermConfig π τ :=
        fun h ↦ hst (blockPermConfig_injective π h)
      simp [Matrix.one_apply_ne hst, Matrix.one_apply_ne hne]
  have hgen :
      isingGlauberGenerator β (multipartiteCoupling sizes) 0 (blockPermConfig π σ)
          (blockPermConfig π τ) =
        isingGlauberGenerator β (multipartiteCoupling sizes) 0 σ τ := by
    rw [isingGlauberGenerator_apply, isingGlauberGenerator_apply,
      ← Equiv.sum_comp (blockPermEquiv π) (fun u ↦
        isingSingleSiteGenerator β (multipartiteCoupling sizes) 0 u σ τ)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hrate :
        isingGlauberFlipRate β (multipartiteCoupling sizes) 0 (blockPermConfig π σ) u =
          isingGlauberFlipRate β (multipartiteCoupling sizes) 0 σ (blockPermEquiv π u) := by
      cases u; simp [isingGlauberFlipRate_multipartite]
    simp only [isingSingleSiteGenerator_apply, hrate, ← blockPermConfig_isingFlipSite,
      (blockPermConfig_injective π).eq_iff]
  rw [h1, hgen]

@[simp, grind =]
theorem pow_glauberMatrix_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (β : ℝ) (t : ℕ) (σ τ : Config sizes) :
    (glauberMatrix sizes β ^ t) (blockPermConfig π σ) (blockPermConfig π τ) =
      (glauberMatrix sizes β ^ t) σ τ := by
  induction t generalizing σ τ with
  | zero =>
    rw [pow_zero]
    by_cases hst : σ = τ
    · subst hst; simp
    · have hne : blockPermConfig π σ ≠ blockPermConfig π τ :=
        fun h ↦ hst (blockPermConfig_injective π h)
      simp [Matrix.one_apply_ne hst, Matrix.one_apply_ne hne]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (blockPermConfigEquiv π)]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    change (glauberMatrix sizes β ^ t) (blockPermConfig π σ) (blockPermConfig π η) *
        glauberMatrix sizes β (blockPermConfig π η) (blockPermConfig π τ) = _
    rw [ih σ η, glauberMatrix_blockPermConfig]

/-- **Zero equilibrium spin mean** (`\thlabel{zerospin}`, part 1 in `arXiv:2102.05279`):
for every site $v \in V$, $\mathbb{E}_\mu[s(\sigma(v))] = 0$. -/
theorem vecExpect_gibbsVec_isingSpin_eq_zero {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (v : MultipartiteVertex sizes) :
    vecExpect (gibbsVec sizes β) (fun σ ↦ isingSpin (σ v)) = 0 := by
  let e : Config sizes ≃ Config sizes :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  have hneg : vecExpect (gibbsVec sizes β) (fun σ ↦ isingSpin (σ v)) =
      -vecExpect (gibbsVec sizes β) (fun σ ↦ isingSpin (σ v)) := by
    rw [vecExpect_apply]
    nth_rw 1 [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [gibbsVec_flipConfig, isingSpin_flipConfig, mul_neg]
  linarith

/-- **Zero equilibrium block magnetization** (`\thlabel{zerospin}`, part 2 in `arXiv:2102.05279`):
for every part $i$, $\mathbb{E}_\mu[S^{(i)}(\sigma)] = 0$. -/
theorem vecExpect_gibbsVec_blockMag_eq_zero {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (i : Fin m) :
    vecExpect (gibbsVec sizes β) (fun σ ↦ blockMag sizes σ i) = 0 := by
  rw [vecExpect_apply]
  have hrew :
      ∑ σ : Config sizes, gibbsVec sizes β σ * blockMag sizes σ i =
        (∑ v : Fin (sizes i), vecExpect (gibbsVec sizes β) (fun σ ↦ isingSpin (σ ⟨i, v⟩))) /
          (totalVertices sizes : ℝ) := by
    simp only [blockMag_def, mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum, vecExpect_apply]
    exact Finset.sum_comm
  rw [hrew]; simp [vecExpect_gibbsVec_isingSpin_eq_zero]

end Symmetries

end Papers.arxiv_2102_05279

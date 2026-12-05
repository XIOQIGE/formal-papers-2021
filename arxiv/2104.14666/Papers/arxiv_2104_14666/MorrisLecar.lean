module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo R. Laing, "The effects of degree
   distributions in random networks of Type-I neurons", arXiv:2104.14666,
   https://arxiv.org/abs/2104.14666, DOI: https://doi.org/10.1103/PhysRevE.103.052305. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Degree Distributions and Morris-Lecar Networks

This module formalizes under standard Lean axioms the directed and undirected network
adjacency operators, the continuous uniform, midpoint-discretized uniform, and shifted symmetric
Beta degree distributions, and the synaptically coupled, gap-junction coupled, and single-neuron
Morris-Lecar conductance-based models studied in Carlo R. Laing, "The effects of degree
distributions in random networks of Type-I neurons" (`arXiv:2104.14666`).

## Main declarations

- `Papers.arxiv_2104_14666.IsZeroOneAdjacency`, `inDegree`, `outDegree`, `meanNetworkDegree`:
  directed and symmetric `0-1` adjacency matrices, vertex degrees, mean network degree, degree-sum
  conservation, and undirected diffusive quadratic identities.
- `Papers.arxiv_2104_14666.uniformDegreePdf`, `midpointDegreeNode`, `midpointDegreeWeight`:
  continuous uniform degree density on `[mk - σ, mk + σ]` with normalization, mean `mk`, variance
  `σ ^ 2 / 3`, and variance broadening in `σ`, together with the `M`-point midpoint-rule uniform
  discretization and its specialization to `M = 100`, `mk = 100`.
- `Papers.arxiv_2104_14666.betaRawIntegral`, `betaNormConst`, `betaDegreePdf`:
  shifted symmetric Beta degree density on `[50, 150]` for shape parameter `1 < α`, proving
  positivity, reflection symmetry around `100`, integrability, unit normalization, exact mean
  `100`, exact variance `2500 / (2 * α + 1)`, and strict variance narrowing in `α`.
- `Papers.arxiv_2104_14666.mlMInf`, `mlWInf`, `mlTauN`, `mlSInf`, `mlIonicCurrent`,
  `mlRecoveryRHS`, `IsMLSynapticSolution`, `IsMLGapSolution`, `IsMLSingleSolution`:
  Morris-Lecar biophysical constants, smooth monotone gating kinetics, synaptic and gap-junction
  network ODE solution predicates, forward-invariance trapping of recovery and synaptic variables,
  and synchronized manifold decoupling under homogeneous drive.
- `Papers.arxiv_2104_14666.mlEquilibriumCurrent`, `mlSingleJacobianDet`,
  `exists_mlFoldThreshold_near`:
  single-neuron Morris-Lecar steady-state current-voltage relation, Jacobian determinant identity
  relating zero-eigenvalue saddle-node equilibria to critical points of `mlEquilibriumCurrent`,
  rigorous enclosure of the SNIC fold threshold near `39.693455`, and a non-degenerate `4`-neuron
  symmetric cycle-network equilibrium witness.

## Source correspondence

- Directed/undirected network adjacency and mean degree: `revised.tex` lines 150–152, 313–314,
  523–527.
- Continuous uniform, `100`-point midpoint rule, and shifted Beta degree distributions:
  `revised.tex` lines 271–273, 308–310, 348–359, 374–375.
- Synaptic and gap-junction Morris-Lecar network equations, population observables `\hat{s}` and
  `\bar{s}`, and single-neuron SNIC firing threshold `I_0 ≈ 39.693455`: `revised.tex` lines
  385–404, 471–484, 798–800, and Appendix A (`sec:app`, lines 974–1023).
-/

public section

namespace Papers.arxiv_2104_14666

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ## Section 1: Directed and Undirected Network Adjacency and Mean Degree -/

/-- Predicate asserting that every entry of an `N × N` network connectivity matrix is `0` or `1`. -/
def IsZeroOneAdjacency {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, A i j = 0 ∨ A i j = 1

theorem isZeroOneAdjacency_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    IsZeroOneAdjacency A ↔ ∀ i j : Fin N, A i j = 0 ∨ A i j = 1 := by rfl

@[simp] theorem isZeroOneAdjacency_zero {N : ℕ} :
    IsZeroOneAdjacency (0 : Matrix (Fin N) (Fin N) ℝ) := fun _ _ => Or.inl rfl

theorem IsZeroOneAdjacency.entry_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsZeroOneAdjacency A) (i j : Fin N) : 0 ≤ A i j := by
  rcases hA i j with h | h <;> linarith

theorem IsZeroOneAdjacency.entry_le_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsZeroOneAdjacency A) (i j : Fin N) : A i j ≤ 1 := by
  rcases hA i j with h | h <;> linarith

/-- In-degree of neuron `i` in connectivity matrix `A`, summing incoming connections `A i j`. -/
def inDegree {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ := ∑ j : Fin N, A i j
theorem inDegree_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    inDegree A i = ∑ j : Fin N, A i j := by rfl
@[simp] theorem inDegree_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    inDegree A i = ∑ j : Fin N, A i j := by rfl

/-- Out-degree of neuron `j` in connectivity matrix `A`, summing outgoing connections `A i j`. -/
def outDegree {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : ℝ := ∑ i : Fin N, A i j
theorem outDegree_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    outDegree A j = ∑ i : Fin N, A i j := by rfl
@[simp] theorem outDegree_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    outDegree A j = ∑ i : Fin N, A i j := by rfl

/-- Mean network degree `(∑ i, ∑ j, A i j) / N` across a network of `N` neurons. -/
noncomputable def meanNetworkDegree {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, A i j) / (N : ℝ)
theorem meanNetworkDegree_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    meanNetworkDegree A = (∑ i : Fin N, ∑ j : Fin N, A i j) / (N : ℝ) := by rfl
@[simp] theorem meanNetworkDegree_zero {N : ℕ} :
    meanNetworkDegree (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by simp [meanNetworkDegree]

/-- The sum of all in-degrees equals the sum of all out-degrees in any finite network. -/
theorem sum_inDegree_eq_sum_outDegree {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i : Fin N, inDegree A i) = ∑ j : Fin N, outDegree A j := by
  simp only [inDegree_apply, outDegree_apply]; exact Finset.sum_comm

/-- The population average of vertex in-degrees equals `meanNetworkDegree A`. -/
theorem mean_inDegree_eq_meanNetworkDegree {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i : Fin N, inDegree A i) / (N : ℝ) = meanNetworkDegree A := by rfl

/-- The population average of vertex out-degrees equals `meanNetworkDegree A`. -/
theorem mean_outDegree_eq_meanNetworkDegree {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (∑ j : Fin N, outDegree A j) / (N : ℝ) = meanNetworkDegree A := by
  rw [← sum_inDegree_eq_sum_outDegree, mean_inDegree_eq_meanNetworkDegree]

/-- Total edge count equals `N * meanNetworkDegree A` whenever `0 < N`. -/
theorem sum_entries_eq_mul_meanNetworkDegree {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, A i j) = (N : ℝ) * meanNetworkDegree A := by
  rw [meanNetworkDegree_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Every vertex in-degree is nonnegative for a `0-1` adjacency matrix. -/
theorem inDegree_nonneg_of_isZeroOneAdjacency {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsZeroOneAdjacency A) (i : Fin N) : 0 ≤ inDegree A i :=
  Finset.sum_nonneg fun j _ => hA.entry_nonneg i j

/-- Every vertex out-degree is nonnegative for a `0-1` adjacency matrix. -/
theorem outDegree_nonneg_of_isZeroOneAdjacency {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsZeroOneAdjacency A) (j : Fin N) : 0 ≤ outDegree A j :=
  Finset.sum_nonneg fun i _ => hA.entry_nonneg i j

/-- The mean network degree is nonnegative for a `0-1` adjacency matrix. -/
theorem meanNetworkDegree_nonneg_of_isZeroOneAdjacency {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsZeroOneAdjacency A) : 0 ≤ meanNetworkDegree A :=
  div_nonneg (Finset.sum_nonneg fun i _ => inDegree_nonneg_of_isZeroOneAdjacency hA i)
    (Nat.cast_nonneg N)

/-- For an undirected symmetric adjacency matrix, in-degree and out-degree coincide. -/
theorem inDegree_eq_outDegree_of_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : A.IsSymm) (i : Fin N) : inDegree A i = outDegree A i := by
  simp only [inDegree_apply, outDegree_apply]
  exact Finset.sum_congr rfl fun j _ => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm j) i

/-- Conservation of total diffusive current: on any symmetric network, the sum of pairwise
differences `A i j * (V j - V i)` vanishes identically. -/
theorem sum_diffusive_coupling_eq_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : A.IsSymm) (V : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i)) = 0 := by
  have hswap : (∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i)) =
      -(∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show A j i = A i j by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm i) j]
    ring
  linarith

/-- Undirected diffusive quadratic energy identity: on any symmetric network, testing the
diffusive coupling against `V` yields `-(1 / 2)` times the weighted Dirichlet energy. -/
theorem sum_diffusive_quadratic_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : A.IsSymm) (V : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i) * V i) =
      -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i) ^ 2 := by
  have hswap : (∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i) * V i) =
      ∑ i : Fin N, ∑ j : Fin N, -(A i j * (V j - V i) * V j) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show A j i = A i j by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm i) j]
    ring
  have htwice : 2 * (∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i) * V i) =
      -(∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i) ^ 2) := by
    calc 2 * (∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i) * V i)
        = (∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i) * V i) +
            (∑ i : Fin N, ∑ j : Fin N, -(A i j * (V j - V i) * V j)) := by linarith [hswap]
      _ = ∑ i : Fin N, ∑ j : Fin N,
            (A i j * (V j - V i) * V i + -(A i j * (V j - V i) * V j)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib.symm
      _ = -(∑ i : Fin N, ∑ j : Fin N, A i j * (V j - V i) ^ 2) := by
          simp_rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-! ## Section 2: Uniform and Shifted Beta Degree Distributions -/

private theorem integral_ite_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ x : ℝ, if a ≤ x ∧ x ≤ b then g x else 0) = ∫ x in a..b, g x := by
  have heq : (fun x : ℝ => if a ≤ x ∧ x ≤ b then g x else 0) = (Icc a b).indicator g := by
    ext x; simp [Set.indicator, Set.mem_Icc]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private theorem integrable_ite_Icc_of_continuousOn {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    Integrable (fun x : ℝ => if a ≤ x ∧ x ≤ b then g x else 0) := by
  have heq : (fun x : ℝ => if a ≤ x ∧ x ≤ b then g x else 0) = (Icc a b).indicator g := by
    ext x; simp [Set.indicator, Set.mem_Icc]
  rw [heq, integrable_indicator_iff measurableSet_Icc]; exact hg.integrableOn_Icc

/-- Continuous uniform degree probability density on `[mk - σ, mk + σ]` with half-width `σ`. -/
noncomputable def uniformDegreePdf (mk σ k : ℝ) : ℝ :=
  if mk - σ ≤ k ∧ k ≤ mk + σ then 1 / (2 * σ) else 0
theorem uniformDegreePdf_def (mk σ k : ℝ) :
    uniformDegreePdf mk σ k = if mk - σ ≤ k ∧ k ≤ mk + σ then 1 / (2 * σ) else 0 := by rfl

@[simp] theorem uniformDegreePdf_of_mem {mk σ k : ℝ} (hk : k ∈ Icc (mk - σ) (mk + σ)) :
    uniformDegreePdf mk σ k = 1 / (2 * σ) := by
  rw [uniformDegreePdf_def, ite_eq_left_iff]; exact fun hnot => False.elim (hnot hk)

@[simp] theorem uniformDegreePdf_of_not_mem {mk σ k : ℝ} (hk : k ∉ Icc (mk - σ) (mk + σ)) :
    uniformDegreePdf mk σ k = 0 := by
  rw [uniformDegreePdf_def, ite_eq_right_iff]; exact fun hmem => False.elim (hk hmem)

/-- Nonnegativity of `uniformDegreePdf mk σ` for `0 < σ`. -/
theorem uniformDegreePdf_nonneg {mk σ : ℝ} (hσ : 0 < σ) (k : ℝ) :
    0 ≤ uniformDegreePdf mk σ k := by
  rw [uniformDegreePdf_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Symmetry of `uniformDegreePdf mk σ` under reflection `k ↦ 2 * mk - k` around `mk`. -/
theorem uniformDegreePdf_reflect (mk σ k : ℝ) :
    uniformDegreePdf mk σ (2 * mk - k) = uniformDegreePdf mk σ k := by
  rw [uniformDegreePdf_def, uniformDegreePdf_def]
  have hiff : (mk - σ ≤ 2 * mk - k ∧ 2 * mk - k ≤ mk + σ) ↔ (mk - σ ≤ k ∧ k ≤ mk + σ) := by
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [hiff]

/-- Integrability of `uniformDegreePdf mk σ` over `ℝ`. -/
theorem integrable_uniformDegreePdf (mk σ : ℝ) : Integrable (uniformDegreePdf mk σ) :=
  integrable_ite_Icc_of_continuousOn continuousOn_const

/-- Integrability of `k ↦ k * uniformDegreePdf mk σ k` over `ℝ`. -/
theorem integrable_mul_uniformDegreePdf (mk σ : ℝ) :
    Integrable (fun k : ℝ => k * uniformDegreePdf mk σ k) := by
  have heq : (fun k : ℝ => k * uniformDegreePdf mk σ k) =
      fun k : ℝ => if mk - σ ≤ k ∧ k ≤ mk + σ then k * (1 / (2 * σ)) else 0 := by
    ext k; rw [uniformDegreePdf_def]; split_ifs <;> ring
  rw [heq]; exact integrable_ite_Icc_of_continuousOn (by fun_prop)

/-- Integrability of `k ↦ (k - mk) ^ 2 * uniformDegreePdf mk σ k` over `ℝ`. -/
theorem integrable_sq_sub_mul_uniformDegreePdf (mk σ : ℝ) :
    Integrable (fun k : ℝ => (k - mk) ^ 2 * uniformDegreePdf mk σ k) := by
  have heq : (fun k : ℝ => (k - mk) ^ 2 * uniformDegreePdf mk σ k) =
      fun k : ℝ => if mk - σ ≤ k ∧ k ≤ mk + σ then (k - mk) ^ 2 * (1 / (2 * σ)) else 0 := by
    ext k; rw [uniformDegreePdf_def]; split_ifs <;> ring
  rw [heq]; exact integrable_ite_Icc_of_continuousOn (by fun_prop)

/-- Unit normalization of `uniformDegreePdf mk σ` for `0 < σ`. -/
theorem integral_uniformDegreePdf {mk σ : ℝ} (hσ : 0 < σ) :
    (∫ k : ℝ, uniformDegreePdf mk σ k) = 1 := by
  rw [show uniformDegreePdf mk σ = fun k => if mk - σ ≤ k ∧ k ≤ mk + σ then 1 / (2 * σ) else 0
    from funext (uniformDegreePdf_def mk σ),
    integral_ite_Icc_eq_intervalIntegral (by linarith) _,
    intervalIntegral.integral_const, smul_eq_mul]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp; ring

/-- Exact mean `mk` of `uniformDegreePdf mk σ` for `0 < σ`. -/
theorem integral_mul_uniformDegreePdf {mk σ : ℝ} (hσ : 0 < σ) :
    (∫ k : ℝ, k * uniformDegreePdf mk σ k) = mk := by
  have heq : (fun k : ℝ => k * uniformDegreePdf mk σ k) =
      fun k : ℝ => if mk - σ ≤ k ∧ k ≤ mk + σ then k * (1 / (2 * σ)) else 0 := by
    ext k; rw [uniformDegreePdf_def]; split_ifs <;> ring
  rw [heq, integral_ite_Icc_eq_intervalIntegral (by linarith) _]
  have hderiv : ∀ x ∈ uIcc (mk - σ) (mk + σ),
      HasDerivAt (fun x : ℝ => x ^ 2 / (4 * σ)) (x * (1 / (2 * σ))) x := by
    intro x _; convert ((hasDerivAt_pow 2 x).div_const (4 * σ)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun x : ℝ => x * (1 / (2 * σ)))).intervalIntegrable _ _)]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp; ring

/-- Exact variance `σ ^ 2 / 3` of `uniformDegreePdf mk σ` for `0 < σ`. -/
theorem integral_sq_sub_mul_uniformDegreePdf {mk σ : ℝ} (hσ : 0 < σ) :
    (∫ k : ℝ, (k - mk) ^ 2 * uniformDegreePdf mk σ k) = σ ^ 2 / 3 := by
  have heq : (fun k : ℝ => (k - mk) ^ 2 * uniformDegreePdf mk σ k) =
      fun k : ℝ => if mk - σ ≤ k ∧ k ≤ mk + σ then (k - mk) ^ 2 * (1 / (2 * σ)) else 0 := by
    ext k; rw [uniformDegreePdf_def]; split_ifs <;> ring
  rw [heq, integral_ite_Icc_eq_intervalIntegral (by linarith) _]
  have hderiv : ∀ x ∈ uIcc (mk - σ) (mk + σ),
      HasDerivAt (fun x : ℝ => (x - mk) ^ 3 / (6 * σ)) ((x - mk) ^ 2 * (1 / (2 * σ))) x := by
    intro x _
    have hsub : HasDerivAt (fun x : ℝ => x - mk) 1 x := (hasDerivAt_id x).sub_const mk
    convert ((hsub.pow 3).div_const (6 * σ)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun x : ℝ => (x - mk) ^ 2 * (1 / (2 * σ)))).intervalIntegrable _ _)]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp; ring

/-- Broadening the uniform half-width `σ` strictly increases the degree variance. -/
theorem uniformDegreePdf_variance_strictMono (mk : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (h12 : σ₁ < σ₂) :
    (∫ k : ℝ, (k - mk) ^ 2 * uniformDegreePdf mk σ₁ k) <
      ∫ k : ℝ, (k - mk) ^ 2 * uniformDegreePdf mk σ₂ k := by
  rw [integral_sq_sub_mul_uniformDegreePdf hσ₁,
    integral_sq_sub_mul_uniformDegreePdf (hσ₁.trans h12)]
  nlinarith

/-- Midpoint quadrature degree node `m` in an `M`-point uniform discretization of
`[mk - σ, mk + σ]`. -/
noncomputable def midpointDegreeNode (mk σ : ℝ) (M : ℕ) (m : Fin M) : ℝ :=
  (mk - σ) + 2 * σ * ((m.1 : ℝ) + 1 / 2) / (M : ℝ)
theorem midpointDegreeNode_def (mk σ : ℝ) (M : ℕ) (m : Fin M) :
    midpointDegreeNode mk σ M m = (mk - σ) + 2 * σ * ((m.1 : ℝ) + 1 / 2) / (M : ℝ) := by rfl
@[simp] theorem midpointDegreeNode_apply (mk σ : ℝ) (M : ℕ) (m : Fin M) :
    midpointDegreeNode mk σ M m = (mk - σ) + 2 * σ * ((m.1 : ℝ) + 1 / 2) / (M : ℝ) := by rfl

/-- Uniform quadrature weight `1 / M` attached to each node of the `M`-point midpoint grid. -/
noncomputable def midpointDegreeWeight (M : ℕ) (_ : Fin M) : ℝ := 1 / (M : ℝ)
theorem midpointDegreeWeight_def (M : ℕ) (m : Fin M) :
    midpointDegreeWeight M m = 1 / (M : ℝ) := by rfl
@[simp] theorem midpointDegreeWeight_apply (M : ℕ) (m : Fin M) :
    midpointDegreeWeight M m = 1 / (M : ℝ) := by rfl

/-- The `M`-point midpoint degree weights sum to `1` for `0 < M`. -/
theorem sum_midpointDegreeWeight {M : ℕ} (hM : 0 < M) :
    (∑ m : Fin M, midpointDegreeWeight M m) = 1 := by
  simp [midpointDegreeWeight_apply, Nat.cast_ne_zero.mpr hM.ne']

/-- Every `M`-point midpoint degree node lies strictly inside `(mk - σ, mk + σ)` for `0 < σ`. -/
theorem midpointDegreeNode_mem_Ioo {mk σ : ℝ} (hσ : 0 < σ) {M : ℕ} (m : Fin M) :
    midpointDegreeNode mk σ M m ∈ Ioo (mk - σ) (mk + σ) := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt m.2)
  have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
  have hm1 : (m.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
  rw [midpointDegreeNode_apply, Set.mem_Ioo]
  refine ⟨by linarith [show 0 < 2 * σ * ((m.1 : ℝ) + 1 / 2) / (M : ℝ) by positivity], ?_⟩
  have hlt : 2 * σ * ((m.1 : ℝ) + 1 / 2) / (M : ℝ) < 2 * σ := by rw [div_lt_iff₀ hM]; nlinarith
  linarith

private theorem sum_fin_val_add_half (M : ℕ) :
    (∑ m : Fin M, ((m.1 : ℝ) + 1 / 2)) = (M : ℝ) ^ 2 / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]; ring

/-- The `M`-point midpoint discretization has exact discrete mean `mk` for every `0 < M`. -/
theorem sum_midpointDegreeWeight_mul_node (mk σ : ℝ) {M : ℕ} (hM : 0 < M) :
    (∑ m : Fin M, midpointDegreeWeight M m * midpointDegreeNode mk σ M m) = mk := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsplit : (∑ m : Fin M, midpointDegreeWeight M m * midpointDegreeNode mk σ M m) =
      (mk - σ) * (∑ m : Fin M, (1 / (M : ℝ))) +
        (2 * σ / ((M : ℝ) ^ 2)) * ∑ m : Fin M, ((m.1 : ℝ) + 1 / 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      simp only [midpointDegreeWeight_apply, midpointDegreeNode_apply]; ring
  rw [hsplit, sum_fin_val_add_half]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring

/-- Specialization to the paper's `100`-point midpoint discretization of `[100 - σ, 100 + σ]`. -/
theorem sum_midpointDegree_100 (σ : ℝ) :
    (∑ m : Fin 100, midpointDegreeWeight 100 m * midpointDegreeNode 100 σ 100 m) = 100 :=
  sum_midpointDegreeWeight_mul_node 100 σ (by decide)

/-- Raw symmetric Beta integral `∫ x in 0..1, x ^ (α - 1) * (1 - x) ^ (α - 1)`. -/
noncomputable def betaRawIntegral (α : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (α - 1)
theorem betaRawIntegral_def (α : ℝ) :
    betaRawIntegral α = ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (α - 1) := by rfl

/-- Normalization constant `C = 1 / (100 * betaRawIntegral α)` for the shifted Beta density. -/
noncomputable def betaNormConst (α : ℝ) : ℝ := 1 / (100 * betaRawIntegral α)
theorem betaNormConst_def (α : ℝ) : betaNormConst α = 1 / (100 * betaRawIntegral α) := by rfl

/-- Shifted symmetric Beta degree probability density supported on `[50, 150]` with shape `α`. -/
noncomputable def betaDegreePdf (α k : ℝ) : ℝ :=
  if 0 ≤ (k - 50) / 100 ∧ (k - 50) / 100 ≤ 1 then
    betaNormConst α * ((k - 50) / 100) ^ (α - 1) * (1 - (k - 50) / 100) ^ (α - 1)
  else 0
theorem betaDegreePdf_def (α k : ℝ) :
    betaDegreePdf α k =
      if 0 ≤ (k - 50) / 100 ∧ (k - 50) / 100 ≤ 1 then
        betaNormConst α * ((k - 50) / 100) ^ (α - 1) * (1 - (k - 50) / 100) ^ (α - 1)
      else 0 := by rfl

@[simp] theorem betaDegreePdf_of_mem (α : ℝ) {k : ℝ} (hk : k ∈ Icc (50 : ℝ) 150) :
    betaDegreePdf α k =
      betaNormConst α * ((k - 50) / 100) ^ (α - 1) * (1 - (k - 50) / 100) ^ (α - 1) := by
  have hcond : 0 ≤ (k - 50) / 100 ∧ (k - 50) / 100 ≤ 1 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  rw [betaDegreePdf_def, ite_eq_left_iff]; exact fun hnot => False.elim (hnot hcond)

@[simp] theorem betaDegreePdf_of_not_mem (α : ℝ) {k : ℝ} (hk : k ∉ Icc (50 : ℝ) 150) :
    betaDegreePdf α k = 0 := by
  have hnot : ¬ (0 ≤ (k - 50) / 100 ∧ (k - 50) / 100 ≤ 1) :=
    fun ⟨h1, h2⟩ => hk ⟨by linarith, by linarith⟩
  rw [betaDegreePdf_def, ite_eq_right_iff]; exact fun hcond => False.elim (hnot hcond)

private theorem continuous_betaKernel {α : ℝ} (hα : 1 < α) :
    Continuous (fun x : ℝ => x ^ (α - 1) * (1 - x) ^ (α - 1)) := by
  have h0 : 0 ≤ α - 1 := by linarith
  exact (Real.continuous_rpow_const h0).mul
    ((Real.continuous_rpow_const h0).comp (by fun_prop : Continuous fun x : ℝ => 1 - x))

/-- Strict positivity of `betaRawIntegral α` for `1 < α`. -/
theorem betaRawIntegral_pos {α : ℝ} (hα : 1 < α) : 0 < betaRawIntegral α := by
  rw [betaRawIntegral_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_betaKernel hα).intervalIntegrable 0 1) (fun x ⟨hx0, hx1⟩ => ?_) zero_lt_one
  exact mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx1) _)

/-- Strict positivity of `betaNormConst α` for `1 < α`. -/
theorem betaNormConst_pos {α : ℝ} (hα : 1 < α) : 0 < betaNormConst α := by
  rw [betaNormConst_def]; have h := betaRawIntegral_pos hα; positivity

/-- Nonnegativity of `betaDegreePdf α k` for `1 < α`. -/
theorem betaDegreePdf_nonneg {α : ℝ} (hα : 1 < α) (k : ℝ) : 0 ≤ betaDegreePdf α k := by
  rw [betaDegreePdf_def]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (betaNormConst_pos hα).le (Real.rpow_nonneg h.1 _))
      (Real.rpow_nonneg (sub_nonneg.mpr h.2) _)
  · exact le_rfl

/-- Strict positivity of `betaDegreePdf α k` on `(50, 150)` for `1 < α`. -/
theorem betaDegreePdf_pos_of_mem_Ioo {α : ℝ} (hα : 1 < α) {k : ℝ} (hk : k ∈ Ioo (50 : ℝ) 150) :
    0 < betaDegreePdf α k := by
  rw [betaDegreePdf_of_mem α ⟨hk.1.le, hk.2.le⟩]
  exact mul_pos (mul_pos (betaNormConst_pos hα) (Real.rpow_pos_of_pos (by linarith [hk.1]) _))
    (Real.rpow_pos_of_pos (by linarith [hk.2]) _)

/-- Reflection symmetry of `betaDegreePdf α` around the mean `100`. -/
theorem betaDegreePdf_symm (α k : ℝ) : betaDegreePdf α (200 - k) = betaDegreePdf α k := by
  rw [betaDegreePdf_def, betaDegreePdf_def, show (200 - k - 50) / 100 = 1 - (k - 50) / 100 by ring,
    show 1 - (1 - (k - 50) / 100) = (k - 50) / 100 by ring]
  have hiff : (0 ≤ 1 - (k - 50) / 100 ∧ 1 - (k - 50) / 100 ≤ 1) ↔
      (0 ≤ (k - 50) / 100 ∧ (k - 50) / 100 ≤ 1) := by
    constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [hiff]
  split_ifs
  · ring
  · rfl

private theorem betaDegreePdf_eq_ite_Icc (α : ℝ) :
    betaDegreePdf α = fun k : ℝ =>
      if 50 ≤ k ∧ k ≤ 150 then
        betaNormConst α * ((k - 50) / 100) ^ (α - 1) * (1 - (k - 50) / 100) ^ (α - 1)
      else 0 := by
  ext k; rw [betaDegreePdf_def]
  have hiff : (0 ≤ (k - 50) / 100 ∧ (k - 50) / 100 ≤ 1) ↔ (50 ≤ k ∧ k ≤ 150) := by
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [hiff]

private theorem continuous_betaShifted {α : ℝ} (hα : 1 < α) :
    Continuous (fun k : ℝ =>
      betaNormConst α * ((k - 50) / 100) ^ (α - 1) * (1 - (k - 50) / 100) ^ (α - 1)) := by
  have h0 : 0 ≤ α - 1 := by linarith
  exact (continuous_const.mul ((Real.continuous_rpow_const h0).comp
    (by fun_prop : Continuous fun k : ℝ => (k - 50) / 100))).mul
    ((Real.continuous_rpow_const h0).comp
      (by fun_prop : Continuous fun k : ℝ => 1 - (k - 50) / 100))

/-- Integrability of `betaDegreePdf α` over `ℝ` for `1 < α`. -/
theorem integrable_betaDegreePdf {α : ℝ} (hα : 1 < α) : Integrable (betaDegreePdf α) := by
  rw [betaDegreePdf_eq_ite_Icc]
  exact integrable_ite_Icc_of_continuousOn (continuous_betaShifted hα).continuousOn

/-- Integrability of `k ↦ k * betaDegreePdf α k` over `ℝ` for `1 < α`. -/
theorem integrable_mul_betaDegreePdf {α : ℝ} (hα : 1 < α) :
    Integrable (fun k : ℝ => k * betaDegreePdf α k) := by
  have hc := continuous_betaShifted hα
  have heq : (fun k : ℝ => k * betaDegreePdf α k) = fun k : ℝ =>
      if 50 ≤ k ∧ k ≤ 150 then
        k * (betaNormConst α * ((k - 50) / 100) ^ (α - 1) * (1 - (k - 50) / 100) ^ (α - 1))
      else 0 := by ext k; rw [congr_fun (betaDegreePdf_eq_ite_Icc α) k]; split_ifs <;> ring
  rw [heq]
  exact integrable_ite_Icc_of_continuousOn
    (by fun_prop : Continuous fun k : ℝ =>
      k * (betaNormConst α * ((k - 50) / 100) ^ (α - 1) *
        (1 - (k - 50) / 100) ^ (α - 1))).continuousOn

/-- Integrability of `k ↦ (k - 100) ^ 2 * betaDegreePdf α k` over `ℝ` for `1 < α`. -/
theorem integrable_sq_sub_mul_betaDegreePdf {α : ℝ} (hα : 1 < α) :
    Integrable (fun k : ℝ => (k - 100) ^ 2 * betaDegreePdf α k) := by
  have hc := continuous_betaShifted hα
  have heq : (fun k : ℝ => (k - 100) ^ 2 * betaDegreePdf α k) = fun k : ℝ =>
      if 50 ≤ k ∧ k ≤ 150 then
        (k - 100) ^ 2 *
          (betaNormConst α * ((k - 50) / 100) ^ (α - 1) * (1 - (k - 50) / 100) ^ (α - 1))
      else 0 := by ext k; rw [congr_fun (betaDegreePdf_eq_ite_Icc α) k]; split_ifs <;> ring
  rw [heq]
  exact integrable_ite_Icc_of_continuousOn
    (by fun_prop : Continuous fun k : ℝ =>
      (k - 100) ^ 2 * (betaNormConst α * ((k - 50) / 100) ^ (α - 1) *
        (1 - (k - 50) / 100) ^ (α - 1))).continuousOn

private theorem integral_mul_betaDegreePdf_eq (α : ℝ) (g : ℝ → ℝ) :
    (∫ k : ℝ, g k * betaDegreePdf α k) =
      100 * betaNormConst α *
        ∫ x in (0 : ℝ)..1, g (100 * x + 50) * (x ^ (α - 1) * (1 - x) ^ (α - 1)) := by
  have heq : (fun k : ℝ => g k * betaDegreePdf α k) = fun k : ℝ =>
      if 50 ≤ k ∧ k ≤ 150 then
        g k * (betaNormConst α * ((k - 50) / 100) ^ (α - 1) * (1 - (k - 50) / 100) ^ (α - 1))
      else 0 := by ext k; rw [congr_fun (betaDegreePdf_eq_ite_Icc α) k]; split_ifs <;> ring
  rw [heq, integral_ite_Icc_eq_intervalIntegral (by norm_num : (50 : ℝ) ≤ 150) _]
  let F : ℝ → ℝ := fun u => g (100 * u + 50) * (u ^ (α - 1) * (1 - u) ^ (α - 1))
  have hsub := intervalIntegral.integral_comp_mul_add F (c := (1 / 100 : ℝ))
    (by norm_num : (1 / 100 : ℝ) ≠ 0) (-1 / 2) (a := 50) (b := 150)
  rw [show (1 / 100 : ℝ) * 50 + (-1 / 2) = 0 by norm_num,
    show (1 / 100 : ℝ) * 150 + (-1 / 2) = 1 by norm_num] at hsub
  have hcongr : (∫ k in (50 : ℝ)..150,
        g k * (betaNormConst α * ((k - 50) / 100) ^ (α - 1) * (1 - (k - 50) / 100) ^ (α - 1))) =
      betaNormConst α * ∫ x in (50 : ℝ)..150, F ((1 / 100 : ℝ) * x + (-1 / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k _ => ?_
    dsimp only [F]
    rw [show 100 * ((1 / 100 : ℝ) * k + (-1 / 2)) + 50 = k by ring,
      show (1 / 100 : ℝ) * k + (-1 / 2) = (k - 50) / 100 by ring]; ring
  rw [hcongr, hsub, smul_eq_mul]; ring

/-- Unit normalization `∫ k, betaDegreePdf α k = 1` for `1 < α`. -/
theorem integral_betaDegreePdf {α : ℝ} (hα : 1 < α) : (∫ k : ℝ, betaDegreePdf α k) = 1 := by
  have h1 := integral_mul_betaDegreePdf_eq α (fun _ => 1)
  simp only [one_mul] at h1
  rw [h1, ← betaRawIntegral_def, betaNormConst_def]
  have hpos := (betaRawIntegral_pos hα).ne'; field_simp

private theorem betaFirstCenteredMoment_eq_zero (α : ℝ) :
    (∫ x in (0 : ℝ)..1, (x - 1 / 2) * (x ^ (α - 1) * (1 - x) ^ (α - 1))) = 0 := by
  let h : ℝ → ℝ := fun x => (x - 1 / 2) * (x ^ (α - 1) * (1 - x) ^ (α - 1))
  have hcomp := intervalIntegral.integral_comp_sub_left h (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  rw [sub_zero, sub_self] at hcomp
  have hneg : (∫ x in (0 : ℝ)..1, h (1 - x)) = -(∫ x in (0 : ℝ)..1, h x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [h]; rw [show 1 - (1 - x) = x by ring]; ring
  have hzero : (∫ x in (0 : ℝ)..1, h x) = 0 := by linarith
  exact hzero

/-- Exact mean `∫ k, k * betaDegreePdf α k = 100` for `1 < α`. -/
theorem integral_mul_betaDegreePdf {α : ℝ} (hα : 1 < α) :
    (∫ k : ℝ, k * betaDegreePdf α k) = 100 := by
  rw [integral_mul_betaDegreePdf_eq α (fun k => k)]
  have hker := continuous_betaKernel hα
  have hsplit : (∫ x in (0 : ℝ)..1, (100 * x + 50) * (x ^ (α - 1) * (1 - x) ^ (α - 1))) =
      100 * (∫ x in (0 : ℝ)..1, (x - 1 / 2) * (x ^ (α - 1) * (1 - x) ^ (α - 1))) +
        100 * betaRawIntegral α := by
    have hi1 : IntervalIntegrable
        (fun x : ℝ => 100 * ((x - 1 / 2) * (x ^ (α - 1) * (1 - x) ^ (α - 1)))) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ =>
        100 * ((x - 1 / 2) * (x ^ (α - 1) * (1 - x) ^ (α - 1)))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun x : ℝ => 100 * (x ^ (α - 1) * (1 - x) ^ (α - 1))) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ =>
        100 * (x ^ (α - 1) * (1 - x) ^ (α - 1))).intervalIntegrable 0 1
    rw [betaRawIntegral_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [hsplit, betaFirstCenteredMoment_eq_zero α, mul_zero, zero_add, betaNormConst_def]
  have hpos := (betaRawIntegral_pos hα).ne'; field_simp

private theorem betaSecondCenteredMoment_eq {α : ℝ} (hα : 1 < α) :
    (∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2 * (x ^ (α - 1) * (1 - x) ^ (α - 1))) =
      betaRawIntegral α / (4 * (2 * α + 1)) := by
  have hα0 : 0 ≤ α := by linarith
  have hker := continuous_betaKernel hα
  have hc_xa : Continuous (fun x : ℝ => x ^ α) := Real.continuous_rpow_const hα0
  have hc_1xa : Continuous (fun x : ℝ => (1 - x) ^ α) :=
    (Real.continuous_rpow_const hα0).comp (by fun_prop : Continuous fun x : ℝ => 1 - x)
  let Φ : ℝ → ℝ := fun x => (x - 1 / 2) * x ^ α * (1 - x) ^ α
  let φ' : ℝ → ℝ := fun x =>
    x ^ α * (1 - x) ^ α - 2 * α * ((x - 1 / 2) ^ 2 * (x ^ (α - 1) * (1 - x) ^ (α - 1)))
  have hΦ_cont : Continuous Φ := by dsimp only [Φ]; fun_prop
  have hφ'_cont : Continuous φ' := by dsimp only [φ']; fun_prop
  have hΦ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (φ' x) x := by
    intro x ⟨hx0, hx1⟩
    have hd1 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    have hd2 : HasDerivAt (fun x : ℝ => x ^ α) (α * x ^ (α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have hd3 := (Real.hasDerivAt_rpow_const (p := α) (Or.inl (sub_pos.mpr hx1).ne')).comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
    have hprod := (hd1.mul hd2).mul hd3
    have hEq : ((1 * x ^ α + (x - 1 / 2) * (α * x ^ (α - 1))) * (1 - x) ^ α +
        (x - 1 / 2) * x ^ α * (α * (1 - x) ^ (α - 1) * (0 - 1))) = φ' x := by
      dsimp only [φ']
      have hx_pow : x ^ α = x * x ^ (α - 1) := by
        conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hx0, Real.rpow_one]
      have h1x_pow : (1 - x) ^ α = (1 - x) * (1 - x) ^ (α - 1) := by
        conv_lhs =>
          rw [show α = 1 + (α - 1) by ring, Real.rpow_add (sub_pos.mpr hx1), Real.rpow_one]
      rw [hx_pow, h1x_pow]; ring
    exact hEq ▸ hprod
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hΦ_cont.continuousOn hΦ_deriv (hφ'_cont.intervalIntegrable 0 1)
  rw [show Φ 1 = 0 by simp [Φ, Real.zero_rpow (by linarith : α ≠ 0)],
    show Φ 0 = 0 by simp [Φ, Real.zero_rpow (by linarith : α ≠ 0)], sub_self] at hftc
  have hiA : IntervalIntegrable (fun x : ℝ => x ^ α * (1 - x) ^ α) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => x ^ α * (1 - x) ^ α).intervalIntegrable 0 1
  have hiB : IntervalIntegrable
      (fun x : ℝ => (x - 1 / 2) ^ 2 * (x ^ (α - 1) * (1 - x) ^ (α - 1))) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ =>
      (x - 1 / 2) ^ 2 * (x ^ (α - 1) * (1 - x) ^ (α - 1))).intervalIntegrable 0 1
  have hsplit1 : (∫ x in (0 : ℝ)..1, φ' x) =
      (∫ x in (0 : ℝ)..1, x ^ α * (1 - x) ^ α) -
        2 * α * ∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2 * (x ^ (α - 1) * (1 - x) ^ (α - 1)) := by
    dsimp only [φ']
    rw [intervalIntegral.integral_sub hiA (hiB.const_mul (2 * α)),
      intervalIntegral.integral_const_mul]
  have hker_rel : (∫ x in (0 : ℝ)..1, x ^ α * (1 - x) ^ α) =
      (1 / 4 : ℝ) * betaRawIntegral α -
        ∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2 * (x ^ (α - 1) * (1 - x) ^ (α - 1)) := by
    have hiRaw : IntervalIntegrable
        (fun x : ℝ => x ^ (α - 1) * (1 - x) ^ (α - 1)) volume 0 1 := hker.intervalIntegrable 0 1
    rw [betaRawIntegral_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hiRaw.const_mul (1 / 4)) hiB]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x ⟨hx0, hx1⟩ => ?_
    have hx_pow : x ^ α = x * x ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hx0, Real.rpow_one]
    have h1x_pow : (1 - x) ^ α = (1 - x) * (1 - x) ^ (α - 1) := by
      conv_lhs =>
        rw [show α = 1 + (α - 1) by ring, Real.rpow_add (sub_pos.mpr hx1), Real.rpow_one]
    rw [hx_pow, h1x_pow]; ring
  rw [hsplit1, hker_rel] at hftc
  rw [eq_div_iff (by linarith : (4 * (2 * α + 1) : ℝ) ≠ 0)]; linarith

/-- Exact variance `2500 / (2 * α + 1)` of the shifted symmetric Beta degree distribution on
`[50, 150]` for `1 < α`. -/
theorem integral_sq_sub_mul_betaDegreePdf {α : ℝ} (hα : 1 < α) :
    (∫ k : ℝ, (k - 100) ^ 2 * betaDegreePdf α k) = 2500 / (2 * α + 1) := by
  rw [integral_mul_betaDegreePdf_eq α (fun k => (k - 100) ^ 2)]
  have hcongr : (∫ x in (0 : ℝ)..1,
        (100 * x + 50 - 100) ^ 2 * (x ^ (α - 1) * (1 - x) ^ (α - 1))) =
      10000 * ∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2 * (x ^ (α - 1) * (1 - x) ^ (α - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [hcongr, betaSecondCenteredMoment_eq hα, betaNormConst_def]
  have hraw : betaRawIntegral α ≠ 0 := (betaRawIntegral_pos hα).ne'
  have hden : 2 * α + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Increasing `α` strictly narrows the shifted Beta degree distribution on `(1, ∞)`. -/
theorem betaDegreePdf_variance_strictAnti {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (h12 : α₁ < α₂) :
    (∫ k : ℝ, (k - 100) ^ 2 * betaDegreePdf α₂ k) <
      ∫ k : ℝ, (k - 100) ^ 2 * betaDegreePdf α₁ k := by
  rw [integral_sq_sub_mul_betaDegreePdf (hα₁.trans h12), integral_sq_sub_mul_betaDegreePdf hα₁]
  exact div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2500) (by linarith) (by linarith)

/-- Benchmark evaluation of the shifted Beta degree variances at `α = 3` and `α = 20`. -/
theorem betaDegreePdf_variance_benchmark_3_20 :
    (∫ k : ℝ, (k - 100) ^ 2 * betaDegreePdf 20 k) = 2500 / 41 ∧
      (∫ k : ℝ, (k - 100) ^ 2 * betaDegreePdf 3 k) = 2500 / 7 ∧
      (∫ k : ℝ, (k - 100) ^ 2 * betaDegreePdf 20 k) <
        ∫ k : ℝ, (k - 100) ^ 2 * betaDegreePdf 3 k := by
  refine ⟨?_, ?_, betaDegreePdf_variance_strictAnti (by norm_num) (by norm_num)⟩
  · rw [integral_sq_sub_mul_betaDegreePdf (by norm_num : (1 : ℝ) < 20)]; norm_num
  · rw [integral_sq_sub_mul_betaDegreePdf (by norm_num : (1 : ℝ) < 3)]; norm_num

/-! ## Section 3: Morris-Lecar Biophysical Parameters and Smooth Gating Kinetics -/

/-- Calcium half-activation voltage `V₁ = -1.2` mV. -/
noncomputable def mlV1 : ℝ := -6 / 5
/-- Calcium activation slope scale `V₂ = 18` mV. -/
noncomputable def mlV2 : ℝ := 18
/-- Potassium recovery half-activation voltage `V₃ = 12` mV. -/
noncomputable def mlV3 : ℝ := 12
/-- Potassium recovery slope scale `V₄ = 17.4` mV. -/
noncomputable def mlV4 : ℝ := 87 / 5
/-- Recovery rate constant `λ₀ = 1 / 15` ms⁻¹. -/
noncomputable def mlLambda0 : ℝ := 1 / 15
/-- Leak maximal conductance `g_L = 2` mS/cm². -/
noncomputable def mlGL : ℝ := 2
/-- Potassium maximal conductance `g_K = 8` mS/cm². -/
noncomputable def mlGK : ℝ := 8
/-- Calcium maximal conductance `g_{Ca} = 4` mS/cm². -/
noncomputable def mlGCa : ℝ := 4
/-- Leak reversal potential `V_L = -60` mV. -/
noncomputable def mlVL : ℝ := -60
/-- Calcium reversal potential `V_{Ca} = 120` mV. -/
noncomputable def mlVCa : ℝ := 120
/-- Potassium reversal potential `V_K = -80` mV. -/
noncomputable def mlVK : ℝ := -80
/-- Membrane capacitance `C = 20` μF/cm². -/
noncomputable def mlCap : ℝ := 20

theorem mlV1_def : mlV1 = -6 / 5 := by rfl
theorem mlV2_def : mlV2 = 18 := by rfl
theorem mlV3_def : mlV3 = 12 := by rfl
theorem mlV4_def : mlV4 = 87 / 5 := by rfl
theorem mlLambda0_def : mlLambda0 = 1 / 15 := by rfl
theorem mlGL_def : mlGL = 2 := by rfl
theorem mlGK_def : mlGK = 8 := by rfl
theorem mlGCa_def : mlGCa = 4 := by rfl
theorem mlVL_def : mlVL = -60 := by rfl
theorem mlVCa_def : mlVCa = 120 := by rfl
theorem mlVK_def : mlVK = -80 := by rfl
theorem mlCap_def : mlCap = 20 := by rfl

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun y : ℝ => Real.sinh y / Real.cosh y :=
    funext fun y => Real.tanh_eq_sinh_div_cosh y
  rw [heq]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp; linarith

private theorem contDiff_tanh : ContDiff ℝ (⊤ : ℕ∞) Real.tanh := by
  have heq : Real.tanh = fun y : ℝ => Real.sinh y / Real.cosh y :=
    funext fun y => Real.tanh_eq_sinh_div_cosh y
  rw [heq]; exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

private theorem strictMono_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_tanh x).deriv]; exact div_pos one_pos (pow_pos (Real.cosh_pos x) 2)

/-- Steady-state calcium activation `m_∞(V) = (1 / 2) * (1 + tanh((V - V₁) / V₂))`. -/
noncomputable def mlMInf (V : ℝ) : ℝ := (1 / 2) * (1 + Real.tanh ((V - mlV1) / mlV2))
theorem mlMInf_def (V : ℝ) :
    mlMInf V = (1 / 2) * (1 + Real.tanh ((V - mlV1) / mlV2)) := by rfl

/-- Steady-state potassium recovery activation `w_∞(V) = (1 / 2) * (1 + tanh((V - V₃) / V₄))`. -/
noncomputable def mlWInf (V : ℝ) : ℝ := (1 / 2) * (1 + Real.tanh ((V - mlV3) / mlV4))
theorem mlWInf_def (V : ℝ) :
    mlWInf V = (1 / 2) * (1 + Real.tanh ((V - mlV3) / mlV4)) := by rfl

/-- Voltage-dependent potassium recovery time-scale factor
`τ_n(V) = 1 / cosh((V - V₃) / (2 * V₄))`. -/
noncomputable def mlTauN (V : ℝ) : ℝ := 1 / Real.cosh ((V - mlV3) / (2 * mlV4))
theorem mlTauN_def (V : ℝ) :
    mlTauN V = 1 / Real.cosh ((V - mlV3) / (2 * mlV4)) := by rfl

/-- Steady-state synaptic drive `s_∞(V) = 1 + tanh(V / 10)`. -/
noncomputable def mlSInf (V : ℝ) : ℝ := 1 + Real.tanh (V / 10)
theorem mlSInf_def (V : ℝ) : mlSInf V = 1 + Real.tanh (V / 10) := by rfl

/-- Total intrinsic ionic current `g_L(V_L - V) + g_{Ca} m_∞(V)(V_{Ca} - V) + g_K n (V_K - V)`. -/
noncomputable def mlIonicCurrent (V n : ℝ) : ℝ :=
  mlGL * (mlVL - V) + mlGCa * mlMInf V * (mlVCa - V) + mlGK * n * (mlVK - V)
theorem mlIonicCurrent_def (V n : ℝ) :
    mlIonicCurrent V n =
      mlGL * (mlVL - V) + mlGCa * mlMInf V * (mlVCa - V) + mlGK * n * (mlVK - V) := by rfl

/-- Potassium recovery gate velocity `λ₀ (w_∞(V) - n) / τ_n(V)`. -/
noncomputable def mlRecoveryRHS (V n : ℝ) : ℝ := mlLambda0 * (mlWInf V - n) / mlTauN V
theorem mlRecoveryRHS_def (V n : ℝ) :
    mlRecoveryRHS V n = mlLambda0 * (mlWInf V - n) / mlTauN V := by rfl

/-- Strict `(0, 1)` range bounds for calcium activation `mlMInf V`. -/
theorem mlMInf_bounds (V : ℝ) : 0 < mlMInf V ∧ mlMInf V < 1 := by
  rw [mlMInf_def]
  exact ⟨by linarith [Real.neg_one_lt_tanh ((V - mlV1) / mlV2)],
         by linarith [Real.tanh_lt_one ((V - mlV1) / mlV2)]⟩

/-- Derivative of `mlMInf` at voltage `V`. -/
theorem hasDerivAt_mlMInf (V : ℝ) :
    HasDerivAt mlMInf (1 / (2 * mlV2 * Real.cosh ((V - mlV1) / mlV2) ^ 2)) V := by
  have hlin : HasDerivAt (fun v : ℝ => (v - mlV1) / mlV2) (1 / mlV2) V := by
    simpa using ((hasDerivAt_id V).sub_const mlV1).div_const mlV2
  have hfull : HasDerivAt (fun v : ℝ => (1 / 2 : ℝ) * (1 + Real.tanh ((v - mlV1) / mlV2)))
      ((1 / 2 : ℝ) * (0 + 1 / Real.cosh ((V - mlV1) / mlV2) ^ 2 * (1 / mlV2))) V :=
    ((hasDerivAt_const V (1 : ℝ)).add ((hasDerivAt_tanh ((V - mlV1) / mlV2)).comp V hlin)).const_mul
      (1 / 2)
  rw [funext mlMInf_def]; convert hfull using 1; ring

/-- Smoothness (`C^∞`) of `mlMInf`. -/
theorem contDiff_mlMInf : ContDiff ℝ (⊤ : ℕ∞) mlMInf := by
  rw [funext mlMInf_def]
  exact contDiff_const.mul (contDiff_const.add
    (contDiff_tanh.comp ((contDiff_id.sub contDiff_const).div_const mlV2)))

/-- Differentiability of `mlMInf` over `ℝ`. -/
theorem differentiable_mlMInf : Differentiable ℝ mlMInf :=
  fun V => (hasDerivAt_mlMInf V).differentiableAt

/-- Strict monotonicity of `mlMInf`. -/
theorem strictMono_mlMInf : StrictMono mlMInf := fun V₁ V₂ h12 => by
  rw [mlMInf_def, mlMInf_def]
  linarith [strictMono_tanh (show (V₁ - mlV1) / mlV2 < (V₂ - mlV1) / mlV2 by
    rw [mlV2_def]; linarith)]

/-- Strict `(0, 1)` range bounds for potassium steady-state activation `mlWInf V`. -/
theorem mlWInf_bounds (V : ℝ) : 0 < mlWInf V ∧ mlWInf V < 1 := by
  rw [mlWInf_def]
  exact ⟨by linarith [Real.neg_one_lt_tanh ((V - mlV3) / mlV4)],
         by linarith [Real.tanh_lt_one ((V - mlV3) / mlV4)]⟩

/-- Derivative of `mlWInf` at voltage `V`. -/
theorem hasDerivAt_mlWInf (V : ℝ) :
    HasDerivAt mlWInf (1 / (2 * mlV4 * Real.cosh ((V - mlV3) / mlV4) ^ 2)) V := by
  have hlin : HasDerivAt (fun v : ℝ => (v - mlV3) / mlV4) (1 / mlV4) V := by
    simpa using ((hasDerivAt_id V).sub_const mlV3).div_const mlV4
  have hfull : HasDerivAt (fun v : ℝ => (1 / 2 : ℝ) * (1 + Real.tanh ((v - mlV3) / mlV4)))
      ((1 / 2 : ℝ) * (0 + 1 / Real.cosh ((V - mlV3) / mlV4) ^ 2 * (1 / mlV4))) V :=
    ((hasDerivAt_const V (1 : ℝ)).add ((hasDerivAt_tanh ((V - mlV3) / mlV4)).comp V hlin)).const_mul
      (1 / 2)
  rw [funext mlWInf_def]; convert hfull using 1; ring

/-- Smoothness (`C^∞`) of `mlWInf`. -/
theorem contDiff_mlWInf : ContDiff ℝ (⊤ : ℕ∞) mlWInf := by
  rw [funext mlWInf_def]
  exact contDiff_const.mul (contDiff_const.add
    (contDiff_tanh.comp ((contDiff_id.sub contDiff_const).div_const mlV4)))

/-- Differentiability of `mlWInf` over `ℝ`. -/
theorem differentiable_mlWInf : Differentiable ℝ mlWInf :=
  fun V => (hasDerivAt_mlWInf V).differentiableAt

/-- Strict monotonicity of `mlWInf`. -/
theorem strictMono_mlWInf : StrictMono mlWInf := fun V₁ V₂ h12 => by
  rw [mlWInf_def, mlWInf_def]
  linarith [strictMono_tanh (show (V₁ - mlV3) / mlV4 < (V₂ - mlV3) / mlV4 by
    rw [mlV4_def]; linarith)]

/-- Range bounds `0 < mlTauN V ∧ mlTauN V ≤ 1` for the recovery time-scale factor. -/
theorem mlTauN_bounds (V : ℝ) : 0 < mlTauN V ∧ mlTauN V ≤ 1 := by
  rw [mlTauN_def]
  have hcpos := Real.cosh_pos ((V - mlV3) / (2 * mlV4))
  exact ⟨div_pos one_pos hcpos, div_le_one_of_le₀ (Real.one_le_cosh _) hcpos.le⟩

/-- Smoothness (`C^∞`) of `mlTauN`. -/
theorem contDiff_mlTauN : ContDiff ℝ (⊤ : ℕ∞) mlTauN := by
  rw [funext mlTauN_def]
  exact contDiff_const.div
    (Real.contDiff_cosh.comp ((contDiff_id.sub contDiff_const).div_const (2 * mlV4)))
    fun _ => (Real.cosh_pos _).ne'

/-- Differentiability of `mlTauN` over `ℝ`. -/
theorem differentiable_mlTauN : Differentiable ℝ mlTauN :=
  contDiff_mlTauN.differentiable (by decide)

/-- Strict `(0, 2)` range bounds for steady-state synaptic activation `mlSInf V`. -/
theorem mlSInf_bounds (V : ℝ) : 0 < mlSInf V ∧ mlSInf V < 2 := by
  rw [mlSInf_def]
  exact ⟨by linarith [Real.neg_one_lt_tanh (V / 10)], by linarith [Real.tanh_lt_one (V / 10)]⟩

/-- Smoothness (`C^∞`) of `mlSInf`. -/
theorem contDiff_mlSInf : ContDiff ℝ (⊤ : ℕ∞) mlSInf := by
  rw [funext mlSInf_def]; exact contDiff_const.add (contDiff_tanh.comp (contDiff_id.div_const 10))

/-- Differentiability of `mlSInf` over `ℝ`. -/
theorem differentiable_mlSInf : Differentiable ℝ mlSInf :=
  contDiff_mlSInf.differentiable (by decide)

/-- Strict monotonicity of `mlSInf`. -/
theorem strictMono_mlSInf : StrictMono mlSInf := fun V₁ V₂ h12 => by
  rw [mlSInf_def, mlSInf_def]; linarith [strictMono_tanh (show V₁ / 10 < V₂ / 10 by linarith)]

/-! ## Section 4: Synaptic and Gap-Junction Morris-Lecar Network ODEs and Forward Invariance -/

/-- Membrane voltage RHS (before dividing by `C`) for neuron `i` under synaptic coupling. -/
noncomputable def mlSynapticVoltageRHS {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk : ℝ) (V n s : Fin N → ℝ) (i : Fin N) : ℝ :=
  mlIonicCurrent (V i) (n i) + I0 + Ihet i + (ε / mk) * ∑ j : Fin N, A i j * s j
theorem mlSynapticVoltageRHS_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk : ℝ) (V n s : Fin N → ℝ) (i : Fin N) :
    mlSynapticVoltageRHS A I0 Ihet ε mk V n s i =
      mlIonicCurrent (V i) (n i) + I0 + Ihet i + (ε / mk) * ∑ j : Fin N, A i j * s j := by rfl

/-- Full state-derivative vector `(dV_i/dt, dn_i/dt, ds_i/dt)` for synaptically coupled neuron
`i` with synaptic time constant `τ`. -/
noncomputable def mlSynapticRHS {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk τ : ℝ) (V n s : Fin N → ℝ) (i : Fin N) : ℝ × ℝ × ℝ :=
  (mlSynapticVoltageRHS A I0 Ihet ε mk V n s i / mlCap,
   mlRecoveryRHS (V i) (n i),
   (mlSInf (V i) - s i) / τ)
theorem mlSynapticRHS_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk τ : ℝ) (V n s : Fin N → ℝ) (i : Fin N) :
    mlSynapticRHS A I0 Ihet ε mk τ V n s i =
      (mlSynapticVoltageRHS A I0 Ihet ε mk V n s i / mlCap,
       mlRecoveryRHS (V i) (n i),
       (mlSInf (V i) - s i) / τ) := by rfl

/-- Trajectory solution predicate for the synaptically coupled Morris-Lecar network on
`[t₀, t₁]`. -/
def IsMLSynapticSolution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk τ : ℝ) (t₀ t₁ : ℝ)
    (V n s : Fin N → ℝ → ℝ) : Prop :=
  t₀ ≤ t₁ ∧
  (∀ i t, t ∈ Icc t₀ t₁ → ∃ v', HasDerivWithinAt (V i) v' (Icc t₀ t₁) t ∧
      mlCap * v' =
        mlSynapticVoltageRHS A I0 Ihet ε mk (fun j => V j t) (fun j => n j t) (fun j => s j t) i) ∧
  (∀ i t, t ∈ Icc t₀ t₁ → HasDerivWithinAt (n i) (mlRecoveryRHS (V i t) (n i t)) (Icc t₀ t₁) t) ∧
  (∀ i t, t ∈ Icc t₀ t₁ →
    ∃ s', HasDerivWithinAt (s i) s' (Icc t₀ t₁) t ∧ τ * s' = mlSInf (V i t) - s i t)

theorem isMLSynapticSolution_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk τ : ℝ) (t₀ t₁ : ℝ)
    (V n s : Fin N → ℝ → ℝ) :
    IsMLSynapticSolution A I0 Ihet ε mk τ t₀ t₁ V n s ↔
      t₀ ≤ t₁ ∧
      (∀ i t, t ∈ Icc t₀ t₁ → ∃ v', HasDerivWithinAt (V i) v' (Icc t₀ t₁) t ∧
          mlCap * v' = mlSynapticVoltageRHS A I0 Ihet ε mk
            (fun j => V j t) (fun j => n j t) (fun j => s j t) i) ∧
      (∀ i t, t ∈ Icc t₀ t₁ →
        HasDerivWithinAt (n i) (mlRecoveryRHS (V i t) (n i t)) (Icc t₀ t₁) t) ∧
      (∀ i t, t ∈ Icc t₀ t₁ →
        ∃ s', HasDerivWithinAt (s i) s' (Icc t₀ t₁) t ∧ τ * s' = mlSInf (V i t) - s i t) := by
  rfl

/-- Population mean synaptic activity `\hat{s}(t) = (∑ i, s i t) / N`. -/
noncomputable def mlMeanSynaptic {N : ℕ} (s : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin N, s i t) / (N : ℝ)
theorem mlMeanSynaptic_def {N : ℕ} (s : Fin N → ℝ → ℝ) (t : ℝ) :
    mlMeanSynaptic s t = (∑ i : Fin N, s i t) / (N : ℝ) := by rfl
@[simp] theorem mlMeanSynaptic_apply {N : ℕ} (s : Fin N → ℝ → ℝ) (t : ℝ) :
    mlMeanSynaptic s t = (∑ i : Fin N, s i t) / (N : ℝ) := by rfl

/-- Time-windowed average `(1 / (t_end - t_start)) * ∫ t in t_start..t_end, mlMeanSynaptic s t`
of the population synaptic activity (`\bar{s}`). -/
noncomputable def mlWindowMeanSynaptic {N : ℕ} (s : Fin N → ℝ → ℝ) (t_start t_end : ℝ) : ℝ :=
  (1 / (t_end - t_start)) * ∫ t in t_start..t_end, mlMeanSynaptic s t
theorem mlWindowMeanSynaptic_def {N : ℕ} (s : Fin N → ℝ → ℝ) (t_start t_end : ℝ) :
    mlWindowMeanSynaptic s t_start t_end =
      (1 / (t_end - t_start)) * ∫ t in t_start..t_end, mlMeanSynaptic s t := by rfl

private theorem nonneg_of_isMaxOn_Icc_of_gt {f : ℝ → ℝ} {t₀ T t_star f' : ℝ}
    (ht_mem : t_star ∈ Icc t₀ T) (hgt : t₀ < t_star) (hmax : IsMaxOn f (Icc t₀ T) t_star)
    (hd : HasDerivWithinAt f f' (Icc t₀ T) t_star) : 0 ≤ f' := by
  by_contra hlt; push Not at hlt
  have hd_left : HasDerivWithinAt f f' (Iio t_star) t_star :=
    hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ⟨hgt, ht_mem.2⟩)
  have hfreq := (hd_left.limsup_slope_le' (lt_irrefl t_star) hlt).frequently
  rcases (hfreq.and_eventually (Ioo_mem_nhdsLT hgt)).exists with ⟨z, hslope, hz⟩
  rw [slope_def_field] at hslope
  have hz_neg : z - t_star < 0 := sub_neg.mpr hz.2
  have hfz_gt : f t_star < f z := by
    have hmul := mul_pos_of_neg_of_neg hslope hz_neg
    rw [div_mul_cancel₀ _ hz_neg.ne] at hmul; linarith
  have hle : f z ≤ f t_star := hmax ⟨hz.1.le, hz.2.le.trans ht_mem.2⟩
  linarith

private theorem upper_barrier_on_Icc {y y' : ℝ → ℝ} {t₀ t₁ B : ℝ} (hy0 : y t₀ ≤ B)
    (hd : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (y' t) (Icc t₀ t₁) t)
    (hbar : ∀ t ∈ Icc t₀ t₁, B < y t → y' t < 0) : ∀ t ∈ Icc t₀ t₁, y t ≤ B := by
  intro T hT; by_contra hgt; push Not at hgt
  let δ : ℝ := (y T - B) / (2 * (T - t₀ + 1))
  have hden_pos : 0 < 2 * (T - t₀ + 1) := by linarith [hT.1]
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hgt) hden_pos
  let g : ℝ → ℝ := fun t => y t - B - δ * (t - t₀)
  have hg_cont : ContinuousOn g (Icc t₀ T) := by
    have hy_cont : ContinuousOn y (Icc t₀ t₁) := fun t ht => (hd t ht).continuousWithinAt
    exact ((hy_cont.mono (Icc_subset_Icc_right hT.2)).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  rcases isCompact_Icc.exists_isMaxOn ⟨t₀, ⟨le_rfl, hT.1⟩⟩ hg_cont with ⟨ts, hts_mem, hts_max⟩
  have hgT_pos : 0 < g T := by
    dsimp only [g, δ]
    have hfrac : (y T - B) / (2 * (T - t₀ + 1)) * (T - t₀) < y T - B := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]; nlinarith [sub_pos.mpr hgt, hT.1]
    linarith
  have hg_ts_pos : 0 < g ts := hgT_pos.trans_le (hts_max ⟨hT.1, le_rfl⟩)
  have hg_t0 : g t₀ ≤ 0 := by dsimp only [g]; linarith
  have hts_gt : t₀ < ts := lt_of_le_of_ne hts_mem.1 fun heq => by rw [heq] at hg_t0; linarith
  have hts_Icc1 : ts ∈ Icc t₀ t₁ := ⟨hts_mem.1, hts_mem.2.trans hT.2⟩
  have hd_y_ts := (hd ts hts_Icc1).mono (Icc_subset_Icc_right hT.2)
  have hd_lin : HasDerivWithinAt (fun t : ℝ => δ * (t - t₀)) (δ * (1 - 0)) (Icc t₀ T) ts :=
    ((hasDerivWithinAt_id ts (Icc t₀ T)).sub (hasDerivWithinAt_const ts (Icc t₀ T) t₀)).const_mul δ
  have hd_g := (hd_y_ts.sub (hasDerivWithinAt_const ts (Icc t₀ T) B)).sub hd_lin
  have hnonneg := nonneg_of_isMaxOn_Icc_of_gt hts_mem hts_gt hts_max hd_g
  have hy_ts_gt : B < y ts := by
    dsimp only [g] at hg_ts_pos; linarith [mul_nonneg hδ_pos.le (sub_nonneg.mpr hts_mem.1)]
  linarith [hbar ts hts_Icc1 hy_ts_gt]

private theorem lower_barrier_on_Icc {y y' : ℝ → ℝ} {t₀ t₁ A : ℝ} (hy0 : A ≤ y t₀)
    (hd : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (y' t) (Icc t₀ t₁) t)
    (hbar : ∀ t ∈ Icc t₀ t₁, y t < A → 0 < y' t) : ∀ t ∈ Icc t₀ t₁, A ≤ y t := by
  have h := upper_barrier_on_Icc (y := fun t => -y t) (y' := fun t => -y' t)
    (t₀ := t₀) (t₁ := t₁) (B := -A) (by linarith) (fun t ht => (hd t ht).neg)
    (fun t ht hlt => neg_lt_zero.mpr (hbar t ht (by linarith)))
  exact fun t ht => by linarith [h t ht]

private theorem mlRecovery_trapping_on_Icc {V n : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hn0 : n t₀ ∈ Icc (0 : ℝ) 1)
    (hd : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt n (mlRecoveryRHS (V t) (n t)) (Icc t₀ t₁) t) :
    ∀ t ∈ Icc t₀ t₁, n t ∈ Icc (0 : ℝ) 1 := by
  have h_lo := lower_barrier_on_Icc hn0.1 hd fun t _ hnt => by
    rw [mlRecoveryRHS_def]
    exact div_pos (by rw [mlLambda0_def]; linarith [(mlWInf_bounds (V t)).1])
      (mlTauN_bounds (V t)).1
  have h_hi := upper_barrier_on_Icc hn0.2 hd fun t _ hnt => by
    rw [mlRecoveryRHS_def]
    exact div_neg_of_neg_of_pos (by rw [mlLambda0_def]; linarith [(mlWInf_bounds (V t)).2])
      (mlTauN_bounds (V t)).1
  exact fun t ht => ⟨h_lo t ht, h_hi t ht⟩

/-- Forward-invariance trapping theorem for synaptically coupled Morris-Lecar networks:
if `0 < τ` and initial recovery and synaptic gates lie in `[0, 1]` and `[0, 2]` respectively,
then `n i t ∈ [0, 1]` and `s i t ∈ [0, 2]` for all `t ∈ [t₀, t₁]`. -/
theorem mlSynaptic_forward_invariance {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {I0 : ℝ} {Ihet : Fin N → ℝ} {ε mk τ t₀ t₁ : ℝ} {V n s : Fin N → ℝ → ℝ}
    (hsol : IsMLSynapticSolution A I0 Ihet ε mk τ t₀ t₁ V n s)
    (hτ : 0 < τ) (hn0 : ∀ i, n i t₀ ∈ Icc (0 : ℝ) 1) (hs0 : ∀ i, s i t₀ ∈ Icc (0 : ℝ) 2) :
    ∀ i, ∀ t ∈ Icc t₀ t₁, n i t ∈ Icc (0 : ℝ) 1 ∧ s i t ∈ Icc (0 : ℝ) 2 := by
  rcases hsol with ⟨_, _, hdn, hds⟩
  intro i
  have hn_trap := mlRecovery_trapping_on_Icc (hn0 i) (hdn i)
  have hds_exp : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (s i) ((mlSInf (V i t) - s i t) / τ) (Icc t₀ t₁) t := by
    intro t ht; rcases hds i t ht with ⟨s', hs'_d, hs'_eq⟩
    exact (show s' = (mlSInf (V i t) - s i t) / τ by rw [eq_div_iff hτ.ne']; linarith) ▸ hs'_d
  have hs_lo := lower_barrier_on_Icc (hs0 i).1 hds_exp fun t _ hst =>
    div_pos (by linarith [(mlSInf_bounds (V i t)).1]) hτ
  have hs_hi := upper_barrier_on_Icc (hs0 i).2 hds_exp fun t _ hst =>
    div_neg_of_neg_of_pos (by linarith [(mlSInf_bounds (V i t)).2]) hτ
  exact fun t ht => ⟨hn_trap t ht, ⟨hs_lo t ht, hs_hi t ht⟩⟩

/-- Forward-invariance bound `[0, 2]` on the population synaptic activity `\hat{s}(t)` for
`0 < N` and `0 < τ`. -/
theorem mlMeanSynaptic_mem_Icc_of_solution {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    {I0 : ℝ} {Ihet : Fin N → ℝ} {ε mk τ t₀ t₁ : ℝ} {V n s : Fin N → ℝ → ℝ}
    (hsol : IsMLSynapticSolution A I0 Ihet ε mk τ t₀ t₁ V n s)
    (hτ : 0 < τ) (hn0 : ∀ i, n i t₀ ∈ Icc (0 : ℝ) 1) (hs0 : ∀ i, s i t₀ ∈ Icc (0 : ℝ) 2) :
    ∀ t ∈ Icc t₀ t₁, mlMeanSynaptic s t ∈ Icc (0 : ℝ) 2 := by
  have htrap := mlSynaptic_forward_invariance hsol hτ hn0 hs0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro t ht; rw [mlMeanSynaptic_apply, Set.mem_Icc]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (htrap i t ht).2.1) hNpos.le, ?_⟩
  rw [div_le_iff₀ hNpos]
  simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (htrap i t ht).2.2

/-- Membrane voltage RHS (before dividing by `C`) for neuron `i` under gap-junction coupling. -/
noncomputable def mlGapVoltageRHS {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk : ℝ) (V n : Fin N → ℝ) (i : Fin N) : ℝ :=
  mlIonicCurrent (V i) (n i) + I0 + Ihet i + (ε / mk) * ∑ j : Fin N, A i j * (V j - V i)
theorem mlGapVoltageRHS_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk : ℝ) (V n : Fin N → ℝ) (i : Fin N) :
    mlGapVoltageRHS A I0 Ihet ε mk V n i =
      mlIonicCurrent (V i) (n i) + I0 + Ihet i +
        (ε / mk) * ∑ j : Fin N, A i j * (V j - V i) := by rfl

/-- Trajectory solution predicate for the gap-junction coupled Morris-Lecar network on
`[t₀, t₁]`. -/
def IsMLGapSolution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk : ℝ) (t₀ t₁ : ℝ) (V n : Fin N → ℝ → ℝ) : Prop :=
  t₀ ≤ t₁ ∧
  (∀ i t, t ∈ Icc t₀ t₁ → ∃ v', HasDerivWithinAt (V i) v' (Icc t₀ t₁) t ∧
      mlCap * v' = mlGapVoltageRHS A I0 Ihet ε mk (fun j => V j t) (fun j => n j t) i) ∧
  (∀ i t, t ∈ Icc t₀ t₁ → HasDerivWithinAt (n i) (mlRecoveryRHS (V i t) (n i t)) (Icc t₀ t₁) t)

theorem isMLGapSolution_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I0 : ℝ) (Ihet : Fin N → ℝ) (ε mk : ℝ) (t₀ t₁ : ℝ) (V n : Fin N → ℝ → ℝ) :
    IsMLGapSolution A I0 Ihet ε mk t₀ t₁ V n ↔
      t₀ ≤ t₁ ∧
      (∀ i t, t ∈ Icc t₀ t₁ → ∃ v', HasDerivWithinAt (V i) v' (Icc t₀ t₁) t ∧
          mlCap * v' = mlGapVoltageRHS A I0 Ihet ε mk (fun j => V j t) (fun j => n j t) i) ∧
      (∀ i t, t ∈ Icc t₀ t₁ →
        HasDerivWithinAt (n i) (mlRecoveryRHS (V i t) (n i t)) (Icc t₀ t₁) t) := by rfl

/-- Trajectory solution predicate for an uncoupled single Morris-Lecar neuron on `[t₀, t₁]`. -/
def IsMLSingleSolution (I0 t₀ t₁ : ℝ) (V n : ℝ → ℝ) : Prop :=
  t₀ ≤ t₁ ∧
  (∀ t ∈ Icc t₀ t₁,
    ∃ v', HasDerivWithinAt V v' (Icc t₀ t₁) t ∧ mlCap * v' = mlIonicCurrent (V t) (n t) + I0) ∧
  (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt n (mlRecoveryRHS (V t) (n t)) (Icc t₀ t₁) t)

theorem isMLSingleSolution_def (I0 t₀ t₁ : ℝ) (V n : ℝ → ℝ) :
    IsMLSingleSolution I0 t₀ t₁ V n ↔
      t₀ ≤ t₁ ∧
      (∀ t ∈ Icc t₀ t₁,
        ∃ v', HasDerivWithinAt V v' (Icc t₀ t₁) t ∧
          mlCap * v' = mlIonicCurrent (V t) (n t) + I0) ∧
      (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt n (mlRecoveryRHS (V t) (n t)) (Icc t₀ t₁) t) := by rfl

/-- Forward invariance of `[0, 1]` for recovery gates along any gap-junction solution. -/
theorem mlGap_recovery_forward_invariance {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {I0 : ℝ} {Ihet : Fin N → ℝ} {ε mk t₀ t₁ : ℝ} {V n : Fin N → ℝ → ℝ}
    (hsol : IsMLGapSolution A I0 Ihet ε mk t₀ t₁ V n)
    (hn0 : ∀ i, n i t₀ ∈ Icc (0 : ℝ) 1) :
    ∀ i, ∀ t ∈ Icc t₀ t₁, n i t ∈ Icc (0 : ℝ) 1 :=
  fun i => mlRecovery_trapping_on_Icc (hn0 i) (hsol.2.2 i)

/-- Synchronized manifold decoupling theorem: when `Ihet = 0` and `0 < N`, `(V, n)` solves
`IsMLSingleSolution` iff `(fun _ => V, fun _ => n)` solves `IsMLGapSolution` for any `A, ε, mk`. -/
theorem isMLSingleSolution_iff_sync_isMLGapSolution {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (I0 ε mk t₀ t₁ : ℝ) (V n : ℝ → ℝ) :
    IsMLSingleSolution I0 t₀ t₁ V n ↔
      IsMLGapSolution A I0 0 ε mk t₀ t₁ (fun _ => V) (fun _ => n) := by
  have hsync : ∀ i : Fin N, ∀ t : ℝ,
      mlGapVoltageRHS A I0 0 ε mk (fun _ => V t) (fun _ => n t) i =
        mlIonicCurrent (V t) (n t) + I0 := fun _ _ => by simp [mlGapVoltageRHS_def]
  refine ⟨fun ⟨ht, hV, hn⟩ => ⟨ht, fun i t hm => by simpa [hsync i t] using hV t hm,
      fun _ t hm => hn t hm⟩, fun ⟨ht, hV, hn⟩ => ?_⟩
  let i₀ : Fin N := ⟨0, hN⟩
  exact ⟨ht, fun t hm => by simpa [hsync i₀ t] using hV i₀ t hm, fun t hm => hn i₀ t hm⟩

/-! ## Section 5: Single-Neuron Morris-Lecar Equilibrium and SNIC Fold Threshold Enclosure -/

/-- Single-neuron steady-state applied current `I_eq(V) = -mlIonicCurrent V (mlWInf V)`. -/
noncomputable def mlEquilibriumCurrent (V : ℝ) : ℝ := -mlIonicCurrent V (mlWInf V)
theorem mlEquilibriumCurrent_def (V : ℝ) :
    mlEquilibriumCurrent V = -mlIonicCurrent V (mlWInf V) := by rfl

/-- Single-neuron Morris-Lecar rest-point characterization at drive `I₀`. -/
theorem mlSingleEquilibrium_iff (I0 V n : ℝ) :
    (mlIonicCurrent V n + I0 = 0 ∧ mlRecoveryRHS V n = 0) ↔
      (n = mlWInf V ∧ mlEquilibriumCurrent V = I0) := by
  rw [mlRecoveryRHS_def, mlEquilibriumCurrent_def]
  have htau : mlTauN V ≠ 0 := (mlTauN_bounds V).1.ne'
  have hlam : mlLambda0 ≠ 0 := by rw [mlLambda0_def]; norm_num
  rw [div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ⟨hI, (h1 | h2) | h3⟩
    · exact False.elim (hlam h1)
    · obtain rfl : n = mlWInf V := by linarith
      exact ⟨rfl, by linarith⟩
    · exact False.elim (htau h3)
  · rintro ⟨rfl, rfl⟩; exact ⟨by ring, Or.inl (Or.inr (sub_self _))⟩

/-- Determinant of the `2 × 2` single-neuron Morris-Lecar Jacobian matrix at `(V, mlWInf V)`. -/
noncomputable def mlSingleJacobianDet (V : ℝ) : ℝ :=
  (deriv (fun v => mlIonicCurrent v (mlWInf V)) V / mlCap) * (-mlLambda0 / mlTauN V) -
    ((mlGK * (mlVK - V)) / mlCap) * (mlLambda0 * deriv mlWInf V / mlTauN V)
theorem mlSingleJacobianDet_def (V : ℝ) :
    mlSingleJacobianDet V =
      (deriv (fun v => mlIonicCurrent v (mlWInf V)) V / mlCap) * (-mlLambda0 / mlTauN V) -
        ((mlGK * (mlVK - V)) / mlCap) * (mlLambda0 * deriv mlWInf V / mlTauN V) := by rfl

/-- Explicit derivative formula for `mlEquilibriumCurrent V`. -/
theorem hasDerivAt_mlEquilibriumCurrent (V : ℝ) :
    HasDerivAt mlEquilibriumCurrent
      (mlGL + mlGCa * (deriv mlMInf V * (V - mlVCa) + mlMInf V) +
        mlGK * (deriv mlWInf V * (V - mlVK) + mlWInf V)) V := by
  have heq : mlEquilibriumCurrent = fun v : ℝ =>
      mlGL * (v - mlVL) + mlGCa * (mlMInf v * (v - mlVCa)) + mlGK * (mlWInf v * (v - mlVK)) := by
    ext v; rw [mlEquilibriumCurrent_def, mlIonicCurrent_def]; ring
  rw [heq]
  have h1 : HasDerivAt (fun v : ℝ => mlGL * (v - mlVL)) (mlGL * 1) V :=
    ((hasDerivAt_id V).sub_const mlVL).const_mul mlGL
  have h2 : HasDerivAt (fun v : ℝ => mlGCa * (mlMInf v * (v - mlVCa)))
      (mlGCa * (deriv mlMInf V * (V - mlVCa) + mlMInf V * 1)) V :=
    ((differentiable_mlMInf V).hasDerivAt.mul ((hasDerivAt_id V).sub_const mlVCa)).const_mul mlGCa
  have h3 : HasDerivAt (fun v : ℝ => mlGK * (mlWInf v * (v - mlVK)))
      (mlGK * (deriv mlWInf V * (V - mlVK) + mlWInf V * 1)) V :=
    ((differentiable_mlWInf V).hasDerivAt.mul ((hasDerivAt_id V).sub_const mlVK)).const_mul mlGK
  convert (h1.add h2).add h3 using 1; ring

/-- Differentiability of `mlEquilibriumCurrent`. -/
theorem differentiable_mlEquilibriumCurrent : Differentiable ℝ mlEquilibriumCurrent :=
  fun V => (hasDerivAt_mlEquilibriumCurrent V).differentiableAt

/-- Continuity of `mlEquilibriumCurrent`. -/
theorem continuous_mlEquilibriumCurrent : Continuous mlEquilibriumCurrent :=
  differentiable_mlEquilibriumCurrent.continuous

/-- Exact factorization of the single-neuron Jacobian determinant:
`mlSingleJacobianDet V = (mlLambda0 / (mlCap * mlTauN V)) * deriv mlEquilibriumCurrent V`. -/
theorem mlSingleJacobianDet_eq (V : ℝ) :
    mlSingleJacobianDet V =
      (mlLambda0 / (mlCap * mlTauN V)) * deriv mlEquilibriumCurrent V := by
  have hpart : HasDerivAt (fun v : ℝ => mlIonicCurrent v (mlWInf V))
      (-mlGL + mlGCa * (deriv mlMInf V * (mlVCa - V) - mlMInf V) - mlGK * mlWInf V) V := by
    have heq : (fun v : ℝ => mlIonicCurrent v (mlWInf V)) = fun v : ℝ =>
        mlGL * (mlVL - v) + mlGCa * (mlMInf v * (mlVCa - v)) + mlGK * mlWInf V * (mlVK - v) := by
      ext v; rw [mlIonicCurrent_def]; ring
    rw [heq]
    have hd1 : HasDerivAt (fun v : ℝ => mlGL * (mlVL - v)) (mlGL * (0 - 1)) V :=
      ((hasDerivAt_const V mlVL).sub (hasDerivAt_id V)).const_mul mlGL
    have hd2 : HasDerivAt (fun v : ℝ => mlGCa * (mlMInf v * (mlVCa - v)))
        (mlGCa * (deriv mlMInf V * (mlVCa - V) + mlMInf V * (0 - 1))) V :=
      ((differentiable_mlMInf V).hasDerivAt.mul
        ((hasDerivAt_const V mlVCa).sub (hasDerivAt_id V))).const_mul mlGCa
    have hd3 : HasDerivAt (fun v : ℝ => mlGK * mlWInf V * (mlVK - v))
        ((mlGK * mlWInf V) * (0 - 1)) V :=
      ((hasDerivAt_const V mlVK).sub (hasDerivAt_id V)).const_mul (mlGK * mlWInf V)
    convert (hd1.add hd2).add hd3 using 1; ring
  rw [mlSingleJacobianDet_def, hpart.deriv, (hasDerivAt_mlEquilibriumCurrent V).deriv]
  have hcap : mlCap ≠ 0 := by rw [mlCap_def]; norm_num
  have htau : mlTauN V ≠ 0 := (mlTauN_bounds V).1.ne'
  field_simp; ring

/-- Zero Jacobian determinant iff `V` is a critical point of `mlEquilibriumCurrent`. -/
theorem mlSingleJacobianDet_eq_zero_iff (V : ℝ) :
    mlSingleJacobianDet V = 0 ↔ deriv mlEquilibriumCurrent V = 0 := by
  rw [mlSingleJacobianDet_eq, mul_eq_zero]
  have hpos : 0 < mlLambda0 / (mlCap * mlTauN V) := by
    have htau := (mlTauN_bounds V).1; rw [mlLambda0_def, mlCap_def]; positivity
  exact ⟨fun h => h.resolve_left hpos.ne', fun h => Or.inr h⟩

/-! ### Verified Taylor-Polynomial Enclosure of the SNIC Fold Threshold near `39.693455` -/

private theorem half_one_add_tanh_eq (u : ℝ) :
    (1 / 2 : ℝ) * (1 + Real.tanh u) = 1 / (1 + Real.exp (-2 * u)) := by
  rw [Real.tanh_eq]
  have he1 : Real.exp u + Real.exp (-u) ≠ 0 :=
    (add_pos (Real.exp_pos u) (Real.exp_pos (-u))).ne'
  have he2 : 1 + Real.exp (-2 * u) ≠ 0 := by linarith [Real.exp_pos (-2 * u)]
  have hexp : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlhs : (1 / 2 : ℝ) * (1 + (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u))) =
      Real.exp u / (Real.exp u + Real.exp (-u)) := by field_simp; ring
  rw [hlhs, div_eq_div_iff he1 he2]
  calc Real.exp u * (1 + Real.exp (-2 * u))
      = Real.exp u + Real.exp u * Real.exp (-2 * u) := by ring
    _ = 1 * (Real.exp u + Real.exp (-u)) := by rw [hexp]; ring

private theorem inv_cosh_sq_eq_four_mul (u : ℝ) :
    1 / Real.cosh u ^ 2 = 4 * ((1 / 2 : ℝ) * (1 + Real.tanh u)) *
      (1 - (1 / 2 : ℝ) * (1 + Real.tanh u)) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hsq := Real.cosh_sq_sub_sinh_sq u; field_simp; linarith

private noncomputable def expPoly8 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040

private theorem expPoly8_eq_sum_range (x : ℝ) :
    expPoly8 x = ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ) := by
  simp only [expPoly8, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

private theorem exp_six_enclosure {z lo1 hi1 lo6 hi6 : ℝ}
    (hz0 : 0 ≤ z) (hz6 : z ≤ 6) (hlo1_pos : 0 ≤ lo1) (hlo1 : lo1 ≤ expPoly8 (z / 6))
    (hhi1 : expPoly8 (z / 6) + (z / 6) ^ 8 * 9 / (40320 * 8) ≤ hi1)
    (hlo6 : lo6 ≤ lo1 ^ 6) (hhi6 : hi1 ^ 6 ≤ hi6) :
    lo6 ≤ Real.exp z ∧ Real.exp z ≤ hi6 := by
  have hx0 : 0 ≤ z / 6 := by linarith
  have hx1 : z / 6 ≤ 1 := by linarith
  have hsum_le := Real.sum_le_exp_of_nonneg hx0 8
  have hexp_ub := Real.exp_bound' hx0 hx1 (n := 8) (by decide)
  rw [← expPoly8_eq_sum_range] at hsum_le hexp_ub
  have hfac : ((Nat.factorial 8 : ℝ) * (8 : ℕ)) = 40320 * 8 := by norm_num [Nat.factorial]
  have hexp_ub' : Real.exp (z / 6) ≤ hi1 :=
    hexp_ub.trans (by rw [hfac]; exact le_trans (by norm_num) hhi1)
  rw [show Real.exp z = Real.exp (z / 6) ^ 6 by rw [← Real.exp_nat_mul]; congr 1; ring]
  exact ⟨hlo6.trans (pow_le_pow_left₀ hlo1_pos (hlo1.trans hsum_le) 6),
    (pow_le_pow_left₀ (Real.exp_pos _).le hexp_ub' 6).trans hhi6⟩

private theorem mlGating_enclosure {V em_lo em_hi ew_lo ew_hi : ℝ}
    (hem_pos : 0 < em_lo) (hew_pos : 0 < ew_lo)
    (hem : em_lo ≤ Real.exp (-2 * ((V - mlV1) / mlV2)) ∧
      Real.exp (-2 * ((V - mlV1) / mlV2)) ≤ em_hi)
    (hew : ew_lo ≤ Real.exp (-2 * ((V - mlV3) / mlV4)) ∧
      Real.exp (-2 * ((V - mlV3) / mlV4)) ≤ ew_hi) :
    (1 / (1 + em_hi) ≤ mlMInf V ∧ mlMInf V ≤ 1 / (1 + em_lo)) ∧
      (1 / (1 + ew_hi) ≤ mlWInf V ∧ mlWInf V ≤ 1 / (1 + ew_lo)) := by
  rw [mlMInf_def, mlWInf_def, half_one_add_tanh_eq, half_one_add_tanh_eq]
  have hm1 : 0 < 1 + Real.exp (-2 * ((V - mlV1) / mlV2)) := by
    linarith [Real.exp_pos (-2 * ((V - mlV1) / mlV2))]
  have hw1 : 0 < 1 + Real.exp (-2 * ((V - mlV3) / mlV4)) := by
    linarith [Real.exp_pos (-2 * ((V - mlV3) / mlV4))]
  exact ⟨⟨one_div_le_one_div_of_le hm1 (by linarith [hem.2]),
      one_div_le_one_div_of_le (by linarith) (by linarith [hem.1])⟩,
    ⟨one_div_le_one_div_of_le hw1 (by linarith [hew.2]),
      one_div_le_one_div_of_le (by linarith) (by linarith [hew.1])⟩⟩

private theorem mlGating_bounds_at_left :
    (1 / (1 + 2346609 / 100000) ≤ mlMInf (-148 / 5) ∧
      mlMInf (-148 / 5) ≤ 1 / (1 + 11733 / 500)) ∧
    (1 / (1 + 1491203 / 12500) ≤ mlWInf (-148 / 5) ∧
      mlWInf (-148 / 5) ≤ 1 / (1 + 5964731 / 50000)) := by
  have hzm : -2 * (((-148 / 5 : ℝ) - mlV1) / mlV2) = 142 / 45 := by
    rw [mlV1_def, mlV2_def]; norm_num
  have hzw : -2 * (((-148 / 5 : ℝ) - mlV3) / mlV4) = 416 / 87 := by
    rw [mlV3_def, mlV4_def]; norm_num
  have hem := exp_six_enclosure (z := 142 / 45) (lo1 := 211503 / 125000) (hi1 := 67681 / 40000)
    (lo6 := 11733 / 500) (hi6 := 2346609 / 100000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expPoly8]) (by norm_num [expPoly8]) (by norm_num) (by norm_num)
  have hew := exp_six_enclosure (z := 416 / 87) (lo1 := 88749 / 40000) (hi1 := 221873 / 100000)
    (lo6 := 5964731 / 50000) (hi6 := 1491203 / 12500) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expPoly8]) (by norm_num [expPoly8]) (by norm_num) (by norm_num)
  exact mlGating_enclosure (by norm_num) (by norm_num) (hzm.symm ▸ hem) (hzw.symm ▸ hew)

private theorem mlGating_bounds_at_mid :
    (1 / (1 + 11691399 / 500000) ≤ mlMInf (-3696 / 125) ∧
      mlMInf (-3696 / 125) ≤ 1 / (1 + 5845691 / 250000)) ∧
    (1 / (1 + 59429113 / 500000) ≤ mlWInf (-3696 / 125) ∧
      mlWInf (-3696 / 125) ≤ 1 / (1 + 14857093 / 125000)) := by
  have hzm : -2 * (((-3696 / 125 : ℝ) - mlV1) / mlV2) = 394 / 125 := by
    rw [mlV1_def, mlV2_def]; norm_num
  have hzw : -2 * (((-3696 / 125 : ℝ) - mlV3) / mlV4) = 3464 / 725 := by
    rw [mlV3_def, mlV4_def]; norm_num
  have hem := exp_six_enclosure (z := 394 / 125) (lo1 := 8455111 / 5000000)
    (hi1 := 8455113 / 5000000) (lo6 := 5845691 / 250000) (hi6 := 11691399 / 500000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expPoly8]) (by norm_num [expPoly8]) (by norm_num) (by norm_num)
  have hew := exp_six_enclosure (z := 3464 / 725) (lo1 := 2771707 / 1250000)
    (hi1 := 11086851 / 5000000) (lo6 := 14857093 / 125000) (hi6 := 59429113 / 500000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expPoly8]) (by norm_num [expPoly8]) (by norm_num) (by norm_num)
  exact mlGating_enclosure (by norm_num) (by norm_num) (hzm.symm ▸ hem) (hzw.symm ▸ hew)

private theorem mlGating_bounds_at_right :
    (1 / (1 + 582107 / 25000) ≤ mlMInf (-2953 / 100) ∧
      mlMInf (-2953 / 100) ≤ 1 / (1 + 2328419 / 100000)) ∧
    (1 / (1 + 5917017 / 50000) ≤ mlWInf (-2953 / 100) ∧
      mlWInf (-2953 / 100) ≤ 1 / (1 + 739617 / 6250)) := by
  have hzm : -2 * (((-2953 / 100 : ℝ) - mlV1) / mlV2) = 2833 / 900 := by
    rw [mlV1_def, mlV2_def]; norm_num
  have hzw : -2 * (((-2953 / 100 : ℝ) - mlV3) / mlV4) = 4153 / 870 := by
    rw [mlV3_def, mlV4_def]; norm_num
  have hem := exp_six_enclosure (z := 2833 / 900) (lo1 := 211229 / 125000)
    (hi1 := 1689833 / 1000000) (lo6 := 2328419 / 100000) (hi6 := 582107 / 25000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expPoly8]) (by norm_num [expPoly8]) (by norm_num) (by norm_num)
  have hew := exp_six_enclosure (z := 4153 / 870) (lo1 := 276969 / 125000)
    (hi1 := 2215757 / 1000000) (lo6 := 739617 / 6250) (hi6 := 5917017 / 50000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expPoly8]) (by norm_num [expPoly8]) (by norm_num) (by norm_num)
  exact mlGating_enclosure (by norm_num) (by norm_num) (hzm.symm ▸ hem) (hzw.symm ▸ hew)

private theorem mlEquilibriumCurrent_point_bounds :
    mlEquilibriumCurrent (-148 / 5) < 3969343 / 100000 ∧
      3969343 / 100000 < mlEquilibriumCurrent (-3696 / 125) ∧
      mlEquilibriumCurrent (-3696 / 125) < 3969356 / 100000 ∧
      mlEquilibriumCurrent (-2953 / 100) < 3969339 / 100000 := by
  have heq : ∀ V : ℝ, mlEquilibriumCurrent V =
      2 * (V + 60) - 4 * mlMInf V * (120 - V) + 8 * mlWInf V * (V + 80) := fun V => by
    rw [mlEquilibriumCurrent_def, mlIonicCurrent_def, mlGL_def, mlVL_def, mlGCa_def,
      mlVCa_def, mlGK_def, mlVK_def]; ring
  rcases mlGating_bounds_at_left with ⟨⟨hma_lo, _⟩, ⟨_, hwa_hi⟩⟩
  rcases mlGating_bounds_at_mid with ⟨⟨hm0_lo, hm0_hi⟩, ⟨hw0_lo, hw0_hi⟩⟩
  rcases mlGating_bounds_at_right with ⟨⟨hmb_lo, _⟩, ⟨_, hwb_hi⟩⟩
  exact ⟨by rw [heq (-148 / 5)]; linarith, by rw [heq (-3696 / 125)]; linarith,
         by rw [heq (-3696 / 125)]; linarith, by rw [heq (-2953 / 100)]; linarith⟩

private theorem deriv_mlEquilibriumCurrent_abs_le {V : ℝ}
    (hV : V ∈ Icc (-148 / 5 : ℝ) (-2953 / 100)) :
    |deriv mlEquilibriumCurrent V| ≤ 3 / 200 := by
  rcases hV with ⟨hVa, hVb⟩
  have hm_lo := mlGating_bounds_at_left.1.1.trans (strictMono_mlMInf.monotone hVa)
  have hm_hi := (strictMono_mlMInf.monotone hVb).trans mlGating_bounds_at_right.1.2
  have hw_lo := mlGating_bounds_at_left.2.1.trans (strictMono_mlWInf.monotone hVa)
  have hw_hi := (strictMono_mlWInf.monotone hVb).trans mlGating_bounds_at_right.2.2
  have hdm_eq : deriv mlMInf V = (1 / 9 : ℝ) * mlMInf V * (1 - mlMInf V) := by
    rw [(hasDerivAt_mlMInf V).deriv]
    have hsech := inv_cosh_sq_eq_four_mul ((V - mlV1) / mlV2)
    rw [← mlMInf_def V] at hsech
    rw [show 1 / (2 * mlV2 * Real.cosh ((V - mlV1) / mlV2) ^ 2) =
      (1 / (2 * mlV2)) * (1 / Real.cosh ((V - mlV1) / mlV2) ^ 2) by ring, hsech, mlV2_def]; ring
  have hdw_eq : deriv mlWInf V = (10 / 87 : ℝ) * mlWInf V * (1 - mlWInf V) := by
    rw [(hasDerivAt_mlWInf V).deriv]
    have hsech := inv_cosh_sq_eq_four_mul ((V - mlV3) / mlV4)
    rw [← mlWInf_def V] at hsech
    rw [show 1 / (2 * mlV4 * Real.cosh ((V - mlV3) / mlV4) ^ 2) =
      (1 / (2 * mlV4)) * (1 / Real.cosh ((V - mlV3) / mlV4) ^ 2) by ring, hsech, mlV4_def]; ring
  have hdm_lo : (1 / 9 : ℝ) * (1 / (1 + 2346609 / 100000)) *
      (1 - 1 / (1 + 2328419 / 100000)) ≤ deriv mlMInf V := by rw [hdm_eq]; nlinarith
  have hdm_hi : deriv mlMInf V ≤ (1 / 9 : ℝ) * (1 / (1 + 2328419 / 100000)) *
      (1 - 1 / (1 + 2346609 / 100000)) := by rw [hdm_eq]; nlinarith
  have hdw_lo : (10 / 87 : ℝ) * (1 / (1 + 1491203 / 12500)) *
      (1 - 1 / (1 + 739617 / 6250)) ≤ deriv mlWInf V := by rw [hdw_eq]; nlinarith
  have hdw_hi : deriv mlWInf V ≤ (10 / 87 : ℝ) * (1 / (1 + 739617 / 6250)) *
      (1 - 1 / (1 + 1491203 / 12500)) := by rw [hdw_eq]; nlinarith
  rw [(hasDerivAt_mlEquilibriumCurrent V).deriv, mlGL_def, mlGCa_def, mlVCa_def, mlGK_def,
    mlVK_def, abs_le]
  constructor <;> nlinarith

/-- Rigorous existence and quantitative enclosure of the single-neuron Morris-Lecar SNIC fold
threshold in `(-30, -29)`: there exists `V_fold ∈ (-30, -29)` that is a local maximum of
`mlEquilibriumCurrent`, satisfies `deriv mlEquilibriumCurrent V_fold = 0` and
`mlSingleJacobianDet V_fold = 0`, and has fold current within `10⁻³` of `39.693455`. -/
theorem exists_mlFoldThreshold_near :
    ∃ V_fold ∈ Ioo (-30 : ℝ) (-29 : ℝ),
      IsLocalMax mlEquilibriumCurrent V_fold ∧
      deriv mlEquilibriumCurrent V_fold = 0 ∧
      mlSingleJacobianDet V_fold = 0 ∧
      |mlEquilibriumCurrent V_fold - 39.693455| < 1 / 1000 := by
  have hv0_mem : (-3696 / 125 : ℝ) ∈ Icc (-148 / 5 : ℝ) (-2953 / 100) := by norm_num
  rcases isCompact_Icc.exists_isMaxOn ⟨-3696 / 125, hv0_mem⟩
      continuous_mlEquilibriumCurrent.continuousOn with ⟨Vf, hVf_Icc, hVf_max⟩
  rcases mlEquilibriumCurrent_point_bounds with ⟨ha_lt, hv0_gt, hv0_lt, hb_lt⟩
  have hVf_ge_v0 : mlEquilibriumCurrent (-3696 / 125) ≤ mlEquilibriumCurrent Vf :=
    hVf_max hv0_mem
  have hVf_ne_a : Vf ≠ -148 / 5 := fun heq => by subst heq; linarith
  have hVf_ne_b : Vf ≠ -2953 / 100 := fun heq => by subst heq; linarith
  have hVf_Ioo : Vf ∈ Ioo (-148 / 5 : ℝ) (-2953 / 100) :=
    ⟨lt_of_le_of_ne hVf_Icc.1 hVf_ne_a.symm, lt_of_le_of_ne hVf_Icc.2 hVf_ne_b⟩
  have hloc : IsLocalMax mlEquilibriumCurrent Vf :=
    hVf_max.isLocalMax (Icc_mem_nhds hVf_Ioo.1 hVf_Ioo.2)
  have hderiv0 : deriv mlEquilibriumCurrent Vf = 0 := hloc.deriv_eq_zero
  have hVf_ub : mlEquilibriumCurrent Vf ≤
      mlEquilibriumCurrent (-3696 / 125) + (3 / 200) * |Vf - (-3696 / 125)| := by
    rcases lt_trichotomy Vf (-3696 / 125) with hlt | rfl | hgt
    · rcases exists_deriv_eq_slope mlEquilibriumCurrent hlt
          continuous_mlEquilibriumCurrent.continuousOn
          differentiable_mlEquilibriumCurrent.differentiableOn with ⟨c, hc, hslope⟩
      have hdc := abs_le.mp (deriv_mlEquilibriumCurrent_abs_le
        ⟨hVf_Icc.1.trans hc.1.le, hc.2.le.trans (by norm_num)⟩)
      have hpos : 0 < (-3696 / 125 : ℝ) - Vf := sub_pos.mpr hlt
      have heq_diff : mlEquilibriumCurrent (-3696 / 125) - mlEquilibriumCurrent Vf =
          deriv mlEquilibriumCurrent c * ((-3696 / 125 : ℝ) - Vf) := by
        rw [hslope, div_mul_cancel₀ _ hpos.ne']
      rw [show |Vf - (-3696 / 125 : ℝ)| = (-3696 / 125 : ℝ) - Vf by
        rw [abs_of_neg (sub_neg.mpr hlt)]; ring]
      nlinarith [hdc.1]
    · simp
    · rcases exists_deriv_eq_slope mlEquilibriumCurrent hgt
          continuous_mlEquilibriumCurrent.continuousOn
          differentiable_mlEquilibriumCurrent.differentiableOn with ⟨c, hc, hslope⟩
      have hdc := abs_le.mp (deriv_mlEquilibriumCurrent_abs_le
        ⟨(by norm_num : (-148 / 5 : ℝ) ≤ -3696 / 125).trans hc.1.le, hc.2.le.trans hVf_Icc.2⟩)
      have hpos : 0 < Vf - (-3696 / 125 : ℝ) := sub_pos.mpr hgt
      have heq_diff : mlEquilibriumCurrent Vf - mlEquilibriumCurrent (-3696 / 125) =
          deriv mlEquilibriumCurrent c * (Vf - (-3696 / 125 : ℝ)) := by
        rw [hslope, div_mul_cancel₀ _ hpos.ne']
      rw [abs_of_pos hpos]; nlinarith [hdc.2]
  have hdist : |Vf - (-3696 / 125 : ℝ)| ≤ 19 / 500 :=
    abs_le.mpr ⟨by linarith [hVf_Icc.1], by linarith [hVf_Icc.2]⟩
  refine ⟨Vf, ⟨by linarith [hVf_Ioo.1], by linarith [hVf_Ioo.2]⟩, hloc, hderiv0,
    (mlSingleJacobianDet_eq_zero_iff Vf).mpr hderiv0, ?_⟩
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ## Section 6: Non-Degenerate `4`-Neuron Symmetric Cycle-Network Benchmark Witness -/

/-- Concrete undirected `4`-vertex `2`-regular cycle adjacency matrix (`A i j = 1` iff `i` and `j`
are adjacent on the `4`-cycle). -/
def mlCycle4Adjacency : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if (i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1 then 1 else 0
theorem mlCycle4Adjacency_def (i j : Fin 4) :
    mlCycle4Adjacency i j = if (i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1 then 1 else 0 := by rfl

/-- The `4`-cycle benchmark matrix is a symmetric `0-1` adjacency matrix with uniform vertex
degree `2` and positive `meanNetworkDegree = 2`. -/
theorem mlCycle4Adjacency_properties :
    IsZeroOneAdjacency mlCycle4Adjacency ∧
      mlCycle4Adjacency.IsSymm ∧
      (∀ i : Fin 4, inDegree mlCycle4Adjacency i = 2) ∧
      meanNetworkDegree mlCycle4Adjacency = 2 := by
  have hdeg : ∀ i : Fin 4, inDegree mlCycle4Adjacency i = 2 := fun i => by
    fin_cases i <;>
      · rw [inDegree_apply, Fin.sum_univ_four, mlCycle4Adjacency_def, mlCycle4Adjacency_def,
          mlCycle4Adjacency_def, mlCycle4Adjacency_def]
        norm_num
  refine ⟨fun i j => by rw [mlCycle4Adjacency_def]; split_ifs <;> simp,
    by ext i j; simp only [Matrix.transpose_apply, mlCycle4Adjacency_def, or_comm],
    hdeg, ?_⟩
  rw [← mean_inDegree_eq_meanNetworkDegree, Fin.sum_univ_four, hdeg 0, hdeg 1, hdeg 2, hdeg 3]
  norm_num

/-- Non-degenerate intended-domain sanity witness: on the `4`-neuron symmetric `2`-regular cycle
network (`meanNetworkDegree = 2 > 0`) with synaptic time constant `τ = 20 > 0`, a concrete
spatially homogeneous resting state at `V = -40` mV simultaneously satisfies `IsMLSynapticSolution`
and `IsMLGapSolution` on `[0, 10]` with physiological gating variables strictly inside `(0, 1)` and
`(0, 2)`. -/
theorem mlCycle4_equilibrium_solutions_exist :
    let A := mlCycle4Adjacency
    let mk := meanNetworkDegree A
    let V0 : ℝ := -40
    let n0 : ℝ := mlWInf V0
    let s0 : ℝ := mlSInf V0
    let ε : ℝ := -1
    let τ : ℝ := 20
    let I0_syn : ℝ := mlEquilibriumCurrent V0 - ε * s0
    let I0_gap : ℝ := mlEquilibriumCurrent V0
    0 < mk ∧ n0 ∈ Ioo (0 : ℝ) 1 ∧ s0 ∈ Ioo (0 : ℝ) 2 ∧
      IsMLSynapticSolution A I0_syn 0 ε mk τ 0 10 (fun _ _ => V0) (fun _ _ => n0) (fun _ _ => s0) ∧
      IsMLGapSolution A I0_gap 0 ε mk 0 10 (fun _ _ => V0) (fun _ _ => n0) := by
  rcases mlCycle4Adjacency_properties with ⟨_, _, hdeg, hmk⟩
  dsimp only
  refine ⟨by linarith, mlWInf_bounds (-40), mlSInf_bounds (-40), ?_, ?_⟩
  · refine ⟨by norm_num, fun i t _ => ⟨0, hasDerivWithinAt_const t _ _, ?_⟩,
      fun i t _ => ?_, fun i t _ => ⟨0, hasDerivWithinAt_const t _ _, by ring⟩⟩
    · have hsum : (∑ j : Fin 4, mlCycle4Adjacency i j * mlSInf (-40)) = 2 * mlSInf (-40) := by
        rw [← Finset.sum_mul, ← inDegree_apply, hdeg i]
      rw [mlSynapticVoltageRHS_def, hsum, hmk, mlEquilibriumCurrent_def]; simp; ring
    · rw [show mlRecoveryRHS (-40) (mlWInf (-40)) = 0 by rw [mlRecoveryRHS_def]; simp]
      exact hasDerivWithinAt_const t _ _
  · rw [← isMLSingleSolution_iff_sync_isMLGapSolution (by decide : 0 < 4)]
    refine ⟨by norm_num, fun t _ => ⟨0, hasDerivWithinAt_const t _ _, ?_⟩, fun t _ => ?_⟩
    · rw [mlEquilibriumCurrent_def]; ring
    · rw [show mlRecoveryRHS (-40) (mlWInf (-40)) = 0 by rw [mlRecoveryRHS_def]; simp]
      exact hasDerivWithinAt_const t _ _

end Papers.arxiv_2104_14666

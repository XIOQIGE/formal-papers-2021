module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Duccio Fanelli,
   "Dynamical systems on hypergraphs", arXiv:2104.01973 (v1), https://arxiv.org/abs/2104.01973.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01973.HypergraphOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# High-Order and Diffusive-Like Coupled Dynamics on Hypergraphs

This module formalizes the two coupled dynamical frameworks on hypergraphs from Sections 2.1,
2.2, and 3 of Timoteo Carletti and Duccio Fanelli, *Dynamical systems on hypergraphs*
(`arXiv:2104.01973v1`), together with homogeneous solution invariance, linearization, Kronecker
product representations, and eigenmode projections.

## Main declarations

- `Papers.arxiv_2104_01973.highOrderCoupledRHS`: normalized adjacency-mediated high-order
  coupled vector field $\frac{1}{d_i}\sum_j D_{ij}\mathbf{F}(\mathbf{x}^{(i)}, \mathbf{x}^{(j)})$.
- `Papers.arxiv_2104_01973.highOrderEdgeCoupledRHS`: hyperedge-sum high-order coupled vector
  field normalized by total incident hyperedge weights.
- `Papers.arxiv_2104_01973.highOrderEdgeCoupledRHS_eq_highOrderCoupledRHS`: equivalence between
  the hyperedge-sum and weighted-adjacency formulations when diagonal weights match $\varphi(1)$.
- `Papers.arxiv_2104_01973.highOrderCoupledRHS_const`,
  `Papers.arxiv_2104_01973.hasDerivAt_const_highOrderCoupled`: invariance of homogeneous
  solutions $\mathbf{x}^{(i)}(t) = \mathbf{s}(t)$ under high-order coupling.
- `Papers.arxiv_2104_01973.fderiv_diag_comp`: diagonal chain rule
  $\partial_{\mathbf{x}}(\mathbf{x} \mapsto \mathbf{F}(\mathbf{x}, \mathbf{x})) =
  \mathbf{J}_1 + \mathbf{J}_2$.
- `Papers.arxiv_2104_01973.highOrderLinearizedRHS`,
  `Papers.arxiv_2104_01973.hasFDerivAt_highOrderCoupledRHS`: Fréchet linearization of the
  high-order coupled vector field around a homogeneous state.
- `Papers.arxiv_2104_01973.highOrderKroneckerOp`,
  `Papers.arxiv_2104_01973.highOrderKroneckerOp_mulVec_uncurry`: Kronecker product operator
  $(\mathbf{J}_1 + \mathbf{J}_2)\otimes \mathbf{I}_n + \mathbf{J}_2 \otimes \mathcal{L}$.
- `Papers.arxiv_2104_01973.highOrder_eigenmode_reconstruction`,
  `Papers.arxiv_2104_01973.highOrder_eigenmode_projection`: right-eigenvector mode
  superposition and left-eigenvector modal projection onto
  $\dot{\mathbf{u}}^{(\alpha)} = [\mathbf{J} + \Lambda^{(\alpha)}\mathbf{J}_2]
  \mathbf{u}^{(\alpha)}$.
- `Papers.arxiv_2104_01973.diffusiveCoupledRHS`,
  `Papers.arxiv_2104_01973.diffusiveEdgeCoupledRHS_eq_diffusiveCoupledRHS`: diffusive-like
  hypergraph-coupled vector field and equivalence with its hyperedge-difference sum.
- `Papers.arxiv_2104_01973.diffusiveCoupledRHS_const`,
  `Papers.arxiv_2104_01973.hasDerivAt_const_diffusiveCoupled`: invariance of homogeneous
  solutions under diffusive-like coupling.
- `Papers.arxiv_2104_01973.diffusiveLinearizedRHS`,
  `Papers.arxiv_2104_01973.hasFDerivAt_diffusiveCoupledRHS`: Fréchet linearization of the
  diffusive-like coupled vector field.
- `Papers.arxiv_2104_01973.isHermitian_combHyperLaplacian`,
  `Papers.arxiv_2104_01973.diffusive_eigenmode_reconstruction`,
  `Papers.arxiv_2104_01973.diffusive_eigenmode_projection`: orthonormal eigenbasis
  decomposition of the linearized diffusive-like system.

## Source correspondence

- `CarlettiFanelli.tex:131-164` (``, `\eqref{eq:sysnhg}`, `\eqref{eq:sysnhg2}`):
  high-order coupled ODEs and equivalence between hyperedge-sum and $\mathbf{D}$-matrix forms.
- `CarlettiFanelli.tex:187-245` (``, `\eqref{eq:homsol}`, `\eqref{eq:finalEq}`,
  `\eqref{eq:finalEq2}`, `\eqref{eq:finalEqalpha}`): homogeneous solution invariance, variational
  linearization, Kronecker product formulation, and eigenmode projection.
- `CarlettiFanelli.tex:390-427` (`\eqref{eq:dotxF}`, `\eqref{eq:maineq}`, `\eqref{eq:GLHGlin}`,
  `\eqref{eq:GLHGlinalpha}`): diffusive-like coupled ODEs, homogeneous invariance, linearization,
  and orthonormal eigenbasis projection.
-/

public section

namespace Papers.arxiv_2104_01973

open Matrix BigOperators
open scoped Kronecker

section HighOrderCoupled

variable {V : Type*} (H : Hypergraph V)

private lemma incidenceMatrix_mul_self (i : H.vertexSet) (α : H.edgeSet) :
    incidenceMatrix H i α * incidenceMatrix H i α = incidenceMatrix H i α := by
  classical
  rw [incidenceMatrix_apply]
  split_ifs <;> norm_num

section EdgeWeights

variable [Fintype H.edgeSet]

/-- Off-diagonal hyperedge sum identity: for $i \neq j$, the sum
$\sum_\alpha e_{i\alpha} e_{j\alpha} \varphi(|E_\alpha|)$ equals $D_{ij}$ unconditionally. -/
theorem sum_incidence_mul_phi_eq_weightedAdjMatrix_of_ne (φ : ℕ → ℝ)
    {i j : H.vertexSet} (hij : i ≠ j) :
    ∑ α : H.edgeSet, incidenceMatrix H i α * incidenceMatrix H j α * φ (α : Set V).ncard =
      weightedAdjMatrix H φ i j := by
  rw [weightedAdjMatrix_apply_of_ne H φ hij, rawWeightedAdjMatrix_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- When every hyperedge incident to node $i$ is a singleton (and at least one such singleton
hyperedge exists), the diagonal hyperedge weight sum $\sum_\alpha e_{i\alpha}\varphi(|E_\alpha|)$
equals $\varphi(1)$. -/
theorem sum_incidence_mul_phi_eq_phi_one_of_singleton (φ : ℕ → ℝ) (i : H.vertexSet)
    (hex : ∃ α₀ : H.edgeSet, (i : V) ∈ (α₀ : Set V))
    (hsing : ∀ α : H.edgeSet, (i : V) ∈ (α : Set V) → (α : Set V).ncard = 1) :
    ∑ α : H.edgeSet, incidenceMatrix H i α * φ (α : Set V).ncard = φ 1 := by
  obtain ⟨α₀, hiα₀⟩ := hex
  rw [Finset.sum_eq_single α₀]
  · rw [incidenceMatrix_apply_of_mem H hiα₀, hsing α₀ hiα₀, one_mul]
  · intro α _ hα
    by_cases hiα : (i : V) ∈ (α : Set V)
    · exfalso
      obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp (hsing α₀ hiα₀)
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hsing α hiα)
      have hiw₀ : (i : V) = w₀ := by simpa [hw₀] using hiα₀
      have hiw : (i : V) = w := by simpa [hw] using hiα
      apply hα
      ext x
      rw [hw, hw₀, ← hiw, ← hiw₀]
    · rw [incidenceMatrix_apply_of_notMem H hiα, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ α₀))

end EdgeWeights

variable [Fintype H.vertexSet] [Fintype H.edgeSet]

/-- Normalized high-order adjacency-mediated coupled vector field (`\eqref{eq:sysnhg2}`):
at node $i$, returns $\frac{1}{d_i}\sum_j D_{ij}\mathbf{F}(\mathbf{x}^{(i)}, \mathbf{x}^{(j)})$.
-/
noncomputable def highOrderCoupledRHS {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (F : E → E → E) (x : H.vertexSet → E) (i : H.vertexSet) : E :=
  (nodeWeightedDegree H φ i)⁻¹ •
    ∑ j : H.vertexSet, weightedAdjMatrix H φ i j • F (x i) (x j)

@[simp]
lemma highOrderCoupledRHS_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (F : E → E → E) (x : H.vertexSet → E) (i : H.vertexSet) :
    highOrderCoupledRHS H φ F x i =
      (nodeWeightedDegree H φ i)⁻¹ •
        ∑ j : H.vertexSet, weightedAdjMatrix H φ i j • F (x i) (x j) := by
  unfold highOrderCoupledRHS; rfl

/-- Hyperedge-sum high-order coupled vector field (`\eqref{eq:sysnhg}`): at node $i$, sums
$e_{i\alpha} e_{j\alpha} \varphi(|E_\alpha|)\mathbf{F}(\mathbf{x}^{(i)}, \mathbf{x}^{(j)})$
over all hyperedges $\alpha$ and nodes $j$, normalized by the total incident weight. -/
noncomputable def highOrderEdgeCoupledRHS {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (F : E → E → E) (x : H.vertexSet → E) (i : H.vertexSet) : E :=
  (∑ α : H.edgeSet, ∑ j : H.vertexSet,
      incidenceMatrix H i α * incidenceMatrix H j α * φ (α : Set V).ncard)⁻¹ •
    ∑ α : H.edgeSet, ∑ j : H.vertexSet,
      (incidenceMatrix H i α * incidenceMatrix H j α * φ (α : Set V).ncard) • F (x i) (x j)

@[simp]
lemma highOrderEdgeCoupledRHS_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (F : E → E → E) (x : H.vertexSet → E) (i : H.vertexSet) :
    highOrderEdgeCoupledRHS H φ F x i =
      (∑ α : H.edgeSet, ∑ j : H.vertexSet,
          incidenceMatrix H i α * incidenceMatrix H j α * φ (α : Set V).ncard)⁻¹ •
        ∑ α : H.edgeSet, ∑ j : H.vertexSet,
          (incidenceMatrix H i α * incidenceMatrix H j α * φ (α : Set V).ncard) •
            F (x i) (x j) := by
  unfold highOrderEdgeCoupledRHS; rfl

/-- Equivalence between the hyperedge-sum formulation (`\eqref{eq:sysnhg}`) and the
weighted-adjacency formulation (`\eqref{eq:sysnhg2}`) when the diagonal incident weight sum at
each vertex $i$ matches $D_{ii} = \varphi(1)$. -/
theorem highOrderEdgeCoupledRHS_eq_highOrderCoupledRHS
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (F : E → E → E)
    (hdiag : ∀ i : H.vertexSet,
      ∑ α : H.edgeSet, incidenceMatrix H i α * φ (α : Set V).ncard = φ 1)
    (x : H.vertexSet → E) (i : H.vertexSet) :
    highOrderEdgeCoupledRHS H φ F x i = highOrderCoupledRHS H φ F x i := by
  have hpair : ∀ j : H.vertexSet,
      ∑ α : H.edgeSet, incidenceMatrix H i α * incidenceMatrix H j α * φ (α : Set V).ncard =
        weightedAdjMatrix H φ i j := by
    intro j
    by_cases hij : i = j
    · subst hij
      rw [weightedAdjMatrix_apply_diag, ← hdiag i]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [incidenceMatrix_mul_self]
    · exact sum_incidence_mul_phi_eq_weightedAdjMatrix_of_ne H φ hij
  simp only [highOrderEdgeCoupledRHS_apply, highOrderCoupledRHS_apply, nodeWeightedDegree_def]
  rw [Finset.sum_comm]
  have hden :
      (∑ j : H.vertexSet, ∑ α : H.edgeSet,
        incidenceMatrix H i α * incidenceMatrix H j α * φ (α : Set V).ncard) =
        ∑ j : H.vertexSet, weightedAdjMatrix H φ i j :=
    Finset.sum_congr rfl fun j _ ↦ hpair j
  rw [hden]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, hpair j]

/-- Homogeneous vector field invariance (`\eqref{eq:homsol}`): when $\mathbf{F}(\mathbf{z},
\mathbf{z}) = \mathbf{f}(\mathbf{z})$ and $d_i \neq 0$, evaluating the high-order coupled
vector field at a spatially uniform configuration $\mathbf{x}^{(i)} = \mathbf{s}$ yields
$\mathbf{f}(\mathbf{s})$ at every node $i$. -/
theorem highOrderCoupledRHS_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (f : E → E) (F : E → E → E)
    (hF : ∀ z : E, F z z = f z)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0)
    (s : E) (i : H.vertexSet) :
    highOrderCoupledRHS H φ F (fun _ ↦ s) i = f s := by
  rw [highOrderCoupledRHS_apply]
  simp only [hF]
  rw [← Finset.sum_smul, ← nodeWeightedDegree_def, smul_smul, inv_mul_cancel₀ (hd i), one_smul]

/-- Homogeneous trajectory invariance (`\eqref{eq:homsol}`): if $\mathbf{s}(t)$ solves the
isolated system $\dot{\mathbf{s}}(t) = \mathbf{f}(\mathbf{s}(t))$, then the synchronized
trajectory $\mathbf{x}^{(i)}(t) = \mathbf{s}(t)$ solves the high-order coupled system. -/
theorem hasDerivAt_const_highOrderCoupled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℕ → ℝ) (f : E → E) (F : E → E → E)
    (hF : ∀ z : E, F z z = f z)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0)
    {s : ℝ → E} {t : ℝ} (hs : HasDerivAt s (f (s t)) t) :
    HasDerivAt (fun τ (_ : H.vertexSet) ↦ s τ)
      (highOrderCoupledRHS H φ F (fun _ ↦ s t)) t := by
  rw [hasDerivAt_pi]
  intro i
  rw [highOrderCoupledRHS_const H φ f F hF hd (s t) i]
  exact hs

end HighOrderCoupled

section HighOrderLinearization

/-- Diagonal chain rule (`CarlettiFanelli.tex:231`, $\mathbf{J} = \mathbf{J}_1 + \mathbf{J}_2$):
for a bivariate map $\mathbf{F}$ with partial Fréchet derivatives $\mathbf{J}_1$ and
$\mathbf{J}_2$ at $(\mathbf{s}_0, \mathbf{s}_0)$, the diagonal map
$\mathbf{z} \mapsto \mathbf{F}(\mathbf{z}, \mathbf{z})$ has Fréchet derivative
$\mathbf{J}_1 + \mathbf{J}_2$ at $\mathbf{s}_0$. -/
theorem fderiv_diag_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → E → G} {s₀ : E} {J : E × E →L[ℝ] G} {J₁ J₂ : E →L[ℝ] G}
    (hF : HasFDerivAt (Function.uncurry F) J (s₀, s₀))
    (h₁ : HasFDerivAt (fun z ↦ F z s₀) J₁ s₀)
    (h₂ : HasFDerivAt (fun z ↦ F s₀ z) J₂ s₀) :
    HasFDerivAt (fun z ↦ F z z) (J₁ + J₂) s₀ := by
  have hid : HasFDerivAt (fun z : E ↦ z) (ContinuousLinearMap.id ℝ E) s₀ := hasFDerivAt_id s₀
  have hconst : HasFDerivAt (fun _ : E ↦ s₀) (0 : E →L[ℝ] E) s₀ := hasFDerivAt_const s₀ s₀
  have hcomp : HasFDerivAt (fun z ↦ F z z)
      (J.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) s₀ :=
    HasFDerivAt.comp (f := fun z : E ↦ (z, z)) s₀ hF (hid.prodMk hid)
  have hleft : HasFDerivAt (fun z ↦ F z s₀)
      (J.comp ((ContinuousLinearMap.id ℝ E).prod 0)) s₀ :=
    HasFDerivAt.comp (f := fun z : E ↦ (z, s₀)) s₀ hF (hid.prodMk hconst)
  have hright : HasFDerivAt (fun z ↦ F s₀ z)
      (J.comp ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) s₀ :=
    HasFDerivAt.comp (f := fun z : E ↦ (s₀, z)) s₀ hF (hconst.prodMk hid)
  have hJ₁ : J₁ = J.comp ((ContinuousLinearMap.id ℝ E).prod 0) := h₁.unique hleft
  have hJ₂ : J₂ = J.comp ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) := h₂.unique hright
  have heq : J.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) = J₁ + J₂ := by
    ext v
    rw [hJ₁, hJ₂]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, add_apply]
    have hv : (v, v) = (v, (0 : E)) + ((0 : E), v) := by simp
    rw [hv, map_add]
  rwa [heq] at hcomp

/-- Matrix-Jacobian specialization of the diagonal chain rule for functions on
$\mathbb{R}^d$. -/
theorem fderiv_diag_comp_matrix {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)} {s₀ : Fin d → ℝ}
    {J : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {J₁ J₂ : Matrix (Fin d) (Fin d) ℝ}
    (hF : HasFDerivAt (Function.uncurry F) J (s₀, s₀))
    (h₁ : HasFDerivAt (fun z ↦ F z s₀) J₁.mulVecLin.toContinuousLinearMap s₀)
    (h₂ : HasFDerivAt (fun z ↦ F s₀ z) J₂.mulVecLin.toContinuousLinearMap s₀) :
    HasFDerivAt (fun z ↦ F z z) (J₁ + J₂).mulVecLin.toContinuousLinearMap s₀ := by
  have h := fderiv_diag_comp hF h₁ h₂
  have hsum : J₁.mulVecLin.toContinuousLinearMap + J₂.mulVecLin.toContinuousLinearMap =
      (J₁ + J₂).mulVecLin.toContinuousLinearMap := by
    ext v k
    simp
  rwa [hsum] at h

section Operators

variable {V : Type*} (H : Hypergraph V) [Fintype H.vertexSet] [Fintype H.edgeSet]

/-- Linearized perturbation operator for the high-order coupled system around a homogeneous
state (`CarlettiFanelli.tex:209`), mapping $\mathbf{u}$ to
$i \mapsto (\mathbf{J}_1 + \mathbf{J}_2)\mathbf{u}^{(i)} + \sum_j \mathcal{L}_{ij}\mathbf{J}_2
\mathbf{u}^{(j)}$. -/
noncomputable def highOrderLinearizedRHS {d : ℕ}
    (φ : ℕ → ℝ) (J₁ J₂ : Matrix (Fin d) (Fin d) ℝ) :
    (H.vertexSet → Fin d → ℝ) →L[ℝ] (H.vertexSet → Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦
        (J₁ + J₂) *ᵥ u i +
          ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j • (J₂ *ᵥ u j)
      map_add' := fun u v ↦ by
        ext i k
        simp [Matrix.mulVec_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u ↦ by
        ext i k
        simp only [Matrix.mulVec_smul, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
          smul_eq_mul, RingHom.id_apply, mul_add]
        congr 1
        calc
          (∑ j : H.vertexSet, consensusHyperLaplacian H φ i j * (c * (J₂ *ᵥ u j) k))
            = ∑ j : H.vertexSet, c * (consensusHyperLaplacian H φ i j * (J₂ *ᵥ u j) k) := by
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = c * ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j * (J₂ *ᵥ u j) k :=
                (Finset.mul_sum _ _ _).symm }

@[simp]
lemma highOrderLinearizedRHS_apply {d : ℕ}
    (φ : ℕ → ℝ) (J₁ J₂ : Matrix (Fin d) (Fin d) ℝ)
    (u : H.vertexSet → Fin d → ℝ) (i : H.vertexSet) :
    highOrderLinearizedRHS H φ J₁ J₂ u i =
      (J₁ + J₂) *ᵥ u i +
        ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j • (J₂ *ᵥ u j) := by
  simp [highOrderLinearizedRHS]

/-- Exact Fréchet derivative of `highOrderCoupledRHS H φ F` at a homogeneous configuration
$\mathbf{x}^{(i)} = \mathbf{s}_0$ (`CarlettiFanelli.tex:200-210`). -/
theorem hasFDerivAt_highOrderCoupledRHS {d : ℕ}
    (φ : ℕ → ℝ) {F : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)} {s₀ : Fin d → ℝ}
    {J : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {J₁ J₂ : Matrix (Fin d) (Fin d) ℝ}
    (hF : HasFDerivAt (Function.uncurry F) J (s₀, s₀))
    (h₁ : HasFDerivAt (fun z ↦ F z s₀) J₁.mulVecLin.toContinuousLinearMap s₀)
    (h₂ : HasFDerivAt (fun z ↦ F s₀ z) J₂.mulVecLin.toContinuousLinearMap s₀)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0) :
    HasFDerivAt (highOrderCoupledRHS H φ F)
      (highOrderLinearizedRHS H φ J₁ J₂) (fun _ ↦ s₀) := by
  let proj : H.vertexSet → (H.vertexSet → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
  have hid : HasFDerivAt (fun z : Fin d → ℝ ↦ z)
      (ContinuousLinearMap.id ℝ (Fin d → ℝ)) s₀ := hasFDerivAt_id s₀
  have hconst : HasFDerivAt (fun _ : Fin d → ℝ ↦ s₀)
      (0 : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) s₀ := hasFDerivAt_const s₀ s₀
  have hleft : J₁.mulVecLin.toContinuousLinearMap =
      J.comp ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod 0) :=
    h₁.unique (HasFDerivAt.comp (f := fun z : Fin d → ℝ ↦ (z, s₀)) s₀ hF (hid.prodMk hconst))
  have hright : J₂.mulVecLin.toContinuousLinearMap =
      J.comp ((0 : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ))) :=
    h₂.unique (HasFDerivAt.comp (f := fun z : Fin d → ℝ ↦ (s₀, z)) s₀ hF (hconst.prodMk hid))
  have hJ_eval : ∀ v w : Fin d → ℝ, J (v, w) = J₁ *ᵥ v + J₂ *ᵥ w := by
    intro v w
    have hvw : (v, w) = (v, (0 : Fin d → ℝ)) + ((0 : Fin d → ℝ), w) := by simp
    rw [hvw, map_add]
    have hv : J (v, (0 : Fin d → ℝ)) = J₁ *ᵥ v := by
      have := congrArg (fun L ↦ L v) hleft
      simpa using this.symm
    have hw : J ((0 : Fin d → ℝ), w) = J₂ *ᵥ w := by
      have := congrArg (fun L ↦ L w) hright
      simpa using this.symm
    rw [hv, hw]
  rw [hasFDerivAt_pi']
  intro i
  have hterm : ∀ j : H.vertexSet,
      HasFDerivAt (fun x : H.vertexSet → Fin d → ℝ ↦
        weightedAdjMatrix H φ i j • F (x i) (x j))
        (weightedAdjMatrix H φ i j • (J.comp ((proj i).prod (proj j))))
        (fun _ ↦ s₀) := by
    intro j
    have hij : HasFDerivAt (fun x : H.vertexSet → Fin d → ℝ ↦ (x i, x j))
        ((proj i).prod (proj j)) (fun _ ↦ s₀) :=
      (proj i).hasFDerivAt.prodMk (proj j).hasFDerivAt
    exact (hF.comp (fun _ ↦ s₀) hij).const_smul (weightedAdjMatrix H φ i j)
  have hsum : HasFDerivAt (fun x : H.vertexSet → Fin d → ℝ ↦
      ∑ j : H.vertexSet, weightedAdjMatrix H φ i j • F (x i) (x j))
      (∑ j : H.vertexSet, weightedAdjMatrix H φ i j •
        (J.comp ((proj i).prod (proj j))))
      (fun _ ↦ s₀) :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hscaled := hsum.const_smul (nodeWeightedDegree H φ i)⁻¹
  have hlin_eq :
      (nodeWeightedDegree H φ i)⁻¹ •
        ∑ j : H.vertexSet, weightedAdjMatrix H φ i j •
          (J.comp ((proj i).prod (proj j))) =
        (ContinuousLinearMap.proj (R := ℝ) i).comp (highOrderLinearizedRHS H φ J₁ J₂) := by
    classical
    ext u k
    simp only [proj, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      highOrderLinearizedRHS_apply, consensusHyperLaplacian_apply, hJ_eval, Pi.smul_apply,
      Pi.add_apply, Finset.sum_apply, smul_eq_mul, Matrix.add_mulVec]
    have hsplit :
        ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * ((J₁ *ᵥ u i) k + (J₂ *ᵥ u j) k) =
          (∑ j : H.vertexSet, weightedAdjMatrix H φ i j) * (J₁ *ᵥ u i) k +
            ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * (J₂ *ᵥ u j) k := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsplit, ← nodeWeightedDegree_def]
    have hdelta :
        ∑ j : H.vertexSet,
          (weightedAdjMatrix H φ i j / nodeWeightedDegree H φ i -
            if i = j then (1 : ℝ) else 0) * (J₂ *ᵥ u j) k =
          (∑ j : H.vertexSet,
            (weightedAdjMatrix H φ i j / nodeWeightedDegree H φ i) * (J₂ *ᵥ u j) k) -
            (J₂ *ᵥ u i) k := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hdelta, mul_add, ← mul_assoc, inv_mul_cancel₀ (hd i), one_mul, Finset.mul_sum]
    have hdiv :
        ∑ j : H.vertexSet,
          (nodeWeightedDegree H φ i)⁻¹ * (weightedAdjMatrix H φ i j * (J₂ *ᵥ u j) k) =
          ∑ j : H.vertexSet,
            (weightedAdjMatrix H φ i j / nodeWeightedDegree H φ i) * (J₂ *ᵥ u j) k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv]
      ring
    rw [hdiv]
    ring
  rwa [hlin_eq] at hscaled

end Operators

section Kronecker

variable {V : Type*} (H : Hypergraph V)

/-- Kronecker-product linearized operator (`\eqref{eq:finalEq}`):
$(\mathbf{J}_1 + \mathbf{J}_2)\otimes \mathbf{I}_n + \mathbf{J}_2 \otimes \mathcal{L}$. -/
noncomputable def highOrderKroneckerOp [DecidableEq H.vertexSet] {d : ℕ}
    (J₁ J₂ : Matrix (Fin d) (Fin d) ℝ)
    (L : Matrix H.vertexSet H.vertexSet ℝ) :
    Matrix (Fin d × H.vertexSet) (Fin d × H.vertexSet) ℝ :=
  (J₁ + J₂) ⊗ₖ (1 : Matrix H.vertexSet H.vertexSet ℝ) + J₂ ⊗ₖ L

@[simp]
lemma highOrderKroneckerOp_apply [DecidableEq H.vertexSet] {d : ℕ}
    (J₁ J₂ : Matrix (Fin d) (Fin d) ℝ)
    (L : Matrix H.vertexSet H.vertexSet ℝ)
    (p q : Fin d × H.vertexSet) :
    highOrderKroneckerOp H J₁ J₂ L p q =
      (J₁ + J₂) p.1 q.1 * (if p.2 = q.2 then 1 else 0) + J₂ p.1 q.1 * L p.2 q.2 := by
  simp [highOrderKroneckerOp, Matrix.one_apply]

/-- Rewriting `highOrderKroneckerOp` in terms of $\mathbf{J} = \mathbf{J}_1 + \mathbf{J}_2$
(`\eqref{eq:finalEq2}`). -/
theorem highOrderKroneckerOp_eq_of_add [DecidableEq H.vertexSet] {d : ℕ}
    {J J₁ J₂ : Matrix (Fin d) (Fin d) ℝ} (hJ : J = J₁ + J₂)
    (L : Matrix H.vertexSet H.vertexSet ℝ) :
    highOrderKroneckerOp H J₁ J₂ L =
      J ⊗ₖ (1 : Matrix H.vertexSet H.vertexSet ℝ) + J₂ ⊗ₖ L := by
  rw [highOrderKroneckerOp, hJ]

variable [Fintype H.vertexSet] [Fintype H.edgeSet]

/-- Kronecker-product matrix-vector action identity (`\eqref{eq:finalEq}`): applying
$(\mathbf{J}_1 + \mathbf{J}_2)\otimes \mathbf{I}_n + \mathbf{J}_2 \otimes \mathcal{L}$ to
`Function.uncurry u` reproduces `highOrderLinearizedRHS` componentwise. -/
theorem highOrderKroneckerOp_mulVec_uncurry [DecidableEq H.vertexSet] {d : ℕ}
    (φ : ℕ → ℝ) (J₁ J₂ : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → H.vertexSet → ℝ) (k : Fin d) (i : H.vertexSet) :
    (highOrderKroneckerOp H J₁ J₂ (consensusHyperLaplacian H φ) *ᵥ Function.uncurry u) (k, i) =
      highOrderLinearizedRHS H φ J₁ J₂ (fun j l ↦ u l j) i k := by
  simp only [Matrix.mulVec, dotProduct, highOrderKroneckerOp_apply, Function.uncurry_apply_pair,
    highOrderLinearizedRHS_apply, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Node-indexed variant of `highOrderKroneckerOp_mulVec_uncurry` for
`u : H.vertexSet → Fin d → ℝ`. -/
theorem highOrderKroneckerOp_mulVec_transpose [DecidableEq H.vertexSet] {d : ℕ}
    (φ : ℕ → ℝ) (J₁ J₂ : Matrix (Fin d) (Fin d) ℝ)
    (u : H.vertexSet → Fin d → ℝ) (k : Fin d) (i : H.vertexSet) :
    (highOrderKroneckerOp H J₁ J₂ (consensusHyperLaplacian H φ) *ᵥ
      Function.uncurry (flip u)) (k, i) =
      highOrderLinearizedRHS H φ J₁ J₂ u i k :=
  highOrderKroneckerOp_mulVec_uncurry H φ J₁ J₂ (flip u) k i

/-- Eigenmode superposition (`\eqref{eq:finalEqalpha}`): if $\boldsymbol{\phi}^{(\alpha)}$ is a
right eigenvector of $\mathcal{L}$ with eigenvalue $\Lambda^{(\alpha)}$ and
$\mathbf{u}^{(\alpha)}(t)$ solves $\dot{\mathbf{u}}^{(\alpha)} =
(\mathbf{J} + \Lambda^{(\alpha)}\mathbf{J}_2)\mathbf{u}^{(\alpha)}$, then the separable mode
$\mathbf{u}(t)_{k, i} = u^{(\alpha)}_k(t)\phi^{(\alpha)}_i$ solves the full Kronecker
linearized system. -/
theorem highOrder_eigenmode_reconstruction [DecidableEq H.vertexSet] {d : ℕ}
    (φ : ℕ → ℝ) {J J₁ J₂ : Matrix (Fin d) (Fin d) ℝ} (hJ : J = J₁ + J₂)
    {φ_α : H.vertexSet → ℝ} {Λ : ℝ}
    (heig : consensusHyperLaplacian H φ *ᵥ φ_α = Λ • φ_α)
    {u_α : ℝ → Fin d → ℝ} {t : ℝ}
    (hu : HasDerivAt u_α ((J + Λ • J₂) *ᵥ u_α t) t) :
    HasDerivAt (fun τ (p : Fin d × H.vertexSet) ↦ u_α τ p.1 * φ_α p.2)
      (highOrderKroneckerOp H J₁ J₂ (consensusHyperLaplacian H φ) *ᵥ
        fun p : Fin d × H.vertexSet ↦ u_α t p.1 * φ_α p.2) t := by
  rw [hasDerivAt_pi] at hu ⊢
  rintro ⟨k, i⟩
  have h1 : HasDerivAt (fun τ ↦ u_α τ k * φ_α i)
      (((J + Λ • J₂) *ᵥ u_α t) k * φ_α i) t :=
    (hu k).mul_const (φ_α i)
  have heig_i :
      ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j * φ_α j = Λ * φ_α i := by
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using congr_fun heig i
  have hrhs :
      (highOrderKroneckerOp H J₁ J₂ (consensusHyperLaplacian H φ) *ᵥ
        fun p : Fin d × H.vertexSet ↦ u_α t p.1 * φ_α p.2) (k, i) =
        ((J + Λ • J₂) *ᵥ u_α t) k * φ_α i := by
    calc
      (highOrderKroneckerOp H J₁ J₂ (consensusHyperLaplacian H φ) *ᵥ
          fun p : Fin d × H.vertexSet ↦ u_α t p.1 * φ_α p.2) (k, i)
        = (∑ l : Fin d, ∑ j : H.vertexSet,
            (J₁ + J₂) k l * (if i = j then (1 : ℝ) else 0) * (u_α t l * φ_α j)) +
          ∑ l : Fin d, ∑ j : H.vertexSet,
            J₂ k l * consensusHyperLaplacian H φ i j * (u_α t l * φ_α j) := by
          simp only [Matrix.mulVec, dotProduct, highOrderKroneckerOp_apply, Fintype.sum_prod_type,
            add_mul, Finset.sum_add_distrib]
      _ = (∑ l : Fin d, (J₁ + J₂) k l * u_α t l) * φ_α i +
          (∑ l : Fin d, Λ * J₂ k l * u_α t l) * φ_α i := by
          congr 1
          · rw [Finset.sum_mul Finset.univ (fun l ↦ (J₁ + J₂) k l * u_α t l) (φ_α i)]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp [mul_assoc]
            · intro j _ hji
              simp [Ne.symm hji]
            · intro hi
              exact False.elim (hi (Finset.mem_univ i))
          · rw [Finset.sum_mul Finset.univ (fun l ↦ Λ * J₂ k l * u_α t l) (φ_α i)]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hfactor :
                (∑ j : H.vertexSet,
                  J₂ k l * consensusHyperLaplacian H φ i j * (u_α t l * φ_α j)) =
                  J₂ k l * u_α t l *
                    ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j * φ_α j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            rw [hfactor, heig_i]
            ring
      _ = ((J + Λ • J₂) *ᵥ u_α t) k * φ_α i := by
          rw [← add_mul, ← Finset.sum_add_distrib, hJ]
          congr 1
          simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
  simpa only [hrhs] using h1

/-- Dual modal projection (`\eqref{eq:finalEqalpha}`): if $\boldsymbol{\psi}^{(\alpha)}$ is a
left eigenvector of $\mathcal{L}$ ($\mathcal{L}^\top \boldsymbol{\psi}^{(\alpha)} =
\Lambda^{(\alpha)}\boldsymbol{\psi}^{(\alpha)}$) and $\mathbf{u}(t)$ solves the full Kronecker
linearized system, then the projected amplitude
$u^{(\alpha)}_k(t) = \sum_i \psi^{(\alpha)}_i u_{k, i}(t)$ solves
$\dot{\mathbf{u}}^{(\alpha)} = (\mathbf{J} + \Lambda^{(\alpha)}\mathbf{J}_2)
\mathbf{u}^{(\alpha)}$. -/
theorem highOrder_eigenmode_projection [DecidableEq H.vertexSet] {d : ℕ}
    (φ : ℕ → ℝ) {J J₁ J₂ : Matrix (Fin d) (Fin d) ℝ} (hJ : J = J₁ + J₂)
    {ψ_α : H.vertexSet → ℝ} {Λ : ℝ}
    (heig : (consensusHyperLaplacian H φ)ᵀ *ᵥ ψ_α = Λ • ψ_α)
    {u : ℝ → Fin d × H.vertexSet → ℝ} {t : ℝ}
    (hu : HasDerivAt u
      (highOrderKroneckerOp H J₁ J₂ (consensusHyperLaplacian H φ) *ᵥ u t) t) :
    HasDerivAt (fun τ (k : Fin d) ↦ ∑ i : H.vertexSet, ψ_α i * u τ (k, i))
      ((J + Λ • J₂) *ᵥ fun k : Fin d ↦ ∑ i : H.vertexSet, ψ_α i * u t (k, i)) t := by
  rw [hasDerivAt_pi] at hu ⊢
  intro k
  have hsum : HasDerivAt (fun τ ↦ ∑ i : H.vertexSet, ψ_α i * u τ (k, i))
      (∑ i : H.vertexSet, ψ_α i *
        (highOrderKroneckerOp H J₁ J₂ (consensusHyperLaplacian H φ) *ᵥ u t) (k, i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hu (k, i)).const_mul (ψ_α i)
  have heig_j : ∀ j : H.vertexSet,
      ∑ i : H.vertexSet, consensusHyperLaplacian H φ i j * ψ_α i = Λ * ψ_α j := by
    intro j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, smul_eq_mul] using
      congr_fun heig j
  have hrhs :
      (∑ i : H.vertexSet, ψ_α i *
        (highOrderKroneckerOp H J₁ J₂ (consensusHyperLaplacian H φ) *ᵥ u t) (k, i)) =
        ((J + Λ • J₂) *ᵥ fun l : Fin d ↦ ∑ i : H.vertexSet, ψ_α i * u t (l, i)) k := by
    calc
      (∑ i : H.vertexSet, ψ_α i *
          (highOrderKroneckerOp H J₁ J₂ (consensusHyperLaplacian H φ) *ᵥ u t) (k, i))
        = (∑ i : H.vertexSet, ∑ l : Fin d, ∑ j : H.vertexSet,
            ψ_α i * ((J₁ + J₂) k l * (if i = j then (1 : ℝ) else 0) * u t (l, j))) +
          ∑ i : H.vertexSet, ∑ l : Fin d, ∑ j : H.vertexSet,
            ψ_α i * (J₂ k l * consensusHyperLaplacian H φ i j * u t (l, j)) := by
          simp only [Matrix.mulVec, dotProduct, highOrderKroneckerOp_apply, Fintype.sum_prod_type,
            add_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ = (∑ l : Fin d, (J₁ + J₂) k l * ∑ i : H.vertexSet, ψ_α i * u t (l, i)) +
          ∑ l : Fin d, Λ * J₂ k l * ∑ j : H.vertexSet, ψ_α j * u t (l, j) := by
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp [mul_left_comm]
            · intro j _ hji
              simp [Ne.symm hji]
            · intro hi
              exact False.elim (hi (Finset.mem_univ i))
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hfactor :
                (∑ i : H.vertexSet,
                  ψ_α i * (J₂ k l * consensusHyperLaplacian H φ i j * u t (l, j))) =
                  J₂ k l * u t (l, j) *
                    ∑ i : H.vertexSet, consensusHyperLaplacian H φ i j * ψ_α i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            rw [hfactor, heig_j j]
            ring
      _ = ((J + Λ • J₂) *ᵥ fun l : Fin d ↦ ∑ i : H.vertexSet, ψ_α i * u t (l, i)) k := by
          rw [← Finset.sum_add_distrib, hJ]
          simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
  rwa [hrhs] at hsum

end Kronecker

end HighOrderLinearization

section DiffusiveCoupled

variable {V : Type*} (H : Hypergraph V) [Fintype H.vertexSet] [Fintype H.edgeSet]

/-- Diffusive-like coupled vector field on a hypergraph (`\eqref{eq:maineq}`): at node $i$,
returns $\mathbf{f}(\mathbf{x}_i) + \varepsilon\sum_j L^H_{ij}\mathbf{G}(\mathbf{x}_j)$. -/
noncomputable def diffusiveCoupledRHS {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (ε : ℝ) (f G : E → E) (x : H.vertexSet → E) (i : H.vertexSet) : E :=
  f (x i) + ε • ∑ j : H.vertexSet, combHyperLaplacian H φ i j • G (x j)

@[simp]
lemma diffusiveCoupledRHS_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (ε : ℝ) (f G : E → E) (x : H.vertexSet → E) (i : H.vertexSet) :
    diffusiveCoupledRHS H φ ε f G x i =
      f (x i) + ε • ∑ j : H.vertexSet, combHyperLaplacian H φ i j • G (x j) := by
  unfold diffusiveCoupledRHS; rfl

/-- Hyperedge-difference equivalence (`CarlettiFanelli.tex:399` $\iff$ `\eqref{eq:maineq}`):
summing $e_{i\alpha} e_{j\alpha}\varphi(|E_\alpha|)(\mathbf{G}(\mathbf{x}_j) -
\mathbf{G}(\mathbf{x}_i))$ over all hyperedges $\alpha$ and nodes $j$ unconditionally equals
$\sum_j L^H_{ij}\mathbf{G}(\mathbf{x}_j)$, because the diagonal $j = i$ term vanishes. -/
theorem diffusiveEdgeCoupledRHS_eq_diffusiveCoupledRHS
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (ε : ℝ) (f G : E → E) (x : H.vertexSet → E) (i : H.vertexSet) :
    f (x i) + ε • ∑ α : H.edgeSet, ∑ j : H.vertexSet,
      (incidenceMatrix H i α * incidenceMatrix H j α * φ (α : Set V).ncard) •
        (G (x j) - G (x i)) =
      diffusiveCoupledRHS H φ ε f G x i := by
  classical
  rw [diffusiveCoupledRHS_apply]
  congr 2
  rw [Finset.sum_comm]
  have h1 :
      (∑ j : H.vertexSet, ∑ α : H.edgeSet,
        (incidenceMatrix H i α * incidenceMatrix H j α * φ (α : Set V).ncard) •
          (G (x j) - G (x i))) =
        ∑ j : H.vertexSet, weightedAdjMatrix H φ i j • (G (x j) - G (x i)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [sum_incidence_mul_phi_eq_weightedAdjMatrix_of_ne H φ hij]
  have hlhs :
      (∑ j : H.vertexSet, weightedAdjMatrix H φ i j • (G (x j) - G (x i))) =
        (∑ j : H.vertexSet, weightedAdjMatrix H φ i j • G (x j)) -
          nodeWeightedDegree H φ i • G (x i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← nodeWeightedDegree_def]
  have hrhs :
      (∑ j : H.vertexSet, combHyperLaplacian H φ i j • G (x j)) =
        (∑ j : H.vertexSet, weightedAdjMatrix H φ i j • G (x j)) -
          nodeWeightedDegree H φ i • G (x i) := by
    simp only [combHyperLaplacian_apply, sub_smul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [h1, hlhs, hrhs]

/-- Zero row-sum property of the combinatorial higher-order Laplacian
$\sum_j L^H_{ij} = 0$ (`CarlettiFanelli.tex:413`). -/
theorem combHyperLaplacian_row_sum (φ : ℕ → ℝ) (i : H.vertexSet) :
    ∑ j : H.vertexSet, combHyperLaplacian H φ i j = 0 := by
  classical
  simp only [combHyperLaplacian_apply, Finset.sum_sub_distrib, ← nodeWeightedDegree_def]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Homogeneous vector field invariance (`CarlettiFanelli.tex:413`): evaluating the
diffusive-like coupled vector field at a spatially uniform state $\mathbf{x}_i = \mathbf{s}$
returns $\mathbf{f}(\mathbf{s})$. -/
theorem diffusiveCoupledRHS_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℕ → ℝ) (ε : ℝ) (f G : E → E) (s : E) (i : H.vertexSet) :
    diffusiveCoupledRHS H φ ε f G (fun _ ↦ s) i = f s := by
  rw [diffusiveCoupledRHS_apply, ← Finset.sum_smul, combHyperLaplacian_row_sum, zero_smul,
    smul_zero, add_zero]

/-- Homogeneous trajectory invariance (`CarlettiFanelli.tex:413`): if $\mathbf{s}(t)$ solves
$\dot{\mathbf{s}}(t) = \mathbf{f}(\mathbf{s}(t))$, then $\mathbf{x}_i(t) = \mathbf{s}(t)$
solves the diffusive-like coupled system. -/
theorem hasDerivAt_const_diffusiveCoupled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℕ → ℝ) (ε : ℝ) (f G : E → E)
    {s : ℝ → E} {t : ℝ} (hs : HasDerivAt s (f (s t)) t) :
    HasDerivAt (fun τ (_ : H.vertexSet) ↦ s τ)
      (diffusiveCoupledRHS H φ ε f G (fun _ ↦ s t)) t := by
  rw [hasDerivAt_pi]
  intro i
  rw [diffusiveCoupledRHS_const H φ ε f G (s t) i]
  exact hs

/-- Linearized perturbation operator for the diffusive-like coupled system (`\eqref{eq:GLHGlin}`):
maps $\mathbf{u}$ to $i \mapsto \mathbf{J}\mathbf{u}_i + \varepsilon\sum_j L^H_{ij}
\mathbf{J}_{\mathbf{G}}\mathbf{u}_j$. -/
noncomputable def diffusiveLinearizedRHS {d : ℕ}
    (φ : ℕ → ℝ) (ε : ℝ) (J JG : Matrix (Fin d) (Fin d) ℝ) :
    (H.vertexSet → Fin d → ℝ) →L[ℝ] (H.vertexSet → Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦
        J *ᵥ u i + ε • ∑ j : H.vertexSet, combHyperLaplacian H φ i j • (JG *ᵥ u j)
      map_add' := fun u v ↦ by
        ext i k
        simp [Matrix.mulVec_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u ↦ by
        ext i k
        simp only [Matrix.mulVec_smul, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
          smul_eq_mul, RingHom.id_apply, mul_add]
        congr 1
        calc
          ε * ∑ j : H.vertexSet, combHyperLaplacian H φ i j * (c * (JG *ᵥ u j) k)
            = ε * ∑ j : H.vertexSet, c * (combHyperLaplacian H φ i j * (JG *ᵥ u j) k) := by
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = c * (ε * ∑ j : H.vertexSet, combHyperLaplacian H φ i j * (JG *ᵥ u j) k) := by
                rw [← Finset.mul_sum]
                ring }

@[simp]
lemma diffusiveLinearizedRHS_apply {d : ℕ}
    (φ : ℕ → ℝ) (ε : ℝ) (J JG : Matrix (Fin d) (Fin d) ℝ)
    (u : H.vertexSet → Fin d → ℝ) (i : H.vertexSet) :
    diffusiveLinearizedRHS H φ ε J JG u i =
      J *ᵥ u i + ε • ∑ j : H.vertexSet, combHyperLaplacian H φ i j • (JG *ᵥ u j) := by
  simp [diffusiveLinearizedRHS]

/-- Exact Fréchet derivative of `diffusiveCoupledRHS H φ ε f G` at a homogeneous configuration
$\mathbf{x}_i = \mathbf{s}_0$ (`\eqref{eq:GLHGlin}`). -/
theorem hasFDerivAt_diffusiveCoupledRHS {d : ℕ}
    (φ : ℕ → ℝ) (ε : ℝ)
    {f G : (Fin d → ℝ) → (Fin d → ℝ)} {s₀ : Fin d → ℝ}
    {J JG : Matrix (Fin d) (Fin d) ℝ}
    (hf : HasFDerivAt f J.mulVecLin.toContinuousLinearMap s₀)
    (hG : HasFDerivAt G JG.mulVecLin.toContinuousLinearMap s₀) :
    HasFDerivAt (diffusiveCoupledRHS H φ ε f G)
      (diffusiveLinearizedRHS H φ ε J JG) (fun _ ↦ s₀) := by
  let proj : H.vertexSet → (H.vertexSet → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
  rw [hasFDerivAt_pi']
  intro i
  have hf_i := hf.comp (fun _ : H.vertexSet ↦ s₀) (proj i).hasFDerivAt
  have hG_sum : HasFDerivAt (fun x : H.vertexSet → Fin d → ℝ ↦
      ∑ j : H.vertexSet, combHyperLaplacian H φ i j • G (x j))
      (∑ j : H.vertexSet, combHyperLaplacian H φ i j •
        (JG.mulVecLin.toContinuousLinearMap.comp (proj j)))
      (fun _ ↦ s₀) :=
    HasFDerivAt.fun_sum fun j _ ↦
      (hG.comp (fun _ : H.vertexSet ↦ s₀) (proj j).hasFDerivAt).const_smul
        (combHyperLaplacian H φ i j)
  have htot := hf_i.add (hG_sum.const_smul ε)
  have hlin_eq :
      J.mulVecLin.toContinuousLinearMap.comp (proj i) +
        ε • ∑ j : H.vertexSet, combHyperLaplacian H φ i j •
          (JG.mulVecLin.toContinuousLinearMap.comp (proj j)) =
        (ContinuousLinearMap.proj (R := ℝ) i).comp (diffusiveLinearizedRHS H φ ε J JG) := by
    ext u k
    simp [proj, diffusiveLinearizedRHS_apply]
  rwa [hlin_eq] at htot

/-- Orthonormal eigenmode reconstruction (`\eqref{eq:GLHGlinalpha}`): if $\mathbf{y}_\alpha(t)$
solves $\dot{\mathbf{y}}_\alpha = [\mathbf{J} + \varepsilon\Lambda^{(\alpha)}_H
\mathbf{J}_{\mathbf{G}}]\mathbf{y}_\alpha$, then the separable mode
$\mathbf{u}_i(t) = \phi_H^{(\alpha)}(i)\,\mathbf{y}_\alpha(t)$ solves the linearized
diffusive-like system. -/
theorem diffusive_eigenmode_reconstruction [DecidableEq H.vertexSet] {d : ℕ}
    (φ : ℕ → ℝ) (ε : ℝ) (J JG : Matrix (Fin d) (Fin d) ℝ)
    (hL : (combHyperLaplacian H φ).IsHermitian) (α : H.vertexSet)
    {y_α : ℝ → Fin d → ℝ} {t : ℝ}
    (hy : HasDerivAt y_α ((J + (ε * hL.eigenvalues α) • JG) *ᵥ y_α t) t) :
    HasDerivAt (fun τ (i : H.vertexSet) (k : Fin d) ↦ hL.eigenvectorBasis α i * y_α τ k)
      (diffusiveLinearizedRHS H φ ε J JG
        (fun i k ↦ hL.eigenvectorBasis α i * y_α t k)) t := by
  rw [hasDerivAt_pi] at hy ⊢
  intro i
  rw [hasDerivAt_pi]
  intro k
  have h1 : HasDerivAt (fun τ ↦ hL.eigenvectorBasis α i * y_α τ k)
      (hL.eigenvectorBasis α i * ((J + (ε * hL.eigenvalues α) • JG) *ᵥ y_α t) k) t :=
    (hy k).const_mul (hL.eigenvectorBasis α i)
  have heig_i :
      ∑ j : H.vertexSet, combHyperLaplacian H φ i j * hL.eigenvectorBasis α j =
        hL.eigenvalues α * hL.eigenvectorBasis α i := by
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using
      congr_fun (hL.mulVec_eigenvectorBasis α) i
  have hrhs :
      diffusiveLinearizedRHS H φ ε J JG
        (fun j l ↦ hL.eigenvectorBasis α j * y_α t l) i k =
        hL.eigenvectorBasis α i * ((J + (ε * hL.eigenvalues α) • JG) *ᵥ y_α t) k := by
    calc
      diffusiveLinearizedRHS H φ ε J JG
          (fun j l ↦ hL.eigenvectorBasis α j * y_α t l) i k
        = (∑ l : Fin d, J k l * (hL.eigenvectorBasis α i * y_α t l)) +
          ε * ∑ j : H.vertexSet, ∑ l : Fin d,
            combHyperLaplacian H φ i j * (JG k l * (hL.eigenvectorBasis α j * y_α t l)) := by
          simp only [diffusiveLinearizedRHS_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      _ = hL.eigenvectorBasis α i * (∑ l : Fin d, J k l * y_α t l) +
          hL.eigenvectorBasis α i * ∑ l : Fin d, ε * hL.eigenvalues α * JG k l * y_α t l := by
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
          · rw [Finset.sum_comm]
            have hswap :
                (∑ l : Fin d, ∑ j : H.vertexSet,
                  combHyperLaplacian H φ i j * (JG k l * (hL.eigenvectorBasis α j * y_α t l))) =
                  ∑ l : Fin d, JG k l * y_α t l *
                    ∑ j : H.vertexSet, combHyperLaplacian H φ i j * hL.eigenvectorBasis α j := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            rw [hswap, heig_i, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
      _ = hL.eigenvectorBasis α i * ((J + (ε * hL.eigenvalues α) • JG) *ᵥ y_α t) k := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
  simpa only [hrhs] using h1

/-- Orthonormal eigenbasis projection (`\eqref{eq:GLHGlinalpha}`): if $\mathbf{u}(t)$ solves
the linearized diffusive-like system (`\eqref{eq:GLHGlin}`), then its orthogonal projection
$\mathbf{y}_\alpha(t) = \sum_i \phi_H^{(\alpha)}(i)\,\mathbf{u}_i(t)$ onto the $\alpha$-th
eigenvector of $\mathbf{L}^H$ solves
$\dot{\mathbf{y}}_\alpha = [\mathbf{J} + \varepsilon\Lambda^{(\alpha)}_H
\mathbf{J}_{\mathbf{G}}]\mathbf{y}_\alpha$. -/
theorem diffusive_eigenmode_projection [DecidableEq H.vertexSet] {d : ℕ}
    (φ : ℕ → ℝ) (ε : ℝ) (J JG : Matrix (Fin d) (Fin d) ℝ)
    (hL : (combHyperLaplacian H φ).IsHermitian) (α : H.vertexSet)
    {u : ℝ → H.vertexSet → Fin d → ℝ} {t : ℝ}
    (hu : HasDerivAt u (diffusiveLinearizedRHS H φ ε J JG (u t)) t) :
    HasDerivAt (fun τ (k : Fin d) ↦ ∑ i : H.vertexSet, hL.eigenvectorBasis α i * u τ i k)
      ((J + (ε * hL.eigenvalues α) • JG) *ᵥ
        fun k : Fin d ↦ ∑ i : H.vertexSet, hL.eigenvectorBasis α i * u t i k) t := by
  rw [hasDerivAt_pi] at hu ⊢
  intro k
  have hsum : HasDerivAt (fun τ ↦ ∑ i : H.vertexSet, hL.eigenvectorBasis α i * u τ i k)
      (∑ i : H.vertexSet, hL.eigenvectorBasis α i *
        diffusiveLinearizedRHS H φ ε J JG (u t) i k) t :=
    HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp (hu i)) k).const_mul (hL.eigenvectorBasis α i)
  have hsym : ∀ i j : H.vertexSet,
      combHyperLaplacian H φ i j = combHyperLaplacian H φ j i := by
    intro i j
    have h := congr_fun (congr_fun hL.eq j) i
    simpa [Matrix.conjTranspose_apply] using h
  have heig_j : ∀ j : H.vertexSet,
      ∑ i : H.vertexSet, combHyperLaplacian H φ j i * hL.eigenvectorBasis α i =
        hL.eigenvalues α * hL.eigenvectorBasis α j := by
    intro j
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using
      congr_fun (hL.mulVec_eigenvectorBasis α) j
  have hrhs :
      (∑ i : H.vertexSet, hL.eigenvectorBasis α i *
        diffusiveLinearizedRHS H φ ε J JG (u t) i k) =
        ((J + (ε * hL.eigenvalues α) • JG) *ᵥ
          fun l : Fin d ↦ ∑ i : H.vertexSet, hL.eigenvectorBasis α i * u t i l) k := by
    calc
      (∑ i : H.vertexSet, hL.eigenvectorBasis α i *
          diffusiveLinearizedRHS H φ ε J JG (u t) i k)
        = (∑ i : H.vertexSet, ∑ l : Fin d, hL.eigenvectorBasis α i * (J k l * u t i l)) +
          ∑ i : H.vertexSet, ∑ j : H.vertexSet, ∑ l : Fin d,
            hL.eigenvectorBasis α i *
              (ε * (combHyperLaplacian H φ i j * (JG k l * u t j l))) := by
          simp only [diffusiveLinearizedRHS_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
            Finset.sum_add_distrib]
      _ = (∑ l : Fin d, J k l * ∑ i : H.vertexSet, hL.eigenvectorBasis α i * u t i l) +
          ∑ l : Fin d, ε * hL.eigenvalues α * JG k l *
            ∑ j : H.vertexSet, hL.eigenvectorBasis α j * u t j l := by
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          · have hswap1 : ∀ j : H.vertexSet,
                (∑ i : H.vertexSet, ∑ l : Fin d,
                  hL.eigenvectorBasis α i *
                    (ε * (combHyperLaplacian H φ i j * (JG k l * u t j l)))) =
                  ∑ l : Fin d, ∑ i : H.vertexSet,
                    hL.eigenvectorBasis α i *
                      (ε * (combHyperLaplacian H φ i j * (JG k l * u t j l))) :=
              fun _ ↦ Finset.sum_comm
            rw [Finset.sum_comm]
            simp_rw [hswap1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hfactor :
                (∑ i : H.vertexSet, hL.eigenvectorBasis α i *
                  (ε * (combHyperLaplacian H φ i j * (JG k l * u t j l)))) =
                  ε * JG k l * u t j l *
                    ∑ i : H.vertexSet, combHyperLaplacian H φ j i * hL.eigenvectorBasis α i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hsym i j]
              ring
            rw [hfactor, heig_j j]
            ring
      _ = ((J + (ε * hL.eigenvalues α) • JG) *ᵥ
            fun l : Fin d ↦ ∑ i : H.vertexSet, hL.eigenvectorBasis α i * u t i l) k := by
          rw [← Finset.sum_add_distrib]
          simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
  rwa [hrhs] at hsum

end DiffusiveCoupled

end Papers.arxiv_2104_01973

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Peimeng Yin, "Energy stable
   Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows",
   arXiv:2101.00152, https://arxiv.org/abs/2101.00152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_00152.DGSpace

import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Penalty-Free DG Bilinear Form, Transversal Symmetry, and Green Consistency

This module formalizes the interface average and jump operators, the unified penalty-free
symmetric bilinear form $G(w, v)$ covering homogeneous Neumann ($\theta = 0$) and periodic
($\theta = 1$) boundary conditions, orientation-independent transversal equivalence, and exact
Green consistency with $\mathcal{L} = -(\Delta + a)$ in Lean under standard Lean axioms for Hailiang
Liu and Peimeng Yin, *Energy stable Runge-Kutta discontinuous Galerkin schemes for fourth order
gradient flows* (`arXiv:2101.00152v1`).

## Main declarations

* `Papers.arxiv_2101_00152.interfaceAvg`, `Papers.arxiv_2101_00152.interfaceJump`,
  `Papers.arxiv_2101_00152.interfaceFluxIntegrand`,
  `Papers.arxiv_2101_00152.facetPairFlux`: interface average $\{v\} = \frac{1}{2}(v_1 + v_2)$,
  jump $[v] = v_2 - v_1$, and symmetric facet flux integrand
  $\{\partial_\nu w\}[v] + [w]\{\partial_\nu v\}$.
* `Papers.arxiv_2101_00152.dgVolumeForm`, `Papers.arxiv_2101_00152.dgInteriorForm`,
  `Papers.arxiv_2101_00152.dgBoundaryForm`, `Papers.arxiv_2101_00152.dgBilinearForm`,
  `Papers.arxiv_2101_00152.dgBilinearFormNeumann`,
  `Papers.arxiv_2101_00152.dgBilinearForm_symm`: volume, interior-interface, and periodic
  boundary parts of the penalty-free DG bilinear form $G(w, v)$ and its symmetry.
* `Papers.arxiv_2101_00152.dgInteriorForm_eq_sum_transversal`: orientation-independence of the
  interior-interface sum over any half-facet transversal.
* `Papers.arxiv_2101_00152.IsPeriodicBoundaryPairing`,
  `Papers.arxiv_2101_00152.dgBilinearFormNeumann_eq_setIntegral_of_smooth`,
  `Papers.arxiv_2101_00152.dgBilinearForm_periodic_eq_setIntegral_of_smooth`: exact Green
  consistency $G(w, v) = \sum_K \int_K (-\Delta w_K - a w_K) v_K\,\mathrm{d}x$ for globally
  $C^1$-smooth $w \in V_h$ under Neumann ($\theta = 0$) and periodic ($\theta = 1$) boundary
  conditions against arbitrary discontinuous $v \in V_h$.

## Source correspondence

In `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):

* Section 2, average $\{\cdot\}$, jump $[\cdot]$, and equation `(2.3)`: `interfaceAvg`,
  `interfaceJump`, `dgVolumeForm`, `dgInteriorForm`, `dgBoundaryForm`, `dgBilinearForm`,
  `dgBilinearFormNeumann`, `dgBilinearForm_symm`, `dgInteriorForm_eq_sum_transversal`,
  `dgBilinearFormNeumann_eq_setIntegral_of_smooth`,
  `dgBilinearForm_periodic_eq_setIntegral_of_smooth`.

## Formalization Notes

None for Section 2 (`(2.3)`).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00152

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section PenaltyFreeBilinearForm

/-- Interface average operator $\{v\} = \frac{1}{2}(v_1 + v_2)$ across a facet. -/
def interfaceAvg (v₁ v₂ : ℝ) : ℝ := (1 / 2 : ℝ) * (v₁ + v₂)

theorem interfaceAvg_def (v₁ v₂ : ℝ) : interfaceAvg v₁ v₂ = (1 / 2 : ℝ) * (v₁ + v₂) := rfl

@[grind =]
theorem interfaceAvg_comm (v₁ v₂ : ℝ) : interfaceAvg v₁ v₂ = interfaceAvg v₂ v₁ := by
  simp [interfaceAvg_def, add_comm]

@[simp, grind =]
theorem interfaceAvg_self (v : ℝ) : interfaceAvg v v = v := by
  simp [interfaceAvg_def]; ring

theorem interfaceAvg_neg (v₁ v₂ : ℝ) : interfaceAvg (-v₁) (-v₂) = -interfaceAvg v₁ v₂ := by
  simp [interfaceAvg_def]; ring

/-- Interface jump operator $[v] = v_2 - v_1$ across a facet oriented from cell $1$ to cell $2$. -/
def interfaceJump (v₁ v₂ : ℝ) : ℝ := v₂ - v₁

theorem interfaceJump_def (v₁ v₂ : ℝ) : interfaceJump v₁ v₂ = v₂ - v₁ := rfl

@[simp, grind =]
theorem interfaceJump_self (v : ℝ) : interfaceJump v v = 0 := by
  simp [interfaceJump_def]

theorem interfaceJump_swap (v₁ v₂ : ℝ) : interfaceJump v₂ v₁ = -interfaceJump v₁ v₂ := by
  simp [interfaceJump_def]

/-- Interface flux integrand $\{\partial_\nu w\}[v] + [w]\{\partial_\nu v\}$ given one-sided
values and normal derivatives along the unit normal $\nu_{1 \to 2}$. -/
def interfaceFluxIntegrand (w₁ w₂ dw₁ dw₂ v₁ v₂ dv₁ dv₂ : ℝ) : ℝ :=
  interfaceAvg dw₁ dw₂ * interfaceJump v₁ v₂ + interfaceJump w₁ w₂ * interfaceAvg dv₁ dv₂

theorem interfaceFluxIntegrand_def (w₁ w₂ dw₁ dw₂ v₁ v₂ dv₁ dv₂ : ℝ) :
    interfaceFluxIntegrand w₁ w₂ dw₁ dw₂ v₁ v₂ dv₁ dv₂ =
      interfaceAvg dw₁ dw₂ * interfaceJump v₁ v₂ +
        interfaceJump w₁ w₂ * interfaceAvg dv₁ dv₂ :=
  rfl

theorem interfaceFluxIntegrand_symm (w₁ w₂ dw₁ dw₂ v₁ v₂ dv₁ dv₂ : ℝ) :
    interfaceFluxIntegrand w₁ w₂ dw₁ dw₂ v₁ v₂ dv₁ dv₂ =
      interfaceFluxIntegrand v₁ v₂ dv₁ dv₂ w₁ w₂ dw₁ dw₂ := by
  simp only [interfaceFluxIntegrand_def]; ring

theorem interfaceFluxIntegrand_flip (w₁ w₂ dw₁ dw₂ v₁ v₂ dv₁ dv₂ : ℝ) :
    interfaceFluxIntegrand w₂ w₁ (-dw₂) (-dw₁) v₂ v₁ (-dv₂) (-dv₁) =
      interfaceFluxIntegrand w₁ w₂ dw₁ dw₂ v₁ v₂ dv₁ dv₂ := by
  simp only [interfaceFluxIntegrand_def, interfaceAvg_def, interfaceJump_def]; ring

theorem interfaceFluxIntegrand_eq_green_of_continuous (w dw₁ dw₂ v₁ v₂ dv₁ dv₂ : ℝ)
    (hdw : dw₁ = dw₂) :
    interfaceFluxIntegrand w w dw₁ dw₂ v₁ v₂ dv₁ dv₂ = dw₂ * v₂ - dw₁ * v₁ := by
  subst hdw
  simp only [interfaceFluxIntegrand_def, interfaceAvg_def, interfaceJump_def]; ring

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Directed facet flux integrand between half-facet `p = (K₁, i₁)` and partner `q = (K₂, i₂)`
with spatial offset `δ` (`δ = 0` for interior facets, periodic translation `δ` for boundary
facets), evaluated at `x ∈ F_p` (and `x + δ ∈ F_q`). -/
def facetPairFlux [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w v : dgSubmodule hmesh k) (p q : MeshSimplex[d] × Fin (d + 1)) (δ : Euc[d]) (x : Euc[d]) :
    ℝ := by
  classical
  exact if h : p.1 ∈ mesh ∧ q.1 ∈ mesh then
    let w₁ : Euc[d] → ℝ := dgCellPoly hmesh h.1 w
    let w₂ : Euc[d] → ℝ := dgCellPoly hmesh h.2 w
    let v₁ : Euc[d] → ℝ := dgCellPoly hmesh h.1 v
    let v₂ : Euc[d] → ℝ := dgCellPoly hmesh h.2 v
    let ν := FiniteElement.simplexOutwardNormal p.1 p.2
    interfaceFluxIntegrand
      (w₁ x) (w₂ (x + δ)) (⟪∇ w₁ x, ν⟫_ℝ) (⟪∇ w₂ (x + δ), ν⟫_ℝ)
      (v₁ x) (v₂ (x + δ)) (⟪∇ v₁ x, ν⟫_ℝ) (⟪∇ v₂ (x + δ), ν⟫_ℝ)
  else 0

private lemma poly_grad_add {k : ℕ} (p₁ p₂ : Module.polyFunSubmodule Euc[d] k) (x : Euc[d]) :
    ∇ ((p₁ : Euc[d] → ℝ) + (p₂ : Euc[d] → ℝ)) x =
      ∇ (p₁ : Euc[d] → ℝ) x + ∇ (p₂ : Euc[d] → ℝ) x := by
  have hd₁ :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p₁.2).1 x
  have hd₂ :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p₂.2).1 x
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left, inner_gradient_left, inner_gradient_left, inner_gradient_left]
  change fderiv ℝ ((p₁ : Euc[d] → ℝ) + (p₂ : Euc[d] → ℝ)) x v = _
  rw [(hd₁.hasFDerivAt.add hd₂.hasFDerivAt).fderiv, add_apply]

private lemma poly_grad_smul {k : ℕ} (c : ℝ) (p : Module.polyFunSubmodule Euc[d] k)
    (x : Euc[d]) :
    ∇ (c • (p : Euc[d] → ℝ)) x = c • ∇ (p : Euc[d] → ℝ) x := by
  have hd := (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.2).1 x
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  change fderiv ℝ (c • (p : Euc[d] → ℝ)) x v = _
  rw [(hd.hasFDerivAt.const_smul c).fderiv, smul_apply, smul_eq_mul]

private lemma integrableOn_poly_closedInterior (T : MeshSimplex[d])
    {f : Euc[d] → ℝ} (hf : Continuous f) :
    IntegrableOn f T.closedInterior volume :=
  hf.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior T)

private lemma continuous_poly_grad {k : ℕ} (p : Module.polyFunSubmodule Euc[d] k) :
    Continuous (∇ (p : Euc[d] → ℝ)) :=
  (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.2).2

private lemma integrableOn_simplexFace_continuous [NeZero d] {T : MeshSimplex[d]}
    {i : Fin (d + 1)} {f : Euc[d] → ℝ} (hf : Continuous f) :
    IntegrableOn f (FiniteElement.simplexFace T i) μHE[d - 1] := by
  have : IsFiniteMeasure ((μHE[d - 1]).restrict (FiniteElement.simplexFace T i)) :=
    ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  obtain ⟨M, hM⟩ := (FiniteElement.isCompact_simplexFace T i).exists_bound_of_continuousOn
    hf.continuousOn
  exact (memLp_top_of_bound (hf.continuousOn.aestronglyMeasurable_of_subset_isCompact
    (FiniteElement.isCompact_simplexFace T i) (FiniteElement.measurableSet_simplexFace T i)
    Subset.rfl) M ((ae_restrict_iff' (FiniteElement.measurableSet_simplexFace T i)).mpr
      (.of_forall hM))).integrable le_top

private lemma facetPairFlux_continuous [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ} (w v : dgSubmodule hmesh k)
    (p q : MeshSimplex[d] × Fin (d + 1)) (δ : Euc[d]) :
    Continuous (facetPairFlux hmesh w v p q δ) := by
  change Continuous (fun x ↦ facetPairFlux hmesh w v p q δ x)
  simp only [facetPairFlux]
  split_ifs with h
  · have hcp : ∀ {T : MeshSimplex[d]} (hT : T ∈ mesh) (u : dgSubmodule hmesh k) (s : Euc[d]),
        Continuous (fun x ↦ (dgCellPoly hmesh hT u : Euc[d] → ℝ) (x + s)) := fun hT u s ↦
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (dgCellPoly hmesh hT u).2).1.continuous.comp (continuous_id.add continuous_const)
    have hcg : ∀ {T : MeshSimplex[d]} (hT : T ∈ mesh) (u : dgSubmodule hmesh k) (s : Euc[d]),
        Continuous (fun x ↦ ⟪∇ (dgCellPoly hmesh hT u : Euc[d] → ℝ) (x + s),
          FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ) := fun hT u s ↦
      ((continuous_poly_grad _).comp (continuous_id.add continuous_const)).inner continuous_const
    have hw₁ : Continuous (fun x ↦ (dgCellPoly hmesh h.1 w : Euc[d] → ℝ) x) := by
      simpa only [add_zero] using hcp h.1 w 0
    have hw₂ := hcp h.2 w δ
    have hv₁ : Continuous (fun x ↦ (dgCellPoly hmesh h.1 v : Euc[d] → ℝ) x) := by
      simpa only [add_zero] using hcp h.1 v 0
    have hv₂ := hcp h.2 v δ
    have hgw₁ : Continuous (fun x ↦ ⟪∇ (dgCellPoly hmesh h.1 w : Euc[d] → ℝ) x,
        FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ) := by
      simpa only [add_zero] using hcg h.1 w 0
    have hgw₂ := hcg h.2 w δ
    have hgv₁ : Continuous (fun x ↦ ⟪∇ (dgCellPoly hmesh h.1 v : Euc[d] → ℝ) x,
        FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ) := by
      simpa only [add_zero] using hcg h.1 v 0
    have hgv₂ := hcg h.2 v δ
    simp only [interfaceFluxIntegrand_def, interfaceAvg_def, interfaceJump_def]
    exact (((continuous_const.mul (hgw₁.add hgw₂)).mul (hv₂.sub hv₁)).add
      ((hw₂.sub hw₁).mul (continuous_const.mul (hgv₁.add hgv₂))))
  · exact continuous_const

private lemma facetPairFlux_add_left [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w₁ w₂ v : dgSubmodule hmesh k) (p q : MeshSimplex[d] × Fin (d + 1)) (δ x : Euc[d]) :
    facetPairFlux hmesh (w₁ + w₂) v p q δ x =
      facetPairFlux hmesh w₁ v p q δ x + facetPairFlux hmesh w₂ v p q δ x := by
  simp only [facetPairFlux]
  split_ifs with h
  · simp only [map_add, Submodule.coe_add, Pi.add_apply, poly_grad_add, inner_add_left,
      interfaceFluxIntegrand_def, interfaceAvg_def, interfaceJump_def]; ring
  · ring

private lemma facetPairFlux_smul_left [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (c : ℝ) (w v : dgSubmodule hmesh k) (p q : MeshSimplex[d] × Fin (d + 1)) (δ x : Euc[d]) :
    facetPairFlux hmesh (c • w) v p q δ x = c * facetPairFlux hmesh w v p q δ x := by
  simp only [facetPairFlux]
  split_ifs with h
  · simp only [map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, poly_grad_smul,
      real_inner_smul_left, interfaceFluxIntegrand_def, interfaceAvg_def, interfaceJump_def]; ring
  · ring

private lemma facetPairFlux_add_right [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w v₁ v₂ : dgSubmodule hmesh k) (p q : MeshSimplex[d] × Fin (d + 1)) (δ x : Euc[d]) :
    facetPairFlux hmesh w (v₁ + v₂) p q δ x =
      facetPairFlux hmesh w v₁ p q δ x + facetPairFlux hmesh w v₂ p q δ x := by
  simp only [facetPairFlux]
  split_ifs with h
  · simp only [map_add, Submodule.coe_add, Pi.add_apply, poly_grad_add, inner_add_left,
      interfaceFluxIntegrand_def, interfaceAvg_def, interfaceJump_def]; ring
  · ring

private lemma facetPairFlux_smul_right [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (c : ℝ) (w v : dgSubmodule hmesh k) (p q : MeshSimplex[d] × Fin (d + 1)) (δ x : Euc[d]) :
    facetPairFlux hmesh w (c • v) p q δ x = c * facetPairFlux hmesh w v p q δ x := by
  simp only [facetPairFlux]
  split_ifs with h
  · simp only [map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, poly_grad_smul,
      real_inner_smul_left, interfaceFluxIntegrand_def, interfaceAvg_def, interfaceJump_def]; ring
  · ring

private lemma facetPairFlux_symm [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w v : dgSubmodule hmesh k) (p q : MeshSimplex[d] × Fin (d + 1)) (δ x : Euc[d]) :
    facetPairFlux hmesh w v p q δ x = facetPairFlux hmesh v w p q δ x := by
  simp only [facetPairFlux]
  split_ifs with h
  · exact interfaceFluxIntegrand_symm _ _ _ _ _ _ _ _
  · rfl

private lemma integrableOn_poly_volumeIntegrand {k : ℕ} (a : ℝ) (T : MeshSimplex[d])
    (p q : Module.polyFunSubmodule Euc[d] k) :
    IntegrableOn (fun x ↦
      ⟪∇ (p : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ -
        a * (p : Euc[d] → ℝ) x * (q : Euc[d] → ℝ) x) T.closedInterior volume :=
  integrableOn_poly_closedInterior T <|
    ((continuous_poly_grad p).inner (continuous_poly_grad q)).sub
      ((continuous_const.mul
        (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          p.2).1.continuous).mul
        (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          q.2).1.continuous)

private lemma poly_volume_integral_add_right {k : ℕ} (a : ℝ) (T : MeshSimplex[d])
    (p q₁ q₂ : Module.polyFunSubmodule Euc[d] k) :
    (∫ x in T.closedInterior,
        (⟪∇ (p : Euc[d] → ℝ) x, ∇ ((q₁ + q₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x⟫_ℝ
          - a * (p : Euc[d] → ℝ) x *
            ((q₁ + q₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x)) =
      (∫ x in T.closedInterior,
        (⟪∇ (p : Euc[d] → ℝ) x, ∇ (q₁ : Euc[d] → ℝ) x⟫_ℝ -
          a * (p : Euc[d] → ℝ) x * (q₁ : Euc[d] → ℝ) x)) +
      (∫ x in T.closedInterior,
        (⟪∇ (p : Euc[d] → ℝ) x, ∇ (q₂ : Euc[d] → ℝ) x⟫_ℝ -
          a * (p : Euc[d] → ℝ) x * (q₂ : Euc[d] → ℝ) x)) := by
  have hpt : (fun x ↦
      ⟪∇ (p : Euc[d] → ℝ) x, ∇ ((q₁ + q₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x⟫_ℝ
        - a * (p : Euc[d] → ℝ) x *
          ((q₁ + q₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x) =
      fun x ↦ (⟪∇ (p : Euc[d] → ℝ) x, ∇ (q₁ : Euc[d] → ℝ) x⟫_ℝ -
          a * (p : Euc[d] → ℝ) x * (q₁ : Euc[d] → ℝ) x) +
        (⟪∇ (p : Euc[d] → ℝ) x, ∇ (q₂ : Euc[d] → ℝ) x⟫_ℝ -
          a * (p : Euc[d] → ℝ) x * (q₂ : Euc[d] → ℝ) x) := by
    ext x
    rw [Submodule.coe_add, poly_grad_add, inner_add_right, Pi.add_apply]
    ring
  rw [hpt, integral_add (integrableOn_poly_volumeIntegrand a T p q₁)
    (integrableOn_poly_volumeIntegrand a T p q₂)]

private lemma poly_volume_integral_smul_right {k : ℕ} (a c : ℝ) (T : MeshSimplex[d])
    (p q : Module.polyFunSubmodule Euc[d] k) :
    (∫ x in T.closedInterior,
        (⟪∇ (p : Euc[d] → ℝ) x, ∇ ((c • q : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x⟫_ℝ
          - a * (p : Euc[d] → ℝ) x *
            ((c • q : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x)) =
      c * ∫ x in T.closedInterior,
        (⟪∇ (p : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ -
          a * (p : Euc[d] → ℝ) x * (q : Euc[d] → ℝ) x) := by
  have hpt : (fun x ↦
      ⟪∇ (p : Euc[d] → ℝ) x, ∇ ((c • q : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x⟫_ℝ
        - a * (p : Euc[d] → ℝ) x *
          ((c • q : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x) =
      fun x ↦ c * (⟪∇ (p : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ -
        a * (p : Euc[d] → ℝ) x * (q : Euc[d] → ℝ) x) := by
    ext x
    rw [SetLike.val_smul, poly_grad_smul, real_inner_smul_right, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hpt, integral_const_mul]

private lemma poly_volume_integral_add_left {k : ℕ} (a : ℝ) (T : MeshSimplex[d])
    (p₁ p₂ q : Module.polyFunSubmodule Euc[d] k) :
    (∫ x in T.closedInterior,
        (⟪∇ ((p₁ + p₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ
          - a * ((p₁ + p₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x *
            (q : Euc[d] → ℝ) x)) =
      (∫ x in T.closedInterior,
        (⟪∇ (p₁ : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ -
          a * (p₁ : Euc[d] → ℝ) x * (q : Euc[d] → ℝ) x)) +
      (∫ x in T.closedInterior,
        (⟪∇ (p₂ : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ -
          a * (p₂ : Euc[d] → ℝ) x * (q : Euc[d] → ℝ) x)) := by
  have hpt : (fun x ↦
      ⟪∇ ((p₁ + p₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ
        - a * ((p₁ + p₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x *
          (q : Euc[d] → ℝ) x) =
      fun x ↦ (⟪∇ (p₁ : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ -
          a * (p₁ : Euc[d] → ℝ) x * (q : Euc[d] → ℝ) x) +
        (⟪∇ (p₂ : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ -
          a * (p₂ : Euc[d] → ℝ) x * (q : Euc[d] → ℝ) x) := by
    ext x
    rw [Submodule.coe_add, poly_grad_add, inner_add_left, Pi.add_apply]
    ring
  rw [hpt, integral_add (integrableOn_poly_volumeIntegrand a T p₁ q)
    (integrableOn_poly_volumeIntegrand a T p₂ q)]

private lemma poly_volume_integral_smul_left {k : ℕ} (a c : ℝ) (T : MeshSimplex[d])
    (p q : Module.polyFunSubmodule Euc[d] k) :
    (∫ x in T.closedInterior,
        (⟪∇ ((c • p : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ
          - a * ((c • p : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x *
            (q : Euc[d] → ℝ) x)) =
      c * ∫ x in T.closedInterior,
        (⟪∇ (p : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ -
          a * (p : Euc[d] → ℝ) x * (q : Euc[d] → ℝ) x) := by
  have hpt : (fun x ↦
      ⟪∇ ((c • p : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ
        - a * ((c • p : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ) x *
          (q : Euc[d] → ℝ) x) =
      fun x ↦ c * (⟪∇ (p : Euc[d] → ℝ) x, ∇ (q : Euc[d] → ℝ) x⟫_ℝ -
        a * (p : Euc[d] → ℝ) x * (q : Euc[d] → ℝ) x) := by
    ext x
    rw [SetLike.val_smul, poly_grad_smul, real_inner_smul_left, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hpt, integral_const_mul]

/-- Volume part of the DG bilinear form:
$\sum_{K \in \mathcal{T}_h} \int_K (\langle \nabla w_K, \nabla v_K \rangle - a w_K v_K)\,
\mathrm{d}x$. -/
def dgVolumeForm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a : ℝ) :
    dgSubmodule hmesh k →ₗ[ℝ] dgSubmodule hmesh k →ₗ[ℝ] ℝ where
  toFun w :=
    { toFun := fun v ↦ ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (⟪∇ (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x,
            ∇ (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x⟫_ℝ -
          a * (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x *
            (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x)
      map_add' := fun v₁ v₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        simp only [map_add]
        exact poly_volume_integral_add_right a T.1 _ _ _
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        simp only [map_smul]
        exact poly_volume_integral_smul_right a c T.1 _ _ }
  map_add' w₁ w₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [map_add]
    exact poly_volume_integral_add_left a T.1 _ _ _
  map_smul' c w := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [map_smul]
    exact poly_volume_integral_smul_left a c T.1 _ _

theorem dgVolumeForm_def [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (a : ℝ) (w v : dgSubmodule hmesh k) :
    dgVolumeForm hmesh k a w v = ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
      (⟪∇ (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x,
          ∇ (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x⟫_ℝ -
        a * (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x *
          (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x) :=
  rfl

theorem dgVolumeForm_symm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (a : ℝ) (w v : dgSubmodule hmesh k) :
    dgVolumeForm hmesh k a w v = dgVolumeForm hmesh k a v w := by
  simp only [dgVolumeForm_def]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  refine setIntegral_congr_fun (FiniteElement.isClosed_closedInterior T.1).measurableSet
    fun x _ ↦ ?_
  rw [real_inner_comm]; ring

/-- Scaled bilinear sum of `facetPairFlux` over a finite set of half-facets `Γ` paired via
`partner`. -/
def facetFluxSumForm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (c : ℝ) (Γ : Finset (MeshSimplex[d] × Fin (d + 1)))
    (partner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d]) :
    dgSubmodule hmesh k →ₗ[ℝ] dgSubmodule hmesh k →ₗ[ℝ] ℝ where
  toFun w :=
    { toFun := fun v ↦ c * ∑ p ∈ Γ, ∫ x in FiniteElement.simplexFace p.1 p.2,
        facetPairFlux hmesh w v p (partner p).1 (partner p).2 x ∂μHE[d - 1]
      map_add' := fun v₁ v₂ ↦ by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp_rw [facetPairFlux_add_right]
        exact integral_add
          (by exact integrableOn_simplexFace_continuous (facetPairFlux_continuous hmesh w v₁ p _ _))
          (by exact integrableOn_simplexFace_continuous (facetPairFlux_continuous hmesh w v₂ p _ _))
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp_rw [facetPairFlux_smul_right, integral_const_mul] }
  map_add' w₁ w₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [facetPairFlux_add_left]
    exact integral_add
      (by exact integrableOn_simplexFace_continuous (facetPairFlux_continuous hmesh w₁ v p _ _))
      (by exact integrableOn_simplexFace_continuous (facetPairFlux_continuous hmesh w₂ v p _ _))
  map_smul' := fun r w ↦ by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [facetPairFlux_smul_left, integral_const_mul]

private lemma facetFluxSumForm_symm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (c : ℝ) (Γ : Finset (MeshSimplex[d] × Fin (d + 1)))
    (partner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (w v : dgSubmodule hmesh k) :
    facetFluxSumForm hmesh k c Γ partner w v = facetFluxSumForm hmesh k c Γ partner v w := by
  simp only [facetFluxSumForm, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun x _ ↦ ?_
  exact facetPairFlux_symm hmesh w v p (partner p).1 (partner p).2 x

/-- Interior-interface part of the penalty-free DG bilinear form:
$\frac{1}{2} \sum_{p \in \Gamma^0_{\mathrm{half}}} \int_{F_p}
(\{\partial_{\nu_p} w\}[v] + [w]\{\partial_{\nu_p} v\})\,\mathrm{d}\mathcal{H}^{d-1}$. -/
def dgInteriorForm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    dgSubmodule hmesh k →ₗ[ℝ] dgSubmodule hmesh k →ₗ[ℝ] ℝ :=
  facetFluxSumForm hmesh k (1 / 2 : ℝ) (FiniteElement.interiorMeshFacets Ω mesh)
    (fun p ↦ (hmesh.interiorPartner p, 0))

theorem dgInteriorForm_def [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (w v : dgSubmodule hmesh k) :
    dgInteriorForm hmesh k w v =
      (1 / 2 : ℝ) * ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
        ∫ x in FiniteElement.simplexFace p.1 p.2,
          facetPairFlux hmesh w v p (hmesh.interiorPartner p) 0 x ∂μHE[d - 1] :=
  rfl

theorem dgInteriorForm_symm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (w v : dgSubmodule hmesh k) :
    dgInteriorForm hmesh k w v = dgInteriorForm hmesh k v w :=
  facetFluxSumForm_symm hmesh k (1 / 2 : ℝ) (FiniteElement.interiorMeshFacets Ω mesh)
    (fun p ↦ (hmesh.interiorPartner p, 0)) w v

/-- Periodic boundary pairing contribution scaled by $\frac{\theta}{2}$:
$\frac{\theta}{2} \sum_{p \in \Gamma^\partial} \int_{F_p}
(\{\partial_\nu w\}[v] + [w]\{\partial_\nu v\})\,\mathrm{d}\mathcal{H}^{d-1}$. -/
def dgBoundaryForm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d]) :
    dgSubmodule hmesh k →ₗ[ℝ] dgSubmodule hmesh k →ₗ[ℝ] ℝ :=
  facetFluxSumForm hmesh k (θ / 2 : ℝ) (FiniteElement.boundaryMeshFacets Ω mesh) bdryPartner

theorem dgBoundaryForm_def [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (w v : dgSubmodule hmesh k) :
    dgBoundaryForm hmesh k θ bdryPartner w v =
      (θ / 2 : ℝ) * ∑ p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
        ∫ x in FiniteElement.simplexFace p.1 p.2,
          facetPairFlux hmesh w v p (bdryPartner p).1 (bdryPartner p).2 x ∂μHE[d - 1] :=
  rfl

@[simp]
theorem dgBoundaryForm_zero [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (w v : dgSubmodule hmesh k) :
    dgBoundaryForm hmesh k 0 bdryPartner w v = 0 := by
  simp [dgBoundaryForm_def]

theorem dgBoundaryForm_symm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (w v : dgSubmodule hmesh k) :
    dgBoundaryForm hmesh k θ bdryPartner w v = dgBoundaryForm hmesh k θ bdryPartner v w :=
  facetFluxSumForm_symm hmesh k (θ / 2 : ℝ) (FiniteElement.boundaryMeshFacets Ω mesh)
    bdryPartner w v

/-- The unified penalty-free DG bilinear form
$G(w, v) = \sum_{K} \int_K (\nabla w \cdot \nabla v - a w v)\,\mathrm{d}x
+ \sum_{e \in \Gamma^0} \int_e (\{\partial_\nu w\}[v] + [w]\{\partial_\nu v\})\,\mathrm{d}s
+ \frac{\theta}{2} \int_{\Gamma^\partial} (\{\partial_\nu w\}[v]
  + [w]\{\partial_\nu v\})\,\mathrm{d}s$. -/
def dgBilinearForm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d]) :
    dgSubmodule hmesh k →ₗ[ℝ] dgSubmodule hmesh k →ₗ[ℝ] ℝ :=
  dgVolumeForm hmesh k a + dgInteriorForm hmesh k + dgBoundaryForm hmesh k θ bdryPartner

theorem dgBilinearForm_def [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (w v : dgSubmodule hmesh k) :
    dgBilinearForm hmesh k a θ bdryPartner w v =
      dgVolumeForm hmesh k a w v + dgInteriorForm hmesh k w v +
        dgBoundaryForm hmesh k θ bdryPartner w v :=
  rfl

/-- Symmetry of the penalty-free DG bilinear form: $G(w, v) = G(v, w)$. -/
theorem dgBilinearForm_symm [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (w v : dgSubmodule hmesh k) :
    dgBilinearForm hmesh k a θ bdryPartner w v =
      dgBilinearForm hmesh k a θ bdryPartner v w := by
  simp only [dgBilinearForm_def, dgVolumeForm_symm, dgInteriorForm_symm, dgBoundaryForm_symm]

/-- Homogeneous Neumann specialization ($\theta = 0$) of the penalty-free DG bilinear form. -/
def dgBilinearFormNeumann [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (a : ℝ) :
    dgSubmodule hmesh k →ₗ[ℝ] dgSubmodule hmesh k →ₗ[ℝ] ℝ :=
  dgVolumeForm hmesh k a + dgInteriorForm hmesh k

theorem dgBilinearForm_zero_eq_neumann [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (w v : dgSubmodule hmesh k) :
    dgBilinearForm hmesh k a 0 bdryPartner w v = dgBilinearFormNeumann hmesh k a w v := by
  simp only [dgBilinearForm_def, dgBilinearFormNeumann, LinearMap.add_apply, dgBoundaryForm_zero,
    add_zero]

theorem dgBilinearFormNeumann_symm [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a : ℝ)
    (w v : dgSubmodule hmesh k) :
    dgBilinearFormNeumann hmesh k a w v = dgBilinearFormNeumann hmesh k a v w := by
  simp only [dgBilinearFormNeumann, LinearMap.add_apply, dgVolumeForm_symm, dgInteriorForm_symm]

/-- Orientation-independence of `dgInteriorForm`: summing $\frac{1}{2}$ over all directed
interior half-facets equals summing over any transversal
$\Gamma_0 \subseteq \Gamma^0_{\mathrm{half}}$ picking one orientation per interior interface. -/
theorem dgInteriorForm_eq_sum_transversal [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (Γ₀ : Finset (MeshSimplex[d] × Fin (d + 1)))
    (hΓ₀_sub : Γ₀ ⊆ FiniteElement.interiorMeshFacets Ω mesh)
    (hΓ₀_disj : ∀ p ∈ Γ₀, hmesh.interiorPartner p ∉ Γ₀)
    (hΓ₀_cov : ∀ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
      p ∈ Γ₀ ∨ hmesh.interiorPartner p ∈ Γ₀)
    (w v : dgSubmodule hmesh k) :
    dgInteriorForm hmesh k w v = ∑ p ∈ Γ₀,
      ∫ x in FiniteElement.simplexFace p.1 p.2,
        facetPairFlux hmesh w v p (hmesh.interiorPartner p) 0 x ∂μHE[d - 1] := by
  classical
  let Γ₁ := Γ₀.image hmesh.interiorPartner
  have hdisj : Disjoint Γ₀ Γ₁ := by
    rw [Finset.disjoint_left]
    intro p hp₀ hp₁
    dsimp only [Γ₁] at hp₁
    rw [Finset.mem_image] at hp₁
    obtain ⟨q, hq₀, hqp⟩ := hp₁
    have hpq : hmesh.interiorPartner p = q := by
      rw [← hqp, hmesh.interiorPartner_interiorPartner (hΓ₀_sub hq₀)]
    exact hΓ₀_disj p hp₀ (hpq ▸ hq₀)
  have hunion : Γ₀.disjUnion Γ₁ hdisj = FiniteElement.interiorMeshFacets Ω mesh := by
    ext p
    simp only [Finset.mem_disjUnion, Γ₁, Finset.mem_image]
    constructor
    · rintro (hp | ⟨q, hq, rfl⟩)
      · exact hΓ₀_sub hp
      · exact (hmesh.interiorPartner_spec (hΓ₀_sub hq)).1
    · intro hp
      rcases hΓ₀_cov p hp with h0 | h1
      · exact Or.inl h0
      · exact Or.inr ⟨hmesh.interiorPartner p, h1, hmesh.interiorPartner_interiorPartner hp⟩
  have hpartner_eq : ∀ p ∈ Γ₀,
      ∫ x in FiniteElement.simplexFace (hmesh.interiorPartner p).1
          (hmesh.interiorPartner p).2,
        facetPairFlux hmesh w v (hmesh.interiorPartner p)
          (hmesh.interiorPartner (hmesh.interiorPartner p)) 0 x ∂μHE[d - 1] =
      ∫ x in FiniteElement.simplexFace p.1 p.2,
        facetPairFlux hmesh w v p (hmesh.interiorPartner p) 0 x ∂μHE[d - 1] := by
    intro p hp₀
    have hp := hΓ₀_sub hp₀
    obtain ⟨hq, hface, hnorm⟩ := hmesh.interiorPartner_spec hp
    have hinv := hmesh.interiorPartner_interiorPartner hp
    rw [← hface, hinv]
    refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun x _ ↦ ?_
    have hm1 : p.1 ∈ mesh := (FiniteElement.mem_interiorMeshFacets_iff.mp hp).1
    have hm2 : (hmesh.interiorPartner p).1 ∈ mesh :=
      (FiniteElement.mem_interiorMeshFacets_iff.mp hq).1
    have h12 : (hmesh.interiorPartner p).1 ∈ mesh ∧ p.1 ∈ mesh := ⟨hm2, hm1⟩
    have h21 : p.1 ∈ mesh ∧ (hmesh.interiorPartner p).1 ∈ mesh := ⟨hm1, hm2⟩
    simp only [facetPairFlux, dite_eq_left h12, dite_eq_left h21, hnorm, inner_neg_right, add_zero]
    exact interfaceFluxIntegrand_flip _ _ _ _ _ _ _ _
  have hsum1 : ∑ p ∈ Γ₁,
      ∫ x in FiniteElement.simplexFace p.1 p.2,
        facetPairFlux hmesh w v p (hmesh.interiorPartner p) 0 x ∂μHE[d - 1] =
      ∑ p ∈ Γ₀, ∫ x in FiniteElement.simplexFace p.1 p.2,
        facetPairFlux hmesh w v p (hmesh.interiorPartner p) 0 x ∂μHE[d - 1] := by
    dsimp only [Γ₁]
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl hpartner_eq
    · intro p₁ hp₁ p₂ hp₂ heq
      have := congrArg hmesh.interiorPartner heq
      rwa [hmesh.interiorPartner_interiorPartner (hΓ₀_sub hp₁),
        hmesh.interiorPartner_interiorPartner (hΓ₀_sub hp₂)] at this
  rw [dgInteriorForm_def, ← hunion, Finset.sum_disjUnion, hsum1]
  ring

/-- Predicate stating that `bdryPartner` is a valid periodic translation pairing on the boundary
facets `boundaryMeshFacets Ω mesh`: `bdryPartner p = (q, δ)` is an involution on boundary facets
with opposite outward normals $\nu_q = -\nu_p$ and $F_q = F_p + \delta$. -/
def IsPeriodicBoundaryPairing (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d])
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d]) :
    Prop :=
  ∀ p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
    let q := (bdryPartner p).1
    let δ := (bdryPartner p).2
    q ∈ FiniteElement.boundaryMeshFacets Ω mesh ∧
    bdryPartner q = (p, -δ) ∧
    FiniteElement.simplexOutwardNormal q.1 q.2 = -FiniteElement.simplexOutwardNormal p.1 p.2 ∧
    FiniteElement.simplexFace q.1 q.2 = (fun x ↦ x + δ) '' FiniteElement.simplexFace p.1 p.2

theorem isPeriodicBoundaryPairing_def (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d])
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d]) :
    IsPeriodicBoundaryPairing Ω mesh bdryPartner =
      ∀ p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
        let q := (bdryPartner p).1
        let δ := (bdryPartner p).2
        q ∈ FiniteElement.boundaryMeshFacets Ω mesh ∧
        bdryPartner q = (p, -δ) ∧
        FiniteElement.simplexOutwardNormal q.1 q.2 = -FiniteElement.simplexOutwardNormal p.1 p.2 ∧
        FiniteElement.simplexFace q.1 q.2 =
          (fun x ↦ x + δ) '' FiniteElement.simplexFace p.1 p.2 :=
  rfl

@[simp, grind =]
theorem isPeriodicBoundaryPairing_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d]} :
    IsPeriodicBoundaryPairing Ω mesh bdryPartner ↔
      ∀ p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
        let q := (bdryPartner p).1
        let δ := (bdryPartner p).2
        q ∈ FiniteElement.boundaryMeshFacets Ω mesh ∧
        bdryPartner q = (p, -δ) ∧
        FiniteElement.simplexOutwardNormal q.1 q.2 = -FiniteElement.simplexOutwardNormal p.1 p.2 ∧
        FiniteElement.simplexFace q.1 q.2 =
          (fun x ↦ x + δ) '' FiniteElement.simplexFace p.1 p.2 :=
  Iff.rfl

private lemma green_first_poly_closedInterior [NeZero d] {k : ℕ} (T : MeshSimplex[d])
    (w v : Module.polyFunSubmodule Euc[d] k) :
    ∫ x in T.closedInterior,
        (⟪∇ (w : Euc[d] → ℝ) x, ∇ (v : Euc[d] → ℝ) x⟫_ℝ +
          (v : Euc[d] → ℝ) x * Δ (w : Euc[d] → ℝ) x) =
      ∑ i : Fin (d + 1), ∫ x in FiniteElement.simplexFace T i,
        (v : Euc[d] → ℝ) x * ⟪∇ (w : Euc[d] → ℝ) x, FiniteElement.simplexOutwardNormal T i⟫_ℝ
          ∂μHE[d - 1] := by
  have hw_c2 : ContDiff ℝ 2 (w : Euc[d] → ℝ) :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule w.2).contDiff.of_le le_top
  have hv_c1 : ContDiff ℝ 1 (v : Euc[d] → ℝ) :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule v.2).contDiff.of_le le_top
  have hgreen := TauCeti.setIntegral_openPolyhedron_green_first
    (FiniteElement.norm_simplexOutwardNormal T)
    (FiniteElement.pairwise_ne_simplexOutwardNormal T)
    (FiniteElement.simplexFacetThreshold T)
    (FiniteElement.interior_closedInterior_eq_openPolyhedron T ▸
      FiniteElement.isBounded_interior_closedInterior T)
    hw_c2 hv_c1
  rw [← FiniteElement.interior_closedInterior_eq_openPolyhedron T,
    setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)] at hgreen
  have hlhs : (∫ x in T.closedInterior,
      (⟪∇ (w : Euc[d] → ℝ) x, ∇ (v : Euc[d] → ℝ) x⟫_ℝ +
        (v : Euc[d] → ℝ) x * Δ (w : Euc[d] → ℝ) x)) =
      ∫ x in T.closedInterior,
        ((v : Euc[d] → ℝ) x * Δ (w : Euc[d] → ℝ) x +
          ⟪∇ (w : Euc[d] → ℝ) x, ∇ (v : Euc[d] → ℝ) x⟫_ℝ) :=
    setIntegral_congr_fun (FiniteElement.isClosed_closedInterior T).measurableSet
      fun x _ ↦ add_comm _ _
  rw [hlhs, hgreen]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FiniteElement.simplexFace_eq_polyhedronFacet T i, finrank_euclideanSpace_fin]

private lemma setIntegral_vadd_euclideanHausdorffMeasure (δ : Euc[d]) (s : Set Euc[d])
    (f : Euc[d] → ℝ) :
    ∫ y in (fun x ↦ x + δ) '' s, f y ∂μHE[d - 1] = ∫ x in s, f (x + δ) ∂μHE[d - 1] := by
  have he_fun : (fun x : Euc[d] ↦ x + δ) = fun x ↦ IsometryEquiv.vaddConst δ x := by
    ext x; simp [add_comm]
  have hmp : MeasurePreserving (IsometryEquiv.vaddConst δ) μHE[d - 1] μHE[d - 1] :=
    (IsometryEquiv.vaddConst δ).measurePreserving_euclideanHausdorffMeasure (d - 1)
  have hemb : MeasurableEmbedding (IsometryEquiv.vaddConst δ) :=
    (IsometryEquiv.vaddConst δ).toHomeomorph.measurableEmbedding
  rw [he_fun, hmp.setIntegral_image_emb hemb f s]
  rfl

private lemma integrableOn_simplexFace_poly_mul_grad [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {T₁ T₂ : MeshSimplex[d]} (h₁ : T₁ ∈ mesh) (h₂ : T₂ ∈ mesh)
    (v w : dgSubmodule hmesh k) (p : MeshSimplex[d] × Fin (d + 1)) (δ : Euc[d]) :
    IntegrableOn (fun x ↦
        (dgCellPoly hmesh h₁ v : Euc[d] → ℝ) (x + δ) *
          ⟪∇ (dgCellPoly hmesh h₂ w : Euc[d] → ℝ) (x + δ),
            FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ)
      (FiniteElement.simplexFace p.1 p.2) μHE[d - 1] :=
  integrableOn_simplexFace_continuous <|
    ((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (dgCellPoly hmesh h₁ v).2).1.continuous.comp (continuous_id.add continuous_const)).mul
      (((continuous_poly_grad _).comp (continuous_id.add continuous_const)).inner continuous_const)

private def facetNormalFluxSum [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w v : dgSubmodule hmesh k) (p : MeshSimplex[d] × Fin (d + 1)) : ℝ := by
  classical
  exact if h : p.1 ∈ mesh then
    ∫ x in FiniteElement.simplexFace p.1 p.2,
      (dgCellPoly hmesh h v : Euc[d] → ℝ) x *
        ⟪∇ (dgCellPoly hmesh h w : Euc[d] → ℝ) x,
          FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ ∂μHE[d - 1]
  else 0

private lemma green_interior_facets_eq_dgInteriorForm [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (w v : dgSubmodule hmesh k)
    (hw_int : ∀ p, ∀ hp : p ∈ FiniteElement.interiorMeshFacets Ω mesh,
      let _q := hmesh.interiorPartner p
      let hp₁ := (FiniteElement.mem_interiorMeshFacets_iff.mp hp).1
      let hq₁ := (FiniteElement.mem_interiorMeshFacets_iff.mp
        (hmesh.interiorPartner_spec hp).1).1
      ∀ x ∈ FiniteElement.simplexFace p.1 p.2,
        (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x = (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) x ∧
        ∇ (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x = ∇ (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) x) :
    (-∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh, facetNormalFluxSum hmesh w v p) =
      dgInteriorForm hmesh k w v := by
  classical
  let S := ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh, facetNormalFluxSum hmesh w v p
  have hbij : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
      facetNormalFluxSum hmesh w v (hmesh.interiorPartner p) = S :=
    Finset.sum_nbij hmesh.interiorPartner (fun _ hp ↦ (hmesh.interiorPartner_spec hp).1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have := congrArg hmesh.interiorPartner heq
        rwa [hmesh.interiorPartner_interiorPartner hp₁,
          hmesh.interiorPartner_interiorPartner hp₂] at this)
      (fun q hq ↦ ⟨hmesh.interiorPartner q, (hmesh.interiorPartner_spec hq).1,
        hmesh.interiorPartner_interiorPartner hq⟩) fun _ _ ↦ rfl
  have h2S : (-S) + (-S) = 2 * dgInteriorForm hmesh k w v := by
    have hsum_eq : (-S) + (-S) =
        ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
          ((-facetNormalFluxSum hmesh w v p) +
            (-facetNormalFluxSum hmesh w v (hmesh.interiorPartner p))) := by
      nth_rw 2 [← hbij]
      rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ neg_add _ _
    rw [hsum_eq, dgInteriorForm_def, ← mul_assoc,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 from by norm_num, one_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hq, hface, hnorm⟩ := hmesh.interiorPartner_spec hp
    have hp₁ : p.1 ∈ mesh := (FiniteElement.mem_interiorMeshFacets_iff.mp hp).1
    have hq₁ : (hmesh.interiorPartner p).1 ∈ mesh :=
      (FiniteElement.mem_interiorMeshFacets_iff.mp hq).1
    simp only [facetNormalFluxSum, dite_eq_left hp₁, dite_eq_left hq₁, ← hface, hnorm,
      inner_neg_right, mul_neg]
    have hint1' : IntegrableOn (fun x ↦
        -((dgCellPoly hmesh hp₁ v : Euc[d] → ℝ) x *
          ⟪∇ (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x,
            FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ))
        (FiniteElement.simplexFace p.1 p.2) μHE[d - 1] := by
      simpa using (integrableOn_simplexFace_poly_mul_grad hmesh hp₁ hp₁ v w p 0).neg
    have hint2 : IntegrableOn (fun x ↦
        (dgCellPoly hmesh hq₁ v : Euc[d] → ℝ) x *
          ⟪∇ (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) x,
            FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ)
        (FiniteElement.simplexFace p.1 p.2) μHE[d - 1] := by
      simpa using integrableOn_simplexFace_poly_mul_grad hmesh hq₁ hq₁ v w p 0
    rw [integral_neg, neg_neg, ← integral_neg]
    refine Eq.trans (integral_add (by exact hint1') (by exact hint2)).symm ?_
    refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun x hx ↦ ?_
    obtain ⟨hw_val, hw_grad⟩ := hw_int p hp x hx
    have hpq : p.1 ∈ mesh ∧ (hmesh.interiorPartner p).1 ∈ mesh := ⟨hp₁, hq₁⟩
    simp only [facetPairFlux]
    rw [dite_eq_left hpq]
    simp only [add_zero]
    have hdw : ⟪∇ (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x,
          FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ =
        ⟪∇ (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) x,
          FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ := by rw [hw_grad]
    rw [hw_val, interfaceFluxIntegrand_eq_green_of_continuous _ _ _ _ _ _ _ hdw]
    ring
  change (-S) = dgInteriorForm hmesh k w v
  linarith

private lemma poly_green_volume_cell [NeZero d] {k : ℕ} (a : ℝ) (T : MeshSimplex[d])
    (w v : Module.polyFunSubmodule Euc[d] k) :
    ∫ x in T.closedInterior,
        (-(Δ (w : Euc[d] → ℝ) x + a * (w : Euc[d] → ℝ) x)) * (v : Euc[d] → ℝ) x =
      (∫ x in T.closedInterior,
        (⟪∇ (w : Euc[d] → ℝ) x, ∇ (v : Euc[d] → ℝ) x⟫_ℝ -
          a * (w : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x)) -
      ∑ i : Fin (d + 1), ∫ x in FiniteElement.simplexFace T i,
        (v : Euc[d] → ℝ) x *
          ⟪∇ (w : Euc[d] → ℝ) x, FiniteElement.simplexOutwardNormal T i⟫_ℝ ∂μHE[d - 1] := by
  have hg := green_first_poly_closedInterior T w v
  have hw_c2 : ContDiff ℝ 2 (w : Euc[d] → ℝ) :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule w.2).contDiff.of_le le_top
  have hv_cont : Continuous (v : Euc[d] → ℝ) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule v.2).1.continuous
  have hint1 : IntegrableOn (fun x ↦ ⟪∇ (w : Euc[d] → ℝ) x, ∇ (v : Euc[d] → ℝ) x⟫_ℝ)
      T.closedInterior volume :=
    integrableOn_poly_closedInterior T ((continuous_poly_grad w).inner (continuous_poly_grad v))
  have hint2 : IntegrableOn (fun x ↦ (v : Euc[d] → ℝ) x * Δ (w : Euc[d] → ℝ) x)
      T.closedInterior volume :=
    integrableOn_poly_closedInterior T (hv_cont.mul hw_c2.continuous_laplacian)
  have hint3 : IntegrableOn (fun x ↦ a * (w : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x)
      T.closedInterior volume :=
    integrableOn_poly_closedInterior T
      (((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        w.2).1.continuous.const_mul a).mul hv_cont)
  rw [integral_add hint1 hint2] at hg
  have hpt1 : (fun x ↦ (-(Δ (w : Euc[d] → ℝ) x + a * (w : Euc[d] → ℝ) x)) * (v : Euc[d] → ℝ) x) =
      fun x ↦ -((v : Euc[d] → ℝ) x * Δ (w : Euc[d] → ℝ) x) -
        a * (w : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x := by ext x; ring
  have hint2neg : IntegrableOn (fun x ↦ -((v : Euc[d] → ℝ) x * Δ (w : Euc[d] → ℝ) x))
      T.closedInterior volume := hint2.neg
  have h12 : (∫ x in T.closedInterior, -((v : Euc[d] → ℝ) x * Δ (w : Euc[d] → ℝ) x) -
        a * (w : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x) =
      -(∫ x in T.closedInterior, (v : Euc[d] → ℝ) x * Δ (w : Euc[d] → ℝ) x) -
        ∫ x in T.closedInterior, a * (w : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x := by
    rw [integral_sub hint2neg hint3, integral_neg]
  have h34 : (∫ x in T.closedInterior,
        (⟪∇ (w : Euc[d] → ℝ) x, ∇ (v : Euc[d] → ℝ) x⟫_ℝ -
          a * (w : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x)) =
      (∫ x in T.closedInterior, ⟪∇ (w : Euc[d] → ℝ) x, ∇ (v : Euc[d] → ℝ) x⟫_ℝ) -
        ∫ x in T.closedInterior, a * (w : Euc[d] → ℝ) x * (v : Euc[d] → ℝ) x :=
    integral_sub hint1 hint3
  rw [hpt1, h12, h34]
  linarith

private lemma dgVolume_eq_setIntegral_add_boundary_terms [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a : ℝ)
    (w v : dgSubmodule hmesh k) :
    (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (-(Δ (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x +
          a * (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x)) *
          (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x) =
      dgVolumeForm hmesh k a w v +
        (-∑ p ∈ FiniteElement.boundaryMeshFacets Ω mesh, facetNormalFluxSum hmesh w v p) +
        (-∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh, facetNormalFluxSum hmesh w v p) := by
  classical
  have hcell : ∀ T ∈ mesh.attach,
      ∫ x in T.1.closedInterior,
          (-(Δ (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x +
            a * (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x)) *
            (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x =
        (∫ x in T.1.closedInterior,
          (⟪∇ (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x,
              ∇ (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x⟫_ℝ -
            a * (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x *
              (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x)) -
        ∑ i : Fin (d + 1), facetNormalFluxSum hmesh w v (T.1, i) := by
    intro T _
    have hf : (∑ i : Fin (d + 1), facetNormalFluxSum hmesh w v (T.1, i)) =
        ∑ i : Fin (d + 1), ∫ x in FiniteElement.simplexFace T.1 i,
          (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x *
            ⟪∇ (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x,
              FiniteElement.simplexOutwardNormal T.1 i⟫_ℝ ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [facetNormalFluxSum]; rw [dite_eq_left T.2]
    rw [hf]
    exact poly_green_volume_cell a T.1 (dgCellPoly hmesh T.2 w) (dgCellPoly hmesh T.2 v)
  rw [Finset.sum_congr rfl hcell, Finset.sum_sub_distrib, ← dgVolumeForm_def]
  have hsum_facets : (∑ T ∈ mesh.attach, ∑ i : Fin (d + 1),
        facetNormalFluxSum hmesh w v (T.1, i)) =
      ∑ T ∈ mesh, ∑ i : Fin (d + 1), facetNormalFluxSum hmesh w v (T, i) :=
    Finset.sum_attach mesh fun T ↦ ∑ i : Fin (d + 1), facetNormalFluxSum hmesh w v (T, i)
  rw [hsum_facets, FiniteElement.sum_mesh_facets_eq_boundary_add_interior Ω mesh
    (facetNormalFluxSum hmesh w v)]
  ring

/-- **Exact Green consistency of `dgBilinearFormNeumann` ($\theta = 0$)** with the second-order
operator $\mathcal{L} = -(\Delta + a)$: for any globally $C^1$-smooth $w \in V_h$ satisfying
$[w] = 0$ and $[\nabla w] = 0$ on interior interfaces and homogeneous Neumann boundary condition
$\partial_{\mathbf{n}} w = 0$ on $\Gamma^\partial$, and for **every** discontinuous $v \in V_h$,
$G(w, v) = \sum_{K \in \mathcal{T}_h} \int_K (-(\Delta w_K + a w_K))\,v_K\,\mathrm{d}x$. -/
theorem dgBilinearFormNeumann_eq_setIntegral_of_smooth [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a : ℝ)
    (w v : dgSubmodule hmesh k)
    (hw_int : ∀ p, ∀ hp : p ∈ FiniteElement.interiorMeshFacets Ω mesh,
      let _q := hmesh.interiorPartner p
      let hp₁ := (FiniteElement.mem_interiorMeshFacets_iff.mp hp).1
      let hq₁ := (FiniteElement.mem_interiorMeshFacets_iff.mp
        (hmesh.interiorPartner_spec hp).1).1
      ∀ x ∈ FiniteElement.simplexFace p.1 p.2,
        (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x = (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) x ∧
        ∇ (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x = ∇ (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) x)
    (hw_bdry : ∀ p, ∀ hp : p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      let hp₁ := (FiniteElement.mem_boundaryMeshFacets_iff.mp hp).1
      ∀ x ∈ FiniteElement.simplexFace p.1 p.2,
        ⟪∇ (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x,
          FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ = 0) :
    dgBilinearFormNeumann hmesh k a w v =
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (-(Δ (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x +
          a * (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x)) *
          (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x := by
  classical
  rw [dgVolume_eq_setIntegral_add_boundary_terms hmesh k a w v]
  have hbdry0 : (∑ p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      facetNormalFluxSum hmesh w v p) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp₁ : p.1 ∈ mesh := (FiniteElement.mem_boundaryMeshFacets_iff.mp hp).1
    dsimp only [facetNormalFluxSum]
    rw [dite_eq_left hp₁]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hw_bdry p hp x hx, mul_zero]
  rw [hbdry0, neg_zero, add_zero, green_interior_facets_eq_dgInteriorForm hmesh k w v hw_int]
  rfl

/-- **Exact Green consistency of `dgBilinearForm` in the periodic case ($\theta = 1$)** with
$\mathcal{L} = -(\Delta + a)$: for any globally $C^1$-smooth, periodic $w \in V_h$ (matching values
and gradients across both interior facets and periodically paired boundary facets), and for
**every** discontinuous $v \in V_h$,
$G(w, v) = \sum_{K \in \mathcal{T}_h} \int_K (-(\Delta w_K + a w_K))\,v_K\,\mathrm{d}x$. -/
theorem dgBilinearForm_periodic_eq_setIntegral_of_smooth [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (hper : IsPeriodicBoundaryPairing Ω mesh bdryPartner)
    (w v : dgSubmodule hmesh k)
    (hw_int : ∀ p, ∀ hp : p ∈ FiniteElement.interiorMeshFacets Ω mesh,
      let _q := hmesh.interiorPartner p
      let hp₁ := (FiniteElement.mem_interiorMeshFacets_iff.mp hp).1
      let hq₁ := (FiniteElement.mem_interiorMeshFacets_iff.mp
        (hmesh.interiorPartner_spec hp).1).1
      ∀ x ∈ FiniteElement.simplexFace p.1 p.2,
        (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x = (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) x ∧
        ∇ (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x = ∇ (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) x)
    (hw_per : ∀ p, ∀ hp : p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      let _q := (bdryPartner p).1
      let δ := (bdryPartner p).2
      let hp₁ := (FiniteElement.mem_boundaryMeshFacets_iff.mp hp).1
      let hq₁ := (FiniteElement.mem_boundaryMeshFacets_iff.mp (hper p hp).1).1
      ∀ x ∈ FiniteElement.simplexFace p.1 p.2,
        (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) (x + δ) = (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x ∧
        ∇ (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) (x + δ) =
          ∇ (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x) :
    dgBilinearForm hmesh k a 1 bdryPartner w v =
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (-(Δ (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x +
          a * (dgCellPoly hmesh T.2 w : Euc[d] → ℝ) x)) *
          (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x := by
  classical
  rw [dgVolume_eq_setIntegral_add_boundary_terms hmesh k a w v,
    green_interior_facets_eq_dgInteriorForm hmesh k w v hw_int]
  let B := ∑ p ∈ FiniteElement.boundaryMeshFacets Ω mesh, facetNormalFluxSum hmesh w v p
  have hbij : ∑ p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      facetNormalFluxSum hmesh w v (bdryPartner p).1 = B :=
    Finset.sum_nbij (fun p ↦ (bdryPartner p).1) (fun p hp ↦ (hper p hp).1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        dsimp only at heq
        have h1 := (hper p₁ hp₁).2.1
        have h2 := (hper p₂ hp₂).2.1
        rw [heq] at h1
        exact congrArg Prod.fst (h1.symm.trans h2))
      (fun q hq ↦ ⟨(bdryPartner q).1, (hper q hq).1, congrArg Prod.fst (hper q hq).2.1⟩)
      fun _ _ ↦ rfl
  have h2B : (-B) + (-B) = 2 * dgBoundaryForm hmesh k 1 bdryPartner w v := by
    have hsum_eq : (-B) + (-B) =
        ∑ p ∈ FiniteElement.boundaryMeshFacets Ω mesh,
          ((-facetNormalFluxSum hmesh w v p) +
            (-facetNormalFluxSum hmesh w v (bdryPartner p).1)) := by
      nth_rw 2 [← hbij]
      rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ neg_add _ _
    rw [hsum_eq, dgBoundaryForm_def, ← mul_assoc,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 from by norm_num, one_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hq, _, hnorm, hface⟩ := hper p hp
    have hp₁ : p.1 ∈ mesh := (FiniteElement.mem_boundaryMeshFacets_iff.mp hp).1
    have hq₁ : (bdryPartner p).1.1 ∈ mesh := (FiniteElement.mem_boundaryMeshFacets_iff.mp hq).1
    simp only [facetNormalFluxSum, dite_eq_left hp₁, dite_eq_left hq₁, hface, hnorm,
      inner_neg_right, mul_neg]
    rw [setIntegral_vadd_euclideanHausdorffMeasure, integral_neg, neg_neg]
    have hint1' : IntegrableOn (fun x ↦
        -((dgCellPoly hmesh hp₁ v : Euc[d] → ℝ) x *
          ⟪∇ (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x,
            FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ))
        (FiniteElement.simplexFace p.1 p.2) μHE[d - 1] := by
      simpa using (integrableOn_simplexFace_poly_mul_grad hmesh hp₁ hp₁ v w p 0).neg
    have hint2 := integrableOn_simplexFace_poly_mul_grad hmesh hq₁ hq₁ v w p (bdryPartner p).2
    rw [← integral_neg]
    refine Eq.trans (integral_add (by exact hint1') (by exact hint2)).symm ?_
    refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun x hx ↦ ?_
    obtain ⟨hw_val, hw_grad⟩ := hw_per p hp x hx
    have hpq : p.1 ∈ mesh ∧ (bdryPartner p).1.1 ∈ mesh := ⟨hp₁, hq₁⟩
    simp only [facetPairFlux]
    rw [dite_eq_left hpq]
    have hdw : ⟪∇ (dgCellPoly hmesh hp₁ w : Euc[d] → ℝ) x,
          FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ =
        ⟪∇ (dgCellPoly hmesh hq₁ w : Euc[d] → ℝ) (x + (bdryPartner p).2),
          FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ := by rw [hw_grad]
    rw [← hw_val, interfaceFluxIntegrand_eq_green_of_continuous _ _ _ _ _ _ _ hdw]
    ring
  have hB_eq : -B = dgBoundaryForm hmesh k 1 bdryPartner w v := by linarith
  rw [dgBilinearForm_def]
  change _ = dgVolumeForm hmesh k a w v + (-B) + dgInteriorForm hmesh k w v
  rw [← hB_eq]
  ring

end PenaltyFreeBilinearForm

end Papers.arxiv_2101_00152

end

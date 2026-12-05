module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Slawomir Stanczak, "Robust Cell-Load Learning with a Small Sample Set", arXiv:2103.11467
   (v1), https://arxiv.org/abs/2103.11467. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2103_11467.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Implicit Differentiability and LIMF Regularity of the Cell-Load Mapping

Formalizes the finite-dimensional implicit function theorem, the partial Jacobians of the residual
load-coupling map `g(r, ρ) = ρ - q(ρ, r)`, invertibility of the load Jacobian via generalized
diagonal dominance, and continuous differentiability and `L`-Lipschitz-monotonic (`LIMF`)
regularity of the implicit rate-to-load mapping from Awan, Cavalcante, and Stanczak
(`arXiv:2103.11467v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11467.implicit_function_theorem`: Finite-dimensional implicit function
  theorem with local uniqueness, `C¹` regularity, and chain-rule Jacobian formula.
- `Papers.arxiv_2103_11467.LoadCouplingNetwork.residualMap`, `contDiffAt_residualMap`:
  Residual map `g(r, ρ) = ρ - q(ρ, r)` and its `C¹` regularity.
- `Papers.arxiv_2103_11467.LoadCouplingNetwork.jacobianRateEntry`, `jacobianRateMatrix`,
  `hasDerivAt_residualMap_rate`: Rate Jacobian entries and partial derivative identity.
- `Papers.arxiv_2103_11467.LoadCouplingNetwork.jacobianLoadEntry`, `jacobianLoadMatrix`,
  `hasDerivAt_residualMap_load`, `fderiv_residualMap_load_apply`: Load Jacobian entries, partial
  derivative identity, and Fréchet derivative representation.
- `Papers.arxiv_2103_11467.exists_appendixC_printed_formula_ne_deriv`: Concrete feasible fixed
  point on a 2-cell, 2-user network (with disjoint per-cell user sets) witnessing the inverted
  power-gain ratio in the printed off-diagonal load Jacobian formula.
- `Papers.arxiv_2103_11467.isUnit_det_of_generalizedDiagDominant`,
  `LoadCouplingNetwork.jacobianLoadMatrix_mulVec_pos`,
  `LoadCouplingNetwork.isUnit_det_jacobianLoadMatrix`: Generalized diagonal dominance
  nonsingularity and invertibility of `∇_ρ^g(r, ρ)` at positive fixed points.
- `Papers.arxiv_2103_11467.LoadCouplingNetwork.isOpen_solvableRateRegion`,
  `LoadCouplingNetwork.contDiffOn_solvableRateRegion_of_fix`,
  `LoadCouplingNetwork.exists_contDiffOn_solvableRateRegion_fix`,
  `LoadCouplingNetwork.exists_isLIMF_of_fix_on_compact`: Openness of `\widetilde{ℛ}`, `C¹`
  regularity of the implicit fixed-point map on `\widetilde{ℛ}`, and `LIMF` regularity on `ℛ`.

## Source correspondence

Corresponds to `daniyal_jrnl_signal_processing_oct.tex`:
- Section II:
  - `\label{fact:implicit_function}`: `implicit_function_theorem`.
- Section V:
  - `\label{theorem:two}`: `LoadCouplingNetwork.isOpen_solvableRateRegion`,
    `LoadCouplingNetwork.exists_contDiffOn_solvableRateRegion_fix`,
    `LoadCouplingNetwork.contDiffOn_solvableRateRegion_of_fix`,
    `LoadCouplingNetwork.exists_isLIMF_of_fix_on_compact`.
- Appendices A-B–A-D:
  - `\label{sec:app_one}`: `LoadCouplingNetwork.jacobianRateEntry`,
    `LoadCouplingNetwork.jacobianRateMatrix`, `LoadCouplingNetwork.hasDerivAt_residualMap_rate`.
  - `\label{sec:app_two}`: `LoadCouplingNetwork.jacobianLoadEntry`,
    `LoadCouplingNetwork.jacobianLoadMatrix`, `LoadCouplingNetwork.hasDerivAt_residualMap_load`,
    `LoadCouplingNetwork.fderiv_residualMap_load_apply`.
  - `\label{sec:app_three}`: `isUnit_det_of_generalizedDiagDominant`,
    `LoadCouplingNetwork.jacobianLoadMatrix_mulVec_pos`,
    `LoadCouplingNetwork.isUnit_det_jacobianLoadMatrix`,
    `LoadCouplingNetwork.isInvertible_fderiv_residualMap_load`.

## Formalization Notes

In `\label{sec:app_two}`, the printed off-diagonal entry of `∇_ρ^g(r, ρ)` (`i ≠ k`) writes the
factor `(p_i G_{i,j}) / (p_k G_{k,j})`, whereas differentiating `γ_{i,j}(ρ)` with respect to
`ρ_k` yields `(p_k G_{k,j}) / (p_i G_{i,j})` (the true ratio used subsequently in
`\label{sec:app_three}`). `exists_appendixC_printed_formula_ne_deriv` exhibits a concrete
feasible fixed point where the printed ratio disagrees with the true partial derivative, and
`LoadCouplingNetwork.jacobianLoadEntry` uses the corrected ratio.
-/

public section

open Filter Set
open scoped BigOperators Topology ContDiff NNReal Matrix

namespace Papers.arxiv_2103_11467

/-! ### Implicit Function Theorem -/

private lemma fderiv_fst_section {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {y : E₁} {x : E₂} (hg : DifferentiableAt ℝ g (y, x)) :
    fderiv ℝ (fun y' ↦ g (y', x)) y = fderiv ℝ g (y, x) ∘L .inl ℝ E₁ E₂ := by
  have h1 : HasFDerivAt (fun y' : E₁ ↦ (y', x)) (.inl ℝ E₁ E₂) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const x y)
  exact (HasFDerivAt.comp (f := fun y' : E₁ ↦ (y', x)) y hg.hasFDerivAt h1).fderiv

private lemma fderiv_snd_section {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {y : E₁} {x : E₂} (hg : DifferentiableAt ℝ g (y, x)) :
    fderiv ℝ (fun x' ↦ g (y, x')) x = fderiv ℝ g (y, x) ∘L .inr ℝ E₁ E₂ := by
  have h2 : HasFDerivAt (fun x' : E₂ ↦ (y, x')) (.inr ℝ E₁ E₂) x :=
    (hasFDerivAt_const y x).prodMk (hasFDerivAt_id x)
  exact (HasFDerivAt.comp (f := fun x' : E₂ ↦ (y, x')) x hg.hasFDerivAt h2).fderiv

private lemma continuousAt_fderiv_of_contDiffAt_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {z₀ : E} (hg : ContDiffAt ℝ 1 g z₀) :
    ContinuousAt (fderiv ℝ g) z₀ := by
  have hg' : ContDiffAt ℝ ((0 : ℕ) + 1) g z₀ := by simpa using hg
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hg' with ⟨f', ⟨u, hu, hf'⟩, hcont⟩
  refine hcont.continuousAt.congr ?_
  filter_upwards [hu] with z hz
  exact (hf' z hz).fderiv.symm

/-- Finite-dimensional implicit function theorem for `g : (Fin M → ℝ) × (Fin N → ℝ) → (Fin M → ℝ)`
solving `g (f x, x) = 0` for the first argument `y = f x` near `(y₀, x₀)`. -/
theorem implicit_function_theorem {M N : ℕ}
    {g : (Fin M → ℝ) × (Fin N → ℝ) → (Fin M → ℝ)}
    {y₀ : Fin M → ℝ} {x₀ : Fin N → ℝ}
    (hg : ContDiffAt ℝ 1 g (y₀, x₀))
    (hg0 : g (y₀, x₀) = 0)
    (hinv : (fderiv ℝ (fun y ↦ g (y, x₀)) y₀).IsInvertible) :
    ∃ (δx δy : ℝ) (f : (Fin N → ℝ) → (Fin M → ℝ)),
      0 < δx ∧ 0 < δy ∧
      f x₀ = y₀ ∧
      MapsTo f (Metric.ball x₀ δx) (Metric.ball y₀ δy) ∧
      (∀ x ∈ Metric.ball x₀ δx, g (f x, x) = 0) ∧
      (∀ x ∈ Metric.ball x₀ δx, ∀ y ∈ Metric.ball y₀ δy, g (y, x) = 0 ↔ y = f x) ∧
      ContDiffOn ℝ 1 f (Metric.ball x₀ δx) ∧
      ∀ x ∈ Metric.ball x₀ δx,
        (fderiv ℝ (fun y ↦ g (y, x)) (f x)).IsInvertible ∧
        fderiv ℝ f x =
          -(fderiv ℝ (fun y ↦ g (y, x)) (f x)).inverse ∘L
            fderiv ℝ (fun x' ↦ g (f x, x')) x := by
  let G : (Fin N → ℝ) × (Fin M → ℝ) → (Fin M → ℝ) := fun p ↦ g (p.2, p.1)
  have hswap : ContDiffAt ℝ 1 (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ (p.2, p.1)) (x₀, y₀) :=
    contDiffAt_snd.prodMk contDiffAt_fst
  have hG : ContDiffAt ℝ 1 G (x₀, y₀) :=
    ContDiffAt.comp (f := fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ (p.2, p.1)) (x₀, y₀) hg hswap
  have hG_inr :
      fderiv ℝ G (x₀, y₀) ∘L .inr ℝ (Fin N → ℝ) (Fin M → ℝ) =
        fderiv ℝ (fun y ↦ g (y, x₀)) y₀ :=
    (fderiv_snd_section hG.differentiableAt_one).symm
  have hinvG : (fderiv ℝ G (x₀, y₀) ∘L .inr ℝ (Fin N → ℝ) (Fin M → ℝ)).IsInvertible := by
    rwa [hG_inr]
  let f : (Fin N → ℝ) → (Fin M → ℝ) := hG.implicitFunction one_ne_zero hinvG
  have hf_self : f x₀ = y₀ := hG.implicitFunction_apply_self one_ne_zero hinvG
  have hf_cd : ContDiffAt ℝ 1 f x₀ := hG.contDiffAt_implicitFunction one_ne_zero hinvG
  have hev_iff : ∀ᶠ p : (Fin N → ℝ) × (Fin M → ℝ) in 𝓝 (x₀, y₀),
      g (p.2, p.1) = 0 ↔ f p.1 = p.2 := by
    have h := hG.eventually_apply_eq_iff_implicitFunction one_ne_zero hinvG
    filter_upwards [h] with p hp
    simpa [G, f, hg0] using hp
  have hev_g_cd : ∀ᶠ p : (Fin N → ℝ) × (Fin M → ℝ) in 𝓝 (x₀, y₀),
      ContDiffAt ℝ 1 g (p.2, p.1) := by
    have h := hg.eventually (by simp)
    exact hswap.continuousAt.eventually h
  have hprod_ev := hev_iff.and hev_g_cd
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hprod_ev
  rcases hprod_ev with ⟨pa, hpa, pb, hpb, hpab⟩
  rcases Metric.mem_nhds_iff.mp hpa with ⟨δ₁, hδ₁_pos, hδ₁⟩
  rcases Metric.mem_nhds_iff.mp hpb with ⟨δy, hδy_pos, hδy⟩
  have hf_cont : ContinuousAt f x₀ := hf_cd.continuousAt
  have hev_maps : ∀ᶠ x in 𝓝 x₀, f x ∈ Metric.ball y₀ δy := by
    have hy₀_mem : f x₀ ∈ Metric.ball y₀ δy := by
      rw [hf_self]
      exact Metric.mem_ball_self hδy_pos
    exact hf_cont.eventually (Metric.isOpen_ball.mem_nhds hy₀_mem)
  have hev_f_cd : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 f x := hf_cd.eventually (by simp)
  have hA_cont : ContinuousAt
      (fun x ↦ fderiv ℝ g (f x, x) ∘L .inl ℝ (Fin M → ℝ) (Fin N → ℝ)) x₀ := by
    have hpair : ContinuousAt (fun x ↦ (f x, x)) x₀ := hf_cont.prodMk continuousAt_id
    have hfd : ContinuousAt (fderiv ℝ g) (f x₀, x₀) := by
      rw [hf_self]
      exact continuousAt_fderiv_of_contDiffAt_one hg
    have hfd_pair : ContinuousAt (fun x ↦ fderiv ℝ g (f x, x)) x₀ :=
      ContinuousAt.comp (g := fderiv ℝ g) (f := fun x ↦ (f x, x)) hfd hpair
    have hcompL : Continuous
        (fun L : ((Fin M → ℝ) × (Fin N → ℝ)) →L[ℝ] (Fin M → ℝ) ↦
          L ∘L .inl ℝ (Fin M → ℝ) (Fin N → ℝ)) :=
      ContinuousLinearMap.compL ℝ (Fin M → ℝ) ((Fin M → ℝ) × (Fin N → ℝ)) (Fin M → ℝ)
        |>.flip (.inl ℝ (Fin M → ℝ) (Fin N → ℝ)) |>.continuous
    exact hcompL.continuousAt.comp hfd_pair
  have hev_invA : ∀ᶠ x in 𝓝 x₀,
      (fderiv ℝ g (f x, x) ∘L .inl ℝ (Fin M → ℝ) (Fin N → ℝ)).IsInvertible := by
    have hmem0 : (fderiv ℝ g (f x₀, x₀) ∘L .inl ℝ (Fin M → ℝ) (Fin N → ℝ)).IsInvertible := by
      rw [hf_self, ← fderiv_fst_section hg.differentiableAt_one]
      exact hinv
    exact hA_cont.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hmem0)
  have hev_ball₁ : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ δ₁ :=
    Metric.ball_mem_nhds x₀ hδ₁_pos
  rcases Metric.mem_nhds_iff.mp (hev_ball₁.and (hev_maps.and (hev_f_cd.and hev_invA))) with
    ⟨δx, hδx_pos, hδx⟩
  have hzero_on : ∀ x ∈ Metric.ball x₀ δx, g (f x, x) = 0 := by
    intro x hx
    rcases hδx hx with ⟨hx₁, hfx, _, _⟩
    exact ((hpab (hδ₁ hx₁) (hδy hfx)).1).mpr rfl
  refine ⟨δx, δy, f, hδx_pos, hδy_pos, hf_self, ?_, hzero_on, ?_, ?_, ?_⟩
  · intro x hx
    exact (hδx hx).2.1
  · intro x hx y hy
    rcases hδx hx with ⟨hx₁, _, _, _⟩
    simpa [eq_comm] using (hpab (hδ₁ hx₁) (hδy hy)).1
  · intro x hx
    exact ((hδx hx).2.2.1).contDiffWithinAt
  · intro x hx
    rcases hδx hx with ⟨hx₁, hfx, hfx_cd, hinv_x⟩
    have hg_cd_x : ContDiffAt ℝ 1 g (f x, x) := (hpab (hδ₁ hx₁) (hδy hfx)).2
    have hg_diff : DifferentiableAt ℝ g (f x, x) := hg_cd_x.differentiableAt_one
    have hf_diff : DifferentiableAt ℝ f x := hfx_cd.differentiableAt_one
    have hinv_fy : (fderiv ℝ (fun y ↦ g (y, x)) (f x)).IsInvertible := by
      rwa [fderiv_fst_section hg_diff]
    refine ⟨hinv_fy, ?_⟩
    have hconst : HasFDerivAt (fun x' ↦ g (f x', x')) (0 : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)) x := by
      refine (hasFDerivAt_const (0 : Fin M → ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with x' hx'
      exact hzero_on x' hx'
    have hpair_fd : HasFDerivAt (fun x' ↦ g (f x', x'))
        ((fderiv ℝ (fun y ↦ g (y, x)) (f x)) ∘L fderiv ℝ f x +
          fderiv ℝ (fun x' ↦ g (f x, x')) x) x := by
      have hpair : HasFDerivAt (fun x' ↦ (f x', x'))
          ((fderiv ℝ f x).prod (.id ℝ (Fin N → ℝ))) x :=
        hf_diff.hasFDerivAt.prodMk (hasFDerivAt_id x)
      refine (HasFDerivAt.comp (f := fun x' ↦ (f x', x')) x hg_diff.hasFDerivAt hpair).congr_fderiv
        ?_
      ext v i
      have hsplit : ((fderiv ℝ f x v, v) : (Fin M → ℝ) × (Fin N → ℝ)) =
          (fderiv ℝ f x v, 0) + (0, v) := by
        refine Prod.ext ?_ ?_ <;> simp
      simp only [fderiv_fst_section hg_diff, fderiv_snd_section hg_diff,
        add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [hsplit, map_add, Pi.add_apply]
    have hsum_zero := hpair_fd.unique hconst
    have heq :
        (fderiv ℝ (fun y ↦ g (y, x)) (f x)) ∘L fderiv ℝ f x =
          -fderiv ℝ (fun x' ↦ g (f x, x')) x :=
      eq_neg_of_add_eq_zero_left hsum_zero
    calc
      fderiv ℝ f x
          = .id ℝ (Fin M → ℝ) ∘L fderiv ℝ f x := by ext; simp
      _ = ((fderiv ℝ (fun y ↦ g (y, x)) (f x)).inverse ∘L
            fderiv ℝ (fun y ↦ g (y, x)) (f x)) ∘L fderiv ℝ f x := by
            rw [hinv_fy.inverse_comp_self]
      _ = (fderiv ℝ (fun y ↦ g (y, x)) (f x)).inverse ∘L
            ((fderiv ℝ (fun y ↦ g (y, x)) (f x)) ∘L fderiv ℝ f x) := by ext; simp
      _ = -(fderiv ℝ (fun y ↦ g (y, x)) (f x)).inverse ∘L
            fderiv ℝ (fun x' ↦ g (f x, x')) x := by
            rw [heq]
            ext v i
            simp

/-! ### Generalized Diagonal Dominance Nonsingularity -/

/-- A square matrix with positive diagonal, nonpositive off-diagonal entries, and a strictly
positive vector mapped into the positive orthant has trivial kernel. -/
theorem mulVec_eq_zero_of_generalizedDiagDominant {M : ℕ}
    {J : Matrix (Fin M) (Fin M) ℝ} {w : Fin M → ℝ}
    (hdiag : ∀ i, 0 < J i i)
    (hoff : ∀ i k, i ≠ k → J i k ≤ 0)
    (hw : ∀ i, 0 < w i)
    (hdom : ∀ i, 0 < (J *ᵥ w) i)
    {v : Fin M → ℝ} (hv : J *ᵥ v = 0) :
    v = 0 := by
  by_contra hv0
  have hex : ∃ i₀ : Fin M, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have huniv : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  rcases Finset.exists_max_image Finset.univ (fun k ↦ |v k| / w k) huniv with ⟨i, _, himax⟩
  set c : ℝ := |v i| / w i
  have hc_pos : 0 < c := by
    have h0 : 0 < |v i₀| / w i₀ := div_pos (abs_pos.mpr hi₀) (hw i₀)
    exact lt_of_lt_of_le h0 (himax i₀ (Finset.mem_univ i₀))
  have hbound : ∀ k : Fin M, |v k| ≤ c * w k := by
    intro k
    exact (div_le_iff₀ (hw k)).mp (himax k (Finset.mem_univ k))
  have hvi_abs : |v i| = c * w i := (div_mul_cancel₀ |v i| (hw i).ne').symm
  have hrow_v : J i i * v i + ∑ k ∈ Finset.univ.erase i, J i k * v k = 0 := by
    have hi := congr_fun hv i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    exact hi
  have hrow_w : J i i * w i + ∑ k ∈ Finset.univ.erase i, J i k * w k = (J *ᵥ w) i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.add_sum_erase Finset.univ (fun k ↦ J i k * w k) (Finset.mem_univ i)
  have hjvi : J i i * |v i| ≤ ∑ k ∈ Finset.univ.erase i, (-J i k) * (c * w k) := by
    have heq : J i i * v i = ∑ k ∈ Finset.univ.erase i, (-J i k) * v k := by
      have hneg : -(∑ k ∈ Finset.univ.erase i, J i k * v k) =
          ∑ k ∈ Finset.univ.erase i, (-J i k) * v k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      linarith
    calc
      J i i * |v i| = |J i i * v i| := by
        rw [abs_mul, abs_of_pos (hdiag i)]
      _ = |∑ k ∈ Finset.univ.erase i, (-J i k) * v k| := by rw [heq]
      _ ≤ ∑ k ∈ Finset.univ.erase i, |(-J i k) * v k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.erase i, (-J i k) * (c * w k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hne : i ≠ k := (Finset.ne_of_mem_erase hk).symm
        have hnonneg : 0 ≤ -J i k := neg_nonneg.mpr (hoff i k hne)
        rw [abs_mul, abs_of_nonneg hnonneg]
        exact mul_le_mul_of_nonneg_left (hbound k) hnonneg
  have hsum_w :
      ∑ k ∈ Finset.univ.erase i, (-J i k) * (c * w k) =
        c * (J i i * w i - (J *ᵥ w) i) := by
    calc
      ∑ k ∈ Finset.univ.erase i, (-J i k) * (c * w k)
          = c * ∑ k ∈ Finset.univ.erase i, (-J i k) * w k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = c * (-(∑ k ∈ Finset.univ.erase i, J i k * w k)) := by
            congr 1
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = c * (J i i * w i - (J *ᵥ w) i) := by
            congr 1
            linarith
  rw [hvi_abs, hsum_w] at hjvi
  have hle0 : c * (J *ᵥ w) i ≤ 0 := by linarith
  linarith [mul_pos hc_pos (hdom i)]

/-- Generalized diagonal dominance implies nonsingularity (`IsUnit J.det`) and invertibility of the
induced continuous linear map. -/
theorem isUnit_det_of_generalizedDiagDominant {M : ℕ}
    {J : Matrix (Fin M) (Fin M) ℝ} {w : Fin M → ℝ}
    (hdiag : ∀ i, 0 < J i i)
    (hoff : ∀ i k, i ≠ k → J i k ≤ 0)
    (hw : ∀ i, 0 < w i)
    (hdom : ∀ i, 0 < (J *ᵥ w) i) :
    IsUnit J.det ∧ ((Matrix.toLin' J).toContinuousLinearMap).IsInvertible := by
  have hinj : Function.Injective (Matrix.toLin' J) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
    exact mulVec_eq_zero_of_generalizedDiagDominant hdiag hoff hw hdom hv
  have hsurj : Function.Surjective (Matrix.toLin' J) :=
    LinearMap.injective_iff_surjective.mp hinj
  choose cols hcols using fun k : Fin M ↦ hsurj (Pi.single k 1)
  let B : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i k ↦ cols k i
  have hJB : J * B = 1 := by
    ext i k
    have hk := congr_fun (hcols k) i
    simpa [Matrix.mul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B,
      Matrix.one_apply, Pi.single_apply, eq_comm] using hk
  have hdet : IsUnit J.det := Matrix.isUnit_det_of_right_inverse hJB
  refine ⟨hdet, ?_⟩
  let e : (Fin M → ℝ) ≃ₗ[ℝ] (Fin M → ℝ) :=
    LinearEquiv.ofBijective (Matrix.toLin' J) ⟨hinj, hsurj⟩
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext v i
  rfl

/-! ### Helper Calculus Lemmas on Finite Products -/

private lemma fderiv_pi_apply_of_hasDerivAt_update {K M : ℕ}
    {F : (Fin K → ℝ) → (Fin M → ℝ)} {x : Fin K → ℝ}
    {J : Matrix (Fin M) (Fin K) ℝ}
    (hF : DifferentiableAt ℝ F x)
    (hpart : ∀ i k, HasDerivAt (fun t ↦ F (Function.update x k t) i) (J i k) (x k))
    (v : Fin K → ℝ) :
    fderiv ℝ F x v = J *ᵥ v := by
  have hbasis : ∀ i k, fderiv ℝ F x (Pi.single k (1 : ℝ)) i = J i k := by
    intro i k
    let e_k : Fin K → ℝ := Pi.single k 1
    have hline_eq : ∀ t : ℝ, Function.update x k t = x + (t - x k) • e_k := by
      intro t
      ext m
      by_cases hmk : m = k
      · subst hmk
        simp [e_k]
      · simp [e_k, hmk]
    have hline_deriv :
        HasDerivAt (fun t : ℝ ↦ x + (t - x k) • e_k) e_k (x k) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - x k) 1 (x k) :=
        (hasDerivAt_id (x k)).sub_const (x k)
      have h2 := h1.smul_const e_k
      simpa using h2.const_add x
    have hline : HasDerivAt (fun t : ℝ ↦ Function.update x k t) e_k (x k) :=
      hline_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall hline_eq)
    have hcomp_vec : HasDerivAt (fun t ↦ F (Function.update x k t))
        (fderiv ℝ F x e_k) (x k) := by
      have hF' : HasFDerivAt F (fderiv ℝ F x) (Function.update x k (x k)) := by
        simpa [Function.update_eq_self] using hF.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ Function.update x k t) (x k) hF' hline
    have hproj : HasFDerivAt (fun y : Fin M → ℝ ↦ y i)
        (ContinuousLinearMap.proj i : (Fin M → ℝ) →L[ℝ] ℝ)
        (F (Function.update x k (x k))) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) i).hasFDerivAt
    have hcomp_i : HasDerivAt (fun t ↦ F (Function.update x k t) i)
        (fderiv ℝ F x e_k i) (x k) :=
      HasFDerivAt.comp_hasDerivAt (f := fun t ↦ F (Function.update x k t)) (x k) hproj hcomp_vec
    exact hcomp_i.unique (hpart i k)
  have hv_decomp : v = ∑ k : Fin K, v k • (Pi.single k 1 : Fin K → ℝ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_lhs => rw [hv_decomp]
  rw [map_sum, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hbasis i k, mul_comm]

private lemma self_lt_one_add_mul_log {γ : ℝ} (hγ : 0 < γ) :
    γ < (1 + γ) * Real.log (1 + γ) := by
  have hlog : 2 * γ / (γ + 2) < Real.log (1 + γ) := Real.lt_log_one_add_of_pos hγ
  have hmul : (1 + γ) * (2 * γ / (γ + 2)) < (1 + γ) * Real.log (1 + γ) :=
    mul_lt_mul_of_pos_left hlog (by linarith)
  have hrat : γ < (1 + γ) * (2 * γ / (γ + 2)) := by
    rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
    nlinarith [sq_pos_of_pos hγ]
  exact hrat.trans hmul

private lemma inv_lt_log_one_add_mul_inv_sq_add_inv {γ : ℝ} (hγ : 0 < γ) :
    γ⁻¹ < Real.log (1 + γ) * (γ⁻¹ ^ 2 + γ⁻¹) := by
  have h := self_lt_one_add_mul_log hγ
  have hdiv : γ / γ ^ 2 < ((1 + γ) * Real.log (1 + γ)) / γ ^ 2 :=
    div_lt_div_of_pos_right h (sq_pos_of_pos hγ)
  have h1 : γ / γ ^ 2 = γ⁻¹ := by
    field_simp [hγ.ne']
  have h2 : ((1 + γ) * Real.log (1 + γ)) / γ ^ 2 = Real.log (1 + γ) * (γ⁻¹ ^ 2 + γ⁻¹) := by
    field_simp [hγ.ne']
  linarith

private lemma strictAntiOn_log_one_add_div :
    StrictAntiOn (fun t : ℝ ↦ Real.log (1 + t) / t) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · refine ((continuousOn_const.add continuousOn_id).log ?_).div continuousOn_id ?_
    · intro t ht
      have ht' : 0 < t := ht
      simp only [Pi.add_apply, id_eq]
      linarith
    · intro t ht
      exact (show 0 < t from ht).ne'
  · intro t ht
    rw [interior_Ioi, mem_Ioi] at ht
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log (by linarith)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) / s)
        (((1 / (1 + t)) * t - Real.log (1 + t) * 1) / t ^ 2) t := by
      simpa [Pi.div_def] using hd_log.div (hasDerivAt_id t) ht.ne'
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos ht)
    have hlt : t / (1 + t) < Real.log (1 + t) := by
      rw [div_lt_iff₀ (by linarith)]
      linarith [self_lt_one_add_mul_log ht]
    have h1 : (1 / (1 + t)) * t = t / (1 + t) := by ring
    linarith

/-! ### Residual Map, Partial Jacobians, and Invertibility -/

namespace LoadCouplingNetwork

variable {M N : ℕ} (net : LoadCouplingNetwork M N)

/-- Residual map `g(r, ρ) = ρ - q(ρ, r)` whose zeros are fixed points of `Γ_r`. -/
noncomputable def residualMap (r : Fin N → ℝ) (rho : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦ rho i - net.loadMap rho r i

/-- Definitional expansion of `LoadCouplingNetwork.residualMap`. -/
theorem residualMap_def (r : Fin N → ℝ) (rho : Fin M → ℝ) :
    net.residualMap r rho = fun i ↦ rho i - net.loadMap rho r i := by
  rfl

/-- Pointwise evaluation of `LoadCouplingNetwork.residualMap`. -/
@[simp, grind =]
theorem residualMap_apply (r : Fin N → ℝ) (rho : Fin M → ℝ) (i : Fin M) :
    net.residualMap r rho i = rho i - net.loadMap rho r i := by
  rfl

/-- Zeros of `net.residualMap r` coincide with fixed points of `net.interferenceMap r`. -/
@[simp]
theorem residualMap_eq_zero_iff (r : Fin N → ℝ) (rho : Fin M → ℝ) :
    net.residualMap r rho = 0 ↔ net.interferenceMap r rho = rho := by
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    simp only [residualMap_apply, Pi.zero_apply, sub_eq_zero] at hi
    rw [interferenceMap_apply, hi]
  · intro h
    ext i
    have hi := congr_fun h i
    rw [interferenceMap_apply] at hi
    simp [residualMap_apply, hi]

private lemma sinrDenom_pos {rho : Fin M → ℝ} (hrho : ∀ m, 0 ≤ rho m) (i : Fin M) (j : Fin N) :
    0 < (∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) + net.noise := by
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (net.power_pos k).le (net.gain_pos k j).le) (hrho k)
  linarith [net.noise_pos]

private lemma logb_one_add_sinr_pos {rho : Fin M → ℝ} (hrho : ∀ m, 0 ≤ rho m)
    (i : Fin M) (j : Fin N) :
    0 < Real.logb 2 (1 + net.sinr rho i j) := by
  rw [← Real.log_div_log]
  refine div_pos ?_ (Real.log_pos one_lt_two)
  exact Real.log_pos (by linarith [net.sinr_pos hrho i j])

private lemma rb_pos : 0 < (net.numBlocks : ℝ) * net.bandwidth := by
  have hR : 0 < (net.numBlocks : ℝ) := Nat.cast_pos.mpr net.numBlocks_pos
  exact mul_pos hR net.bandwidth_pos

/-- Joint continuous differentiability of `Function.uncurry net.residualMap` at any `(r, rho)`
with strictly positive load `rho`. -/
theorem contDiffAt_residualMap {r : Fin N → ℝ} {rho : Fin M → ℝ} (hrho : ∀ i, 0 < rho i) :
    ContDiffAt ℝ 1 (Function.uncurry net.residualMap) (r, rho) := by
  have hrho_nn : ∀ i, 0 ≤ rho i := fun i ↦ (hrho i).le
  rw [contDiffAt_pi]
  intro i
  have hp_rho : ∀ k : Fin M,
      ContDiffAt ℝ 1 (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ p.2 k) (r, rho) := fun k ↦
    ContDiffAt.comp (f := Prod.snd) (r, rho)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) k).contDiff.contDiffAt)
      contDiffAt_snd
  have hp_r : ∀ j : Fin N,
      ContDiffAt ℝ 1 (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ p.1 j) (r, rho) := fun j ↦
    ContDiffAt.comp (f := Prod.fst) (r, rho)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).contDiff.contDiffAt)
      contDiffAt_fst
  have hsinr : ∀ j : Fin N,
      ContDiffAt ℝ 1 (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ net.sinr p.2 i j) (r, rho) := by
    intro j
    have hden : ContDiffAt ℝ 1
        (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦
          (∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * p.2 k) + net.noise)
        (r, rho) := by
      refine (ContDiffAt.sum fun k _ ↦ ?_).add contDiffAt_const
      exact contDiffAt_const.mul (hp_rho k)
    simp only [sinr_def]
    exact contDiffAt_const.div hden (net.sinrDenom_pos hrho_nn i j).ne'
  have hsum : ContDiffAt ℝ 1
      (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦
        ∑ j ∈ net.usersOf i, p.1 j / Real.logb 2 (1 + net.sinr p.2 i j)) (r, rho) := by
    refine ContDiffAt.sum fun j _ ↦ ?_
    have h1 : ContDiffAt ℝ 1
        (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ 1 + net.sinr p.2 i j) (r, rho) :=
      contDiffAt_const.add (hsinr j)
    have hlog : ContDiffAt ℝ 1
        (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ Real.logb 2 (1 + net.sinr p.2 i j)) (r, rho) := by
      simp only [← Real.log_div_log]
      exact (h1.log (by linarith [net.sinr_pos hrho_nn i j])).div_const (Real.log 2)
    exact (hp_r j).div hlog (net.logb_one_add_sinr_pos hrho_nn i j).ne'
  have hload : ContDiffAt ℝ 1
      (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ net.loadMap p.2 p.1 i) (r, rho) := by
    simpa [loadMap_def] using contDiffAt_const.mul hsum
  simpa [Function.uncurry, residualMap_apply] using (hp_rho i).sub hload

/-- Continuous differentiability of `Function.uncurry net.residualMap` on the positive orthant
`ℝ_{>0}^N × ℝ_{>0}^M`. -/
theorem contDiffOn_residualMap :
    ContDiffOn ℝ 1 (Function.uncurry net.residualMap)
      ({r : Fin N → ℝ | ∀ j, 0 < r j} ×ˢ {rho : Fin M → ℝ | ∀ i, 0 < rho i}) := by
  intro p hp
  exact (net.contDiffAt_residualMap hp.2).contDiffWithinAt

/-- Continuous differentiability of `r ↦ net.residualMap r rho` for fixed positive `rho`. -/
theorem contDiff_residualMap_rate {rho : Fin M → ℝ} (hrho : ∀ i, 0 < rho i) :
    ContDiff ℝ 1 (fun r ↦ net.residualMap r rho) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  have hpair : ContDiffAt ℝ 1 (fun r' : Fin N → ℝ ↦ (r', rho)) r :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ContDiffAt.comp (f := fun r' : Fin N → ℝ ↦ (r', rho)) r
    (net.contDiffAt_residualMap hrho) hpair

/-- Continuous differentiability of `rho' ↦ net.residualMap r rho'` at any positive `rho`. -/
theorem contDiffAt_residualMap_load (r : Fin N → ℝ) {rho : Fin M → ℝ} (hrho : ∀ i, 0 < rho i) :
    ContDiffAt ℝ 1 (fun rho' ↦ net.residualMap r rho') rho := by
  have hpair : ContDiffAt ℝ 1 (fun rho' : Fin M → ℝ ↦ (r, rho')) rho :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ContDiffAt.comp (f := fun rho' : Fin M → ℝ ↦ (r, rho')) rho
    (net.contDiffAt_residualMap hrho) hpair

/-- Continuous differentiability of `rho' ↦ net.residualMap r rho'` on the positive orthant. -/
theorem contDiffOn_residualMap_load (r : Fin N → ℝ) :
    ContDiffOn ℝ 1 (fun rho' ↦ net.residualMap r rho') {rho' : Fin M → ℝ | ∀ i, 0 < rho' i} := by
  intro rho hrho
  exact (net.contDiffAt_residualMap_load r hrho).contDiffWithinAt

/-- Entry `(i, j)` of the `M × N` Jacobian `∇_r^g(r, ρ)` of `residualMap` with respect to `r`. -/
noncomputable def jacobianRateEntry (_r : Fin N → ℝ) (rho : Fin M → ℝ)
    (i : Fin M) (j : Fin N) : ℝ :=
  if j ∈ net.usersOf i then
    -1 / ((net.numBlocks : ℝ) * net.bandwidth * Real.logb 2 (1 + net.sinr rho i j))
  else
    0

/-- Definitional expansion of `LoadCouplingNetwork.jacobianRateEntry`. -/
theorem jacobianRateEntry_def (r : Fin N → ℝ) (rho : Fin M → ℝ) (i : Fin M) (j : Fin N) :
    net.jacobianRateEntry r rho i j =
      if j ∈ net.usersOf i then
        -1 / ((net.numBlocks : ℝ) * net.bandwidth * Real.logb 2 (1 + net.sinr rho i j))
      else
        0 := by
  rfl

/-- `M × N` Jacobian matrix `∇_r^g(r, ρ)` of `residualMap` with respect to `r`. -/
noncomputable def jacobianRateMatrix (r : Fin N → ℝ) (rho : Fin M → ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of (net.jacobianRateEntry r rho)

/-- Definitional expansion of `LoadCouplingNetwork.jacobianRateMatrix`. -/
theorem jacobianRateMatrix_def (r : Fin N → ℝ) (rho : Fin M → ℝ) :
    net.jacobianRateMatrix r rho = Matrix.of (net.jacobianRateEntry r rho) := by
  rfl

/-- Entrywise evaluation of `LoadCouplingNetwork.jacobianRateMatrix`. -/
@[simp, grind =]
theorem jacobianRateMatrix_apply (r : Fin N → ℝ) (rho : Fin M → ℝ) (i : Fin M) (j : Fin N) :
    net.jacobianRateMatrix r rho i j = net.jacobianRateEntry r rho i j := by
  rfl

/-- Partial derivative of `residualMap` with respect to rate coordinate `r j`. -/
theorem hasDerivAt_residualMap_rate (r : Fin N → ℝ) (rho : Fin M → ℝ)
    (i : Fin M) (j : Fin N) :
    HasDerivAt (fun t ↦ net.residualMap (Function.update r j t) rho i)
      (net.jacobianRateEntry r rho i j) (r j) := by
  have hterm : ∀ j' ∈ net.usersOf i,
      HasDerivAt (fun t : ℝ ↦ Function.update r j t j' / Real.logb 2 (1 + net.sinr rho i j'))
        (if j' = j then 1 / Real.logb 2 (1 + net.sinr rho i j') else 0) (r j) := by
    intro j' _
    by_cases hjj : j' = j
    · subst hjj
      simp only [Function.update_self, ↓reduceIte]
      simpa [one_div] using (hasDerivAt_id (r j')).div_const (Real.logb 2 (1 + net.sinr rho i j'))
    · simp only [Function.update_of_ne hjj, hjj, ↓reduceIte]
      exact hasDerivAt_const (r j) (r j' / Real.logb 2 (1 + net.sinr rho i j'))
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j' ∈ net.usersOf i,
        Function.update r j t j' / Real.logb 2 (1 + net.sinr rho i j'))
      (∑ j' ∈ net.usersOf i,
        if j' = j then 1 / Real.logb 2 (1 + net.sinr rho i j') else 0) (r j) :=
    HasDerivAt.fun_sum hterm
  have hload : HasDerivAt
      (fun t : ℝ ↦ net.loadMap rho (Function.update r j t) i)
      ((1 / ((net.numBlocks : ℝ) * net.bandwidth)) *
        ∑ j' ∈ net.usersOf i,
          if j' = j then 1 / Real.logb 2 (1 + net.sinr rho i j') else 0) (r j) := by
    simpa [loadMap_def] using hsum.const_mul (1 / ((net.numBlocks : ℝ) * net.bandwidth))
  have hres := (hasDerivAt_const (r j) (rho i)).sub hload
  refine hres.congr_deriv ?_
  rw [jacobianRateEntry_def]
  by_cases hj : j ∈ net.usersOf i
  · simp only [Finset.sum_ite_eq', hj, ↓reduceIte]
    ring
  · simp [Finset.sum_ite_eq', hj]

/-- Evaluation of `deriv` of `residualMap` along rate coordinate `r j`. -/
theorem deriv_residualMap_rate (r : Fin N → ℝ) (rho : Fin M → ℝ) (i : Fin M) (j : Fin N) :
    deriv (fun t ↦ net.residualMap (Function.update r j t) rho i) (r j) =
      net.jacobianRateEntry r rho i j :=
  (net.hasDerivAt_residualMap_rate r rho i j).deriv

/-- Fréchet derivative of `r' ↦ net.residualMap r' rho` represented by `jacobianRateMatrix`. -/
theorem fderiv_residualMap_rate_apply (r : Fin N → ℝ) {rho : Fin M → ℝ}
    (hrho : ∀ i, 0 < rho i) (v : Fin N → ℝ) :
    fderiv ℝ (fun r' ↦ net.residualMap r' rho) r v =
      net.jacobianRateMatrix r rho *ᵥ v := by
  have hdiff : DifferentiableAt ℝ (fun r' ↦ net.residualMap r' rho) r :=
    ((net.contDiff_residualMap_rate hrho).contDiffAt).differentiableAt_one
  exact fderiv_pi_apply_of_hasDerivAt_update hdiff
    (fun i j ↦ net.hasDerivAt_residualMap_rate r rho i j) v

/-- Entry `(i, k)` of the `M × M` Jacobian `∇_ρ^g(r, ρ)` of `residualMap` with respect to `ρ`. -/
noncomputable def jacobianLoadEntry (r : Fin N → ℝ) (rho : Fin M → ℝ) (i k : Fin M) : ℝ :=
  if i = k then
    1
  else
    -∑ j ∈ net.usersOf i,
      Real.log 2 * (r j / ((net.numBlocks : ℝ) * net.bandwidth)) *
        ((net.power k * net.gain k j) / (net.power i * net.gain i j)) /
        ((Real.log (1 + net.sinr rho i j)) ^ 2 *
          ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹))

/-- Definitional expansion of `LoadCouplingNetwork.jacobianLoadEntry`. -/
theorem jacobianLoadEntry_def (r : Fin N → ℝ) (rho : Fin M → ℝ) (i k : Fin M) :
    net.jacobianLoadEntry r rho i k =
      if i = k then
        1
      else
        -∑ j ∈ net.usersOf i,
          Real.log 2 * (r j / ((net.numBlocks : ℝ) * net.bandwidth)) *
            ((net.power k * net.gain k j) / (net.power i * net.gain i j)) /
            ((Real.log (1 + net.sinr rho i j)) ^ 2 *
              ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹)) := by
  rfl

/-- Diagonal entry of `LoadCouplingNetwork.jacobianLoadEntry`. -/
@[simp]
theorem jacobianLoadEntry_self (r : Fin N → ℝ) (rho : Fin M → ℝ) (i : Fin M) :
    net.jacobianLoadEntry r rho i i = 1 := by
  simp [jacobianLoadEntry_def]

/-- Off-diagonal entry of `LoadCouplingNetwork.jacobianLoadEntry`. -/
theorem jacobianLoadEntry_of_ne (r : Fin N → ℝ) (rho : Fin M → ℝ) {i k : Fin M} (hik : i ≠ k) :
    net.jacobianLoadEntry r rho i k =
      -∑ j ∈ net.usersOf i,
        Real.log 2 * (r j / ((net.numBlocks : ℝ) * net.bandwidth)) *
          ((net.power k * net.gain k j) / (net.power i * net.gain i j)) /
          ((Real.log (1 + net.sinr rho i j)) ^ 2 *
            ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹)) := by
  simp [jacobianLoadEntry_def, hik]

/-- `M × M` Jacobian matrix `∇_ρ^g(r, ρ)` of `residualMap` with respect to `ρ`. -/
noncomputable def jacobianLoadMatrix (r : Fin N → ℝ) (rho : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of (net.jacobianLoadEntry r rho)

/-- Definitional expansion of `LoadCouplingNetwork.jacobianLoadMatrix`. -/
theorem jacobianLoadMatrix_def (r : Fin N → ℝ) (rho : Fin M → ℝ) :
    net.jacobianLoadMatrix r rho = Matrix.of (net.jacobianLoadEntry r rho) := by
  rfl

/-- Entrywise evaluation of `LoadCouplingNetwork.jacobianLoadMatrix`. -/
@[simp, grind =]
theorem jacobianLoadMatrix_apply (r : Fin N → ℝ) (rho : Fin M → ℝ) (i k : Fin M) :
    net.jacobianLoadMatrix r rho i k = net.jacobianLoadEntry r rho i k := by
  rfl

/-- Partial derivative of `residualMap` with respect to load coordinate `rho k`. -/
theorem hasDerivAt_residualMap_load (r : Fin N → ℝ) {rho : Fin M → ℝ}
    (hrho : ∀ m, 0 ≤ rho m) (i k : Fin M) :
    HasDerivAt (fun t ↦ net.residualMap r (Function.update rho k t) i)
      (net.jacobianLoadEntry r rho i k) (rho k) := by
  by_cases hik : i = k
  · subst hik
    have hload_const :
        ∀ t : ℝ, net.loadMap (Function.update rho i t) r i = net.loadMap rho r i := by
      intro t
      have hsinr_eq : ∀ j, net.sinr (Function.update rho i t) i j = net.sinr rho i j := by
        intro j
        rw [sinr_def, sinr_def]
        have hsum_eq :
            ∑ m ∈ Finset.univ.erase i, net.power m * net.gain m j * Function.update rho i t m =
              ∑ m ∈ Finset.univ.erase i, net.power m * net.gain m j * rho m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
        rw [hsum_eq]
      simp only [loadMap_def, hsinr_eq]
    have hfun : (fun t : ℝ ↦ net.residualMap r (Function.update rho i t) i) =
        fun t : ℝ ↦ t - net.loadMap rho r i := by
      ext t
      simp [residualMap_apply, hload_const t]
    rw [hfun, jacobianLoadEntry_self]
    exact (hasDerivAt_id (rho i : ℝ)).sub_const (net.loadMap rho r i)
  · rw [net.jacobianLoadEntry_of_ne r rho hik]
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    have hterm : ∀ j ∈ net.usersOf i,
        HasDerivAt (fun t : ℝ ↦ r j / Real.logb 2 (1 + net.sinr (Function.update rho k t) i j))
          (Real.log 2 * r j *
            ((net.power k * net.gain k j) / (net.power i * net.gain i j)) /
            ((Real.log (1 + net.sinr rho i j)) ^ 2 *
              ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹))) (rho k) := by
      intro j _
      set D0 : ℝ := (∑ m ∈ Finset.univ.erase i, net.power m * net.gain m j * rho m) + net.noise
      have hD0_pos : 0 < D0 := net.sinrDenom_pos hrho i j
      have hD_term : ∀ m ∈ Finset.univ.erase i,
          HasDerivAt (fun t : ℝ ↦ net.power m * net.gain m j * Function.update rho k t m)
            (if m = k then net.power m * net.gain m j else 0) (rho k) := by
        intro m _
        by_cases hmk : m = k
        · subst hmk
          simp only [Function.update_self, ↓reduceIte]
          simpa [mul_one] using (hasDerivAt_id (rho m)).const_mul (net.power m * net.gain m j)
        · simp only [Function.update_of_ne hmk, hmk, ↓reduceIte]
          exact hasDerivAt_const (rho k) (net.power m * net.gain m j * rho m)
      have hD_deriv : HasDerivAt
          (fun t : ℝ ↦
            (∑ m ∈ Finset.univ.erase i,
              net.power m * net.gain m j * Function.update rho k t m) + net.noise)
          (net.power k * net.gain k j) (rho k) := by
        have hsum_d : HasDerivAt
            (fun t : ℝ ↦ ∑ m ∈ Finset.univ.erase i,
              net.power m * net.gain m j * Function.update rho k t m)
            (∑ m ∈ Finset.univ.erase i,
              if m = k then net.power m * net.gain m j else 0) (rho k) :=
          HasDerivAt.fun_sum hD_term
        simpa [Finset.sum_ite_eq', hk_mem] using hsum_d.add_const net.noise
      have hD_val :
          (∑ m ∈ Finset.univ.erase i,
            net.power m * net.gain m j * Function.update rho k (rho k) m) + net.noise = D0 := by
        simp only [Function.update_eq_self, D0]
      have hsinr_deriv : HasDerivAt
          (fun t : ℝ ↦ net.sinr (Function.update rho k t) i j)
          (-(net.power i * net.gain i j * (net.power k * net.gain k j)) / D0 ^ 2) (rho k) := by
        have hd := (hasDerivAt_const (rho k) (net.power i * net.gain i j)).div hD_deriv
          (by rw [hD_val]; exact hD0_pos.ne')
        rw [hD_val] at hd
        simpa only [Pi.div_def, zero_mul, zero_sub, sinr_def] using hd
      set γ0 : ℝ := net.sinr rho i j
      have hγ0_pos : 0 < γ0 := net.sinr_pos hrho i j
      have hγ0_eq : γ0 = (net.power i * net.gain i j) / D0 := by
        simp only [γ0, sinr_def, D0]
      have h1_val : 1 + net.sinr (Function.update rho k (rho k)) i j = 1 + γ0 := by
        simp [γ0, Function.update_eq_self]
      have hlog_deriv : HasDerivAt
          (fun t : ℝ ↦ Real.log (1 + net.sinr (Function.update rho k t) i j))
          ((-(net.power i * net.gain i j * (net.power k * net.gain k j)) / D0 ^ 2) / (1 + γ0))
          (rho k) := by
        have h1 := hsinr_deriv.const_add 1
        have hlog := h1.log (by rw [h1_val]; linarith)
        simpa [h1_val] using hlog
      have hlogb_deriv : HasDerivAt
          (fun t : ℝ ↦ Real.logb 2 (1 + net.sinr (Function.update rho k t) i j))
          (((-(net.power i * net.gain i j * (net.power k * net.gain k j)) / D0 ^ 2) / (1 + γ0)) /
            Real.log 2) (rho k) := by
        simp only [← Real.log_div_log]
        exact hlog_deriv.div_const (Real.log 2)
      have hlogb_val : Real.logb 2 (1 + net.sinr (Function.update rho k (rho k)) i j) =
          Real.log (1 + γ0) / Real.log 2 := by
        simp [← Real.log_div_log, γ0, Function.update_eq_self]
      have hL0_pos : 0 < Real.log (1 + γ0) := Real.log_pos (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hquot : HasDerivAt
          (fun t : ℝ ↦ r j / Real.logb 2 (1 + net.sinr (Function.update rho k t) i j))
          (-(r j *
            (((-(net.power i * net.gain i j * (net.power k * net.gain k j)) / D0 ^ 2) /
              (1 + γ0)) / Real.log 2)) /
            (Real.log (1 + γ0) / Real.log 2) ^ 2) (rho k) := by
        have hq := (hasDerivAt_const (rho k) (r j)).div hlogb_deriv (by
          rw [hlogb_val]
          exact (div_pos hL0_pos hlog2_pos).ne')
        rw [hlogb_val] at hq
        simpa only [Pi.div_def, zero_mul, zero_sub] using hq
      refine hquot.congr_deriv ?_
      have hpi : net.power i ≠ 0 := (net.power_pos i).ne'
      have hgi : net.gain i j ≠ 0 := (net.gain_pos i j).ne'
      have hD0_ne : D0 ≠ 0 := hD0_pos.ne'
      have hγ0_ne : γ0 ≠ 0 := hγ0_pos.ne'
      have h1γ0_ne : 1 + γ0 ≠ 0 := by linarith
      have hL0_ne : Real.log (1 + γ0) ≠ 0 := hL0_pos.ne'
      have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
      rw [hγ0_eq] at hγ0_ne h1γ0_ne hL0_ne ⊢
      field_simp
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ j ∈ net.usersOf i,
          r j / Real.logb 2 (1 + net.sinr (Function.update rho k t) i j))
        (∑ j ∈ net.usersOf i,
          Real.log 2 * r j *
            ((net.power k * net.gain k j) / (net.power i * net.gain i j)) /
            ((Real.log (1 + net.sinr rho i j)) ^ 2 *
              ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹))) (rho k) :=
      HasDerivAt.fun_sum hterm
    have hload : HasDerivAt
        (fun t : ℝ ↦ net.loadMap (Function.update rho k t) r i)
        ((1 / ((net.numBlocks : ℝ) * net.bandwidth)) *
          ∑ j ∈ net.usersOf i,
            Real.log 2 * r j *
              ((net.power k * net.gain k j) / (net.power i * net.gain i j)) /
              ((Real.log (1 + net.sinr rho i j)) ^ 2 *
                ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹))) (rho k) := by
      simpa [loadMap_def] using hsum.const_mul (1 / ((net.numBlocks : ℝ) * net.bandwidth))
    have hrho_i : HasDerivAt (fun t : ℝ ↦ Function.update rho k t i) 0 (rho k) := by
      simp only [Function.update_of_ne hik]
      exact hasDerivAt_const (rho k) (rho i)
    refine (hrho_i.sub hload).congr_deriv ?_
    rw [zero_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Evaluation of `deriv` of `residualMap` along load coordinate `rho k`. -/
theorem deriv_residualMap_load (r : Fin N → ℝ) {rho : Fin M → ℝ}
    (hrho : ∀ m, 0 ≤ rho m) (i k : Fin M) :
    deriv (fun t ↦ net.residualMap r (Function.update rho k t) i) (rho k) =
      net.jacobianLoadEntry r rho i k :=
  (net.hasDerivAt_residualMap_load r hrho i k).deriv

/-- Fréchet derivative of `rho' ↦ net.residualMap r rho'` represented by `jacobianLoadMatrix`. -/
theorem fderiv_residualMap_load_apply (r : Fin N → ℝ) {rho : Fin M → ℝ}
    (hrho : ∀ i, 0 < rho i) (v : Fin M → ℝ) :
    fderiv ℝ (fun rho' ↦ net.residualMap r rho') rho v =
      net.jacobianLoadMatrix r rho *ᵥ v := by
  have hdiff : DifferentiableAt ℝ (fun rho' ↦ net.residualMap r rho') rho :=
    (net.contDiffAt_residualMap_load r hrho).differentiableAt_one
  exact fderiv_pi_apply_of_hasDerivAt_update hdiff
    (fun i k ↦ net.hasDerivAt_residualMap_load r (fun m ↦ (hrho m).le) i k) v

/-- Equality of continuous linear maps between `fderiv` of `residualMap` in `rho` and
`jacobianLoadMatrix`. -/
theorem fderiv_residualMap_load (r : Fin N → ℝ) {rho : Fin M → ℝ} (hrho : ∀ i, 0 < rho i) :
    fderiv ℝ (fun rho' ↦ net.residualMap r rho') rho =
      (Matrix.toLin' (net.jacobianLoadMatrix r rho)).toContinuousLinearMap := by
  ext v i
  have hv := congr_fun (net.fderiv_residualMap_load_apply r hrho v) i
  simpa [Matrix.toLin'_apply] using hv

/-- At any positive fixed point `net.loadMap rho r = rho` with `r > 0`, `jacobianLoadMatrix` maps
`rho` strictly into the positive orthant. -/
theorem jacobianLoadMatrix_mulVec_pos {r : Fin N → ℝ} {rho : Fin M → ℝ}
    (hr : ∀ j, 0 < r j) (hrho : ∀ i, 0 < rho i) (hfix : net.loadMap rho r = rho) (i : Fin M) :
    0 < (net.jacobianLoadMatrix r rho *ᵥ rho) i := by
  have hrho_nn : ∀ m, 0 ≤ rho m := fun m ↦ (hrho m).le
  have hsplit : (net.jacobianLoadMatrix r rho *ᵥ rho) i =
      rho i + ∑ k ∈ Finset.univ.erase i, net.jacobianLoadEntry r rho i k * rho k := by
    simp only [Matrix.mulVec, dotProduct, jacobianLoadMatrix_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), jacobianLoadEntry_self, one_mul]
  have hoff_sum :
      ∑ k ∈ Finset.univ.erase i, net.jacobianLoadEntry r rho i k * rho k =
        -∑ j ∈ net.usersOf i,
          (r j / ((net.numBlocks : ℝ) * net.bandwidth * Real.logb 2 (1 + net.sinr rho i j))) *
            (((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) /
              (net.power i * net.gain i j)) /
              (Real.log (1 + net.sinr rho i j) *
                ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹))) := by
    have hk_rw : ∀ k ∈ Finset.univ.erase i,
        net.jacobianLoadEntry r rho i k * rho k =
          -∑ j ∈ net.usersOf i,
            Real.log 2 * (r j / ((net.numBlocks : ℝ) * net.bandwidth)) *
              ((net.power k * net.gain k j * rho k) / (net.power i * net.gain i j)) /
              ((Real.log (1 + net.sinr rho i j)) ^ 2 *
                ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹)) := by
      intro k hk
      have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [net.jacobianLoadEntry_of_ne r rho hik, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hk_rw, Finset.sum_neg_distrib, neg_inj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set γ : ℝ := net.sinr rho i j
    set L : ℝ := Real.log (1 + γ)
    set S : ℝ := γ⁻¹ ^ 2 + γ⁻¹
    set RB : ℝ := (net.numBlocks : ℝ) * net.bandwidth
    set P : ℝ := net.power i * net.gain i j
    have hγ_pos : 0 < γ := net.sinr_pos hrho_nn i j
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hL_ne : L ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hS_ne : S ≠ 0 := (by positivity : 0 < S).ne'
    have hrb_ne : RB ≠ 0 := net.rb_pos.ne'
    have hpi_ne : P ≠ 0 := (mul_pos (net.power_pos i) (net.gain_pos i j)).ne'
    simp only [← Real.log_div_log]
    change ∑ x ∈ Finset.univ.erase i,
        Real.log 2 * (r j / RB) * (net.power x * net.gain x j * rho x / P) / (L ^ 2 * S) =
      r j / (RB * (L / Real.log 2)) *
        ((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) / P / (L * S))
    have hpull :
        ∑ x ∈ Finset.univ.erase i,
          Real.log 2 * (r j / RB) * (net.power x * net.gain x j * rho x / P) / (L ^ 2 * S) =
        (Real.log 2 * (r j / RB) / (P * (L ^ 2 * S))) *
          ∑ x ∈ Finset.univ.erase i, net.power x * net.gain x j * rho x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      field_simp
    rw [hpull]
    field_simp
  have hlt_load :
      ∑ j ∈ net.usersOf i,
        (r j / ((net.numBlocks : ℝ) * net.bandwidth * Real.logb 2 (1 + net.sinr rho i j))) *
          (((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) /
            (net.power i * net.gain i j)) /
            (Real.log (1 + net.sinr rho i j) *
              ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹))) <
      net.loadMap rho r i := by
    have hload_sum : net.loadMap rho r i =
        ∑ j ∈ net.usersOf i,
          r j / ((net.numBlocks : ℝ) * net.bandwidth * Real.logb 2 (1 + net.sinr rho i j)) := by
      rw [loadMap_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hload_sum]
    have hterm_strict : ∀ j : Fin N,
        (r j / ((net.numBlocks : ℝ) * net.bandwidth * Real.logb 2 (1 + net.sinr rho i j))) *
          (((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) /
            (net.power i * net.gain i j)) /
            (Real.log (1 + net.sinr rho i j) *
              ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹))) <
        r j / ((net.numBlocks : ℝ) * net.bandwidth * Real.logb 2 (1 + net.sinr rho i j)) := by
      intro j
      have hc_pos : 0 < r j /
          ((net.numBlocks : ℝ) * net.bandwidth * Real.logb 2 (1 + net.sinr rho i j)) :=
        div_pos (hr j) (mul_pos net.rb_pos (net.logb_one_add_sinr_pos hrho_nn i j))
      have hγ_pos : 0 < net.sinr rho i j := net.sinr_pos hrho_nn i j
      have hnum_lt :
          (∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) /
            (net.power i * net.gain i j) < (net.sinr rho i j)⁻¹ := by
        have hinv_eq : (net.sinr rho i j)⁻¹ =
            ((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) + net.noise) /
              (net.power i * net.gain i j) := by
          rw [sinr_def, inv_div]
        rw [hinv_eq]
        exact div_lt_div_of_pos_right (by linarith [net.noise_pos])
          (mul_pos (net.power_pos i) (net.gain_pos i j))
      have hden_gt : (net.sinr rho i j)⁻¹ <
          Real.log (1 + net.sinr rho i j) * ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹) :=
        inv_lt_log_one_add_mul_inv_sq_add_inv hγ_pos
      have hden_pos : 0 <
          Real.log (1 + net.sinr rho i j) * ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹) :=
        lt_trans (inv_pos.mpr hγ_pos) hden_gt
      have hratio_lt :
          ((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) /
            (net.power i * net.gain i j)) /
            (Real.log (1 + net.sinr rho i j) *
              ((net.sinr rho i j)⁻¹ ^ 2 + (net.sinr rho i j)⁻¹)) < 1 :=
        (div_lt_one hden_pos).mpr (hnum_lt.trans hden_gt)
      nlinarith
    rcases net.usersOf_nonempty i with ⟨j₀, hj₀⟩
    exact Finset.sum_lt_sum (fun j _ ↦ (hterm_strict j).le) ⟨j₀, hj₀, hterm_strict j₀⟩
  have hfix_i : net.loadMap rho r i = rho i := congr_fun hfix i
  linarith

private lemma jacobianLoadEntry_nonpos_of_ne {r : Fin N → ℝ} {rho : Fin M → ℝ}
    (hr : ∀ j, 0 < r j) (hrho : ∀ i, 0 < rho i) {i k : Fin M} (hik : i ≠ k) :
    net.jacobianLoadEntry r rho i k ≤ 0 := by
  have hrho_nn : ∀ m, 0 ≤ rho m := fun m ↦ (hrho m).le
  rw [net.jacobianLoadEntry_of_ne r rho hik]
  refine neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ ?_)
  have hγ : 0 < net.sinr rho i j := net.sinr_pos hrho_nn i j
  have hL : 0 < Real.log (1 + net.sinr rho i j) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrj : 0 ≤ r j := (hr j).le
  have hrb : 0 < (net.numBlocks : ℝ) * net.bandwidth := net.rb_pos
  have hp_num : 0 < net.power k * net.gain k j := mul_pos (net.power_pos k) (net.gain_pos k j)
  have hp_den : 0 < net.power i * net.gain i j := mul_pos (net.power_pos i) (net.gain_pos i j)
  positivity

/-- Nonsingularity of `jacobianLoadMatrix` at any positive fixed point `net.loadMap rho r = rho`
with `r > 0`. -/
theorem isUnit_det_jacobianLoadMatrix {r : Fin N → ℝ} {rho : Fin M → ℝ}
    (hr : ∀ j, 0 < r j) (hrho : ∀ i, 0 < rho i) (hfix : net.loadMap rho r = rho) :
    IsUnit (net.jacobianLoadMatrix r rho).det :=
  (isUnit_det_of_generalizedDiagDominant (w := rho) (fun i ↦ by simp)
    (fun i k hik ↦ net.jacobianLoadEntry_nonpos_of_ne hr hrho hik) hrho
    (net.jacobianLoadMatrix_mulVec_pos hr hrho hfix)).1

/-- Invertibility of `fderiv ℝ (fun rho' ↦ net.residualMap r rho') rho` at any positive fixed point
`net.loadMap rho r = rho` with `r > 0`. -/
theorem isInvertible_fderiv_residualMap_load {r : Fin N → ℝ} {rho : Fin M → ℝ}
    (hr : ∀ j, 0 < r j) (hrho : ∀ i, 0 < rho i) (hfix : net.loadMap rho r = rho) :
    (fderiv ℝ (fun rho' ↦ net.residualMap r rho') rho).IsInvertible := by
  rw [net.fderiv_residualMap_load r hrho]
  exact (isUnit_det_of_generalizedDiagDominant (w := rho) (fun i ↦ by simp)
    (fun i k hik ↦ net.jacobianLoadEntry_nonpos_of_ne hr hrho hik) hrho
    (net.jacobianLoadMatrix_mulVec_pos hr hrho hfix)).2

/-! ### Uniqueness, Smoothness, and LIMF Regularity of the Implicit Cell-Load Map -/

private lemma loadMap_mono_rho {r : Fin N → ℝ} {rho₁ rho₂ : Fin M → ℝ}
    (hr : ∀ j, 0 ≤ r j) (hrho₁ : ∀ m, 0 ≤ rho₁ m) (hle : rho₁ ≤ rho₂) (i : Fin M) :
    net.loadMap rho₁ r i ≤ net.loadMap rho₂ r i := by
  have hrho₂ : ∀ m, 0 ≤ rho₂ m := fun m ↦ (hrho₁ m).trans (hle m)
  rw [loadMap_def, loadMap_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity [net.rb_pos])
  have hden_le :
      (∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho₁ k) + net.noise ≤
        (∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho₂ k) + net.noise := by
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
    exact mul_le_mul_of_nonneg_left (hle k)
      (mul_nonneg (net.power_pos k).le (net.gain_pos k j).le)
  have hsinr_le : net.sinr rho₂ i j ≤ net.sinr rho₁ i j := by
    rw [sinr_def, sinr_def]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (net.power_pos i).le (net.gain_pos i j).le)
      (net.sinrDenom_pos hrho₁ i j) hden_le
  have hlogb_le :
      Real.logb 2 (1 + net.sinr rho₂ i j) ≤ Real.logb 2 (1 + net.sinr rho₁ i j) := by
    simp only [← Real.log_div_log]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    exact Real.log_le_log (by linarith [net.sinr_pos hrho₂ i j]) (by linarith)
  exact div_le_div_of_nonneg_left (hr j) (net.logb_one_add_sinr_pos hrho₂ i j) hlogb_le

private lemma loadMap_scale_lt {r : Fin N → ℝ} {rho : Fin M → ℝ} {α : ℝ}
    (hr : ∀ j, 0 < r j) (hrho : ∀ m, 0 < rho m) (hα : 1 < α) (i : Fin M) :
    net.loadMap (α • rho) r i < α * net.loadMap rho r i := by
  have hrho_nn : ∀ m, 0 ≤ rho m := fun m ↦ (hrho m).le
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hαrho_nn : ∀ m, 0 ≤ (α • rho) m := fun m ↦ mul_nonneg hα_pos.le (hrho_nn m)
  rcases net.usersOf_nonempty i with ⟨j₀, hj₀⟩
  have hterm_lt : ∀ j : Fin N,
      r j / Real.logb 2 (1 + net.sinr (α • rho) i j) <
        α * (r j / Real.logb 2 (1 + net.sinr rho i j)) := by
    intro j
    set γ : ℝ := net.sinr rho i j
    have hγ_pos : 0 < γ := net.sinr_pos hrho_nn i j
    have hsinr_gt : γ / α < net.sinr (α • rho) i j := by
      have hden_lt :
          (∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * (α * rho k)) + net.noise <
            α * ((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) + net.noise) := by
        have hpull :
            ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * (α * rho k) =
              α * ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hpull]
        nlinarith [net.noise_pos]
      have hdiv_eq : γ / α =
          (net.power i * net.gain i j) /
            (α * ((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) +
              net.noise)) := by
        simp only [γ, sinr_def, div_div, mul_comm α]
      rw [hdiv_eq, sinr_def]
      exact div_lt_div_of_pos_left (mul_pos (net.power_pos i) (net.gain_pos i j))
        (net.sinrDenom_pos hαrho_nn i j) hden_lt
    have hγ_div_lt : γ / α < γ := div_lt_self hγ_pos hα
    have hγ_div_pos : 0 < γ / α := div_pos hγ_pos hα_pos
    have hanti := strictAntiOn_log_one_add_div hγ_div_pos hγ_pos hγ_div_lt
    have hlog_gt : Real.log (1 + γ) / α < Real.log (1 + γ / α) := by
      have h1 : (Real.log (1 + γ) / γ) * (γ / α) <
          (Real.log (1 + γ / α) / (γ / α)) * (γ / α) :=
        mul_lt_mul_of_pos_right hanti hγ_div_pos
      have hlhs : (Real.log (1 + γ) / γ) * (γ / α) = Real.log (1 + γ) / α := by
        field_simp [hγ_pos.ne', hα_pos.ne']
      have hrhs : (Real.log (1 + γ / α) / (γ / α)) * (γ / α) = Real.log (1 + γ / α) :=
        div_mul_cancel₀ _ hγ_div_pos.ne'
      linarith
    have hlog_gt2 : Real.log (1 + γ) / α < Real.log (1 + net.sinr (α • rho) i j) :=
      hlog_gt.trans (Real.log_lt_log (by linarith) (by linarith))
    have hlogb_gt :
        Real.logb 2 (1 + γ) / α < Real.logb 2 (1 + net.sinr (α • rho) i j) := by
      simp only [← Real.log_div_log]
      have h := div_lt_div_of_pos_right hlog_gt2 (Real.log_pos one_lt_two)
      simpa [div_right_comm] using h
    have hlogb_pos : 0 < Real.logb 2 (1 + γ) / α :=
      div_pos (net.logb_one_add_sinr_pos hrho_nn i j) hα_pos
    have hrecip := div_lt_div_of_pos_left (hr j) hlogb_pos hlogb_gt
    have hrhs_eq : r j / (Real.logb 2 (1 + γ) / α) = α * (r j / Real.logb 2 (1 + γ)) := by
      field_simp [(net.logb_one_add_sinr_pos hrho_nn i j).ne', hα_pos.ne']
    rwa [hrhs_eq] at hrecip
  have hsum_lt :
      ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr (α • rho) i j) <
        α * ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr rho i j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum (fun j _ ↦ (hterm_lt j).le) ⟨j₀, hj₀, hterm_lt j₀⟩
  have hmul := mul_lt_mul_of_pos_left hsum_lt (div_pos zero_lt_one net.rb_pos)
  rw [loadMap_def, loadMap_def]
  linarith

private lemma le_of_pos_fix_interferenceMap {r : Fin N → ℝ} {rho₁ rho₂ : Fin M → ℝ}
    (hr : ∀ j, 0 < r j) (hrho₁ : ∀ i, 0 < rho₁ i) (hrho₂ : ∀ i, 0 < rho₂ i)
    (hfix₁ : net.interferenceMap r rho₁ = rho₁)
    (hfix₂ : net.interferenceMap r rho₂ = rho₂) :
    rho₂ ≤ rho₁ := by
  by_contra hnot
  have hex : ∃ i₀ : Fin M, rho₁ i₀ < rho₂ i₀ := by
    by_contra hall
    push Not at hall
    exact hnot hall
  rcases hex with ⟨i₀, hi₀⟩
  have huniv : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  rcases Finset.exists_max_image Finset.univ (fun k ↦ rho₂ k / rho₁ k) huniv with
    ⟨i, _, himax⟩
  set α : ℝ := rho₂ i / rho₁ i
  have hα_gt_one : 1 < α := by
    have h0 : 1 < rho₂ i₀ / rho₁ i₀ := (one_lt_div (hrho₁ i₀)).mpr hi₀
    exact lt_of_lt_of_le h0 (himax i₀ (Finset.mem_univ i₀))
  have hle_scale : rho₂ ≤ α • rho₁ := by
    intro k
    exact (div_le_iff₀ (hrho₁ k)).mp (himax k (Finset.mem_univ k))
  have hi_eq : rho₂ i = α * rho₁ i := (div_mul_cancel₀ (rho₂ i) (hrho₁ i).ne').symm
  have hstep1 : rho₂ i ≤ net.loadMap (α • rho₁) r i := by
    have hf₂ := congr_fun hfix₂ i
    rw [interferenceMap_apply] at hf₂
    rw [← hf₂]
    exact net.loadMap_mono_rho (fun j ↦ (hr j).le) (fun m ↦ (hrho₂ m).le) hle_scale i
  have hstep2 : net.loadMap (α • rho₁) r i < α * rho₁ i := by
    have hf₁ := congr_fun hfix₁ i
    rw [interferenceMap_apply] at hf₁
    calc
      net.loadMap (α • rho₁) r i < α * net.loadMap rho₁ r i :=
        net.loadMap_scale_lt hr hrho₁ hα_gt_one i
      _ = α * rho₁ i := by rw [hf₁]
  linarith

private lemma eq_of_pos_fix_interferenceMap {r : Fin N → ℝ} {rho₁ rho₂ : Fin M → ℝ}
    (hr : ∀ j, 0 < r j) (hrho₁ : ∀ i, 0 < rho₁ i) (hrho₂ : ∀ i, 0 < rho₂ i)
    (hfix₁ : net.interferenceMap r rho₁ = rho₁)
    (hfix₂ : net.interferenceMap r rho₂ = rho₂) :
    rho₁ = rho₂ :=
  le_antisymm
    (net.le_of_pos_fix_interferenceMap hr hrho₂ hrho₁ hfix₂ hfix₁)
    (net.le_of_pos_fix_interferenceMap hr hrho₁ hrho₂ hfix₁ hfix₂)

private lemma local_contDiff_fix {r₀ : Fin N → ℝ} {rho₀ : Fin M → ℝ}
    (hr₀ : ∀ j, 0 < r₀ j) (hrho₀ : ∀ i, 0 < rho₀ i)
    (hfix₀ : net.interferenceMap r₀ rho₀ = rho₀) :
    ∃ (δ : ℝ) (ψ : (Fin N → ℝ) → (Fin M → ℝ)),
      0 < δ ∧
      ψ r₀ = rho₀ ∧
      ContDiffOn ℝ 1 ψ (Metric.ball r₀ δ) ∧
      ∀ r ∈ Metric.ball r₀ δ,
        (∀ j, 0 < r j) ∧ (∀ i, 0 < ψ r i) ∧ net.interferenceMap r (ψ r) = ψ r := by
  let g : (Fin M → ℝ) × (Fin N → ℝ) → (Fin M → ℝ) := fun p ↦ net.residualMap p.2 p.1
  have hg_cd : ContDiffAt ℝ 1 g (rho₀, r₀) := by
    have hswap : ContDiffAt ℝ 1
        (fun p : (Fin M → ℝ) × (Fin N → ℝ) ↦ (p.2, p.1)) (rho₀, r₀) :=
      contDiffAt_snd.prodMk contDiffAt_fst
    exact ContDiffAt.comp (f := fun p : (Fin M → ℝ) × (Fin N → ℝ) ↦ (p.2, p.1)) (rho₀, r₀)
      (net.contDiffAt_residualMap hrho₀) hswap
  have hg0 : g (rho₀, r₀) = 0 := (net.residualMap_eq_zero_iff r₀ rho₀).mpr hfix₀
  have hfix_load : net.loadMap rho₀ r₀ = rho₀ := by
    simpa [interferenceMap_def] using hfix₀
  have hinv : (fderiv ℝ (fun rho ↦ g (rho, r₀)) rho₀).IsInvertible :=
    net.isInvertible_fderiv_residualMap_load hr₀ hrho₀ hfix_load
  rcases implicit_function_theorem hg_cd hg0 hinv with
    ⟨δ₁, δy, ψ, hδ₁_pos, _, hψ_self, _, hψ_zero, _, hψ_cd, _⟩
  have hopen_r : IsOpen {r : Fin N → ℝ | ∀ j, 0 < r j} := by
    have heq : {r : Fin N → ℝ | ∀ j, 0 < r j} =
        ⋂ j : Fin N, (fun r : Fin N → ℝ ↦ r j) ⁻¹' Ioi 0 := by
      ext r
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
  have hopen_rho : IsOpen {rho : Fin M → ℝ | ∀ i, 0 < rho i} := by
    have heq : {rho : Fin M → ℝ | ∀ i, 0 < rho i} =
        ⋂ i : Fin M, (fun rho : Fin M → ℝ ↦ rho i) ⁻¹' Ioi 0 := by
      ext rho
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  have hψ_cont : ContinuousAt ψ r₀ :=
    ((hψ_cd r₀ (Metric.mem_ball_self hδ₁_pos)).continuousWithinAt).continuousAt
      (Metric.ball_mem_nhds r₀ hδ₁_pos)
  have hev_r : ∀ᶠ r in 𝓝 r₀, ∀ j, 0 < r j := hopen_r.mem_nhds hr₀
  have hev_ψ : ∀ᶠ r in 𝓝 r₀, ∀ i, 0 < ψ r i := by
    have hmem0 : ψ r₀ ∈ {rho : Fin M → ℝ | ∀ i, 0 < rho i} := by
      rw [hψ_self]
      exact hrho₀
    exact hψ_cont.eventually (hopen_rho.mem_nhds hmem0)
  have hev_ball : ∀ᶠ r in 𝓝 r₀, r ∈ Metric.ball r₀ δ₁ := Metric.ball_mem_nhds r₀ hδ₁_pos
  rcases Metric.mem_nhds_iff.mp (hev_ball.and (hev_r.and hev_ψ)) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, ψ, hδ_pos, hψ_self, hψ_cd.mono fun r hr ↦ (hδ hr).1, ?_⟩
  intro r hr
  rcases hδ hr with ⟨hr₁, hr_pos, hψ_pos⟩
  refine ⟨hr_pos, hψ_pos, ?_⟩
  exact (net.residualMap_eq_zero_iff r (ψ r)).mp (hψ_zero r hr₁)

/-- The solvable rate region `\widetilde{ℛ}` is an open subset of `Fin N → ℝ`. -/
theorem isOpen_solvableRateRegion : IsOpen net.solvableRateRegion := by
  rw [Metric.isOpen_iff]
  intro r₀ hr₀
  rw [solvableRateRegion_def] at hr₀
  rcases hr₀ with ⟨hr₀_pos, rho₀, hrho₀_pos, hfix₀⟩
  rcases net.local_contDiff_fix hr₀_pos hrho₀_pos hfix₀ with ⟨δ, ψ, hδ_pos, _, _, hψ_prop⟩
  refine ⟨δ, hδ_pos, fun r hr ↦ ?_⟩
  rcases hψ_prop r hr with ⟨hr_pos, hψ_pos, hfix⟩
  rw [solvableRateRegion_def]
  exact ⟨hr_pos, ψ r, hψ_pos, hfix⟩

/-- Any positive fixed-point map `fImp` on `net.solvableRateRegion` is `C¹` on
`net.solvableRateRegion`. -/
theorem contDiffOn_solvableRateRegion_of_fix {fImp : (Fin N → ℝ) → (Fin M → ℝ)}
    (hfImp : ∀ r ∈ net.solvableRateRegion,
      (∀ i, 0 < fImp r i) ∧ net.interferenceMap r (fImp r) = fImp r) :
    ContDiffOn ℝ 1 fImp net.solvableRateRegion := by
  intro r₀ hr₀
  have hr₀_pos : ∀ j, 0 < r₀ j := by
    rw [solvableRateRegion_def] at hr₀
    exact hr₀.1
  rcases hfImp r₀ hr₀ with ⟨hf_pos₀, hfix₀⟩
  rcases net.local_contDiff_fix hr₀_pos hf_pos₀ hfix₀ with ⟨δ, ψ, hδ_pos, _, hψ_cd, hψ_prop⟩
  have hψ_at : ContDiffAt ℝ 1 ψ r₀ :=
    (hψ_cd r₀ (Metric.mem_ball_self hδ_pos)).contDiffAt (Metric.ball_mem_nhds r₀ hδ_pos)
  have heq : fImp =ᶠ[𝓝 r₀] ψ := by
    filter_upwards [Metric.ball_mem_nhds r₀ hδ_pos] with r hr
    rcases hψ_prop r hr with ⟨hr_pos, hψ_pos, hψ_fix⟩
    have hr_solv : r ∈ net.solvableRateRegion := by
      rw [solvableRateRegion_def]
      exact ⟨hr_pos, ψ r, hψ_pos, hψ_fix⟩
    rcases hfImp r hr_solv with ⟨hf_pos, hf_fix⟩
    exact net.eq_of_pos_fix_interferenceMap hr_pos hf_pos hψ_pos hf_fix hψ_fix
  exact (hψ_at.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Existence of a continuously differentiable positive fixed-point map `fImp` on the solvable rate
domain `\widetilde{ℛ}`. -/
theorem exists_contDiffOn_solvableRateRegion_fix :
    ∃ fImp : (Fin N → ℝ) → (Fin M → ℝ),
      ContDiffOn ℝ 1 fImp net.solvableRateRegion ∧
      ∀ r ∈ net.solvableRateRegion,
        (∀ i, 0 < fImp r i) ∧ net.interferenceMap r (fImp r) = fImp r := by
  classical
  have hex_solv : ∀ r : Fin N → ℝ, r ∈ net.solvableRateRegion →
      ∃ rho : Fin M → ℝ, (∀ i, 0 < rho i) ∧ net.interferenceMap r rho = rho := by
    intro r hr
    rw [solvableRateRegion_def] at hr
    exact hr.2
  let fImp : (Fin N → ℝ) → (Fin M → ℝ) := fun r ↦
    if hr : r ∈ net.solvableRateRegion then Classical.choose (hex_solv r hr) else 0
  have hfImp : ∀ r ∈ net.solvableRateRegion,
      (∀ i, 0 < fImp r i) ∧ net.interferenceMap r (fImp r) = fImp r := by
    intro r hr
    have hf_eq : fImp r = Classical.choose (hex_solv r hr) :=
      dite_eq_left_of_eq_true (eq_true hr)
    rw [hf_eq]
    exact Classical.choose_spec (hex_solv r hr)
  exact ⟨fImp, net.contDiffOn_solvableRateRegion_of_fix hfImp, hfImp⟩

private lemma norm_le_euclideanNorm {K : ℕ} (v : Fin K → ℝ) :
    ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg v)).mpr fun j ↦ ?_
  have hsq : v j ^ 2 ≤ euclideanNorm v ^ 2 := by
    rw [euclideanNorm_sq]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ j)
  rw [Real.norm_eq_abs]
  have habs_sq : |v j| ^ 2 ≤ euclideanNorm v ^ 2 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (v j), euclideanNorm_nonneg v]

/-- If `net.feasibleRateRegion` is compact and a positive fixed-point map `fImp` on
`net.solvableRateRegion` is componentwise monotone on `net.feasibleRateRegion`, then `fImp` belongs
to the `LIMF` class on `net.feasibleRateRegion`. -/
theorem exists_isLIMF_of_fix_on_compact {fImp : (Fin N → ℝ) → (Fin M → ℝ)}
    (hfImp : ∀ r ∈ net.solvableRateRegion,
      (∀ i, 0 < fImp r i) ∧ net.interferenceMap r (fImp r) = fImp r)
    (hcomp : IsCompact net.feasibleRateRegion)
    (hmono : IsMonotoneOnSet net.feasibleRateRegion fImp) :
    ∃ L : Fin M → ℝ, IsLIMF net.feasibleRateRegion L fImp := by
  have hcd : ContDiffOn ℝ 1 fImp net.solvableRateRegion :=
    net.contDiffOn_solvableRateRegion_of_fix hfImp
  have hopen : IsOpen net.solvableRateRegion := net.isOpen_solvableRateRegion
  have hsub : net.feasibleRateRegion ⊆ net.solvableRateRegion :=
    net.feasibleRateRegion_subset_solvableRateRegion
  have hloc : LocallyLipschitzOn net.feasibleRateRegion fImp := by
    intro r hr
    have hcd_at : ContDiffAt ℝ 1 fImp r :=
      (hcd r (hsub hr)).contDiffAt (hopen.mem_nhds (hsub hr))
    rcases hcd_at.exists_lipschitzOnWith with ⟨K, t, ht, hK⟩
    exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  rcases LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp hloc with ⟨K, hK⟩
  refine ⟨fun _ ↦ (K : ℝ), ?_⟩
  rw [isLIMF_def]
  refine ⟨hK.continuousOn, hmono, ?_⟩
  rw [isVecLipschitzOnSet_def]
  refine ⟨fun _ ↦ K.coe_nonneg, fun i x hx y hy ↦ ?_⟩
  have hdist_xy := lipschitzOnWith_iff_dist_le_mul.mp hK x hx y hy
  have hcoord : |fImp x i - fImp y i| ≤ dist (fImp x) (fImp y) := by
    simpa [Real.dist_eq] using dist_le_pi_dist (fImp x) (fImp y) i
  have hnorm : dist x y ≤ euclideanNorm (x - y) := by
    rw [dist_eq_norm]
    exact norm_le_euclideanNorm (x - y)
  calc
    |fImp x i - fImp y i| ≤ dist (fImp x) (fImp y) := hcoord
    _ ≤ (K : ℝ) * dist x y := hdist_xy
    _ ≤ (K : ℝ) * euclideanNorm (x - y) :=
      mul_le_mul_of_nonneg_left hnorm K.coe_nonneg

end LoadCouplingNetwork

/-! ### Counterexample to the Printed Off-Diagonal Ratio in the Load Jacobian -/

/-- There exists a 2-cell, 2-user `LoadCouplingNetwork 2 2` (with disjoint user associations
`usersOf i = {i}` and `rMin` inducing `rhoMin`) and a feasible fixed point `(r, rho)` with
`r ∈ net.feasibleRateRegion`, `rho ∈ net.feasibleLoadSet`, and `net.interferenceMap r rho = rho` at
which the partial derivative `∂g_0 / ∂ρ_1` disagrees with the formula printed in the source
appendix using the inverted power-gain ratio `(p_0 G_{0,j}) / (p_1 G_{1,j})`. -/
theorem exists_appendixC_printed_formula_ne_deriv :
    ∃ (net : LoadCouplingNetwork 2 2) (r : Fin 2 → ℝ) (rho : Fin 2 → ℝ),
      (∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → Disjoint (net.usersOf i₁) (net.usersOf i₂)) ∧
      r ∈ net.feasibleRateRegion ∧
      rho ∈ net.feasibleLoadSet ∧
      net.interferenceMap r rho = rho ∧
      deriv (fun t ↦ net.residualMap r (Function.update rho 1 t) 0) (rho 1) ≠
        -∑ j ∈ net.usersOf 0,
          Real.log 2 * (r j / ((net.numBlocks : ℝ) * net.bandwidth)) *
            ((net.power 0 * net.gain 0 j) / (net.power 1 * net.gain 1 j)) /
            ((Real.log (1 + net.sinr rho 0 j)) ^ 2 *
              ((net.sinr rho 0 j)⁻¹ ^ 2 + (net.sinr rho 0 j)⁻¹)) := by
  have hlogb4 : Real.logb 2 4 = 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [← Real.log_div_log, h4, Real.log_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ 2 (Real.log_pos one_lt_two).ne'
  let net : LoadCouplingNetwork 2 2 := {
    power := ![44 / 29, 120 / 29]
    power_pos := by
      intro i
      fin_cases i <;> norm_num
    gain := fun _ _ ↦ 1
    gain_pos := fun _ _ ↦ zero_lt_one
    noise := 1
    noise_pos := zero_lt_one
    numBlocks := 1
    numBlocks_pos := Nat.zero_lt_one
    bandwidth := 1
    bandwidth_pos := zero_lt_one
    usersOf := fun i ↦ {i}
    usersOf_nonempty := fun i ↦ Finset.singleton_nonempty i
    user_served := fun j ↦ ⟨j, Finset.mem_singleton_self j⟩
    rMin := ![1 / 4, 1 / 4]
    rMin_pos := by
      intro j
      fin_cases j <;> norm_num
    rhoMin := ![1 / 4, 1 / 8]
    rhoMin_pos := by
      intro i
      fin_cases i <;> norm_num
    rhoMin_le_one := by
      intro i
      fin_cases i <;> norm_num
    rMin_induces_rhoMin := by
      intro i
      fin_cases i
      · dsimp only
        simp only [Fin.zero_eta, Fin.isValue]
        have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        rw [he0, Finset.sum_singleton, Finset.sum_singleton]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (1 : ℝ) + (44 / 29 : ℝ) * 1 / ((120 / 29 : ℝ) * 1 * (1 / 8) + 1) = 2 by norm_num,
          Real.logb_self_eq_one one_lt_two]
        norm_num
      · dsimp only
        simp only [Fin.mk_one, Fin.isValue]
        have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
        rw [he1, Finset.sum_singleton, Finset.sum_singleton]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (1 : ℝ) + (120 / 29 : ℝ) * 1 / ((44 / 29 : ℝ) * 1 * (1 / 4) + 1) = 4 by norm_num,
          hlogb4]
        norm_num
  }
  let r : Fin 2 → ℝ := net.rMin
  let rho : Fin 2 → ℝ := net.rhoMin
  have hsinr0 : net.sinr rho 0 0 = 1 := by
    have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    simp only [LoadCouplingNetwork.sinr_def, herase0, Finset.sum_singleton, net, rho]
    norm_num
  have hfix : net.interferenceMap r rho = rho := net.interferenceMap_rMin_rhoMin
  have hr_feas : r ∈ net.feasibleRateRegion := by
    rw [LoadCouplingNetwork.feasibleRateRegion_def]
    exact ⟨net.rMin_pos, le_rfl, rho, net.rhoMin_pos, hfix, le_rfl, net.rhoMin_le_one⟩
  have hrho_feas : rho ∈ net.feasibleLoadSet := by
    rw [LoadCouplingNetwork.feasibleLoadSet_def]
    exact ⟨net.rhoMin_pos, r, hr_feas, le_rfl, hfix, net.rhoMin_le_one⟩
  have hdisj : ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → Disjoint (net.usersOf i₁) (net.usersOf i₂) := by
    intro i₁ i₂ hne
    simpa [net] using hne
  refine ⟨net, r, rho, hdisj, hr_feas, hrho_feas, hfix, ?_⟩
  rw [net.deriv_residualMap_load r (fun m ↦ (net.rhoMin_pos m).le) 0 1,
    net.jacobianLoadEntry_of_ne r rho (by decide)]
  have hu0 : net.usersOf 0 = {0} := rfl
  simp only [hu0, Finset.sum_singleton, hsinr0, show (1 : ℝ) + 1 = 2 by norm_num]
  simp only [net, r]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  intro heq
  field_simp [hlog2_ne] at heq
  norm_num at heq

end Papers.arxiv_2103_11467

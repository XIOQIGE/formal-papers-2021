module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data*", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2107_00384.ForwardJacobian
public import Papers.arxiv_2107_00384.SplittingAlgorithm
public import Papers.arxiv_2107_00384.SplittingCounterexamples

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Splitting Stationarity, `β → ∞` Recovery, and Smoothness Counterexamples

Completes the Section 4 analysis for A. Buccini and P. Díaz de Alba, *A variational non-linear
constrained model for the inversion of FDEM data* (`paper.tex`,
lines 289–308): first-order Fréchet stationarity on the open positive orthant for `1 < q`, global
consensus recovery as `β → ∞`, counterexamples to finite-`β` cluster consensus and `C¹`
smoothness at `0` for `0 < q ≤ 1`, and a joint physical non-vacuity witness.

## Main declarations

* **Open-orthant Fréchet stationarity (`1 < q`)**:
  `differentiableAt_sigmaSubproblemEnergy_of_pos`,
  `fderiv_sigmaSubproblemEnergy_eq_zero_of_isCoordMin`,
  `differentiable_xiSubproblemEnergy_of_one_lt`, `fderiv_xiSubproblemEnergy_eq_zero_of_isMin`,
  `fderiv_fdemSplittingEnergy_eq_zero_of_isCoordMin`.
* **`β → ∞` consensus recovery, Erratum 1 counterexamples, & witness**:
  `exists_subseq_tendsto_isMin_fdemNoisyObj_of_splitting`, `erratum_altMin_cluster_ne_of_initial`,
  `not_differentiableAt_rpowSum_fdemLaplacianVec_zero`,
  `not_differentiableAt_xiSubproblemEnergy_zero`, `exists_splitting_altMin_witness`.

## Source correspondence & errata

* `paper.tex`, Section 4 (`\label{sect:min}`, lines 289–308).
* **Erratum 1 (`paper.tex:294, 301–308`)**: Finite-`β` consensus `Σ* = Ξ* = \widehat{Σ}` fails
  for all finite `β > 0` (`erratum_altMin_cluster_ne_of_initial`), while `Ξ ↦ ‖D(Ξ)‖_q^q` fails
  Fréchet differentiability at `0` for `0 < q ≤ 1`
  (`not_differentiableAt_rpowSum_fdemLaplacianVec_zero`); consensus recovery holds as `β → ∞`
  (`exists_subseq_tendsto_isMin_fdemNoisyObj_of_splitting`).
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2107_00384

private lemma firstCountableTopology_matrix (n N : ℕ) :
    FirstCountableTopology (Matrix (Fin n) (Fin N) ℝ) := by
  change FirstCountableTopology (Fin n → Fin N → ℝ); infer_instance

private lemma mapClusterPt_of_subseq {α : Type*} [TopologicalSpace α] {u : ℕ → α} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {x : α} (hx : Tendsto (u ∘ φ) atTop (𝓝 x)) : MapClusterPt x atTop u :=
  hx.mapClusterPt.clusterPt.mono (Filter.map_mono hφ.tendsto_atTop)

private lemma tendsto_uncurry {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : α → β → γ} (hF : Continuous (fun p : α × β ↦ F p.1 p.2))
    {u : ℕ → α} {v : ℕ → β} {a : α} {b : β}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun k ↦ F (u k) (v k)) atTop (𝓝 (F a b)) :=
  hF.continuousAt.tendsto.comp (hu.prodMk_nhds hv)

/-! ### Section 5: First-order Fréchet stationarity on the open orthant (`1 < q`) -/

section Stationarity

open scoped Matrix.Norms.Elementwise

private def realMatColCLM (n N : ℕ) (j : Fin N) :
    Matrix (Fin n) (Fin N) ℝ →L[ℝ] (Fin n → ℝ) where
  toFun S := realMatCol S j
  map_add' S T := realMatCol_add S T j
  map_smul' c S := realMatCol_smul c S j
  cont := continuous_realMatCol j

private def fdemLaplacianCLM (n N : ℕ) :
    Matrix (Fin n) (Fin N) ℝ →L[ℝ] (Fin N × Fin n → ℝ) where
  toFun := fdemLaplacianVec n N
  map_add' := fdemLaplacianVec_add n N
  map_smul' := fdemLaplacianVec_smul n N
  cont := continuous_fdemLaplacianVec n N

private def matEntryCLM (n N : ℕ) (i : Fin n) (j : Fin N) :
    Matrix (Fin n) (Fin N) ℝ →L[ℝ] ℝ where
  toFun S := S i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma differentiable_frobeniusNormSq {n N : ℕ} :
    Differentiable ℝ (frobeniusNormSq : Matrix (Fin n) (Fin N) ℝ → ℝ) := by
  rw [show (frobeniusNormSq : Matrix (Fin n) (Fin N) ℝ → ℝ) =
      fun S ↦ ∑ i : Fin n, ∑ j : Fin N, (matEntryCLM n N i j S) ^ 2 from by
    ext S; rw [frobeniusNormSq_def]; rfl]
  exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
    (matEntryCLM n N i j).differentiable.pow 2

private lemma differentiableAt_half_complexFrobeniusNormSq_sub (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {S : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hS : ∀ j : Fin N, realMatCol S j ∈ colConePos cfg.n) :
    DifferentiableAt ℝ (fun T : Matrix (Fin cfg.n) (Fin N) ℝ ↦
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg T - Bδ)) S := by
  rw [show (fun T : Matrix (Fin cfg.n) (Fin N) ℝ ↦
        (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg T - Bδ)) = fun T ↦
      (1 / 2 : ℝ) * ∑ p : MeasIdx cfg, ∑ j : Fin N,
        (((fdemVec cfg (realMatColCLM cfg.n N j T) p - Bδ p j).re) ^ 2 +
          ((fdemVec cfg (realMatColCLM cfg.n N j T) p - Bδ p j).im) ^ 2) from by
    ext T; rw [complexFrobeniusNormSq_def]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply, fdemDataMat_apply, Complex.normSq_apply, sq, sq]; rfl]
  refine (DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_).const_mul _
  have hcomp : DifferentiableAt ℝ (fun σ ↦ fdemVec cfg σ p) (realMatColCLM cfg.n N j S) :=
    differentiableAt_pi.mp (differentiableAt_fdemVec_of_pos cfg (hS j)) p
  have hvec : DifferentiableAt ℝ (fun T ↦ fdemVec cfg (realMatColCLM cfg.n N j T) p - Bδ p j) S :=
    (DifferentiableAt.comp S hcomp (realMatColCLM cfg.n N j).differentiableAt).sub
      (differentiableAt_const (Bδ p j))
  exact ((Complex.reCLM.differentiableAt.comp S hvec).pow 2).add
    ((Complex.imCLM.differentiableAt.comp S hvec).pow 2)

/-- Open-orthant Fréchet differentiability of `sigmaSubproblemEnergy cfg N Bδ β Ξ` at any `S`
whose columns all lie in `colConePos cfg.n`. -/
theorem differentiableAt_sigmaSubproblemEnergy_of_pos (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (β : ℝ) (Ξ : Matrix (Fin cfg.n) (Fin N) ℝ)
    {S : Matrix (Fin cfg.n) (Fin N) ℝ} (hS : ∀ j : Fin N, realMatCol S j ∈ colConePos cfg.n) :
    DifferentiableAt ℝ (sigmaSubproblemEnergy cfg N Bδ β Ξ) S := by
  rw [show sigmaSubproblemEnergy cfg N Bδ β Ξ = fun T ↦
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg T - Bδ) +
        (β / 2) * frobeniusNormSq (T - Ξ) from by ext T; rw [sigmaSubproblemEnergy_def]]
  exact (differentiableAt_half_complexFrobeniusNormSq_sub cfg N Bδ hS).add
    ((differentiable_frobeniusNormSq.comp (differentiable_id.sub (differentiable_const Ξ))
      S).const_mul (β / 2))

/-- Differentiability and vanishing of `fderiv ℝ (sigmaSubproblemEnergy cfg N Bδ β Ξstar) Sstar`
for any interior `Σ`-subproblem minimizer (`∀ j, realMatCol Sstar j ∈ colConePos cfg.n`). -/
theorem fderiv_sigmaSubproblemEnergy_eq_zero_of_isCoordMin (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (β : ℝ) (Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ)
    {Sstar : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hpos : ∀ j : Fin N, realMatCol Sstar j ∈ colConePos cfg.n)
    (hmin : ∀ S : Matrix (Fin cfg.n) (Fin N) ℝ,
      sigmaSubproblemObj cfg N Bδ β Ξstar Sstar ≤ sigmaSubproblemObj cfg N Bδ β Ξstar S) :
    DifferentiableAt ℝ (sigmaSubproblemEnergy cfg N Bδ β Ξstar) Sstar ∧
    fderiv ℝ (sigmaSubproblemEnergy cfg N Bδ β Ξstar) Sstar = 0 := by
  let U : Set (Matrix (Fin cfg.n) (Fin N) ℝ) :=
    ⋂ j : Fin N, (fun S : Matrix (Fin cfg.n) (Fin N) ℝ ↦ realMatCol S j) ⁻¹' colConePos cfg.n
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦ (isOpen_colConePos cfg.n).preimage (continuous_realMatCol j)
  have hU_cone : U ⊆ nonnegMatCone cfg.n N := fun S hS ↦
    mem_nonnegMatCone_iff_cols.mpr fun j ↦ colConePos_subset_nonnegCone cfg.n (mem_iInter.mp hS j)
  have hloc : IsLocalMin (sigmaSubproblemEnergy cfg N Bδ β Ξstar) Sstar := by
    filter_upwards [hU_open.mem_nhds (mem_iInter.mpr hpos)] with S hS
    have hobj := hmin S
    rwa [sigmaSubproblemObj_of_mem Ξstar (hU_cone (mem_iInter.mpr hpos)),
      sigmaSubproblemObj_of_mem Ξstar (hU_cone hS), EReal.coe_le_coe_iff] at hobj
  exact ⟨differentiableAt_sigmaSubproblemEnergy_of_pos cfg N Bδ β Ξstar hpos, hloc.fderiv_eq_zero⟩

private lemma differentiable_rpowSum_of_one_lt {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1 < q) :
    Differentiable ℝ (rpowSum q : (ι → ℝ) → ℝ) := fun x ↦ by
  let coord : ι → (ι → ℝ) →L[ℝ] ℝ := fun i ↦
    { toFun := fun y ↦ y i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply i }
  rw [show (rpowSum q : (ι → ℝ) → ℝ) = fun y ↦ ∑ i : ι, |coord i y| ^ q from by
    ext y; rw [rpowSum_def]; rfl]
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have hg : DifferentiableAt ℝ (fun t : ℝ ↦ |t| ^ q) (coord i x) :=
    (hasDerivAt_abs_rpow (x i) hq).differentiableAt
  exact DifferentiableAt.comp x hg (coord i).differentiableAt

/-- Global Fréchet differentiability of `xiSubproblemEnergy cfg N γ q β S` whenever `1 < q`. -/
theorem differentiable_xiSubproblemEnergy_of_one_lt (cfg : FDEMDevice) (N : ℕ)
    (γ : ℝ) {q : ℝ} (hq : 1 < q) (β : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    Differentiable ℝ (xiSubproblemEnergy cfg N γ q β S) := by
  rw [show xiSubproblemEnergy cfg N γ q β S = fun Ξ ↦
      (γ / q) * rpowSum q (fdemLaplacianCLM cfg.n N Ξ) + (β / 2) * frobeniusNormSq (S - Ξ) from by
    ext Ξ; rw [xiSubproblemEnergy_def]; rfl]
  exact (((differentiable_rpowSum_of_one_lt hq).comp
    (fdemLaplacianCLM cfg.n N).differentiable).const_mul _).add
    ((differentiable_frobeniusNormSq.comp
      ((differentiable_const S).sub differentiable_id)).const_mul (β / 2))

/-- Differentiability and vanishing of `fderiv ℝ (xiSubproblemEnergy cfg N γ q β S) Ξstar` for
any minimizer when `1 < q`. -/
theorem fderiv_xiSubproblemEnergy_eq_zero_of_isMin (cfg : FDEMDevice) (N : ℕ)
    (γ : ℝ) {q : ℝ} (hq : 1 < q) (β : ℝ) {S Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hmin : ∀ Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
      xiSubproblemEnergy cfg N γ q β S Ξstar ≤ xiSubproblemEnergy cfg N γ q β S Ξ) :
    Differentiable ℝ (xiSubproblemEnergy cfg N γ q β S) ∧
    fderiv ℝ (xiSubproblemEnergy cfg N γ q β S) Ξstar = 0 := by
  have hloc : IsLocalMin (xiSubproblemEnergy cfg N γ q β S) Ξstar := Eventually.of_forall hmin
  exact ⟨differentiable_xiSubproblemEnergy_of_one_lt cfg N γ hq β S, hloc.fderiv_eq_zero⟩

/-- Joint Fréchet differentiability and stationarity (`fderiv = 0`) of `fdemSplittingEnergy` at any
coordinatewise minimizer `(Sstar, Ξstar)` with `∀ j, realMatCol Sstar j ∈ colConePos cfg.n` and
`1 < q`. -/
theorem fderiv_fdemSplittingEnergy_eq_zero_of_isCoordMin (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ : ℝ) {q : ℝ} (hq : 1 < q) (β : ℝ)
    {Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hpos : ∀ j : Fin N, realMatCol Sstar j ∈ colConePos cfg.n)
    (hSmin : ∀ S : Matrix (Fin cfg.n) (Fin N) ℝ,
      sigmaSubproblemObj cfg N Bδ β Ξstar Sstar ≤ sigmaSubproblemObj cfg N Bδ β Ξstar S)
    (hΞmin : ∀ Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
      xiSubproblemEnergy cfg N γ q β Sstar Ξstar ≤ xiSubproblemEnergy cfg N γ q β Sstar Ξ) :
    DifferentiableAt ℝ (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
      fdemSplittingEnergy cfg N Bδ γ q β p.1 p.2) (Sstar, Ξstar) ∧
    fderiv ℝ (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
      fdemSplittingEnergy cfg N Bδ γ q β p.1 p.2) (Sstar, Ξstar) = 0 := by
  let E : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ → ℝ :=
    fun p ↦ fdemSplittingEnergy cfg N Bδ γ q β p.1 p.2
  have hE_diff : DifferentiableAt ℝ E (Sstar, Ξstar) := by
    rw [show E = fun p ↦ (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg p.1 - Bδ) +
        (γ / q) * rpowSum q (fdemLaplacianCLM cfg.n N p.2) +
        (β / 2) * frobeniusNormSq (p.1 - p.2) from by
      ext p; simp only [E, fdemSplittingEnergy_def]; rfl]
    exact (((differentiableAt_half_complexFrobeniusNormSq_sub cfg N Bδ hpos).comp (Sstar, Ξstar)
      (differentiableAt_fst (𝕜 := ℝ))).add ((((differentiable_rpowSum_of_one_lt hq).comp
        (fdemLaplacianCLM cfg.n N).differentiable).comp (differentiable_snd (𝕜 := ℝ))
          (Sstar, Ξstar)).const_mul (γ / q))).add
      ((differentiable_frobeniusNormSq.comp
        ((differentiable_fst (𝕜 := ℝ)).sub (differentiable_snd (𝕜 := ℝ)))
        (Sstar, Ξstar)).const_mul (β / 2))
  obtain ⟨hS_diff, hS_fd0⟩ :=
    fderiv_sigmaSubproblemEnergy_eq_zero_of_isCoordMin cfg N Bδ β Ξstar hpos hSmin
  obtain ⟨hΞ_diff, hΞ_fd0⟩ :=
    fderiv_xiSubproblemEnergy_eq_zero_of_isMin cfg N γ hq β hΞmin
  have hS0 : HasFDerivAt (sigmaSubproblemEnergy cfg N Bδ β Ξstar)
      (0 : Matrix (Fin cfg.n) (Fin N) ℝ →L[ℝ] ℝ) Sstar := by
    rw [← hS_fd0]; exact hS_diff.hasFDerivAt
  have hΞ0 : HasFDerivAt (xiSubproblemEnergy cfg N γ q β Sstar)
      (0 : Matrix (Fin cfg.n) (Fin N) ℝ →L[ℝ] ℝ) Ξstar := by
    rw [← hΞ_fd0]; exact (hΞ_diff Ξstar).hasFDerivAt
  have hS_fd : HasFDerivAt (fun S ↦ E (S, Ξstar))
      (0 : Matrix (Fin cfg.n) (Fin N) ℝ →L[ℝ] ℝ) Sstar := by
    refine ((hS0.add (hasFDerivAt_const
      ((γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξstar)) Sstar)).congr_of_eventuallyEq
      (Eventually.of_forall fun S ↦ ?_)).congr_fderiv
      (add_zero (0 : Matrix (Fin cfg.n) (Fin N) ℝ →L[ℝ] ℝ))
    dsimp only [E, Pi.add_apply]
    exact fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add cfg N Bδ γ q β S Ξstar
  have hΞ_fd : HasFDerivAt (fun Ξ ↦ E (Sstar, Ξ))
      (0 : Matrix (Fin cfg.n) (Fin N) ℝ →L[ℝ] ℝ) Ξstar := by
    refine (((hasFDerivAt_const
      ((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg Sstar - Bδ)) Ξstar).add
      hΞ0).congr_of_eventuallyEq (Eventually.of_forall fun Ξ ↦ ?_)).congr_fderiv
      (zero_add (0 : Matrix (Fin cfg.n) (Fin N) ℝ →L[ℝ] ℝ))
    dsimp only [E, Pi.add_apply]
    exact fdemSplittingEnergy_eq_add_xiSubproblemEnergy cfg N Bδ γ q β Sstar Ξ
  have hinl : HasFDerivAt (fun S : Matrix (Fin cfg.n) (Fin N) ℝ ↦ (S, Ξstar))
      ((ContinuousLinearMap.id ℝ (Matrix (Fin cfg.n) (Fin N) ℝ)).prod 0) Sstar :=
    (hasFDerivAt_id (𝕜 := ℝ) Sstar).prodMk (hasFDerivAt_const Ξstar Sstar)
  have hinr : HasFDerivAt (fun Ξ : Matrix (Fin cfg.n) (Fin N) ℝ ↦ (Sstar, Ξ))
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Matrix (Fin cfg.n) (Fin N) ℝ)))
      Ξstar :=
    (hasFDerivAt_const Sstar Ξstar).prodMk (hasFDerivAt_id (𝕜 := ℝ) Ξstar)
  have h1 := hE_diff.hasFDerivAt.comp Sstar hinl
  have h2 := hE_diff.hasFDerivAt.comp Ξstar hinr
  have hzero1 := h1.unique hS_fd
  have hzero2 := h2.unique hΞ_fd
  refine ⟨hE_diff, ContinuousLinearMap.ext fun ⟨dS, dΞ⟩ ↦ ?_⟩
  have hv1 : fderiv ℝ E (Sstar, Ξstar) (dS, 0) = 0 :=
    congrArg (fun L : Matrix (Fin cfg.n) (Fin N) ℝ →L[ℝ] ℝ ↦ L dS) hzero1
  have hv2 : fderiv ℝ E (Sstar, Ξstar) (0, dΞ) = 0 :=
    congrArg (fun L : Matrix (Fin cfg.n) (Fin N) ℝ →L[ℝ] ℝ ↦ L dΞ) hzero2
  change fderiv ℝ E (Sstar, Ξstar) (dS, dΞ) =
    (0 : (Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ) →L[ℝ] ℝ) (dS, dΞ)
  rw [show (dS, dΞ) = (dS, 0) + (0, dΞ) by ext <;> simp, map_add, hv1, hv2, add_zero, zero_apply]

end Stationarity

/-! ### Section 6: Sharp `β → ∞` global recovery repairing Erratum 1 -/

section BetaInfinityLimit

/-- **Sharp Repaired Penalty Limit (`β → ∞`, repairing `paper.tex:294, 307`)**: for any survey
`cfg`, `N`, `Bδ`, `0 < γ`, `0 < q`, any `β : ℕ → ℝ` with `∀ k, 0 < β k` and `β → ∞`, and
global minimizers `(Sseq k, Ξseq k)` of `fdemSplittingObj cfg N Bδ γ q (β k)`,
`frobeniusNormSq (Sseq k - Ξseq k) → 0` and a subsequence converges to a consensus global
minimizer `Sstar ∈ nonnegMatCone cfg.n N` of `fdemNoisyObj cfg N Bδ γ q`. -/
theorem exists_subseq_tendsto_isMin_fdemNoisyObj_of_splitting (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q : ℝ} (hγ : 0 < γ) (hq : 0 < q)
    (β : ℕ → ℝ) (hβ_pos : ∀ k, 0 < β k) (hβ_top : Tendsto β atTop atTop)
    (Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ)
    (hmin : ∀ k : ℕ, ∀ S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
      fdemSplittingObj cfg N Bδ γ q (β k) (Sseq k) (Ξseq k) ≤
        fdemSplittingObj cfg N Bδ γ q (β k) S Ξ) :
    Tendsto (fun k ↦ frobeniusNormSq (Sseq k - Ξseq k)) atTop (𝓝 0) ∧
    ∃ (φ : ℕ → ℕ) (Sstar : Matrix (Fin cfg.n) (Fin N) ℝ),
      StrictMono φ ∧ Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) ∧
      Tendsto (Ξseq ∘ φ) atTop (𝓝 Sstar) ∧ Sstar ∈ nonnegMatCone cfg.n N ∧
      ∀ S : Matrix (Fin cfg.n) (Fin N) ℝ,
        fdemNoisyObj cfg N Bδ γ q Sstar ≤ fdemNoisyObj cfg N Bδ γ q S := by
  let M : ℝ := fdemNoisyEnergy cfg N Bδ γ q 0
  have hSseq_cone : ∀ k, Sseq k ∈ nonnegMatCone cfg.n N := fun k ↦
    (fdemSplittingObj_lt_top_iff cfg N Bδ γ q (β k) (Sseq k) (Ξseq k)).mp <|
      lt_of_le_of_lt (hmin k 0 0) ((fdemSplittingObj_lt_top_iff cfg N Bδ γ q (β k) 0 0).mpr
        (zero_mem_nonnegMatCone cfg.n N))
  have hE_le : ∀ k, fdemSplittingEnergy cfg N Bδ γ q (β k) (Sseq k) (Ξseq k) ≤ M := fun k ↦ by
    have h0 := hmin k 0 0
    rwa [fdemSplittingObj_of_mem (hSseq_cone k),
      fdemSplittingObj_of_mem (zero_mem_nonnegMatCone cfg.n N), EReal.coe_le_coe_iff,
      fdemSplittingEnergy_self] at h0
  have hdiff_le : ∀ k, frobeniusNormSq (Sseq k - Ξseq k) ≤ (2 * M) / β k := fun k ↦ by
    have hk := hE_le k; rw [fdemSplittingEnergy_def] at hk
    rw [le_div_iff₀ (hβ_pos k)]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (complexFrobeniusNormSq_nonneg (fdemDataMat cfg (Sseq k) - Bδ)),
      mul_nonneg (div_pos hγ hq).le (rpowSum_nonneg q (fdemLaplacianVec cfg.n N (Ξseq k)))]
  have hdiff_tendsto : Tendsto (fun k ↦ frobeniusNormSq (Sseq k - Ξseq k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hβ_top) (fun k ↦ frobeniusNormSq_nonneg _) hdiff_le
  have hrpow_le : ∀ k, rpowSum q (fdemLaplacianVec cfg.n N (Ξseq k)) ≤ (q / γ) * M := fun k ↦ by
    have hk := hE_le k; rw [fdemSplittingEnergy_def] at hk
    have h1 : (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N (Ξseq k)) ≤ M := by
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (complexFrobeniusNormSq_nonneg (fdemDataMat cfg (Sseq k) - Bδ)),
        mul_nonneg (by positivity [hβ_pos k] : 0 ≤ β k / 2)
          (frobeniusNormSq_nonneg (Sseq k - Ξseq k))]
    have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hq hγ).le
    rwa [show (q / γ) * ((γ / q) * rpowSum q (fdemLaplacianVec cfg.n N (Ξseq k))) =
      rpowSum q (fdemLaplacianVec cfg.n N (Ξseq k)) by field_simp [hγ.ne', hq.ne']] at hmul
  obtain ⟨C₂, _, hC₂⟩ := frobeniusNormSq_le_of_rpowSum_laplacian_le cfg.n N hq ((q / γ) * M)
  have hK : IsCompact {Ξ : Matrix (Fin cfg.n) (Fin N) ℝ | frobeniusNormSq Ξ ≤ C₂} :=
    isCompact_of_isClosed_frobeniusNormSq_le
      (isClosed_le continuous_frobeniusNormSq continuous_const) fun _ h ↦ h
  have hfc := firstCountableTopology_matrix cfg.n N
  obtain ⟨Sstar, _, φ, hφ_mono, hφ_Ξ⟩ := hK.tendsto_subseq fun k ↦ hC₂ (Ξseq k) (hrpow_le k)
  have hφ_S : Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) := by
    have hadd := hφ_Ξ.add ((tendsto_zero_of_tendsto_frobeniusNormSq hdiff_tendsto).comp
      hφ_mono.tendsto_atTop)
    rw [add_zero] at hadd; exact hadd.congr fun r ↦ by simp
  have hSstar_cone := (isClosed_nonnegMatCone cfg.n N).mem_of_tendsto hφ_S
    (Eventually.of_forall fun r ↦ hSseq_cone (φ r))
  refine ⟨hdiff_tendsto, φ, Sstar, hφ_mono, hφ_S, hφ_Ξ, hSstar_cone, fun S ↦ ?_⟩
  by_cases hS : S ∈ nonnegMatCone cfg.n N
  · rw [fdemNoisyObj_of_mem hSstar_cone, fdemNoisyObj_of_mem hS, EReal.coe_le_coe_iff]
    let F : Matrix (Fin cfg.n) (Fin N) ℝ → Matrix (Fin cfg.n) (Fin N) ℝ → ℝ := fun A B ↦
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg A - Bδ) +
        (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N B)
    have hF_cont : Continuous (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
        F p.1 p.2) :=
      (continuous_const.mul (continuous_complexFrobeniusNormSq.comp
        (((continuous_fdemDataMat cfg N).comp continuous_fst).sub continuous_const))).add
        (continuous_const.mul ((continuous_rpowSum hq.le).comp
          ((continuous_fdemLaplacianVec cfg.n N).comp continuous_snd)))
    have hlhs := tendsto_uncurry hF_cont hφ_S hφ_Ξ
    rw [show F Sstar Sstar = fdemNoisyEnergy cfg N Bδ γ q Sstar from
      (fdemNoisyEnergy_def cfg N Bδ γ q Sstar).symm] at hlhs
    refine le_of_tendsto hlhs (Eventually.of_forall fun r ↦ ?_)
    have hcmp := hmin (φ r) S S
    rw [fdemSplittingObj_of_mem (hSseq_cone (φ r)), fdemSplittingObj_of_mem hS,
      EReal.coe_le_coe_iff, fdemSplittingEnergy_self, fdemSplittingEnergy_def] at hcmp
    dsimp only [F, Function.comp_def]
    linarith [mul_nonneg (by positivity [hβ_pos (φ r)] : 0 ≤ β (φ r) / 2)
      (frobeniusNormSq_nonneg (Sseq (φ r) - Ξseq (φ r)))]
  · rw [fdemNoisyObj_of_notMem hS]; exact le_top

end BetaInfinityLimit

/-! ### Section 7: Counterexamples to `paper.tex:307` and `[GS99]` smoothness (`paper.tex:301`) -/

section Counterexamples

/-- **Disproof of consensus (`paper.tex:307`) for every finite `β > 0`**: using a multi-layer
physical `FDEMDevice` (`cfg.n = 2`, `cfg.μ₀ = vacuumPermeability`) and `(S_ref, Bδ, γ)` as in
`erratum_splitting_global_min_ne`, for every `N > 0`, `q ∈ (0, 2]`, and EVERY finite `β > 0`,
starting `IsAltMinSeq` from `Ξseq 0 = S_ref` admits cluster points, yet NO cluster point
`(Sstar, Ξstar)` can satisfy `Sstar = Ξstar`. -/
theorem erratum_altMin_cluster_ne_of_initial :
    ∃ cfg : FDEMDevice, cfg.n = 2 ∧ cfg.μ₀ = vacuumPermeability ∧
      ∀ (N : ℕ), 0 < N →
        ∃ (S_ref : Matrix (Fin cfg.n) (Fin N) ℝ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ),
          S_ref ∈ nonnegMatCone cfg.n N ∧ Bδ = fdemDataMat cfg S_ref ∧ Bδ ≠ 0 ∧
          ∀ q ∈ Ioc (0 : ℝ) 2, ∃ γ > 0, ∀ β > 0,
            (∃ Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ,
              IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq ∧ Ξseq 0 = S_ref) ∧
            ∀ Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ,
              IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq → Ξseq 0 = S_ref →
                (∃ Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ,
                  MapClusterPt (Sstar, Ξstar) atTop (fun k ↦ (Sseq k, Ξseq k))) ∧
                ∀ Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ,
                  MapClusterPt (Sstar, Ξstar) atTop (fun k ↦ (Sseq k, Ξseq k)) →
                    Sstar ≠ Ξstar := by
  obtain ⟨ρ₀, hρ₀_pos, hpos⟩ := fdemSingleGen_im_pos_of_small_rho_n_one Nat.zero_lt_one Fin.elim0
    vacuumPermeability_pos (fun _ ↦ 1) zero_lt_one zero_lt_one zero_lt_one
  let cfg : FDEMDevice :=
    { n := 2, hn := Nat.zero_lt_two, mρ := 1, mh := 1, mω := 1, d := fun _ ↦ 1,
      hd := fun _ ↦ zero_lt_one, μ₀ := vacuumPermeability, hμ₀ := vacuumPermeability_pos,
      ρ := fun _ ↦ ρ₀, hρ := fun _ ↦ hρ₀_pos, h := fun _ ↦ 1, hh := fun _ ↦ zero_lt_one,
      ω := fun _ ↦ 1, hω := fun _ ↦ zero_lt_one }
  have hvec_ne : fdemVec cfg (fun _ ↦ 1) ≠ 0 := fun h0 ↦ by
    have him := hpos ρ₀ ⟨hρ₀_pos, le_rfl⟩
    have hval := congrArg (fun f : MeasIdx cfg → ℂ ↦ (f (0, 0, 0, 0)).im) h0
    simp only [fdemVec_apply, Pi.zero_apply, Complex.zero_im] at hval
    change (fdemSingleGen 2 Nat.zero_lt_two (fun _ ↦ 1) vacuumPermeability 0 (fun _ ↦ 1)
      (fun _ ↦ vacuumPermeability) 1 1 ρ₀).im = 0 at hval
    rw [fdemSingleGen_two_const Nat.zero_lt_two Nat.zero_lt_one (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) vacuumPermeability_pos 0 1 1 1 ρ₀ zero_lt_one] at hval
    linarith
  refine ⟨cfg, rfl, rfl, fun N hN ↦ ?_⟩
  let S_ref : Matrix (Fin cfg.n) (Fin N) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ := fdemDataMat cfg S_ref
  have hS_ref_cone : S_ref ∈ nonnegMatCone cfg.n N := fun _ _ ↦ zero_le_one
  have hBδ_ne : Bδ ≠ 0 := fun h0 ↦ hvec_ne <| by
    ext p; have hcol : realMatCol S_ref ⟨0, hN⟩ = fun _ ↦ (1 : ℝ) := rfl
    simpa [Bδ, fdemDataMat_apply, hcol] using
      congrArg (fun M : Matrix (MeasIdx cfg) (Fin N) ℂ ↦ M p ⟨0, hN⟩) h0
  refine ⟨S_ref, Bδ, hS_ref_cone, rfl, hBδ_ne, fun q hq ↦ ?_⟩
  have hq_pos : 0 < q := hq.1
  have hB_pos : 0 < complexFrobeniusNormSq Bδ := lt_of_le_of_ne (complexFrobeniusNormSq_nonneg Bδ)
    (fun h0 ↦ hBδ_ne (complexFrobeniusNormSq_eq_zero_iff.mp h0.symm))
  set D_val := (1 / 2 : ℝ) * complexFrobeniusNormSq Bδ
  set R_val := rpowSum q (fdemLaplacianVec cfg.n N S_ref)
  have hR_nn : 0 ≤ R_val := rpowSum_nonneg q _
  let γ := q * D_val / (2 * (R_val + 1))
  have hγ_pos : 0 < γ := by dsimp [γ, D_val]; positivity
  have hγ_lt : (γ / q) * R_val < D_val := by
    have hfrac : R_val / (2 * (R_val + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [show (γ / q) * R_val = D_val * (R_val / (2 * (R_val + 1))) by
      dsimp [γ]; field_simp [hq_pos.ne']]
    nlinarith [show 0 < D_val by dsimp [D_val]; positivity]
  refine ⟨γ, hγ_pos, fun β hβ ↦ ⟨exists_isAltMinSeq cfg N Bδ hγ_pos.le hq_pos hβ S_ref, ?_⟩⟩
  intro Sseq Ξseq hseq hΞ₀
  obtain ⟨_, φ₀, S₀, Ξ₀, hφ₀_mono, hφ₀_S, hφ₀_Ξ, _, _, _⟩ :=
    exists_subseq_tendsto_isAltMinSeq cfg N Bδ hγ_pos hq_pos hβ hseq
  refine ⟨⟨S₀, Ξ₀, mapClusterPt_of_subseq hφ₀_mono (hφ₀_S.prodMk_nhds hφ₀_Ξ)⟩,
    fun Sstar Ξstar hcl h_eq ↦ ?_⟩
  have hfc := firstCountableTopology_matrix cfg.n N
  obtain ⟨φ, hφ_mono, hφ_tendsto⟩ := hcl.tendsto_subseq
  have hφ_S : Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tendsto
  have hφ_Ξ : Tendsto (Ξseq ∘ φ) atTop (𝓝 Ξstar) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tendsto
  have hΞ_min := isMin_xiSubproblemEnergy_of_tendsto_isAltMinSeq hq_pos hseq
    hφ_mono.tendsto_atTop hφ_S hφ_Ξ
  have hSstar_zero : Sstar = 0 := xiSubproblem_minimizer_eq_zero_of_eq cfg N hq_pos hγ_pos hβ
    Sstar Ξstar (fun Ξ' ↦ by simpa [xiSubproblemEnergy_def] using hΞ_min Ξ') h_eq
  have hΞstar_zero : Ξstar = 0 := h_eq.symm.trans hSstar_zero
  have hE1_le : fdemSplittingEnergy cfg N Bδ γ q β (Sseq 1) (Ξseq 1) ≤ (γ / q) * R_val := by
    have hS1_min := (hseq 0).1 S_ref
    rw [hΞ₀, sigmaSubproblemObj_of_mem S_ref (isAltMinSeq_mem_nonnegMatCone hseq 0),
      sigmaSubproblemObj_of_mem S_ref hS_ref_cone, EReal.coe_le_coe_iff,
      sigmaSubproblemEnergy_def, sigmaSubproblemEnergy_def, sub_self (fdemDataMat cfg S_ref),
      complexFrobeniusNormSq_zero, sub_self S_ref, frobeniusNormSq_zero] at hS1_min
    have hE1_0 : fdemSplittingEnergy cfg N Bδ γ q β (Sseq 1) (Ξseq 0) ≤ (γ / q) * R_val := by
      rw [hΞ₀, fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add, sigmaSubproblemEnergy_def]
      dsimp [R_val]; linarith
    exact (altMinSeq_xi_halfstep_le hseq 0).trans hE1_0
  have hE_lim : Tendsto (fun r ↦ fdemSplittingEnergy cfg N Bδ γ q β (Sseq (φ r)) (Ξseq (φ r)))
      atTop (𝓝 D_val) := by
    have h0 := (continuous_fdemSplittingEnergy cfg N Bδ γ hq_pos.le β).continuousAt.tendsto.comp
      hφ_tendsto
    rwa [show fdemSplittingEnergy cfg N Bδ γ q β Sstar Ξstar = D_val by
      rw [hSstar_zero, hΞstar_zero, fdemSplittingEnergy_def, fdemDataMat_zero,
        complexFrobeniusNormSq_sub_comm, sub_zero, fdemLaplacianVec_zero,
        rpowSum_zero_of_ne_zero hq_pos.ne', sub_self, frobeniusNormSq_zero]; dsimp [D_val]; ring]
      at h0
  linarith [le_of_tendsto hE_lim (by
    filter_upwards [hφ_mono.tendsto_atTop.eventually (Ici_mem_atTop 1)] with r hr
    exact (altMinSeq_energy_le_one hseq hr).trans hE1_le)]

section SmoothnessCounterexamples

open scoped Matrix.Norms.Elementwise

/-- **Refutation of `[GS99]` $C^1$ smoothness (`paper.tex:301`)**: for every `0 < n`, `0 < N`, and
`0 < q ≤ 1`, `Ξ ↦ rpowSum q (fdemLaplacianVec n N Ξ)` is NOT Fréchet differentiable at `0`. -/
theorem not_differentiableAt_rpowSum_fdemLaplacianVec_zero {n N : ℕ}
    (hn : 0 < n) (hN : 0 < N) {q : ℝ} (hq_pos : 0 < q) (hq_le : q ≤ 1) :
    ¬ DifferentiableAt ℝ (fun Ξ : Matrix (Fin n) (Fin N) ℝ ↦
      rpowSum q (fdemLaplacianVec n N Ξ)) 0 := by
  intro hdiff
  let V : Matrix (Fin n) (Fin N) ℝ :=
    Matrix.of fun i j ↦ if i = ⟨0, hn⟩ ∧ j = ⟨0, hN⟩ then (1 : ℝ) else 0
  have hV_ne : V ≠ 0 := fun h0 ↦ by
    simpa [V] using congrArg (fun M : Matrix (Fin n) (Fin N) ℝ ↦ M ⟨0, hn⟩ ⟨0, hN⟩) h0
  have hD_ne : fdemLaplacianVec n N V ≠ 0 := fun h0 ↦
    hV_ne (fdemLaplacianVec_injective n N (by rwa [fdemLaplacianVec_zero]))
  let R := rpowSum q (fdemLaplacianVec n N V)
  have hR_pos : 0 < R :=
    lt_of_le_of_ne (rpowSum_nonneg q _) (fun h0 ↦ hD_ne ((rpowSum_eq_zero_iff hq_pos).mp h0.symm))
  let F : Matrix (Fin n) (Fin N) ℝ → ℝ := fun Ξ ↦ rpowSum q (fdemLaplacianVec n N Ξ)
  let g := F ∘ fun t : ℝ ↦ t • V
  have hdiff0 : DifferentiableAt ℝ F ((0 : ℝ) • V) := by
    change DifferentiableAt ℝ F 0 at hdiff; rwa [zero_smul]
  have hg_diff : DifferentiableAt ℝ g 0 := hdiff0.comp 0 (differentiableAt_id.smul_const V)
  have hg_eq : ∀ t : ℝ, g t = |t| ^ q * R := fun t ↦ by
    dsimp [g, F, R, Function.comp_def]
    rw [fdemLaplacianVec_smul, rpowSum_def, rpowSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg _)]
  rcases eq_or_lt_of_le hq_le with rfl | hq_lt
  · exact not_differentiableAt_abs_zero (by
      rw [show (abs : ℝ → ℝ) = fun t ↦ R⁻¹ * g t from by
        ext t; rw [hg_eq t, Real.rpow_one]; field_simp [hR_pos.ne']]
      exact hg_diff.const_mul R⁻¹)
  · have hg0 : g 0 = 0 := by simp [hg_eq 0, Real.zero_rpow hq_pos.ne']
    have hderiv : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
      simpa only [zero_add, smul_eq_mul, hg0, sub_zero] using hg_diff.hasDerivAt.tendsto_slope_zero
    let tseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have htseq_pos : ∀ k : ℕ, 0 < tseq k := fun k ↦ by dsimp [tseq]; positivity
    have htseq_tend : Tendsto tseq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ (htseq_pos k).ne')
    have hslope_eq : ∀ k : ℕ, (tseq k)⁻¹ * (g (tseq k) - g 0) = ((k : ℝ) + 1) ^ (1 - q) * R := by
      intro k; rw [hg0, sub_zero, hg_eq (tseq k), abs_of_pos (htseq_pos k)]
      calc (tseq k)⁻¹ * (tseq k ^ q * R) = ((tseq k)⁻¹ ^ (1 : ℝ) * tseq k ^ q) * R := by
            rw [Real.rpow_one]; ring
        _ = (((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (-q)) * R := by
            dsimp [tseq]; rw [inv_inv, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
        _ = ((k : ℝ) + 1) ^ (1 - q) * R := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < (k : ℝ) + 1), sub_eq_add_neg]
    have hslope_top : Tendsto (fun k : ℕ ↦ (tseq k)⁻¹ * (g (tseq k) - g 0)) atTop atTop := by
      simp_rw [hslope_eq]
      exact ((tendsto_rpow_atTop (sub_pos.mpr hq_lt)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_mul_const hR_pos
    exact not_tendsto_atTop_of_tendsto_nhds (hderiv.comp htseq_tend) hslope_top

/-- Refutation of `[GS99]` $C^1$ smoothness for `xiSubproblemEnergy` at `Ξ = 0` whenever
`0 < N`, `0 < γ`, and `0 < q ≤ 1`. -/
theorem not_differentiableAt_xiSubproblemEnergy_zero (cfg : FDEMDevice) {N : ℕ} (hN : 0 < N)
    {γ q : ℝ} (hγ : 0 < γ) (hq_pos : 0 < q) (hq_le : q ≤ 1)
    (β : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    ¬ DifferentiableAt ℝ (xiSubproblemEnergy cfg N γ q β S) 0 := by
  intro hdiff
  let entry : Fin cfg.n → Fin N → Matrix (Fin cfg.n) (Fin N) ℝ →L[ℝ] ℝ := fun i j ↦
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hquad : DifferentiableAt ℝ
      (fun Ξ : Matrix (Fin cfg.n) (Fin N) ℝ ↦ (β / 2) * frobeniusNormSq (S - Ξ)) 0 := by
    rw [show (fun Ξ : Matrix (Fin cfg.n) (Fin N) ℝ ↦ (β / 2) * frobeniusNormSq (S - Ξ)) =
        fun Ξ ↦ (β / 2) * ∑ i : Fin cfg.n, ∑ j : Fin N, (S i j - entry i j Ξ) ^ 2 from by
      ext Ξ; rw [frobeniusNormSq_def]; rfl]
    refine (DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_).const_mul _
    exact ((differentiableAt_const _).sub (entry i j).differentiableAt).pow 2
  have hsub : DifferentiableAt ℝ (fun Ξ : Matrix (Fin cfg.n) (Fin N) ℝ ↦
      rpowSum q (fdemLaplacianVec cfg.n N Ξ)) 0 := by
    refine ((hdiff.sub hquad).const_mul (q / γ)).congr_of_eventuallyEq
      (Eventually.of_forall fun Ξ ↦ ?_)
    dsimp only [Pi.sub_apply]; rw [xiSubproblemEnergy_def]; field_simp [hγ.ne', hq_pos.ne']; ring
  exact not_differentiableAt_rpowSum_fdemLaplacianVec_zero cfg.hn hN hq_pos hq_le hsub

end SmoothnessCounterexamples

end Counterexamples

/-! ### Section 8: Joint intended-domain non-vacuity witness -/

section JointWitness

/-- Joint intended-domain non-vacuity witness on a genuine `2 × 2` physical FDEM survey
(`cfg.n = 2`, `N = 2`, `cfg.μ₀ = vacuumPermeability`, `q = 1`): exhibits nonzero realizable data
`Bδ = fdemDataMat cfg S_true ≠ 0`, an alternating minimization sequence `IsAltMinSeq` with half-step
monotonicity and cluster-point coordinatewise global minimality, and `β → ∞` recovery of a global
minimizer of `fdemNoisyObj`. -/
theorem exists_splitting_altMin_witness :
    ∃ (cfg : FDEMDevice) (S_true : Matrix (Fin cfg.n) (Fin 2) ℝ)
      (Bδ : Matrix (MeasIdx cfg) (Fin 2) ℂ) (Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin 2) ℝ)
      (φ : ℕ → ℕ) (Sstar Ξstar : Matrix (Fin cfg.n) (Fin 2) ℝ)
      (β : ℕ → ℝ) (Smin Ξmin : ℕ → Matrix (Fin cfg.n) (Fin 2) ℝ)
      (ψ : ℕ → ℕ) (Shat : Matrix (Fin cfg.n) (Fin 2) ℝ),
      cfg.n = 2 ∧ cfg.μ₀ = vacuumPermeability ∧
      S_true ∈ nonnegMatCone cfg.n 2 ∧ S_true ≠ 0 ∧ Bδ = fdemDataMat cfg S_true ∧ Bδ ≠ 0 ∧
      IsAltMinSeq cfg 2 Bδ 1 1 1 Sseq Ξseq ∧ Ξseq 0 = S_true ∧
      (∀ k : ℕ, 1 ≤ k →
        fdemSplittingEnergy cfg 2 Bδ 1 1 1 (Sseq (k + 1)) (Ξseq (k + 1)) ≤
          fdemSplittingEnergy cfg 2 Bδ 1 1 1 (Sseq (k + 1)) (Ξseq k) ∧
        fdemSplittingEnergy cfg 2 Bδ 1 1 1 (Sseq (k + 1)) (Ξseq k) ≤
          fdemSplittingEnergy cfg 2 Bδ 1 1 1 (Sseq k) (Ξseq k) ∧
        Sseq (k + 1) ∈ nonnegMatCone cfg.n 2) ∧
      Tendsto (fun k ↦ frobeniusNormSq (Ξseq (k + 1) - Ξseq k)) atTop (𝓝 0) ∧
      StrictMono φ ∧ Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) ∧ Tendsto (Ξseq ∘ φ) atTop (𝓝 Ξstar) ∧
      MapClusterPt (Sstar, Ξstar) atTop (fun k ↦ (Sseq k, Ξseq k)) ∧
      Sstar ∈ nonnegMatCone cfg.n 2 ∧
      (∀ S, sigmaSubproblemObj cfg 2 Bδ 1 Ξstar Sstar ≤ sigmaSubproblemObj cfg 2 Bδ 1 Ξstar S) ∧
      (∀ Ξ, xiSubproblemEnergy cfg 2 1 1 1 Sstar Ξstar ≤ xiSubproblemEnergy cfg 2 1 1 1 Sstar Ξ) ∧
      (∀ k, 0 < β k) ∧ Tendsto β atTop atTop ∧
      (∀ k S Ξ, fdemSplittingObj cfg 2 Bδ 1 1 (β k) (Smin k) (Ξmin k) ≤
        fdemSplittingObj cfg 2 Bδ 1 1 (β k) S Ξ) ∧
      Tendsto (fun k ↦ frobeniusNormSq (Smin k - Ξmin k)) atTop (𝓝 0) ∧
      StrictMono ψ ∧ Tendsto (Smin ∘ ψ) atTop (𝓝 Shat) ∧ Tendsto (Ξmin ∘ ψ) atTop (𝓝 Shat) ∧
      Shat ∈ nonnegMatCone cfg.n 2 ∧
      ∀ S, fdemNoisyObj cfg 2 Bδ 1 1 Shat ≤ fdemNoisyObj cfg 2 Bδ 1 1 S := by
  obtain ⟨ρ₀, hρ₀_pos, hpos⟩ := fdemSingleGen_im_pos_of_small_rho_n_one Nat.zero_lt_one Fin.elim0
    vacuumPermeability_pos (fun _ ↦ 1) zero_lt_one zero_lt_one zero_lt_one
  let cfg : FDEMDevice :=
    { n := 2, hn := Nat.zero_lt_two, mρ := 1, mh := 1, mω := 1, d := fun _ ↦ 1,
      hd := fun _ ↦ zero_lt_one, μ₀ := vacuumPermeability, hμ₀ := vacuumPermeability_pos,
      ρ := fun _ ↦ ρ₀, hρ := fun _ ↦ hρ₀_pos, h := fun _ ↦ 1, hh := fun _ ↦ zero_lt_one,
      ω := fun _ ↦ 1, hω := fun _ ↦ zero_lt_one }
  let S_true : Matrix (Fin cfg.n) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (1 : ℝ) else ((i.1 + 2 : ℕ) : ℝ)
  have hS_true_cone : S_true ∈ nonnegMatCone cfg.n 2 := fun i j ↦ by
    dsimp [S_true]; split_ifs <;> positivity
  have hS_true_ne : S_true ≠ 0 := fun h0 ↦ by
    simpa [S_true] using congrArg (fun M : Matrix (Fin cfg.n) (Fin 2) ℝ ↦ M ⟨0, cfg.hn⟩ 0) h0
  let Bδ : Matrix (MeasIdx cfg) (Fin 2) ℂ := fdemDataMat cfg S_true
  have hBδ_ne : Bδ ≠ 0 := fun h0 ↦ by
    have him := hpos ρ₀ ⟨hρ₀_pos, le_rfl⟩
    have hval := congrArg (fun M : Matrix (MeasIdx cfg) (Fin 2) ℂ ↦ (M (0, 0, 0, 0) 0).im) h0
    have hcol : realMatCol S_true 0 = fun _ ↦ (1 : ℝ) := by ext i; simp [S_true, realMatCol_apply]
    have hae : (fun lam : ℝ ↦
          ((lam : ℂ) ^ (1 - (0 : Fin 2).1)) * ((Real.exp (-2 * 1 * lam) : ℝ) : ℂ) *
            reflFactorGen 2 Nat.zero_lt_two (fun _ ↦ 1) vacuumPermeability (fun _ ↦ 1)
              (fun _ ↦ vacuumPermeability) 1 lam) =ᵐ[MeasureTheory.volume.restrict (Ioi (0 : ℝ))]
        fun lam : ℝ ↦ ((lam : ℂ) ^ (1 - (0 : Fin 2).1)) * ((Real.exp (-2 * 1 * lam) : ℝ) : ℂ) *
            reflFactorGen 1 Nat.zero_lt_one Fin.elim0 vacuumPermeability (fun _ ↦ 1)
              (fun _ ↦ vacuumPermeability) 1 lam := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with lam hlam
      rw [reflFactorGen_two_const Nat.zero_lt_two Nat.zero_lt_one (fun _ ↦ 1)
        (fun _ ↦ zero_lt_one) vacuumPermeability_pos 1 zero_lt_one hlam]
    have hB0 : Bδ (0, 0, 0, 0) 0 =
        fdemSingleGen 1 Nat.zero_lt_one Fin.elim0 cfg.μ₀ 0 (fun _ ↦ 1) (fun _ ↦ cfg.μ₀) 1 1 ρ₀ := by
      change fdemDataMat cfg S_true (0, 0, 0, 0) 0 = _
      rw [fdemDataMat_apply, hcol, fdemVec_apply, fdemSingleGen_def, fdemSingleGen_def]
      dsimp only [cfg]; rw [MeasureTheory.hankelTransform_congr_ae hae]
    rw [hB0, Matrix.zero_apply, Complex.zero_im] at hval; linarith
  obtain ⟨Sseq, Ξseq, hseq, hΞ₀⟩ :=
    exists_isAltMinSeq cfg 2 Bδ zero_le_one zero_lt_one zero_lt_one S_true
  obtain ⟨_, φ, Sstar, Ξstar, hφ_mono, hφ_S, hφ_Ξ, _, _, _⟩ :=
    exists_subseq_tendsto_isAltMinSeq cfg 2 Bδ zero_lt_one zero_lt_one zero_lt_one hseq
  have hcl : MapClusterPt (Sstar, Ξstar) atTop (fun k ↦ (Sseq k, Ξseq k)) :=
    mapClusterPt_of_subseq hφ_mono (hφ_S.prodMk_nhds hφ_Ξ)
  obtain ⟨hSstar_cone, hSstar_min, hΞstar_min, _, _⟩ :=
    isCoordMin_cluster_isAltMinSeq cfg 2 Bδ 1 zero_lt_one 1 hseq hcl
  have hdiff_Ξ := (tendsto_frobeniusNormSq_diff_isAltMinSeq_of_one_le cfg 2 Bδ zero_le_one le_rfl
    zero_lt_one hseq).2
  let β : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ by dsimp [β]; positivity
  have hβ_top : Tendsto β atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  classical
  have hex_min : ∀ k : ℕ, ∃ p : Matrix (Fin cfg.n) (Fin 2) ℝ × Matrix (Fin cfg.n) (Fin 2) ℝ,
      ∀ S Ξ, fdemSplittingObj cfg 2 Bδ 1 1 (β k) p.1 p.2 ≤
        fdemSplittingObj cfg 2 Bδ 1 1 (β k) S Ξ := fun k ↦
    let ⟨S', _, Ξ', h'⟩ := exists_isMin_fdemSplittingObj cfg 2 Bδ zero_lt_one zero_lt_one (hβ_pos k)
    ⟨(S', Ξ'), h'⟩
  obtain ⟨hdiff_min, ψ, Shat, hψ_mono, hψ_S, hψ_Ξ, hShat_cone, hShat_min⟩ :=
    exists_subseq_tendsto_isMin_fdemNoisyObj_of_splitting cfg 2 Bδ zero_lt_one zero_lt_one β
      hβ_pos hβ_top (fun k ↦ (Classical.choose (hex_min k)).1)
      (fun k ↦ (Classical.choose (hex_min k)).2) (fun k ↦ Classical.choose_spec (hex_min k))
  exact ⟨cfg, S_true, Bδ, Sseq, Ξseq, φ, Sstar, Ξstar, β,
    (fun k ↦ (Classical.choose (hex_min k)).1), (fun k ↦ (Classical.choose (hex_min k)).2),
    ψ, Shat, rfl, rfl, hS_true_cone, hS_true_ne, rfl, hBδ_ne, hseq, hΞ₀,
    fun k hk ↦ altMinSeq_energy_antitone hseq hk, hdiff_Ξ, hφ_mono, hφ_S, hφ_Ξ, hcl,
    hSstar_cone, hSstar_min, hΞstar_min, hβ_pos, hβ_top,
    (fun k ↦ Classical.choose_spec (hex_min k)), hdiff_min, hψ_mono, hψ_S, hψ_Ξ,
    hShat_cone, hShat_min⟩

end JointWitness

end Papers.arxiv_2107_00384

end

end

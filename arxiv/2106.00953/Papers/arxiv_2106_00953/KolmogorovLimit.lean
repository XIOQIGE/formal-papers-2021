module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.ContinuousCell
public import Papers.arxiv_2106_00953.KolmogorovLimitBootstrap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Appendix A: Limit of $\varepsilon \to 0$ in the Time-Dependent Kolmogorov Flow

This module formalizes Appendix A (`sec:Limit-K-Flow`, lines 1028–1053) of Zhongjian Wang,
Jack Xin, and Zhiwen Zhang (2021), *"Convergence analysis of a Lagrangian numerical scheme in
computing effective diffusivity of 3D time-dependent flows"* (`arXiv:2106.00953v1`):

1. **Intermediate corrector & steady time-independence (lines 1038–1048)**:
   `tdKolmogorovIntermediateCorrector` solves $(\partial_\tau + \mathcal{L}^\varepsilon)
   \boldsymbol\chi^\varepsilon_0 = -\mathbf{v}^0$, and `tdKolmogorovZeroCorrector_timeIndep`
   proves that $\boldsymbol\chi^0$ is independent of $\tau$ ($\partial_\tau \boldsymbol\chi^0 = 0$).
2. **Uniform-in-`ε` Fourier derivative bounds**: `DerivBound` estimates for `v^ε` and
   $\mathcal{O}(|\varepsilon|)$ `DerivBound` estimates for `v^0 - v^ε` and
   $(\mathbf{v}^0 - \mathbf{v}^\varepsilon) \cdot \nabla_{\mathbf{x}} \boldsymbol\chi^0$ for
   $|\varepsilon| \le 1$.
3. **Convergence via Proposition 4.4 and quantitative bootstrap (lines 1049–1053)**:
   * $L^2(\mathbb{T}^4)$ and $H^1_x(\mathbb{T}^4)$ convergence of $\boldsymbol\chi^\varepsilon_0$
     to $\boldsymbol\chi^0$ (`tdKolmogorov_intermediate_tendsto_L2`),
   * $\mathcal{O}(|\varepsilon|)$ uniform (`supNorm` and $\nabla_{\mathbf{x}}$ `supNorm`)
     convergence $\boldsymbol\chi^\varepsilon_0 \to \boldsymbol\chi^0$
     (`tdKolmogorov_intermediate_sub_zero_sup_le`),
   * $\mathcal{O}(|\varepsilon|)$ uniform convergence $\boldsymbol\chi^\varepsilon \to
     \boldsymbol\chi^\varepsilon_0$ (`tdKolmogorov_eps_sub_intermediate_sup_le`), and
   * $\mathcal{O}(|\varepsilon|)$ convergence of $\boldsymbol\chi^\varepsilon \to \boldsymbol\chi^0$
     and of the Eulerian effective diffusivity matrix `eulerDiffusivity (v^ε) χ^ε σ` to
     `eulerDiffusivity (v^0) χ^0 σ` (`tdKolmogorov_corrector_sup_le`,
     `tdKolmogorov_eulerDiffusivity_tendsto`).

## Main declarations

* `Papers.«arxiv-2106.00953».tdKolmogorovIntermediateCorrector`
* `Papers.«arxiv-2106.00953».tdKolmogorovZeroCorrector_timeIndep`
* `Papers.«arxiv-2106.00953».tdKolmogorov_intermediate_tendsto_L2`
* `Papers.«arxiv-2106.00953».tdKolmogorov_intermediate_sub_zero_sup_le`
* `Papers.«arxiv-2106.00953».tdKolmogorov_eps_sub_intermediate_sup_le`
* `Papers.«arxiv-2106.00953».tdKolmogorov_corrector_sup_le`
* `Papers.«arxiv-2106.00953».tdKolmogorov_eulerDiffusivity_tendsto`

## Source correspondence & formalization notes

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Appendix A (`sec:Limit-K-Flow`, lines 1034–1052).
* Formalization notes: None.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Intermediate Corrector (line 1038) and Steady Time-Independence (line 1045) -/

section IntermediateAndTimeIndep

/-- Intermediate corrector $\boldsymbol\chi^\varepsilon_0$ solving line 1038:
$(\partial_\tau + \mathcal{L}^\varepsilon) \boldsymbol\chi^\varepsilon_0 = -\mathbf{v}^0$
with spatial zero mean. -/
def tdKolmogorovIntermediateCorrector (σ : ℝ) (hσ : σ ≠ 0) (ε : ℝ) (j : Fin 3) :
    SpaceTimeTorus 3 → ℝ :=
  Classical.choose (continuous_cellproblem_exists (tdKolmogorovGeneralFlow3D ε) hσ
    ((tdKolmogorovGeneralFlow3D 0).smooth j) ((tdKolmogorovGeneralFlow3D 0).meanZero j))

/-- Smoothness of `tdKolmogorovIntermediateCorrector`. -/
theorem tdKolmogorovIntermediateCorrector_smooth (σ : ℝ) (hσ : σ ≠ 0) (ε : ℝ) (j : Fin 3) :
    IsSmoothSpaceTime 3 (tdKolmogorovIntermediateCorrector σ hσ ε j) :=
  (Classical.choose_spec (continuous_cellproblem_exists (tdKolmogorovGeneralFlow3D ε) hσ
    ((tdKolmogorovGeneralFlow3D 0).smooth j) ((tdKolmogorovGeneralFlow3D 0).meanZero j))).1

/-- Zero spatial mean of `tdKolmogorovIntermediateCorrector`. -/
theorem tdKolmogorovIntermediateCorrector_meanZero (σ : ℝ) (hσ : σ ≠ 0) (ε : ℝ) (j : Fin 3) :
    IsMeanZeroSpace 3 (tdKolmogorovIntermediateCorrector σ hσ ε j) :=
  (Classical.choose_spec (continuous_cellproblem_exists (tdKolmogorovGeneralFlow3D ε) hσ
    ((tdKolmogorovGeneralFlow3D 0).smooth j) ((tdKolmogorovGeneralFlow3D 0).meanZero j))).2.1

/-- PDE identity (line 1038) for `tdKolmogorovIntermediateCorrector`. -/
theorem tdKolmogorovIntermediateCorrector_eq (σ : ℝ) (hσ : σ ≠ 0) (ε : ℝ) (j : Fin 3)
    (p : SpaceTimeTorus 3) :
    kolmogorovOp (tdKolmogorovGeneralFlow3D ε) σ
      (tdKolmogorovIntermediateCorrector σ hσ ε j) p =
        -(tdKolmogorovGeneralFlow3D 0).val j p :=
  (Classical.choose_spec (continuous_cellproblem_exists (tdKolmogorovGeneralFlow3D ε) hσ
    ((tdKolmogorovGeneralFlow3D 0).smooth j) ((tdKolmogorovGeneralFlow3D 0).meanZero j))).2.2 p

/-- At `ε = 0`, `tdKolmogorovIntermediateCorrector` coincides with `continuousCellCorrector` for
`tdKolmogorovGeneralFlow3D 0`. -/
theorem tdKolmogorovIntermediateCorrector_zero (σ : ℝ) (hσ : σ ≠ 0) (j : Fin 3) :
    tdKolmogorovIntermediateCorrector σ hσ 0 j =
      continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j :=
  continuousCellCorrector_unique (tdKolmogorovGeneralFlow3D 0) σ hσ j
    (tdKolmogorovIntermediateCorrector_smooth σ hσ 0 j)
    (tdKolmogorovIntermediateCorrector_meanZero σ hσ 0 j)
    (tdKolmogorovIntermediateCorrector_eq σ hσ 0 j)

private lemma tdKolmogorovGeneralFlow3D_zero_timeIndep (i : Fin 3) (τ₁ τ₂ : UnitAddCircle)
    (x : UnitAddTorus (Fin 3)) :
    (tdKolmogorovGeneralFlow3D 0).val i (τ₁, x) = (tdKolmogorovGeneralFlow3D 0).val i (τ₂, x) := by
  obtain ⟨t₁, ht₁⟩ := QuotientAddGroup.mk_surjective τ₁
  obtain ⟨t₂, ht₂⟩ := QuotientAddGroup.mk_surjective τ₂
  obtain ⟨y, hy⟩ := TauCeti.UnitAddTorus.surjective_coe x
  have h1 : (τ₁, x) = spaceTimeLift t₁ y := by
    rw [spaceTimeLift_apply]; exact Prod.ext ht₁.symm hy.symm
  have h2 : (τ₂, x) = spaceTimeLift t₂ y := by
    rw [spaceTimeLift_apply]; exact Prod.ext ht₂.symm hy.symm
  rw [tdKolmogorovGeneralFlow3D_val, h1, h2, tdKolmogorovFlow3D_zero, tdKolmogorovFlow3D_zero]

/-- **Time-independence (line 1045)**: the steady Kolmogorov corrector $\boldsymbol\chi^0$ is
independent of the temporal variable $\tau$, and satisfies $\partial_\tau \boldsymbol\chi^0 = 0$. -/
theorem tdKolmogorovZeroCorrector_timeIndep (σ : ℝ) (hσ : σ ≠ 0) (j : Fin 3) :
    (∀ (τ₁ τ₂ : UnitAddCircle) (x : UnitAddTorus (Fin 3)),
      continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j (τ₁, x) =
        continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j (τ₂, x)) ∧
    ∀ p : SpaceTimeTorus 3,
      partialTau (continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j) p = 0 := by
  let χ₀ := continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j
  have hχ_sm := continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D 0) σ hσ j
  have hshift : ∀ τ₀ : UnitAddCircle, ∀ τ x, χ₀ (τ + τ₀, x) = χ₀ (τ, x) := by
    intro τ₀
    obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective τ₀
    let u : SpaceTimeTorus 3 → ℝ := fun p ↦ χ₀ (p.1 + (t₀ : UnitAddCircle), p.2)
    have hu_sm : IsSmoothSpaceTime 3 u := by
      rw [isSmoothSpaceTime_iff]
      have heq : (fun q : ℝ × (Fin 3 → ℝ) ↦ u (spaceTimeLift q.1 q.2)) =
          fun q ↦ χ₀ (spaceTimeLift (q.1 + t₀) q.2) := funext fun q ↦ by
        simp [u, spaceTimeLift_apply, QuotientAddGroup.mk_add]
      rw [heq]
      exact (isSmoothSpaceTime_iff.mp hχ_sm).comp ((contDiff_fst.add contDiff_const).prodMk
        contDiff_snd)
    have hu_mean : IsMeanZeroSpace 3 u := by
      rw [isMeanZeroSpace_iff]; intro τ
      exact isMeanZeroSpace_iff.mp
        (continuousCellCorrector_meanZero (tdKolmogorovGeneralFlow3D 0) σ hσ j)
        (τ + (t₀ : UnitAddCircle))
    have hu_eq : ∀ p : SpaceTimeTorus 3, kolmogorovOp (tdKolmogorovGeneralFlow3D 0) σ u p =
        -(tdKolmogorovGeneralFlow3D 0).val j p := fun p ↦ by
      let p' : SpaceTimeTorus 3 := (p.1 + (t₀ : UnitAddCircle), p.2)
      have htau : partialTau u p = partialTau χ₀ p' := by
        have hfn : (fun s : ℝ ↦ u (p.1 + (s : UnitAddCircle), p.2)) =
            fun s : ℝ ↦ χ₀ (p'.1 + (s : UnitAddCircle), p'.2) := funext fun s ↦ by
          simp only [u, p']; congr 2; abel
        rw [partialTau_apply, partialTau_apply, hfn]
      have hsp (i : Fin 3) : partialSpace i u p = partialSpace i χ₀ p' := by
        have hfn : (fun s : ℝ ↦ u (p.1, fun k ↦ p.2 k + if k = i then (s : UnitAddCircle) else 0)) =
            fun s : ℝ ↦ χ₀ (p'.1, fun k ↦ p'.2 k + if k = i then (s : UnitAddCircle) else 0) :=
          funext fun _ ↦ rfl
        rw [partialSpace_apply, partialSpace_apply, hfn]
      have hsp_fn (i : Fin 3) :
          partialSpace i u = fun q ↦ partialSpace i χ₀ (q.1 + (t₀ : UnitAddCircle), q.2) := by
        ext q
        have hfn : (fun s : ℝ ↦ u (q.1, fun k ↦ q.2 k + if k = i then (s : UnitAddCircle) else 0)) =
            fun s : ℝ ↦ χ₀ (q.1 + (t₀ : UnitAddCircle),
              fun k ↦ q.2 k + if k = i then (s : UnitAddCircle) else 0) := funext fun _ ↦ rfl
        rw [partialSpace_apply, partialSpace_apply, hfn]
      have hlap : laplacianSpace u p = laplacianSpace χ₀ p' := by
        rw [laplacianSpace_apply, laplacianSpace_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfn : (fun s : ℝ ↦
              partialSpace i u (p.1, fun k ↦ p.2 k + if k = i then (s : UnitAddCircle) else 0)) =
            fun s : ℝ ↦ partialSpace i χ₀
              (p'.1, fun k ↦ p'.2 k + if k = i then (s : UnitAddCircle) else 0) :=
          funext fun s ↦ congrFun (hsp_fn i) _
        rw [partialSpace_apply, partialSpace_apply, hfn]
      rw [kolmogorovOp_apply, htau, hlap]
      simp_rw [hsp, tdKolmogorovGeneralFlow3D_zero_timeIndep _ p.1 p'.1 p.2]
      have hsol := continuousCellCorrector_eq (tdKolmogorovGeneralFlow3D 0) σ hσ j p'
      rw [kolmogorovOp_apply] at hsol
      rw [hsol]
    have heq := continuousCellCorrector_unique (tdKolmogorovGeneralFlow3D 0) σ hσ j hu_sm hu_mean
      hu_eq
    intro τ x
    exact congrFun heq (τ, x)
  refine ⟨fun τ₁ τ₂ x ↦ ?_, fun p ↦ ?_⟩
  · have h := hshift (τ₁ - τ₂) τ₂ x
    simpa [add_sub_cancel] using h
  · have hconst : (fun s : ℝ ↦ χ₀ (p.1 + (s : UnitAddCircle), p.2)) = fun _ ↦ χ₀ p :=
      funext fun s ↦ hshift (s : UnitAddCircle) p.1 p.2
    rw [partialTau_apply, hconst, deriv_const]

/-- **Proposition 4.4 convergence (line 1050)**: $\boldsymbol\chi^\varepsilon_0 \to
\boldsymbol\chi^0$ in $L^2(\mathbb{T}^4)$ and $H^1_x(\mathbb{T}^4)$ as $\varepsilon \to 0$. -/
theorem tdKolmogorov_intermediate_tendsto_L2 (σ : ℝ) (hσ : σ ≠ 0) (j : Fin 3) :
    Tendsto (fun ε : ℝ ↦ ∫ p : SpaceTimeTorus 3,
        (tdKolmogorovIntermediateCorrector σ hσ ε j p -
          continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p) ^ 2)
      (𝓝 0) (𝓝 0) ∧
    ∀ i : Fin 3, Tendsto (fun ε : ℝ ↦ ∫ p : SpaceTimeTorus 3,
        (partialSpace i (tdKolmogorovIntermediateCorrector σ hσ ε j) p -
          partialSpace i (continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j) p) ^ 2)
      (𝓝 0) (𝓝 0) := by
  have hL2 := kolmogorov_prop4_2_L2_tendsto hσ ((tdKolmogorovGeneralFlow3D 0).val j)
    ((tdKolmogorovGeneralFlow3D 0).smooth j) ((tdKolmogorovGeneralFlow3D 0).meanZero j)
    (fun ε ↦ tdKolmogorovIntermediateCorrector σ hσ ε j)
    (tdKolmogorovIntermediateCorrector_smooth σ hσ · j)
    (tdKolmogorovIntermediateCorrector_meanZero σ hσ · j)
    (fun ε ↦ tdKolmogorovIntermediateCorrector_eq σ hσ ε j)
  simpa only [tdKolmogorovIntermediateCorrector_zero σ hσ j] using hL2

end IntermediateAndTimeIndep

/-! ### 2. Uniform Derivative & Fourier-Decay Bounds on `SpaceTimeTorus 3` -/

section UniformDerivBounds

private lemma liftToTorus_tdKolmogorov_apply (ε : ℝ) (i : Fin 3) (z : Fin 4 → ℝ) :
    liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i) (fun k ↦ (z k : UnitAddCircle)) =
      (Real.sin (2 * π * z (i - 1).succ + ε * Real.sin (2 * π * z 0)) : ℂ) := by
  have hst : (spaceTimeEquiv 3).symm (fun k ↦ (z k : UnitAddCircle)) =
      spaceTimeLift (z 0) (Fin.tail z) := by
    simp [spaceTimeLift_apply, Fin.tail_def]
  rw [liftToTorus_apply, hst, tdKolmogorovGeneralFlow3D_val, tdKolmogorovFlow3D_val_apply]
  rfl

private def kolmogorovWave (i : Fin 3) (p : (Fin 4 → ℝ) × ℝ) : ℂ :=
  (Real.sin (2 * π * p.1 (i - 1).succ + p.2 * Real.sin (2 * π * p.1 0)) : ℂ)

private lemma contDiff_kolmogorovWave (i : Fin 3) : ContDiff ℝ ∞ (kolmogorovWave i) := by
  unfold kolmogorovWave
  refine Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp ?_)
  have h1 : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ ↦ 2 * π * p.1 (i - 1).succ) :=
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (i - 1).succ).comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ ↦ p.2 * Real.sin (2 * π * p.1 0)) :=
    contDiff_snd.mul (Real.contDiff_sin.comp (contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).comp contDiff_fst)))
  exact h1.add h2

private lemma contDiff_iteratedFDeriv_prod_left {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E₁ × E₂ → G} (hf : ContDiff ℝ ∞ f) (j : ℕ) (u : E₁) (ε : E₂) :
    iteratedFDeriv ℝ j (fun x : E₁ ↦ f (x, ε)) u =
      (iteratedFDeriv ℝ j f (u, ε)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ E₁ E₂) := by
  let ι : E₁ →ᴬ[ℝ] E₁ × E₂ :=
    { toFun := fun x ↦ (x, ε)
      linear := LinearMap.inl ℝ E₁ E₂
      map_vadd' := fun p v ↦ by simp
      cont := by fun_prop }
  have hι : ι.contLinear = ContinuousLinearMap.inl ℝ E₁ E₂ := by ext x <;> rfl
  have hTS := hf.ftaylorSeries
  have hTS_comp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (f ∘ ⇑ι)
      (fun y k ↦ (ftaylorSeries ℝ f (ι y) k).compContinuousLinearMap fun _ ↦ ι.contLinear) :=
    hasFTaylorSeriesUpToOn_univ_iff.mp
      ((hTS.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap ι)
  simp only [hι] at hTS_comp
  have hcomp1 := hTS_comp.eq_iteratedFDeriv (m := j) (by simp) u
  have hcomp2 := hTS.eq_iteratedFDeriv (m := j) (by simp) (u, ε)
  rw [← hcomp2]
  exact hcomp1.symm

private lemma kolmogorovWave_periodic (i : Fin 3) (ε : ℝ) (z n : Fin 4 → ℝ)
    (hn : ∀ m, ∃ k : ℤ, n m = (k : ℝ)) :
    kolmogorovWave i (z + n, ε) = kolmogorovWave i (z, ε) := by
  obtain ⟨k, hk⟩ := hn (i - 1).succ
  obtain ⟨k0, hk0⟩ := hn 0
  unfold kolmogorovWave
  simp only [Pi.add_apply]
  have hsin0 : Real.sin (2 * π * (z 0 + n 0)) = Real.sin (2 * π * z 0) := by
    rw [hk0, mul_add, mul_comm (2 * π) (k0 : ℝ), Real.sin_add_int_mul_two_pi]
  have hsinc : Real.sin (2 * π * (z (i - 1).succ + n (i - 1).succ) +
      ε * Real.sin (2 * π * (z 0 + n 0))) =
      Real.sin (2 * π * z (i - 1).succ + ε * Real.sin (2 * π * z 0)) := by
    rw [hsin0, hk]
    have hadd : 2 * π * (z (i - 1).succ + (k : ℝ)) + ε * Real.sin (2 * π * z 0) =
        (2 * π * z (i - 1).succ + ε * Real.sin (2 * π * z 0)) + (k : ℝ) * (2 * π) := by ring
    rw [hadd, Real.sin_add_int_mul_two_pi]
  rw [hsinc]

private lemma exists_derivBound_tdKolmogorov (k : ℕ) :
    ∃ M ≥ 0, ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ i : Fin 3,
      TauCeti.UnitAddTorus.DerivBound k M (liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i)) := by
  let K : Set ((Fin 4 → ℝ) × ℝ) := (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hM : ∀ (j : ℕ) (i : Fin 3), ∃ M ≥ 0, ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ z : Fin 4 → ℝ,
      ‖iteratedFDeriv ℝ j (fun x : Fin 4 → ℝ ↦
        liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i)
          (fun m ↦ (x m : UnitAddCircle))) z‖ ≤ M := by
    intro j i
    let φ : (Fin 4 → ℝ) × ℝ → ((Fin 4 → ℝ) [×j]→L[ℝ] ℂ) := fun p ↦
      (iteratedFDeriv ℝ j (kolmogorovWave i) p).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ)
    have hφ_cont : Continuous φ :=
      (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
        ((contDiff_kolmogorovWave i).iteratedFDeriv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφ_cont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun ε hε z ↦ ?_⟩
    let n : Fin 4 → ℝ := fun m ↦ (⌊z m⌋ : ℝ)
    let u : Fin 4 → ℝ := z - n
    have hu_mem : (u, ε) ∈ K := ⟨fun m _ ↦ ⟨sub_nonneg.mpr (Int.floor_le _),
      sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one (z m)])⟩, hε⟩
    have hper : (fun x : Fin 4 → ℝ ↦ kolmogorovWave i (x + n, ε)) =
        fun x ↦ kolmogorovWave i (x, ε) :=
      funext fun x ↦ kolmogorovWave_periodic i ε x n fun m ↦ ⟨⌊z m⌋, rfl⟩
    have heq_f : (fun x : Fin 4 → ℝ ↦
        liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i) (fun m ↦ (x m : UnitAddCircle))) =
        fun x ↦ kolmogorovWave i (x, ε) :=
      funext fun x ↦ liftToTorus_tdKolmogorov_apply ε i x
    have h1 : iteratedFDeriv ℝ j (fun x ↦ kolmogorovWave i (x, ε)) u = φ (u, ε) :=
      contDiff_iteratedFDeriv_prod_left (contDiff_kolmogorovWave i) j u ε
    have h2 : iteratedFDeriv ℝ j (fun x ↦ kolmogorovWave i (x, ε)) z =
        iteratedFDeriv ℝ j (fun x ↦ kolmogorovWave i (x, ε)) u := by
      have hz : u + n = z := sub_add_cancel z n
      rw [← hz, ← iteratedFDeriv_comp_add_right]
      simp_rw [hper]
    rw [heq_f, h2, h1]
    exact (hB (u, ε) hu_mem).trans (le_max_left _ _)
  choose M hM0 hMb using hM
  refine ⟨∑ j ∈ Finset.range (k + 1), ∑ i : Fin 3, M j i,
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hM0 j i, fun ε hε i ↦ ?_⟩
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj z
  exact (hMb j i ε hε z).trans <|
    (Finset.single_le_sum (f := fun i' : Fin 3 ↦ M j i') (fun _ _ ↦ hM0 j _)
      (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun j' : ℕ ↦ ∑ i' : Fin 3, M j' i')
      (fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦ hM0 j' i')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

private lemma exists_derivBound_tdKolmogorov_sub (k : ℕ) :
    ∃ D ≥ 0, ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ i : Fin 3,
      TauCeti.UnitAddTorus.DerivBound k (|ε| * D)
        (liftToTorus (fun p ↦ (tdKolmogorovGeneralFlow3D 0).val i p -
          (tdKolmogorovGeneralFlow3D ε).val i p)) := by
  let K : Set ((Fin 4 → ℝ) × ℝ) := (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hD : ∀ (j : ℕ) (i : Fin 3), ∃ D ≥ 0, ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ z : Fin 4 → ℝ,
      ‖iteratedFDeriv ℝ j (fun x : Fin 4 → ℝ ↦
        (liftToTorus ((tdKolmogorovGeneralFlow3D 0).val i) (fun m ↦ (x m : UnitAddCircle)) -
          liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i) (fun m ↦ (x m : UnitAddCircle)))) z‖ ≤
        |ε| * D := by
    intro j i
    let compCLM : (((Fin 4 → ℝ) × ℝ) [×j]→L[ℝ] ℂ) →L[ℝ] ((Fin 4 → ℝ) [×j]→L[ℝ] ℂ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ ↦ ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ)
    let φ : (Fin 4 → ℝ) × ℝ → ((Fin 4 → ℝ) [×j]→L[ℝ] ℂ) := fun p ↦
      compCLM (iteratedFDeriv ℝ j (kolmogorovWave i) p)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      compCLM.contDiff.comp
        ((contDiff_kolmogorovWave i).iteratedFDeriv_right (m := (∞ : ℕ∞ω)) (by simp))
    let dφ : (Fin 4 → ℝ) × ℝ → ((Fin 4 → ℝ) [×j]→L[ℝ] ℂ) := fun p ↦
      fderiv ℝ φ p (0, 1)
    have hdφ_cont : Continuous dφ :=
      ((hφ_cd.fderiv_right (by decide : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const).continuous
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hdφ_cont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun ε hε z ↦ ?_⟩
    let n : Fin 4 → ℝ := fun m ↦ (⌊z m⌋ : ℝ)
    let u : Fin 4 → ℝ := z - n
    have hper (ε' : ℝ) : (fun x : Fin 4 → ℝ ↦ kolmogorovWave i (x + n, ε')) =
        fun x ↦ kolmogorovWave i (x, ε') :=
      funext fun x ↦ kolmogorovWave_periodic i ε' x n fun m ↦ ⟨⌊z m⌋, rfl⟩
    have heq0 : (fun x : Fin 4 → ℝ ↦
        liftToTorus ((tdKolmogorovGeneralFlow3D 0).val i) (fun m ↦ (x m : UnitAddCircle))) =
        fun x ↦ kolmogorovWave i (x, 0) :=
      funext fun x ↦ liftToTorus_tdKolmogorov_apply 0 i x
    have heqε : (fun x : Fin 4 → ℝ ↦
        liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i) (fun m ↦ (x m : UnitAddCircle))) =
        fun x ↦ kolmogorovWave i (x, ε) :=
      funext fun x ↦ liftToTorus_tdKolmogorov_apply ε i x
    have hcd0 : ContDiff ℝ j (fun x : Fin 4 → ℝ ↦ kolmogorovWave i (x, 0)) :=
      ((contDiff_kolmogorovWave i).of_le (mod_cast le_top)).comp (contDiff_id.prodMk contDiff_const)
    have hcdε : ContDiff ℝ j (fun x : Fin 4 → ℝ ↦ kolmogorovWave i (x, ε)) :=
      ((contDiff_kolmogorovWave i).of_le (mod_cast le_top)).comp (contDiff_id.prodMk contDiff_const)
    have hsub_fn : (fun x : Fin 4 → ℝ ↦
        liftToTorus ((tdKolmogorovGeneralFlow3D 0).val i) (fun m ↦ (x m : UnitAddCircle)) -
          liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i) (fun m ↦ (x m : UnitAddCircle))) =
        (fun x ↦ kolmogorovWave i (x, 0)) - fun x ↦ kolmogorovWave i (x, ε) :=
      funext fun x ↦ congrArg₂ Sub.sub (congrFun heq0 x) (congrFun heqε x)
    rw [hsub_fn, iteratedFDeriv_sub_apply hcd0.contDiffAt hcdε.contDiffAt]
    have hz_u : u + n = z := sub_add_cancel z n
    have hsub_u : iteratedFDeriv ℝ j (fun x ↦ kolmogorovWave i (x, 0)) z -
        iteratedFDeriv ℝ j (fun x ↦ kolmogorovWave i (x, ε)) z = φ (u, 0) - φ (u, ε) := by
      have hu0 : iteratedFDeriv ℝ j (fun x ↦ kolmogorovWave i (x, 0)) z = φ (u, 0) := by
        rw [← hz_u, ← iteratedFDeriv_comp_add_right]; simp_rw [hper 0]
        exact contDiff_iteratedFDeriv_prod_left (contDiff_kolmogorovWave i) j u 0
      have huε : iteratedFDeriv ℝ j (fun x ↦ kolmogorovWave i (x, ε)) z = φ (u, ε) := by
        rw [← hz_u, ← iteratedFDeriv_comp_add_right]; simp_rw [hper ε]
        exact contDiff_iteratedFDeriv_prod_left (contDiff_kolmogorovWave i) j u ε
      rw [hu0, huε]
    rw [hsub_u]
    have hdiff_s : ∀ s : ℝ, HasDerivAt (fun t ↦ φ (u, t)) (dφ (u, s)) s := fun s ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (u, t)) (0, 1) s :=
        (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
      exact ((hφ_cd.differentiable (by decide) (u, s)).hasFDerivAt).comp_hasDerivAt s hd
    have hbd_s : ∀ s ∈ Icc (-1 : ℝ) 1, ‖deriv (fun t ↦ φ (u, t)) s‖ ≤ max B 0 := fun s hs ↦ by
      rw [(hdiff_s s).deriv]
      have hus : (u, s) ∈ K := ⟨fun m _ ↦ ⟨sub_nonneg.mpr (Int.floor_le _),
        sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one (z m)])⟩, hs⟩
      exact (hB (u, s) hus).trans (le_max_left _ _)
    have hmvt := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (hdiff_s s).differentiableAt) hbd_s (x := ε) (y := (0 : ℝ)) hε
      ⟨by norm_num, by norm_num⟩
    simpa only [Real.norm_eq_abs, zero_sub, abs_neg, mul_comm (max B 0) |ε|] using hmvt
  choose D hD0 hDb using hD
  refine ⟨∑ j ∈ Finset.range (k + 1), ∑ i : Fin 3, D j i,
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hD0 j i, fun ε hε i ↦ ?_⟩
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj z
  have heq : (fun x : Fin 4 → ℝ ↦ liftToTorus (fun p ↦ (tdKolmogorovGeneralFlow3D 0).val i p -
        (tdKolmogorovGeneralFlow3D ε).val i p) (fun m ↦ (x m : UnitAddCircle))) =
      fun x ↦ liftToTorus ((tdKolmogorovGeneralFlow3D 0).val i) (fun m ↦ (x m : UnitAddCircle)) -
        liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i) (fun m ↦ (x m : UnitAddCircle)) :=
    funext fun x ↦ by simp [liftToTorus_apply]
  rw [heq]
  calc ‖iteratedFDeriv ℝ j (fun x ↦
          liftToTorus ((tdKolmogorovGeneralFlow3D 0).val i) (fun m ↦ (x m : UnitAddCircle)) -
          liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i) (fun m ↦ (x m : UnitAddCircle))) z‖
      ≤ |ε| * D j i := hDb j i ε hε z
    _ ≤ |ε| * ∑ i' : Fin 3, D j i' :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun i' : Fin 3 ↦ D j i') (fun _ _ ↦ hD0 j _)
            (Finset.mem_univ i))
          (abs_nonneg _)
    _ ≤ |ε| * ∑ j' ∈ Finset.range (k + 1), ∑ i' : Fin 3, D j' i' :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦ hD0 j' i')
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (abs_nonneg _)

private lemma derivBound_mul_liftToTorus {d k : ℕ} {f g : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) (hg : IsSmoothSpaceTime d g) {Mf Mg : ℝ}
    (hMf : TauCeti.UnitAddTorus.DerivBound k Mf (liftToTorus f))
    (hMg : TauCeti.UnitAddTorus.DerivBound k Mg (liftToTorus g)) :
    TauCeti.UnitAddTorus.DerivBound k (2 ^ k * Mf * Mg) (liftToTorus (fun p ↦ f p * g p)) := by
  have hfC : ContDiff ℝ ∞ fun x : Fin (d + 1) → ℝ ↦
      liftToTorus f fun i ↦ (x i : UnitAddCircle) :=
    TauCeti.UnitAddTorus.mem_smoothFunctions.1 (liftToTorus_mem_smoothFunctions hf)
  have hgC : ContDiff ℝ ∞ fun x : Fin (d + 1) → ℝ ↦
      liftToTorus g fun i ↦ (x i : UnitAddCircle) :=
    TauCeti.UnitAddTorus.mem_smoothFunctions.1 (liftToTorus_mem_smoothFunctions hg)
  have hMf0 : 0 ≤ Mf := hMf.nonneg
  have hMg0 : 0 ≤ Mg := hMg.nonneg
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  have heq : (fun y : Fin (d + 1) → ℝ ↦
      liftToTorus (fun p ↦ f p * g p) fun i ↦ (y i : UnitAddCircle)) =
      (fun y ↦ (liftToTorus f fun i ↦ (y i : UnitAddCircle)) *
        (liftToTorus g fun i ↦ (y i : UnitAddCircle))) :=
    funext fun y ↦ by simp [liftToTorus_apply]
  rw [heq]
  refine (norm_iteratedFDeriv_mul_le hfC hgC x (by exact_mod_cast le_top)).trans ?_
  calc ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
        ‖iteratedFDeriv ℝ r (fun y ↦ liftToTorus f fun i ↦ (y i : UnitAddCircle)) x‖ *
        ‖iteratedFDeriv ℝ (j - r) (fun y ↦ liftToTorus g fun i ↦ (y i : UnitAddCircle)) x‖
      ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * Mf * Mg :=
        Finset.sum_le_sum fun r hr ↦ by
          have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hMf.norm_iteratedFDeriv_le (hrj.trans hj) x)
            (by positivity))
            (hMg.norm_iteratedFDeriv_le ((Nat.sub_le j r).trans hj) x) (norm_nonneg _)
            (mul_nonneg (by positivity) hMf0)
    _ = ((∑ r ∈ Finset.range (j + 1), j.choose r : ℕ) : ℝ) * Mf * Mg := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, Nat.cast_sum]
    _ = 2 ^ j * Mf * Mg := by rw [Nat.sum_range_choose]; push_cast; ring
    _ ≤ 2 ^ k * Mf * Mg := by
        gcongr
        exact one_le_two

private lemma kolmogorovParaBound_smul_right {d : ℕ} (σ : ℝ) (V F : ℕ → ℝ) (Lf c : ℝ) (n : ℕ) :
    kolmogorovParaBound d σ V (fun m ↦ c * F m) (c * Lf) n =
      c * kolmogorovParaBound d σ V F Lf n := by
  induction n with
  | zero => simp only [kolmogorovParaBound_zero]; ring
  | succ n ih =>
    rcases n with _ | _ | m
    · rw [kolmogorovParaBound_one, kolmogorovParaBound_one]; ring
    · rw [kolmogorovParaBound_two, kolmogorovParaBound_two]; ring
    · rw [kolmogorovParaBound_add_three, kolmogorovParaBound_add_three, ih]
      ring

private lemma kolmogorovSupBound_smul_right {d : ℕ} (σ : ℝ) (V F : ℕ → ℝ) (Lf c : ℝ) :
    kolmogorovSupBound d σ V (fun m ↦ c * F m) (c * Lf) =
      c * kolmogorovSupBound d σ V F Lf := by
  rw [kolmogorovSupBound_def, kolmogorovSupBound_def, kolmogorovParaBound_smul_right]; ring

private lemma kolmogorovGradSupBound_smul_right {d : ℕ} (σ : ℝ) (V F : ℕ → ℝ) (Lf c : ℝ) :
    kolmogorovGradSupBound d σ V (fun m ↦ c * F m) (c * Lf) =
      c * kolmogorovGradSupBound d σ V F Lf := by
  rw [kolmogorovGradSupBound_def, kolmogorovGradSupBound_def, kolmogorovParaBound_smul_right]; ring

private lemma exists_uniform_kolmogorov_coeffs :
    ∃ (V : ℕ → ℝ), (∀ m, 0 ≤ V m) ∧
      ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ m i,
        ∑' r : Fin 4 → ℤ,
          (1 + ‖r‖) ^ m * ‖UnitAddTorus.mFourierCoeff
            (liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i)) r‖ ≤ V m := by
  choose M hM0 hMb using exists_derivBound_tdKolmogorov
  let S : ℝ := ∑' r : Fin 4 → ℤ, ((1 + ‖r‖) ^ (Fintype.card (Fin 4) + 1))⁻¹
  have hS_sum : Summable fun r : Fin 4 → ℤ ↦ ((1 + ‖r‖) ^ (Fintype.card (Fin 4) + 1))⁻¹ :=
    TauCeti.summable_pi_int_inv_one_add_norm_pow
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨fun m ↦ 2 ^ (m + Fintype.card (Fin 4) + 2) * M (m + Fintype.card (Fin 4) + 1) * S,
    fun m ↦ mul_nonneg (mul_nonneg (by positivity) (hM0 _)) hS0, fun ε hε m i ↦ ?_⟩
  have hsm := TauCeti.UnitAddTorus.mem_smoothFunctions.1
    (liftToTorus_mem_smoothFunctions ((tdKolmogorovGeneralFlow3D ε).smooth i))
  have hdec : ∀ r : Fin 4 → ℤ,
      (1 + ‖r‖) ^ m * ‖UnitAddTorus.mFourierCoeff
          (liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i)) r‖ ≤
        (2 ^ (m + Fintype.card (Fin 4) + 2) * M (m + Fintype.card (Fin 4) + 1)) *
          ((1 + ‖r‖) ^ (Fintype.card (Fin 4) + 1))⁻¹ := fun r ↦
    TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le_mul_inv
      (hsm.of_le (by exact_mod_cast le_top)) (hMb (m + Fintype.card (Fin 4) + 1) ε hε i) r
  have hsum_v : Summable fun r : Fin 4 → ℤ ↦
      (1 + ‖r‖) ^ m * ‖UnitAddTorus.mFourierCoeff
        (liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i)) r‖ := by
    simpa only [one_mul, mul_comm] using TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
      (liftToTorus_mem_smoothFunctions ((tdKolmogorovGeneralFlow3D ε).smooth i)) zero_le_one m
  calc ∑' r : Fin 4 → ℤ, (1 + ‖r‖) ^ m * ‖UnitAddTorus.mFourierCoeff
          (liftToTorus ((tdKolmogorovGeneralFlow3D ε).val i)) r‖
      ≤ ∑' r : Fin 4 → ℤ, (2 ^ (m + Fintype.card (Fin 4) + 2) *
          M (m + Fintype.card (Fin 4) + 1)) * ((1 + ‖r‖) ^ (Fintype.card (Fin 4) + 1))⁻¹ :=
        hsum_v.tsum_le_tsum hdec (hS_sum.mul_left _)
    _ = 2 ^ (m + Fintype.card (Fin 4) + 2) * M (m + Fintype.card (Fin 4) + 1) * S :=
        tsum_mul_left

end UniformDerivBounds

/-! ### 3. $\mathcal{O}(|\varepsilon|)$ Convergence of Correctors & Effective Diffusivity -/

section ConvergenceBounds

private lemma integral_sq_le_sq_supNorm {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) {B : ℝ} (hB : ∀ p, |f p| ≤ B) :
    ∫ p : SpaceTimeTorus d, f p ^ 2 ≤ B ^ 2 := by
  have hint := integrable_of_cont_st (hf.continuous.pow 2)
  have hle : ∫ p : SpaceTimeTorus d, f p ^ 2 ≤ ∫ _ : SpaceTimeTorus d, B ^ 2 :=
    integral_mono hint (integrable_const _) fun p ↦ by
      have := sq_le_sq' (neg_le_of_abs_le (hB p)) (le_trans (le_abs_self _) (hB p))
      exact this
  simpa [integral_const, Measure.real, measure_univ] using hle

/-- **Comparison (line 1051)**: $\boldsymbol\chi^\varepsilon$ converges to the intermediate
corrector $\boldsymbol\chi^\varepsilon_0$ at rate $\mathcal{O}(|\varepsilon|)$ in both
$C^0$ (`supNorm`) and spatial gradient $C^1_x$ norms for $|\varepsilon| \le 1$. -/
theorem tdKolmogorov_eps_sub_intermediate_sup_le (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ C > 0, ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ j : Fin 3,
      supNorm (fun p ↦ continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
        tdKolmogorovIntermediateCorrector σ hσ ε j p) ≤ C * |ε| ∧
      ∀ i : Fin 3,
        supNorm (partialSpace i (fun p ↦
          continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
            tdKolmogorovIntermediateCorrector σ hσ ε j p)) ≤ C * |ε| := by
  obtain ⟨V, hV0, hV⟩ := exists_uniform_kolmogorov_coeffs
  choose D hD0 hDb using exists_derivBound_tdKolmogorov_sub
  let F₀ : ℕ → ℝ := fun m ↦ 2 ^ (m + 1) * D m
  have hF0 : ∀ m, 0 ≤ F₀ m := fun m ↦ mul_nonneg (by positivity) (hD0 m)
  let C₀ := max (kolmogorovSupBound 3 σ V F₀ 1) (kolmogorovGradSupBound 3 σ V F₀ 1)
  refine ⟨C₀ + 1, by
    have : 0 ≤ C₀ := le_max_of_le_left (supNorm_nonneg _ |>.trans (by
      exact le_of_eq_of_le rfl (by
        have h := supNorm_le_of_kolmogorovOp_eq (tdKolmogorovGeneralFlow3D 0) hσ
          (isSmoothSpaceTime_const 0) (isMeanZeroSpace_iff.mpr fun _ ↦ by simp)
          (isSmoothSpaceTime_const 0)
          (fun _ ↦ by simp [kolmogorovOp_apply, partialTau_apply, partialSpace_apply,
            laplacianSpace_apply])
          hV0 hF0 (fun m i ↦ hV 0 (by norm_num) m i)
          (fun m k ↦ by
            have hz : liftToTorus (fun _ : SpaceTimeTorus 3 ↦ (0 : ℝ)) = 0 := by ext; simp
            rw [hz, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
            simp [hF0 m])
          zero_le_one (by simp)
        exact h)))
    linarith, fun ε hε j ↦ ?_⟩
  let u : SpaceTimeTorus 3 → ℝ := fun p ↦
    continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
      tdKolmogorovIntermediateCorrector σ hσ ε j p
  let f : SpaceTimeTorus 3 → ℝ := fun p ↦
    (tdKolmogorovGeneralFlow3D 0).val j p - (tdKolmogorovGeneralFlow3D ε).val j p
  have hu_sm : IsSmoothSpaceTime 3 u := isSmoothSpaceTime_sub
    (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D ε) σ hσ j)
    (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j)
  have hu_mean : IsMeanZeroSpace 3 u := isMeanZeroSpace_iff.mpr fun τ ↦ by
    have hi1 : Integrable (fun x : UnitAddTorus (Fin 3) ↦
        continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j (τ, x)) volume :=
      ((continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D ε) σ hσ j).continuous.comp
        ((continuous_const (y := τ)).prodMk continuous_id)).integrable_of_hasCompactSupport
          (μ := (volume : Measure (UnitAddTorus (Fin 3)))) (.of_compactSpace _)
    have hi2 : Integrable (fun x : UnitAddTorus (Fin 3) ↦
        tdKolmogorovIntermediateCorrector σ hσ ε j (τ, x)) volume :=
      ((tdKolmogorovIntermediateCorrector_smooth σ hσ ε j).continuous.comp
        ((continuous_const (y := τ)).prodMk continuous_id)).integrable_of_hasCompactSupport
          (μ := (volume : Measure (UnitAddTorus (Fin 3)))) (.of_compactSpace _)
    change ∫ x : UnitAddTorus (Fin 3),
      (continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j (τ, x) -
        tdKolmogorovIntermediateCorrector σ hσ ε j (τ, x)) = 0
    rw [integral_sub hi1 hi2,
      isMeanZeroSpace_iff.mp
        (continuousCellCorrector_meanZero (tdKolmogorovGeneralFlow3D ε) σ hσ j) τ,
      isMeanZeroSpace_iff.mp (tdKolmogorovIntermediateCorrector_meanZero σ hσ ε j) τ,
      sub_zero]
  have hf_sm : IsSmoothSpaceTime 3 f := isSmoothSpaceTime_sub
    ((tdKolmogorovGeneralFlow3D 0).smooth j) ((tdKolmogorovGeneralFlow3D ε).smooth j)
  have hEq : ∀ p, kolmogorovOp (tdKolmogorovGeneralFlow3D ε) σ u p = f p := fun p ↦ by
    rw [kolmogorovOp_sub (tdKolmogorovGeneralFlow3D ε) σ
        (continuousCellCorrector_smooth _ σ hσ j)
        (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j) p,
      continuousCellCorrector_eq (tdKolmogorovGeneralFlow3D ε) σ hσ j p,
      tdKolmogorovIntermediateCorrector_eq σ hσ ε j p]
    dsimp only [f]; ring
  have hF : ∀ m k, (1 + ‖k‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ ≤
      |ε| * F₀ m := fun m k ↦ by
    have hsm := TauCeti.UnitAddTorus.mem_smoothFunctions.1 (liftToTorus_mem_smoothFunctions hf_sm)
    have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
      (hsm.of_le (by exact_mod_cast le_top)) (hDb m ε hε j) k
    exact hdec.trans_eq (by dsimp only [F₀]; ring)
  have hLf : ∫ p : SpaceTimeTorus 3, f p ^ 2 ≤ (|ε| * 1) ^ 2 :=
    integral_sq_le_sq_supNorm hf_sm fun p ↦ by
      rw [mul_one]
      dsimp only [f]
      rw [← abs_neg (_ - _), neg_sub]
      exact tdKolmogorovGeneralFlow3D_sub_abs_le ε j p
  have hsup := (supNorm_le_of_kolmogorovOp_eq (tdKolmogorovGeneralFlow3D ε) hσ hu_sm hu_mean hf_sm
    hEq hV0 (fun m ↦ mul_nonneg (abs_nonneg ε) (hF0 m)) (hV ε hε) hF
    (mul_nonneg (abs_nonneg ε) zero_le_one) hLf).trans_eq
    (kolmogorovSupBound_smul_right σ V F₀ 1 |ε|)
  have hgrad (i : Fin 3) := (supNorm_partialSpace_le_of_kolmogorovOp_eq
    (tdKolmogorovGeneralFlow3D ε) hσ hu_sm hu_mean hf_sm hEq hV0
    (fun m ↦ mul_nonneg (abs_nonneg ε) (hF0 m)) (hV ε hε) hF
    (mul_nonneg (abs_nonneg ε) zero_le_one) hLf i).trans_eq
    (kolmogorovGradSupBound_smul_right σ V F₀ 1 |ε|)
  refine ⟨(hsup.trans_eq (mul_comm _ _)).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) (abs_nonneg _)),
    fun i ↦ ((hgrad i).trans_eq (mul_comm _ _)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) (abs_nonneg _))⟩

/-- **Comparison (line 1050)**: the intermediate corrector $\boldsymbol\chi^\varepsilon_0$
converges to the steady corrector $\boldsymbol\chi^0$ at rate $\mathcal{O}(|\varepsilon|)$ in
both $C^0$ (`supNorm`) and spatial gradient $C^1_x$ norms for $|\varepsilon| \le 1$. -/
theorem tdKolmogorov_intermediate_sub_zero_sup_le (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ C > 0, ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ j : Fin 3,
      supNorm (fun p ↦ tdKolmogorovIntermediateCorrector σ hσ ε j p -
        continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p) ≤ C * |ε| ∧
      ∀ i : Fin 3,
        supNorm (partialSpace i (fun p ↦ tdKolmogorovIntermediateCorrector σ hσ ε j p -
          continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p)) ≤ C * |ε| := by
  obtain ⟨V, hV0, hV⟩ := exists_uniform_kolmogorov_coeffs
  choose D hD0 hDb using exists_derivBound_tdKolmogorov_sub
  let χ₀ (j : Fin 3) := continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j
  have hχ_sm (j : Fin 3) := continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D 0) σ hσ j
  have hd_sm (j i : Fin 3) := isSmoothSpaceTime_partialSpace i (hχ_sm j)
  choose Bd hBdm using fun (j i : Fin 3) (m : ℕ) ↦
    TauCeti.UnitAddTorus.exists_derivBound (liftToTorus_mem_smoothFunctions (hd_sm j i)) m
  let Bmax : ℕ → ℝ := fun m ↦ ∑ j : Fin 3, ∑ i : Fin 3, Bd j i m
  have hBmax0 (m : ℕ) : 0 ≤ Bmax m := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
    (hBdm j i m).nonneg
  have hBd_le (j i : Fin 3) (m : ℕ) :
      TauCeti.UnitAddTorus.DerivBound m (Bmax m) (liftToTorus (partialSpace i (χ₀ j))) :=
    (hBdm j i m).mono ((Finset.single_le_sum (fun i' _ ↦ (hBdm j i' m).nonneg)
      (Finset.mem_univ i)).trans (Finset.single_le_sum
        (fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦ (hBdm j' i' m).nonneg) (Finset.mem_univ j)))
  let F₀ : ℕ → ℝ := fun m ↦ 3 * 2 ^ (m + 1) * (2 ^ m * D m * Bmax m)
  have hF0 (m : ℕ) : 0 ≤ F₀ m := mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) (hD0 m)) (hBmax0 m))
  let L₀ : ℝ := 3 * Bmax 0
  have hL0 : 0 ≤ L₀ := mul_nonneg (by positivity) (hBmax0 0)
  let C₀ := max (kolmogorovSupBound 3 σ V F₀ L₀) (kolmogorovGradSupBound 3 σ V F₀ L₀)
  have hC0 : 0 ≤ C₀ := le_max_of_le_left <| by
    have := supNorm_le_of_kolmogorovOp_eq (tdKolmogorovGeneralFlow3D 0) hσ
      (isSmoothSpaceTime_const 0) (isMeanZeroSpace_iff.mpr fun _ ↦ by simp)
      (isSmoothSpaceTime_const 0)
      (fun _ ↦ by simp [kolmogorovOp_apply, partialTau_apply, partialSpace_apply,
        laplacianSpace_apply])
      hV0 hF0 (fun m i ↦ hV 0 (by norm_num) m i)
      (fun m k ↦ by
        have hz : liftToTorus (fun _ : SpaceTimeTorus 3 ↦ (0 : ℝ)) = 0 := by ext; simp
        rw [hz, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        simp [hF0 m])
      hL0 (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]; exact sq_nonneg L₀)
    exact (supNorm_nonneg _).trans this
  refine ⟨C₀ + 1, by linarith, fun ε hε j ↦ ?_⟩
  let u : SpaceTimeTorus 3 → ℝ := fun p ↦ tdKolmogorovIntermediateCorrector σ hσ ε j p - χ₀ j p
  let term (i : Fin 3) (p : SpaceTimeTorus 3) : ℝ :=
    ((tdKolmogorovGeneralFlow3D 0).val i p - (tdKolmogorovGeneralFlow3D ε).val i p) *
      partialSpace i (χ₀ j) p
  let f : SpaceTimeTorus 3 → ℝ := fun p ↦ ∑ i : Fin 3, term i p
  have hu_sm : IsSmoothSpaceTime 3 u := isSmoothSpaceTime_sub
    (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j) (hχ_sm j)
  have hu_mean : IsMeanZeroSpace 3 u := isMeanZeroSpace_iff.mpr fun τ ↦ by
    have hi1 : Integrable (fun x : UnitAddTorus (Fin 3) ↦
        tdKolmogorovIntermediateCorrector σ hσ ε j (τ, x)) volume :=
      ((tdKolmogorovIntermediateCorrector_smooth σ hσ ε j).continuous.comp
        ((continuous_const (y := τ)).prodMk continuous_id)).integrable_of_hasCompactSupport
          (μ := (volume : Measure (UnitAddTorus (Fin 3)))) (.of_compactSpace _)
    have hi2 : Integrable (fun x : UnitAddTorus (Fin 3) ↦ χ₀ j (τ, x)) volume :=
      ((hχ_sm j).continuous.comp
        ((continuous_const (y := τ)).prodMk continuous_id)).integrable_of_hasCompactSupport
          (μ := (volume : Measure (UnitAddTorus (Fin 3)))) (.of_compactSpace _)
    change ∫ x : UnitAddTorus (Fin 3),
      (tdKolmogorovIntermediateCorrector σ hσ ε j (τ, x) - χ₀ j (τ, x)) = 0
    rw [integral_sub hi1 hi2,
      isMeanZeroSpace_iff.mp (tdKolmogorovIntermediateCorrector_meanZero σ hσ ε j) τ,
      isMeanZeroSpace_iff.mp
        (continuousCellCorrector_meanZero (tdKolmogorovGeneralFlow3D 0) σ hσ j) τ,
      sub_zero]
  have hterm_sm (i : Fin 3) : IsSmoothSpaceTime 3 (term i) := isSmoothSpaceTime_mul
    (isSmoothSpaceTime_sub ((tdKolmogorovGeneralFlow3D 0).smooth i)
      ((tdKolmogorovGeneralFlow3D ε).smooth i))
    (hd_sm j i)
  have hf_sm : IsSmoothSpaceTime 3 f := isSmoothSpaceTime_sum Finset.univ fun i _ ↦ hterm_sm i
  have hEq : ∀ p, kolmogorovOp (tdKolmogorovGeneralFlow3D ε) σ u p = f p := fun p ↦ by
    rw [kolmogorovOp_sub (tdKolmogorovGeneralFlow3D ε) σ
        (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j) (hχ_sm j) p,
      tdKolmogorovIntermediateCorrector_eq σ hσ ε j p]
    have hsol0 := continuousCellCorrector_eq (tdKolmogorovGeneralFlow3D 0) σ hσ j p
    rw [kolmogorovOp_apply] at hsol0 ⊢
    rw [← hsol0]
    simp only [f, term, sub_mul, Finset.sum_sub_distrib]
    ring
  have hderiv_f (m : ℕ) : TauCeti.UnitAddTorus.DerivBound m (|ε| * (3 * (2 ^ m * D m * Bmax m)))
      (liftToTorus f) := by
    have hterm_b (i : Fin 3) :
        TauCeti.UnitAddTorus.DerivBound m (|ε| * (2 ^ m * D m * Bmax m))
          (liftToTorus (term i)) := by
      have hm := derivBound_mul_liftToTorus (isSmoothSpaceTime_sub
        ((tdKolmogorovGeneralFlow3D 0).smooth i) ((tdKolmogorovGeneralFlow3D ε).smooth i))
        (hd_sm j i) (hDb m ε hε i) (hBd_le j i m)
      exact hm.mono (le_of_eq (by ring))
    rw [TauCeti.UnitAddTorus.derivBound_iff]
    intro r hr x
    have heq : (fun y : Fin 4 → ℝ ↦ liftToTorus f fun k ↦ (y k : UnitAddCircle)) =
        fun y ↦ ∑ i : Fin 3, liftToTorus (term i) fun k ↦ (y k : UnitAddCircle) := by
      ext y; simp [f, liftToTorus_apply]
    have hcd (i : Fin 3) : ContDiff ℝ r fun y : Fin 4 → ℝ ↦
        liftToTorus (term i) fun k ↦ (y k : UnitAddCircle) :=
      (TauCeti.UnitAddTorus.mem_smoothFunctions.1
        (liftToTorus_mem_smoothFunctions (hterm_sm i))).of_le (by exact_mod_cast le_top)
    rw [heq, iteratedFDeriv_sum (u := Finset.univ)
      (f := fun (i : Fin 3) (y : Fin 4 → ℝ) ↦ liftToTorus (term i) fun k ↦ (y k : UnitAddCircle))
      (fun i _ ↦ hcd i), Finset.sum_apply]
    calc ‖∑ i : Fin 3, iteratedFDeriv ℝ r (fun y ↦
            liftToTorus (term i) fun k ↦ (y k : UnitAddCircle)) x‖
        ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ r (fun y ↦
            liftToTorus (term i) fun k ↦ (y k : UnitAddCircle)) x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, |ε| * (2 ^ m * D m * Bmax m) :=
          Finset.sum_le_sum fun i _ ↦ (hterm_b i).norm_iteratedFDeriv_le hr x
      _ = |ε| * (3 * (2 ^ m * D m * Bmax m)) := by simp; ring
  have hF : ∀ m k, (1 + ‖k‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ ≤
      |ε| * F₀ m := fun m k ↦ by
    have hsm := TauCeti.UnitAddTorus.mem_smoothFunctions.1 (liftToTorus_mem_smoothFunctions hf_sm)
    have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
      (hsm.of_le (by exact_mod_cast le_top)) (hderiv_f m) k
    exact hdec.trans_eq (by dsimp only [F₀]; ring)
  have hLf : ∫ p : SpaceTimeTorus 3, f p ^ 2 ≤ (|ε| * L₀) ^ 2 :=
    integral_sq_le_sq_supNorm hf_sm fun p ↦ by
      have hsub_le (i : Fin 3) : |term i p| ≤ |ε| * Bmax 0 := by
        rw [abs_mul]
        have hv := tdKolmogorovGeneralFlow3D_sub_abs_le ε i p
        rw [← abs_neg (_ - _), neg_sub] at hv
        have hd0 : |partialSpace i (χ₀ j) p| ≤ Bmax 0 := by
          obtain ⟨y, rfl⟩ := (spaceTimeEquiv 3).symm.surjective p
          obtain ⟨x, hx⟩ := TauCeti.UnitAddTorus.surjective_coe y
          have h0 := (hBd_le j i 0).norm_iteratedFDeriv_le le_rfl x
          rw [norm_iteratedFDeriv_zero, liftToTorus_apply] at h0
          have hx' : (fun m ↦ (x m : UnitAddCircle)) = y := hx
          rw [hx', Complex.norm_real] at h0
          exact h0
        exact mul_le_mul hv hd0 (abs_nonneg _) (abs_nonneg _)
      calc |f p| ≤ ∑ i : Fin 3, |term i p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, |ε| * Bmax 0 := Finset.sum_le_sum fun i _ ↦ hsub_le i
        _ = |ε| * L₀ := by simp [L₀]; ring
  have hsup := (supNorm_le_of_kolmogorovOp_eq (tdKolmogorovGeneralFlow3D ε) hσ hu_sm hu_mean hf_sm
    hEq hV0 (fun m ↦ mul_nonneg (abs_nonneg ε) (hF0 m)) (hV ε hε) hF
    (mul_nonneg (abs_nonneg ε) hL0) hLf).trans_eq
    (kolmogorovSupBound_smul_right σ V F₀ L₀ |ε|)
  have hgrad (i : Fin 3) := (supNorm_partialSpace_le_of_kolmogorovOp_eq
    (tdKolmogorovGeneralFlow3D ε) hσ hu_sm hu_mean hf_sm hEq hV0
    (fun m ↦ mul_nonneg (abs_nonneg ε) (hF0 m)) (hV ε hε) hF
    (mul_nonneg (abs_nonneg ε) hL0) hLf i).trans_eq
    (kolmogorovGradSupBound_smul_right σ V F₀ L₀ |ε|)
  refine ⟨(hsup.trans_eq (mul_comm _ _)).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) (abs_nonneg _)),
    fun i ↦ ((hgrad i).trans_eq (mul_comm _ _)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) (abs_nonneg _))⟩

/-- **Main Appendix A convergence (line 1052)**: $\boldsymbol\chi^\varepsilon$ converges to
the steady time-independent corrector $\boldsymbol\chi^0$ at rate $\mathcal{O}(|\varepsilon|)$
in $C^0$ (`supNorm`) and spatial $C^1_x$ norms. -/
theorem tdKolmogorov_corrector_sup_le (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ C > 0, ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ j : Fin 3,
      supNorm (fun p ↦ continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
        continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p) ≤ C * |ε| ∧
      ∀ i : Fin 3,
        supNorm (partialSpace i (fun p ↦
          continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
            continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p)) ≤ C * |ε| := by
  obtain ⟨C₁, hC₁, h1⟩ := tdKolmogorov_eps_sub_intermediate_sup_le σ hσ
  obtain ⟨C₂, hC₂, h2⟩ := tdKolmogorov_intermediate_sub_zero_sup_le σ hσ
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun ε hε j ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · refine supNorm_le (mul_nonneg (add_pos hC₁ hC₂).le (abs_nonneg ε)) fun p ↦ ?_
    have hsm1 := isSmoothSpaceTime_sub
      (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D ε) σ hσ j)
      (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j)
    have hsm2 := isSmoothSpaceTime_sub (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j)
      (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D 0) σ hσ j)
    calc |continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
            continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p|
        ≤ |continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
              tdKolmogorovIntermediateCorrector σ hσ ε j p| +
            |tdKolmogorovIntermediateCorrector σ hσ ε j p -
              continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p| :=
          abs_sub_le _ _ _
      _ ≤ supNorm (fun q ↦ continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j q -
              tdKolmogorovIntermediateCorrector σ hσ ε j q) +
            supNorm (fun q ↦ tdKolmogorovIntermediateCorrector σ hσ ε j q -
              continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j q) :=
          add_le_add (abs_le_supNorm_of_continuous hsm1.continuous p)
            (abs_le_supNorm_of_continuous hsm2.continuous p)
      _ ≤ C₁ * |ε| + C₂ * |ε| := add_le_add (h1 ε hε j).1 (h2 ε hε j).1
      _ = (C₁ + C₂) * |ε| := by ring
  · have hsm1 := isSmoothSpaceTime_partialSpace i (isSmoothSpaceTime_sub
      (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D ε) σ hσ j)
      (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j))
    have hsm2 := isSmoothSpaceTime_partialSpace i (isSmoothSpaceTime_sub
      (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j)
      (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D 0) σ hσ j))
    have hlin : ∀ p, partialSpace i (fun q ↦
          continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j q -
            continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j q) p =
        partialSpace i (fun q ↦
          continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j q -
            tdKolmogorovIntermediateCorrector σ hσ ε j q) p +
        partialSpace i (fun q ↦ tdKolmogorovIntermediateCorrector σ hσ ε j q -
          continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j q) p := fun p ↦ by
      have h1s := isSmoothSpaceTime_sub
        (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D ε) σ hσ j)
        (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j)
      have h2s := isSmoothSpaceTime_sub (tdKolmogorovIntermediateCorrector_smooth σ hσ ε j)
        (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D 0) σ hσ j)
      have hd1 := hasDerivAt_lift_space i h1s p
      have hd2 := hasDerivAt_lift_space i h2s p
      have hsum := (hd1.add hd2).deriv
      have hfn : (fun s : ℝ ↦ (continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j
          (p.1, fun k ↦ p.2 k + if k = i then (s : UnitAddCircle) else 0) -
          continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j
          (p.1, fun k ↦ p.2 k + if k = i then (s : UnitAddCircle) else 0))) =
          (fun s : ℝ ↦ continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j
            (p.1, fun k ↦ p.2 k + if k = i then (s : UnitAddCircle) else 0) -
            tdKolmogorovIntermediateCorrector σ hσ ε j
            (p.1, fun k ↦ p.2 k + if k = i then (s : UnitAddCircle) else 0)) +
          (fun s : ℝ ↦ tdKolmogorovIntermediateCorrector σ hσ ε j
            (p.1, fun k ↦ p.2 k + if k = i then (s : UnitAddCircle) else 0) -
            continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j
            (p.1, fun k ↦ p.2 k + if k = i then (s : UnitAddCircle) else 0)) :=
        funext fun s ↦ by dsimp only [Pi.add_apply]; ring
      rw [partialSpace_apply, hfn, hsum]
    refine supNorm_le (mul_nonneg (add_pos hC₁ hC₂).le (abs_nonneg ε)) fun p ↦ ?_
    rw [hlin p]
    calc |partialSpace i (fun q ↦ continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j q -
              tdKolmogorovIntermediateCorrector σ hσ ε j q) p +
            partialSpace i (fun q ↦ tdKolmogorovIntermediateCorrector σ hσ ε j q -
              continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j q) p|
        ≤ |partialSpace i (fun q ↦ continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j q -
              tdKolmogorovIntermediateCorrector σ hσ ε j q) p| +
            |partialSpace i (fun q ↦ tdKolmogorovIntermediateCorrector σ hσ ε j q -
              continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j q) p| :=
          abs_add_le _ _
      _ ≤ supNorm (partialSpace i (fun q ↦
              continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j q -
              tdKolmogorovIntermediateCorrector σ hσ ε j q)) +
            supNorm (partialSpace i (fun q ↦ tdKolmogorovIntermediateCorrector σ hσ ε j q -
              continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j q)) :=
          add_le_add (abs_le_supNorm_of_continuous hsm1.continuous p)
            (abs_le_supNorm_of_continuous hsm2.continuous p)
      _ ≤ C₁ * |ε| + C₂ * |ε| := add_le_add ((h1 ε hε j).2 i) ((h2 ε hε j).2 i)
      _ = (C₁ + C₂) * |ε| := by ring

/-- **Appendix A convergence of effective diffusivity (line 1031)**: as $\varepsilon \to 0$,
the Eulerian effective diffusivity matrix of the time-dependent Kolmogorov flow converges at
rate $\mathcal{O}(|\varepsilon|)$ to that of the steady Kolmogorov flow. -/
theorem tdKolmogorov_eulerDiffusivity_tendsto (σ : ℝ) (hσ : σ ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦ eulerDiffusivity (tdKolmogorovGeneralFlow3D ε)
        (continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ) σ)
      (𝓝 0)
      (𝓝 (eulerDiffusivity (tdKolmogorovGeneralFlow3D 0)
        (continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ) σ)) := by
  obtain ⟨C, hC, hχ⟩ := tdKolmogorov_corrector_sup_le σ hσ
  have hMχ : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Fin 3) p,
      |continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p| ≤ M := by
    choose Mj hMj0 hMjb using fun j : Fin 3 ↦
      (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D 0) σ hσ j).exists_abs_le
    exact ⟨∑ j : Fin 3, Mj j, Finset.sum_nonneg fun j _ ↦ hMj0 j,
      fun j p ↦ (hMjb j p).trans (Finset.single_le_sum (fun j' _ ↦ hMj0 j') (Finset.mem_univ j))⟩
  obtain ⟨Mχ, hMχ0, hMχb⟩ := hMχ
  have hcoord : ∀ i j : Fin 3, Tendsto
      (fun ε : ℝ ↦ eulerDiffusivity (tdKolmogorovGeneralFlow3D ε)
        (continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ) σ i j)
      (𝓝 0)
      (𝓝 (eulerDiffusivity (tdKolmogorovGeneralFlow3D 0)
        (continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ) σ i j)) := by
    intro i j
    have hbound : ∀ ε ∈ Icc (-1 : ℝ) 1,
        |eulerDiffusivity (tdKolmogorovGeneralFlow3D ε)
            (continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ) σ i j -
          eulerDiffusivity (tdKolmogorovGeneralFlow3D 0)
            (continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ) σ i j| ≤
          (C + Mχ) * |ε| := fun ε hε ↦ by
      simp only [eulerDiffusivity_apply, add_sub_add_left_eq_sub]
      have hi1 : Integrable (fun p : SpaceTimeTorus 3 ↦ (tdKolmogorovGeneralFlow3D ε).val i p *
          continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p) volume :=
        integrable_of_cont_st (((tdKolmogorovGeneralFlow3D ε).smooth i).continuous.mul
          (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D ε) σ hσ j).continuous)
      have hi0 : Integrable (fun p : SpaceTimeTorus 3 ↦ (tdKolmogorovGeneralFlow3D 0).val i p *
          continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p) volume :=
        integrable_of_cont_st (((tdKolmogorovGeneralFlow3D 0).smooth i).continuous.mul
          (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D 0) σ hσ j).continuous)
      rw [← integral_sub hi1 hi0]
      refine (abs_integral_le_integral_abs).trans ?_
      have hpt (p : SpaceTimeTorus 3) :
          |(tdKolmogorovGeneralFlow3D ε).val i p *
              continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
            (tdKolmogorovGeneralFlow3D 0).val i p *
              continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p| ≤
            (C + Mχ) * |ε| := by
        have hv1 : |(tdKolmogorovGeneralFlow3D ε).val i p| ≤ 1 := by
          obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective p.1
          choose y hy using fun k : Fin 3 ↦ QuotientAddGroup.mk_surjective (p.2 k)
          have hp : p = spaceTimeLift t y := by
            rw [spaceTimeLift_apply]; exact Prod.ext ht.symm (funext hy).symm
          rw [hp, tdKolmogorovGeneralFlow3D_val, tdKolmogorovFlow3D_val_apply]
          exact Real.abs_sin_le_one _
        have hχd : |continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
            continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p| ≤ C * |ε| := by
          have hsm := isSmoothSpaceTime_sub
            (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D ε) σ hσ j)
            (continuousCellCorrector_smooth (tdKolmogorovGeneralFlow3D 0) σ hσ j)
          exact (abs_le_supNorm_of_continuous hsm.continuous p).trans (hχ ε hε j).1
        have hvd : |(tdKolmogorovGeneralFlow3D ε).val i p -
            (tdKolmogorovGeneralFlow3D 0).val i p| ≤ |ε| :=
          tdKolmogorovGeneralFlow3D_sub_abs_le ε i p
        have heq : (tdKolmogorovGeneralFlow3D ε).val i p *
              continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
            (tdKolmogorovGeneralFlow3D 0).val i p *
              continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p =
            (tdKolmogorovGeneralFlow3D ε).val i p *
              (continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
                continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p) +
            ((tdKolmogorovGeneralFlow3D ε).val i p - (tdKolmogorovGeneralFlow3D 0).val i p) *
              continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p := by ring
        rw [heq]
        calc |((tdKolmogorovGeneralFlow3D ε).val i p) * _ + _ * _|
            ≤ |(tdKolmogorovGeneralFlow3D ε).val i p| *
                |continuousCellCorrector (tdKolmogorovGeneralFlow3D ε) σ hσ j p -
                  continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p| +
              |(tdKolmogorovGeneralFlow3D ε).val i p - (tdKolmogorovGeneralFlow3D 0).val i p| *
                |continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ j p| := by
              exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ 1 * (C * |ε|) + |ε| * Mχ :=
              add_le_add (mul_le_mul hv1 hχd (abs_nonneg _) zero_le_one)
                (mul_le_mul hvd (hMχb j p) (abs_nonneg _) (abs_nonneg _))
          _ = (C + Mχ) * |ε| := by ring
      have hint_abs := (hi1.sub hi0).abs
      have hle := integral_mono hint_abs (integrable_const ((C + Mχ) * |ε|)) hpt
      simpa [integral_const, Measure.real, measure_univ] using hle
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlin : Tendsto (fun ε : ℝ ↦ (C + Mχ) * |ε|) (𝓝 0) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := C + Mχ)).mul
        (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
      simpa using h
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) hbound) hlin
  exact (continuous_id.matrixOf.continuousAt (x := fun i j ↦
    eulerDiffusivity (tdKolmogorovGeneralFlow3D 0)
      (continuousCellCorrector (tdKolmogorovGeneralFlow3D 0) σ hσ) σ i j)).tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hcoord i j)

end ConvergenceBounds

end Papers.arxiv_2106_00953

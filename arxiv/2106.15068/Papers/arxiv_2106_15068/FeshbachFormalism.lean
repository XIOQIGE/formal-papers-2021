module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, "What is the resonant
   state in open quantum systems?", arXiv:2106.15068 (v1), https://arxiv.org/abs/2106.15068,
   DOI: https://doi.org/10.1088/1742-6596/2038/1/012013. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Feshbach Projection Formalism and Non-Markovian Evolution

This module formalizes the Feshbach projection formalism for open quantum systems from
Hatano (`arXiv:2106.15068v1`):

1. **Complementary projections**: algebraic identities for idempotent linear and continuous
   linear projections, orthogonality and self-adjointness on inner product spaces, and
   concrete spatial projections on `L^2(ℝ)` restricting to `[-ℓ, ℓ]` and its complement.
2. **Nonlinear eigenvalue problem**: Schur-complement reduction of the time-independent
   Schrödinger equation to `H_eff(E)` via both the environmental subspace resolvent (covering
   `E = 0`) and the full-space resolvent, in `LinearMap` and `ContinuousLinearMap` settings.
3. **Non-Markovian Volterra evolution and errata**: coupled system-environment TDSE dynamics,
   repaired Duhamel solution for `Q Ψ(t)` and non-Markovian Volterra equation for `P Ψ(t)`,
   plus counterexamples refuting the literal printed equations (omitted `1 / (i * ℏ)`
   prefactor and wrong `+i` exponent sign).

## Source correspondence

Formalizes Section 3.1, Eqs. `(32)`–`(44)` (``–``, Fig. `fig4`), of
Naomichi Hatano, *"What is the resonant state in open quantum systems?"*, `arXiv:2106.15068v1`
(`hatano_updated.tex`).

## Formalization Notes

Eqs. `(43)`–`(44)` (``, ``): literal printed formulas omit `1/(i ℏ)` and
use `+i` instead of `-i` in the environmental propagator (`erratum_eq420_*`, `erratum_eq430_*`);
repaired by `feshbach_Q_duhamel_eq` and `feshbach_nonMarkovian_evolution_ihbar_eq`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15068

open MeasureTheory
open scoped InnerProductSpace Topology

section ComplementaryProjections

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Complementary linear operator `I - P` associated with `P : Module.End ℂ V`. -/
def compProj (P : Module.End ℂ V) : Module.End ℂ V := LinearMap.id - P

/-- Defining equation for `compProj`. -/
theorem compProj_def (P : Module.End ℂ V) : compProj P = LinearMap.id - P := by rfl

/-- Pointwise evaluation of `compProj`. -/
@[simp] theorem compProj_apply (P : Module.End ℂ V) (v : V) : compProj P v = v - P v := by rfl

private theorem proj_idem_apply {P : Module.End ℂ V} (hP : P ∘ₗ P = P) (v : V) :
    P (P v) = P v := DFunLike.congr_fun hP v

/-- `compProj P` is idempotent whenever `P` is idempotent. -/
theorem compProj_idempotent {P : Module.End ℂ V} (hP : P ∘ₗ P = P) :
    compProj P ∘ₗ compProj P = compProj P := by
  ext v; simp [compProj_apply, map_sub, proj_idem_apply hP]

/-- Applying `compProj P` twice leaves its value unchanged when `P` is idempotent. -/
theorem compProj_idem_apply {P : Module.End ℂ V} (hP : P ∘ₗ P = P) (v : V) :
    compProj P (compProj P v) = compProj P v := DFunLike.congr_fun (compProj_idempotent hP) v

/-- Composition `P ∘ₗ compProj P` vanishes when `P` is idempotent. -/
theorem proj_comp_compProj {P : Module.End ℂ V} (hP : P ∘ₗ P = P) : P ∘ₗ compProj P = 0 := by
  ext v; simp [compProj_apply, map_sub, proj_idem_apply hP]

/-- Pointwise vanishing of `P (compProj P v)` for idempotent `P`. -/
theorem proj_compProj_apply {P : Module.End ℂ V} (hP : P ∘ₗ P = P) (v : V) :
    P (compProj P v) = 0 := DFunLike.congr_fun (proj_comp_compProj hP) v

/-- Composition `compProj P ∘ₗ P` vanishes when `P` is idempotent. -/
theorem compProj_comp_proj {P : Module.End ℂ V} (hP : P ∘ₗ P = P) : compProj P ∘ₗ P = 0 := by
  ext v; simp [compProj_apply, proj_idem_apply hP]

/-- Pointwise vanishing of `compProj P (P v)` for idempotent `P`. -/
theorem compProj_proj_apply {P : Module.End ℂ V} (hP : P ∘ₗ P = P) (v : V) :
    compProj P (P v) = 0 := DFunLike.congr_fun (compProj_comp_proj hP) v

/-- `P + compProj P` equals the identity operator. -/
theorem proj_add_compProj (P : Module.End ℂ V) : P + compProj P = LinearMap.id := by
  ext v; simp [compProj_apply]

/-- Decomposition `P v + compProj P v = v`. -/
theorem proj_add_compProj_apply (P : Module.End ℂ V) (v : V) : P v + compProj P v = v :=
  DFunLike.congr_fun (proj_add_compProj P) v

end ComplementaryProjections

section ContinuousComplementaryProjections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Complementary continuous linear operator `1 - P` associated with `P : E →L[ℂ] E`. -/
def compProjCLM (P : E →L[ℂ] E) : E →L[ℂ] E := 1 - P

/-- Defining equation for `compProjCLM`. -/
theorem compProjCLM_def (P : E →L[ℂ] E) : compProjCLM P = 1 - P := by rfl

/-- Pointwise evaluation of `compProjCLM`. -/
@[simp] theorem compProjCLM_apply (P : E →L[ℂ] E) (x : E) : compProjCLM P x = x - P x := by rfl

private theorem projCLM_idem_apply {P : E →L[ℂ] E} (hP : P ∘L P = P) (x : E) :
    P (P x) = P x := DFunLike.congr_fun hP x

/-- `compProjCLM P` is idempotent whenever `P` is idempotent. -/
theorem compProjCLM_idempotent {P : E →L[ℂ] E} (hP : P ∘L P = P) :
    compProjCLM P ∘L compProjCLM P = compProjCLM P := by
  ext x; simp [compProjCLM_apply, map_sub, projCLM_idem_apply hP]

/-- Pointwise idempotence of `compProjCLM P` when `P` is idempotent. -/
theorem compProjCLM_idem_apply {P : E →L[ℂ] E} (hP : P ∘L P = P) (x : E) :
    compProjCLM P (compProjCLM P x) = compProjCLM P x :=
  DFunLike.congr_fun (compProjCLM_idempotent hP) x

/-- Composition `P ∘L compProjCLM P` vanishes when `P` is idempotent. -/
theorem proj_comp_compProjCLM {P : E →L[ℂ] E} (hP : P ∘L P = P) : P ∘L compProjCLM P = 0 := by
  ext x; simp [compProjCLM_apply, map_sub, projCLM_idem_apply hP]

/-- Composition `compProjCLM P ∘L P` vanishes when `P` is idempotent. -/
theorem compProjCLM_comp_proj {P : E →L[ℂ] E} (hP : P ∘L P = P) : compProjCLM P ∘L P = 0 := by
  ext x; simp [compProjCLM_apply, projCLM_idem_apply hP]

/-- `P + compProjCLM P` equals the identity continuous linear map. -/
theorem proj_add_compProjCLM (P : E →L[ℂ] E) : P + compProjCLM P = 1 := by
  ext x; simp [compProjCLM_apply]

/-- Decomposition `P x + compProjCLM P x = x`. -/
theorem proj_add_compProjCLM_apply (P : E →L[ℂ] E) (x : E) : P x + compProjCLM P x = x :=
  DFunLike.congr_fun (proj_add_compProjCLM P) x

end ContinuousComplementaryProjections

section OrthogonalProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The complementary projection `1 - P` is self-adjoint when `P` is self-adjoint. -/
theorem isSelfAdjoint_compProjCLM {P : E →L[ℂ] E} (hP_sa : IsSelfAdjoint P) :
    IsSelfAdjoint (compProjCLM P) := by
  rw [compProjCLM_def, ContinuousLinearMap.isSelfAdjoint_iff', map_sub,
    ContinuousLinearMap.adjoint_one, hP_sa.adjoint_eq]

/-- Ranges of a self-adjoint idempotent projection and its complement are orthogonal. -/
theorem inner_proj_compProjCLM {P : E →L[ℂ] E} (hP : P ∘L P = P) (hP_sa : IsSelfAdjoint P)
    (x y : E) : ⟪P x, compProjCLM P y⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hP_sa.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, proj_comp_compProjCLM hP, zero_apply, inner_zero_right]

end OrthogonalProjections

section SpatialL2Projections

private theorem spatialProjInner_memLp (ℓ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp ((Set.Icc (-ℓ) ℓ).indicator ψ) 2 volume :=
  (Lp.memLp ψ).indicator measurableSet_Icc.nullMeasurableSet

/-- Concrete spatial projection onto `[-ℓ, ℓ]` acting on `L^2(ℝ)`. -/
def spatialProjInner (ℓ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (spatialProjInner_memLp ℓ ψ).toLp ((Set.Icc (-ℓ) ℓ).indicator ψ)
      map_add' := fun ψ φ ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (spatialProjInner_memLp ℓ (ψ + φ)),
          MemLp.coeFn_toLp (spatialProjInner_memLp ℓ ψ),
          MemLp.coeFn_toLp (spatialProjInner_memLp ℓ φ),
          Lp.coeFn_add ((spatialProjInner_memLp ℓ ψ).toLp ((Set.Icc (-ℓ) ℓ).indicator ψ))
            ((spatialProjInner_memLp ℓ φ).toLp ((Set.Icc (-ℓ) ℓ).indicator φ)),
          Lp.coeFn_add ψ φ] with x h0 h1 h2 hadd hψφ
        rw [h0, hadd, Pi.add_apply, h1, h2]
        simp only [Set.indicator_apply, hψφ, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c ψ ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (spatialProjInner_memLp ℓ (c • ψ)),
          MemLp.coeFn_toLp (spatialProjInner_memLp ℓ ψ),
          Lp.coeFn_smul c ((spatialProjInner_memLp ℓ ψ).toLp ((Set.Icc (-ℓ) ℓ).indicator ψ)),
          Lp.coeFn_smul c ψ] with x h0 h1 hsm hψc
        rw [RingHom.id_apply, h0, hsm, Pi.smul_apply, h1]
        simp only [Set.indicator_apply, hψc, Pi.smul_apply]; split_ifs <;> simp }
    1 (fun ψ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ)
        (eLpNorm_indicator_le (⇑ψ) measurableSet_Icc.nullMeasurableSet))

/-- Defining equation for `spatialProjInner`. -/
theorem spatialProjInner_def (ℓ : ℝ) :
    (spatialProjInner ℓ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) =
      fun ψ ↦ ((Lp.memLp ψ).indicator measurableSet_Icc.nullMeasurableSet).toLp
        ((Set.Icc (-ℓ) ℓ).indicator ψ) := by rfl

/-- Pointwise formula for `spatialProjInner ℓ ψ`. -/
@[simp] theorem spatialProjInner_apply (ℓ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    spatialProjInner ℓ ψ = ((Lp.memLp ψ).indicator measurableSet_Icc.nullMeasurableSet).toLp
      ((Set.Icc (-ℓ) ℓ).indicator ψ) := by rfl

/-- Almost-everywhere pointwise characterization of `spatialProjInner ℓ ψ`. -/
theorem spatialProjInner_coeFn_ae (ℓ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(spatialProjInner ℓ ψ) =ᵐ[volume] (Set.Icc (-ℓ) ℓ).indicator ψ := by
  rw [spatialProjInner_apply]; exact MemLp.coeFn_toLp _

/-- On `[-ℓ, ℓ]`, `spatialProjInner ℓ ψ` agrees almost everywhere with `ψ`. -/
theorem spatialProjInner_coeFn_mem_ae (ℓ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc (-ℓ) ℓ → spatialProjInner ℓ ψ x = ψ x :=
  (spatialProjInner_coeFn_ae ℓ ψ).mono fun _ hx hm ↦ hx.trans (Set.indicator_of_mem hm _)

/-- Outside `[-ℓ, ℓ]`, `spatialProjInner ℓ ψ` vanishes almost everywhere. -/
theorem spatialProjInner_coeFn_notMem_ae (ℓ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), (x < -ℓ ∨ ℓ < x) → spatialProjInner ℓ ψ x = 0 :=
  (spatialProjInner_coeFn_ae ℓ ψ).mono fun _ hx hout ↦ hx.trans <| Set.indicator_of_notMem
    (fun hm ↦ hout.elim (fun h ↦ not_le_of_gt h (Set.mem_Icc.mp hm).1)
      (fun h ↦ not_le_of_gt h (Set.mem_Icc.mp hm).2)) _

/-- Concrete complementary spatial projection onto `(-∞, -ℓ) ∪ (ℓ, ∞)` on `L^2(ℝ)`. -/
def spatialProjOuter (ℓ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  compProjCLM (spatialProjInner ℓ)

/-- Defining equation for `spatialProjOuter`. -/
theorem spatialProjOuter_def (ℓ : ℝ) :
    spatialProjOuter ℓ = compProjCLM (spatialProjInner ℓ) := by rfl

/-- Pointwise evaluation of `spatialProjOuter`. -/
@[simp] theorem spatialProjOuter_apply (ℓ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    spatialProjOuter ℓ ψ = ψ - spatialProjInner ℓ ψ := by rfl

/-- Almost-everywhere pointwise characterization of `spatialProjOuter ℓ ψ`. -/
theorem spatialProjOuter_coeFn_ae (ℓ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(spatialProjOuter ℓ ψ) =ᵐ[volume] (Set.Icc (-ℓ) ℓ)ᶜ.indicator ψ := by
  filter_upwards [Lp.coeFn_sub ψ (spatialProjInner ℓ ψ), spatialProjInner_coeFn_ae ℓ ψ]
    with x hxsub hxind
  rw [spatialProjOuter_apply, hxsub, Pi.sub_apply, hxind]
  by_cases hm : x ∈ Set.Icc (-ℓ) ℓ <;> simp [hm]

/-- On `[-ℓ, ℓ]`, `spatialProjOuter ℓ ψ` vanishes almost everywhere. -/
theorem spatialProjOuter_coeFn_mem_ae (ℓ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc (-ℓ) ℓ → spatialProjOuter ℓ ψ x = 0 :=
  (spatialProjOuter_coeFn_ae ℓ ψ).mono fun _ hx hm ↦
    hx.trans (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm) _)

/-- Outside `[-ℓ, ℓ]`, `spatialProjOuter ℓ ψ` agrees almost everywhere with `ψ`. -/
theorem spatialProjOuter_coeFn_notMem_ae (ℓ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), (x < -ℓ ∨ ℓ < x) → spatialProjOuter ℓ ψ x = ψ x :=
  (spatialProjOuter_coeFn_ae ℓ ψ).mono fun _ hx hout ↦ hx.trans <| Set.indicator_of_mem
    (fun hm ↦ hout.elim (fun h ↦ not_le_of_gt h (Set.mem_Icc.mp hm).1)
      (fun h ↦ not_le_of_gt h (Set.mem_Icc.mp hm).2)) _

/-- `spatialProjInner ℓ` is idempotent under composition. -/
theorem spatialProjInner_idempotent (ℓ : ℝ) :
    spatialProjInner ℓ ∘L spatialProjInner ℓ = spatialProjInner ℓ := by
  ext1 ψ; refine Lp.ext ?_
  filter_upwards [spatialProjInner_coeFn_ae ℓ (spatialProjInner ℓ ψ),
    spatialProjInner_coeFn_ae ℓ ψ] with x hx1 hx2
  rw [ContinuousLinearMap.comp_apply, hx1]
  by_cases hm : x ∈ Set.Icc (-ℓ) ℓ
  · rw [Set.indicator_of_mem hm, hx2, Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, hx2, Set.indicator_of_notMem hm]

/-- `spatialProjInner ℓ` satisfies `P ^ 2 = P`. -/
theorem spatialProjInner_sq (ℓ : ℝ) : spatialProjInner ℓ ^ 2 = spatialProjInner ℓ := by
  rw [sq, ContinuousLinearMap.mul_def]; exact spatialProjInner_idempotent ℓ

/-- `spatialProjOuter ℓ` is idempotent under composition. -/
theorem spatialProjOuter_idempotent (ℓ : ℝ) :
    spatialProjOuter ℓ ∘L spatialProjOuter ℓ = spatialProjOuter ℓ :=
  compProjCLM_idempotent (spatialProjInner_idempotent ℓ)

/-- `spatialProjOuter ℓ` satisfies `Q ^ 2 = Q`. -/
theorem spatialProjOuter_sq (ℓ : ℝ) : spatialProjOuter ℓ ^ 2 = spatialProjOuter ℓ := by
  rw [sq, ContinuousLinearMap.mul_def]; exact spatialProjOuter_idempotent ℓ

/-- Composition `P ∘L Q` vanishes for the concrete `L^2(ℝ)` spatial projections. -/
theorem spatialProjInner_comp_outer (ℓ : ℝ) : spatialProjInner ℓ ∘L spatialProjOuter ℓ = 0 :=
  proj_comp_compProjCLM (spatialProjInner_idempotent ℓ)

/-- Composition `Q ∘L P` vanishes for the concrete `L^2(ℝ)` spatial projections. -/
theorem spatialProjOuter_comp_inner (ℓ : ℝ) : spatialProjOuter ℓ ∘L spatialProjInner ℓ = 0 :=
  compProjCLM_comp_proj (spatialProjInner_idempotent ℓ)

/-- `P + Q = 1` for the concrete `L^2(ℝ)` spatial projections. -/
theorem spatialProjInner_add_outer (ℓ : ℝ) : spatialProjInner ℓ + spatialProjOuter ℓ = 1 :=
  proj_add_compProjCLM (spatialProjInner ℓ)

/-- The concrete `L^2(ℝ)` inner spatial projection is self-adjoint. -/
theorem isSelfAdjoint_spatialProjInner (ℓ : ℝ) : IsSelfAdjoint (spatialProjInner ℓ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ; change ⟪spatialProjInner ℓ ψ, φ⟫_ℂ = ⟪ψ, spatialProjInner ℓ φ⟫_ℂ
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [spatialProjInner_coeFn_ae ℓ ψ, spatialProjInner_coeFn_ae ℓ φ] with x hψ hφ
  rw [hψ, hφ]; by_cases hm : x ∈ Set.Icc (-ℓ) ℓ <;> simp [hm]

/-- The concrete `L^2(ℝ)` outer spatial projection is self-adjoint. -/
theorem isSelfAdjoint_spatialProjOuter (ℓ : ℝ) : IsSelfAdjoint (spatialProjOuter ℓ) :=
  isSelfAdjoint_compProjCLM (isSelfAdjoint_spatialProjInner ℓ)

/-- Concrete `L^2(ℝ)` inner and outer projected states are orthogonal. -/
theorem inner_spatialProjInner_outer (ℓ : ℝ) (ψ φ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪spatialProjInner ℓ ψ, spatialProjOuter ℓ φ⟫_ℂ = 0 :=
  inner_proj_compProjCLM (spatialProjInner_idempotent ℓ) (isSelfAdjoint_spatialProjInner ℓ) ψ φ

end SpatialL2Projections

section FeshbachEigenvalue

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Projected operator block `A ∘ₗ H ∘ₗ B` on a `ℂ`-module `V`. -/
def projOp (A H B : Module.End ℂ V) : Module.End ℂ V := A ∘ₗ H ∘ₗ B

/-- Defining equation for `projOp`. -/
theorem projOp_def (A H B : Module.End ℂ V) : projOp A H B = A ∘ₗ H ∘ₗ B := by rfl

/-- Pointwise evaluation of `projOp`. -/
@[simp] theorem projOp_apply (A H B : Module.End ℂ V) (v : V) :
    projOp A H B v = A (H (B v)) := by rfl

/-- Equivalence between `H ψ = E • ψ` and the projected system with `P + Q`. -/
theorem feshbach_projected_eigenvalue_iff (P H : Module.End ℂ V) (E : ℂ) (ψ : V) :
    H ψ = E • ψ ↔ P (H ((P + compProj P) ψ)) = E • P ψ ∧
      compProj P (H ((P + compProj P) ψ)) = E • compProj P ψ := by
  rw [proj_add_compProj P, LinearMap.id_apply]
  refine ⟨fun h ↦ ⟨by rw [h, map_smul], by rw [h, map_smul]⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  calc H ψ = P (H ψ) + compProj P (H ψ) := (proj_add_compProj_apply P (H ψ)).symm
    _ = E • (P ψ + compProj P ψ) := by rw [h1, h2, smul_add]
    _ = E • ψ := by rw [proj_add_compProj_apply]

/-- Equivalence between `H ψ = E • ψ` and the coupled Feshbach block system. -/
theorem feshbach_split_eigenvalue_iff {P : Module.End ℂ V} (hP : P ∘ₗ P = P)
    (H : Module.End ℂ V) (E : ℂ) (ψ : V) :
    H ψ = E • ψ ↔ projOp P H P (P ψ) + projOp P H (compProj P) (compProj P ψ) = E • P ψ ∧
      projOp (compProj P) H P (P ψ) +
        projOp (compProj P) H (compProj P) (compProj P ψ) = E • compProj P ψ := by
  rw [feshbach_projected_eigenvalue_iff P H E ψ]
  simp only [LinearMap.add_apply, map_add, projOp_apply, proj_idem_apply hP,
    compProj_idem_apply hP]

/-- Restriction of `Q ∘ₗ H ∘ₗ Q` to `LinearMap.range (compProj P)`. -/
def envSubOp (P H : Module.End ℂ V) : Module.End ℂ (LinearMap.range (compProj P)) where
  toFun x := ⟨projOp (compProj P) H (compProj P) x.1, ⟨H (compProj P x.1), rfl⟩⟩
  map_add' _ _ := by ext; simp [projOp_apply, map_add]
  map_smul' _ _ := by ext; simp [projOp_apply, map_smul]

/-- Pointwise subtype-coerced evaluation of `envSubOp`. -/
@[simp] theorem envSubOp_coe_apply (P H : Module.End ℂ V) (x : LinearMap.range (compProj P)) :
    (envSubOp P H x : V) = projOp (compProj P) H (compProj P) x.1 := by rfl

/-- Coupling map `QHP` valued in `LinearMap.range (compProj P)`. -/
def toEnvRange (P H : Module.End ℂ V) : V →ₗ[ℂ] LinearMap.range (compProj P) where
  toFun v := ⟨projOp (compProj P) H P v, ⟨H (P v), rfl⟩⟩
  map_add' _ _ := by ext; simp [projOp_apply, map_add]
  map_smul' _ _ := by ext; simp [projOp_apply, map_smul]

/-- Pointwise subtype-coerced evaluation of `toEnvRange`. -/
@[simp] theorem toEnvRange_coe_apply (P H : Module.End ℂ V) (v : V) :
    (toEnvRange P H v : V) = projOp (compProj P) H P v := by rfl

/-- Effective Feshbach Hamiltonian built from a subspace resolvent `R_Q` of `E - QHQ`. -/
def feshbachHeff (P H : Module.End ℂ V)
    (R_Q : Module.End ℂ (LinearMap.range (compProj P))) : Module.End ℂ V :=
  projOp P H P +
    projOp P H (compProj P) ∘ₗ (LinearMap.range (compProj P)).subtype ∘ₗ R_Q ∘ₗ toEnvRange P H

/-- Defining equation for `feshbachHeff`. -/
theorem feshbachHeff_def (P H : Module.End ℂ V)
    (R_Q : Module.End ℂ (LinearMap.range (compProj P))) :
    feshbachHeff P H R_Q = projOp P H P + projOp P H (compProj P) ∘ₗ
      (LinearMap.range (compProj P)).subtype ∘ₗ R_Q ∘ₗ toEnvRange P H := by rfl

/-- Pointwise evaluation of `feshbachHeff`. -/
@[simp] theorem feshbachHeff_apply (P H : Module.End ℂ V)
    (R_Q : Module.End ℂ (LinearMap.range (compProj P))) (v : V) :
    feshbachHeff P H R_Q v =
      projOp P H P v + projOp P H (compProj P) (R_Q (toEnvRange P H v) : V) := by rfl

private theorem linear_inv_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    {A R : Module.End ℂ W} (hL : R ∘ₗ A = LinearMap.id) (hR : A ∘ₗ R = LinearMap.id)
    (x y : W) : A x = y ↔ x = R y :=
  ⟨fun h ↦ by rw [← h, ← LinearMap.comp_apply, hL, LinearMap.id_apply],
   fun h ↦ by rw [h, ← LinearMap.comp_apply, hR, LinearMap.id_apply]⟩

private theorem add_eq_iff_sub_eq {W : Type*} [AddCommGroup W] (a b c : W) :
    a + b = c ↔ c - b = a :=
  ⟨fun h ↦ sub_eq_iff_eq_add.mpr h.symm, fun h ↦ (sub_eq_iff_eq_add.mp h).symm⟩

/-- Schur-complement equivalence between `H ψ = E • ψ` and the nonlinear eigenvalue problem
for `feshbachHeff`, valid for arbitrary `E : ℂ` (including `E = 0`). -/
theorem feshbach_eigenvalue_iff {P : Module.End ℂ V} (hP : P ∘ₗ P = P)
    (H : Module.End ℂ V) (E : ℂ) (R_Q : Module.End ℂ (LinearMap.range (compProj P)))
    (hL : R_Q ∘ₗ (E • LinearMap.id - envSubOp P H) = LinearMap.id)
    (hR : (E • LinearMap.id - envSubOp P H) ∘ₗ R_Q = LinearMap.id) (ψ : V) :
    H ψ = E • ψ ↔ feshbachHeff P H R_Q (P ψ) = E • P ψ ∧
      compProj P ψ = (R_Q (toEnvRange P H (P ψ)) : V) := by
  rw [feshbach_split_eigenvalue_iff hP H E ψ]
  let qψ : LinearMap.range (compProj P) := ⟨compProj P ψ, ⟨ψ, rfl⟩⟩
  let qhp : LinearMap.range (compProj P) := toEnvRange P H (P ψ)
  have hsub : projOp (compProj P) H P (P ψ) +
        projOp (compProj P) H (compProj P) (compProj P ψ) = E • compProj P ψ ↔
      (E • (LinearMap.id : Module.End ℂ (LinearMap.range (compProj P))) -
        envSubOp P H) qψ = qhp := by
    rw [Subtype.ext_iff]; exact add_eq_iff_sub_eq _ _ _
  rw [hsub, linear_inv_iff hL hR qψ qhp, Subtype.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [feshbachHeff_apply, ← h2], h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rwa [feshbachHeff_apply, ← h2] at h1, h2⟩⟩

/-- Full-space effective Feshbach Hamiltonian built from a full-space resolvent `R`. -/
def feshbachHeffFull (P H R : Module.End ℂ V) : Module.End ℂ V :=
  projOp P H P + projOp P H (compProj P) ∘ₗ R ∘ₗ projOp (compProj P) H P

/-- Defining equation for `feshbachHeffFull`. -/
theorem feshbachHeffFull_def (P H R : Module.End ℂ V) : feshbachHeffFull P H R =
    projOp P H P + projOp P H (compProj P) ∘ₗ R ∘ₗ projOp (compProj P) H P := by rfl

/-- Pointwise evaluation of `feshbachHeffFull`. -/
@[simp] theorem feshbachHeffFull_apply (P H R : Module.End ℂ V) (v : V) :
    feshbachHeffFull P H R v =
      projOp P H P v + projOp P H (compProj P) (R (projOp (compProj P) H P v)) := by rfl

/-- Full-space resolvent version of the Feshbach nonlinear eigenvalue equivalence. -/
theorem feshbach_eigenvalue_iff_of_resolvent {P : Module.End ℂ V} (hP : P ∘ₗ P = P)
    (H : Module.End ℂ V) (E : ℂ) (R : Module.End ℂ V)
    (hL : R ∘ₗ (E • LinearMap.id - projOp (compProj P) H (compProj P)) = LinearMap.id)
    (hR : (E • LinearMap.id - projOp (compProj P) H (compProj P)) ∘ₗ R = LinearMap.id)
    (ψ : V) :
    H ψ = E • ψ ↔ feshbachHeffFull P H R (P ψ) = E • P ψ ∧
      compProj P ψ = R (projOp (compProj P) H P (P ψ)) := by
  rw [feshbach_split_eigenvalue_iff hP H E ψ]
  have hsub : projOp (compProj P) H P (P ψ) +
        projOp (compProj P) H (compProj P) (compProj P ψ) = E • compProj P ψ ↔
      (E • (LinearMap.id : Module.End ℂ V) -
        projOp (compProj P) H (compProj P)) (compProj P ψ) =
        projOp (compProj P) H P (P ψ) := add_eq_iff_sub_eq _ _ _
  rw [hsub, linear_inv_iff hL hR (compProj P ψ) (projOp (compProj P) H P (P ψ))]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [feshbachHeffFull_apply, ← h2], h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rwa [feshbachHeffFull_apply, ← h2] at h1, h2⟩⟩

end FeshbachEigenvalue

section ContinuousFeshbachEigenvalue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Projected continuous linear operator block `A ∘L H ∘L B`. -/
def projOpCLM (A H B : E →L[ℂ] E) : E →L[ℂ] E := A ∘L H ∘L B

/-- Defining equation for `projOpCLM`. -/
theorem projOpCLM_def (A H B : E →L[ℂ] E) : projOpCLM A H B = A ∘L H ∘L B := by rfl

/-- Pointwise evaluation of `projOpCLM`. -/
@[simp] theorem projOpCLM_apply (A H B : E →L[ℂ] E) (x : E) :
    projOpCLM A H B x = A (H (B x)) := by rfl

private theorem proj_H_decomp {P : E →L[ℂ] E} (hP : P ∘L P = P) (A H : E →L[ℂ] E) (ψ : E) :
    A (H ψ) = projOpCLM A H P (P ψ) + projOpCLM A H (compProjCLM P) (compProjCLM P ψ) := by
  conv_lhs => rw [← proj_add_compProjCLM_apply P ψ]
  simp only [map_add, projOpCLM_apply, projCLM_idem_apply hP, compProjCLM_idem_apply hP]

/-- Equivalence between `H ψ = z • ψ` and the continuous-linear Feshbach block system. -/
theorem feshbach_split_eigenvalue_clm_iff {P : E →L[ℂ] E} (hP : P ∘L P = P)
    (H : E →L[ℂ] E) (z : ℂ) (ψ : E) :
    H ψ = z • ψ ↔ projOpCLM P H P (P ψ) +
        projOpCLM P H (compProjCLM P) (compProjCLM P ψ) = z • P ψ ∧
      projOpCLM (compProjCLM P) H P (P ψ) +
        projOpCLM (compProjCLM P) H (compProjCLM P) (compProjCLM P ψ) =
        z • compProjCLM P ψ := by
  rw [← proj_H_decomp hP P H ψ, ← proj_H_decomp hP (compProjCLM P) H ψ]
  refine ⟨fun h ↦ ⟨by rw [h, map_smul], by rw [h, map_smul]⟩, fun ⟨hp, hq⟩ ↦ ?_⟩
  calc H ψ = P (H ψ) + compProjCLM P (H ψ) := (proj_add_compProjCLM_apply P (H ψ)).symm
    _ = z • (P ψ + compProjCLM P ψ) := by rw [hp, hq, smul_add]
    _ = z • ψ := by rw [proj_add_compProjCLM_apply]

/-- Continuous-linear effective Feshbach Hamiltonian `PHP + PHQ ∘L R ∘L QHP`. -/
def feshbachHeffCLM (P H R : E →L[ℂ] E) : E →L[ℂ] E :=
  projOpCLM P H P + projOpCLM P H (compProjCLM P) ∘L R ∘L projOpCLM (compProjCLM P) H P

/-- Defining equation for `feshbachHeffCLM`. -/
theorem feshbachHeffCLM_def (P H R : E →L[ℂ] E) : feshbachHeffCLM P H R = projOpCLM P H P +
    projOpCLM P H (compProjCLM P) ∘L R ∘L projOpCLM (compProjCLM P) H P := by rfl

/-- Pointwise evaluation of `feshbachHeffCLM`. -/
@[simp] theorem feshbachHeffCLM_apply (P H R : E →L[ℂ] E) (x : E) :
    feshbachHeffCLM P H R x = projOpCLM P H P x +
      projOpCLM P H (compProjCLM P) (R (projOpCLM (compProjCLM P) H P x)) := by rfl

private theorem clm_inv_iff {A R : E →L[ℂ] E} (hL : R ∘L A = 1) (hR : A ∘L R = 1)
    (x y : E) : A x = y ↔ x = R y :=
  ⟨fun h ↦ by rw [← h, ← ContinuousLinearMap.comp_apply, hL, one_apply_eq_self],
   fun h ↦ by rw [h, ← ContinuousLinearMap.comp_apply, hR, one_apply_eq_self]⟩

/-- Continuous-linear Feshbach nonlinear eigenvalue equivalence via a resolvent `R`. -/
theorem feshbach_eigenvalue_clm_iff {P : E →L[ℂ] E} (hP : P ∘L P = P)
    (H : E →L[ℂ] E) (z : ℂ) (R : E →L[ℂ] E)
    (hL : R ∘L (z • 1 - projOpCLM (compProjCLM P) H (compProjCLM P)) = 1)
    (hR : (z • 1 - projOpCLM (compProjCLM P) H (compProjCLM P)) ∘L R = 1) (ψ : E) :
    H ψ = z • ψ ↔ feshbachHeffCLM P H R (P ψ) = z • P ψ ∧
      compProjCLM P ψ = R (projOpCLM (compProjCLM P) H P (P ψ)) := by
  rw [feshbach_split_eigenvalue_clm_iff hP H z ψ]
  have hsub : projOpCLM (compProjCLM P) H P (P ψ) +
        projOpCLM (compProjCLM P) H (compProjCLM P) (compProjCLM P ψ) = z • compProjCLM P ψ ↔
      (z • 1 - projOpCLM (compProjCLM P) H (compProjCLM P)) (compProjCLM P ψ) =
        projOpCLM (compProjCLM P) H P (P ψ) := add_eq_iff_sub_eq _ _ _
  rw [hsub, clm_inv_iff hL hR (compProjCLM P ψ) (projOpCLM (compProjCLM P) H P (P ψ))]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [feshbachHeffCLM_apply, ← h2], h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rwa [feshbachHeffCLM_apply, ← h2] at h1, h2⟩⟩

end ContinuousFeshbachEigenvalue

section NonMarkovianEvolution

private theorem inv_I_mul_ofReal {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    (1 / (Complex.I * (ℏ : ℂ))) = -(Complex.I / (ℏ : ℂ)) := by
  have hc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ; field_simp [hc]; simp [Complex.I_sq]

private theorem hasDerivAt_clm_const_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) {u : ℝ → E} {u' : E} {t : ℝ}
    (hu : HasDerivAt u u' t) : HasDerivAt (fun s ↦ L (u s)) (L u') t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu

private theorem hasDerivAt_clm_apply_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℝ → E →L[ℂ] E} {c' : E →L[ℂ] E} {u : ℝ → E} {u' : E} {t : ℝ}
    (hc : HasDerivAt c c' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ (c s) (u s)) (c' (u t) + c t u') t :=
  ((ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ
    ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hc).clm_apply hu

private theorem clm_exp_smul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (a b : ℂ) :
    NormedSpace.exp (a • A) ∘L NormedSpace.exp (b • A) = NormedSpace.exp ((a + b) • A) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  rw [← ContinuousLinearMap.mul_def,
    ← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _), ← add_smul]

section SplitTDSE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Coupled system-environment time-dependent Schrödinger equations obtained by applying
complementary projections `P` and `Q = 1 - P`. -/
theorem feshbach_split_tdse {ℏ : ℝ} (hℏ : ℏ ≠ 0) {H P : E →L[ℂ] E} (hP : P ∘L P = P)
    {Ψ : ℝ → E} {t : ℝ} (hΨ : HasDerivAt Ψ ((1 / (Complex.I * (ℏ : ℂ))) • H (Ψ t)) t) :
    HasDerivAt (fun s ↦ (Complex.I * (ℏ : ℂ)) • P (Ψ s))
        (projOpCLM P H P (P (Ψ t)) +
          projOpCLM P H (compProjCLM P) (compProjCLM P (Ψ t))) t ∧
      HasDerivAt (fun s ↦ (Complex.I * (ℏ : ℂ)) • compProjCLM P (Ψ s))
        (projOpCLM (compProjCLM P) H P (P (Ψ t)) +
          projOpCLM (compProjCLM P) H (compProjCLM P) (compProjCLM P (Ψ t))) t := by
  have hc : Complex.I * (ℏ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hℏ)
  refine ⟨?_, ?_⟩
  · have hd := (hasDerivAt_clm_const_apply P hΨ).const_smul (Complex.I * (ℏ : ℂ))
    convert hd using 1
    rw [← map_smul, smul_smul, mul_one_div_cancel hc, one_smul, proj_H_decomp hP P H (Ψ t)]
  · have hd := (hasDerivAt_clm_const_apply (compProjCLM P) hΨ).const_smul (Complex.I * (ℏ : ℂ))
    convert hd using 1
    rw [← map_smul, smul_smul, mul_one_div_cancel hc, one_smul,
      proj_H_decomp hP (compProjCLM P) H (Ψ t)]

end SplitTDSE

section DuhamelVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Environmental unitary-type propagator `exp(-i Δt QHQ / ℏ)` for `Q ∘L H ∘L Q`. -/
def envPropagator (ℏ : ℝ) (Q H : E →L[ℂ] E) (Δt : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-(Complex.I * (Δt : ℂ) / (ℏ : ℂ))) • projOpCLM Q H Q)

/-- Defining equation for `envPropagator`. -/
theorem envPropagator_def (ℏ : ℝ) (Q H : E →L[ℂ] E) (Δt : ℝ) : envPropagator ℏ Q H Δt =
    NormedSpace.exp ((-(Complex.I * (Δt : ℂ) / (ℏ : ℂ))) • projOpCLM Q H Q) := by rfl

/-- At `Δt = 0`, the environmental propagator is the identity operator. -/
@[simp] theorem envPropagator_zero (ℏ : ℝ) (Q H : E →L[ℂ] E) :
    envPropagator ℏ Q H 0 = 1 := by simp [envPropagator_def, NormedSpace.exp_zero]

private theorem envPropagator_eq_exp_real_smul (ℏ : ℝ) (Q H : E →L[ℂ] E) (Δt : ℝ) :
    envPropagator ℏ Q H Δt =
      NormedSpace.exp (Δt • ((-(Complex.I / (ℏ : ℂ))) • projOpCLM Q H Q)) := by
  rw [envPropagator_def]; congr 1
  change _ = (Δt : ℂ) • ((-(Complex.I / (ℏ : ℂ))) • projOpCLM Q H Q)
  rw [smul_smul]; congr 1; ring

private theorem envPropagator_neg_eq_exp_real_smul (ℏ : ℝ) (Q H : E →L[ℂ] E) (τ : ℝ) :
    envPropagator ℏ Q H (-τ) =
      NormedSpace.exp (τ • ((Complex.I / (ℏ : ℂ)) • projOpCLM Q H Q)) := by
  rw [envPropagator_def]; congr 1
  change _ = (τ : ℂ) • ((Complex.I / (ℏ : ℂ)) • projOpCLM Q H Q)
  rw [smul_smul]; congr 1; push_cast; ring

variable [CompleteSpace E]

/-- Semigroup property for `envPropagator` under time addition. -/
theorem envPropagator_add (ℏ : ℝ) (Q H : E →L[ℂ] E) (s t : ℝ) :
    envPropagator ℏ Q H (s + t) = envPropagator ℏ Q H s ∘L envPropagator ℏ Q H t := by
  rw [envPropagator_def, envPropagator_def, envPropagator_def, clm_exp_smul_add]
  congr 2; push_cast; ring

/-- Inverse property `envPropagator ℏ Q H t ∘L envPropagator ℏ Q H (-t) = 1`. -/
theorem envPropagator_comp_neg (ℏ : ℝ) (Q H : E →L[ℂ] E) (t : ℝ) :
    envPropagator ℏ Q H t ∘L envPropagator ℏ Q H (-t) = 1 := by
  rw [← envPropagator_add, add_neg_cancel, envPropagator_zero]

/-- Time derivative of `t ↦ envPropagator ℏ Q H (-t)`. -/
theorem hasDerivAt_envPropagator_neg (ℏ : ℝ) (Q H : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun s ↦ envPropagator ℏ Q H (-s))
      (envPropagator ℏ Q H (-t) ∘L ((Complex.I / (ℏ : ℂ)) • projOpCLM Q H Q)) t := by
  have hf : (fun s : ℝ ↦ envPropagator ℏ Q H (-s)) =
      fun s : ℝ ↦ NormedSpace.exp (s • ((Complex.I / (ℏ : ℂ)) • projOpCLM Q H Q)) :=
    funext (envPropagator_neg_eq_exp_real_smul ℏ Q H)
  rw [hf, ← ContinuousLinearMap.mul_def, envPropagator_neg_eq_exp_real_smul]
  exact hasDerivAt_exp_smul_const ((Complex.I / (ℏ : ℂ)) • projOpCLM Q H Q) t

/-- Continuity of `Δt ↦ envPropagator ℏ Q H Δt`. -/
theorem continuous_envPropagator (ℏ : ℝ) (Q H : E →L[ℂ] E) :
    Continuous (fun Δt ↦ envPropagator ℏ Q H Δt) := by
  rw [show (fun Δt : ℝ ↦ envPropagator ℏ Q H Δt) = _ from
    funext (envPropagator_eq_exp_real_smul ℏ Q H)]
  exact continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_exp_smul_const ((-(Complex.I / (ℏ : ℂ))) • projOpCLM Q H Q) t).continuousAt

/-- Repaired Duhamel integral solution for `Q (Ψ t)` under `Q (Ψ 0) = 0`. -/
theorem feshbach_Q_duhamel_eq {ℏ : ℝ} (hℏ : ℏ ≠ 0) {H P : E →L[ℂ] E} (hP : P ∘L P = P)
    {Ψ : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hΨ : ∀ s ∈ Set.Icc 0 t, HasDerivAt Ψ ((-(Complex.I / (ℏ : ℂ))) • H (Ψ s)) s)
    (hQ0 : compProjCLM P (Ψ 0) = 0) :
    compProjCLM P (Ψ t) = (1 / (Complex.I * (ℏ : ℂ))) • ∫ τ in (0 : ℝ)..t,
      envPropagator ℏ (compProjCLM P) H (t - τ) (projOpCLM (compProjCLM P) H P (P (Ψ τ))) := by
  let Q := compProjCLM P
  let F : ℝ → E := fun τ ↦ envPropagator ℏ Q H (-τ) (Q (Ψ τ))
  let g : ℝ → E := fun τ ↦
    envPropagator ℏ Q H (-τ) ((1 / (Complex.I * (ℏ : ℂ))) • projOpCLM Q H P (P (Ψ τ)))
  have hF_deriv : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt F (g τ) τ := fun τ hτ ↦ by
    have hd := hasDerivAt_clm_apply_complex (hasDerivAt_envPropagator_neg ℏ Q H τ)
      (hasDerivAt_clm_const_apply Q (hΨ τ ((Set.uIcc_of_le ht).symm ▸ hτ)))
    convert hd using 1; dsimp only [g]
    rw [ContinuousLinearMap.comp_apply, ← map_add]; congr 1
    rw [smul_apply, map_smul, proj_H_decomp hP Q H (Ψ τ), smul_add, inv_I_mul_ofReal hℏ]; module
  have hint : IntervalIntegrable g volume 0 t :=
    (((continuous_envPropagator ℏ Q H).comp continuous_neg).continuousOn.clm_apply
      (((projOpCLM Q H P ∘L P).continuous.comp_continuousOn fun s hs ↦
        (hΨ s hs).continuousAt.continuousWithinAt).const_smul _)).intervalIntegrable_of_Icc ht
  have hftc : ∫ τ in (0 : ℝ)..t, g τ = envPropagator ℏ Q H (-t) (Q (Ψ t)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    dsimp only [F]; rw [show Q (Ψ 0) = 0 from hQ0]; simp
  have hkern : (fun τ ↦ envPropagator ℏ Q H t (g τ)) = fun τ ↦ (1 / (Complex.I * (ℏ : ℂ))) •
      envPropagator ℏ Q H (t - τ) (projOpCLM Q H P (P (Ψ τ))) := by
    ext τ; dsimp only [g]
    rw [map_smul, map_smul, ← ContinuousLinearMap.comp_apply (envPropagator ℏ Q H t),
      ← envPropagator_add, ← sub_eq_add_neg]
  calc Q (Ψ t) = envPropagator ℏ Q H t (envPropagator ℏ Q H (-t) (Q (Ψ t))) := by
        rw [← ContinuousLinearMap.comp_apply, envPropagator_comp_neg, one_apply_eq_self]
    _ = envPropagator ℏ Q H t (∫ τ in (0 : ℝ)..t, g τ) := by rw [hftc]
    _ = ∫ τ in (0 : ℝ)..t, envPropagator ℏ Q H t (g τ) :=
        ((envPropagator ℏ Q H t).intervalIntegral_comp_comm hint).symm
    _ = (1 / (Complex.I * (ℏ : ℂ))) • ∫ τ in (0 : ℝ)..t,
          envPropagator ℏ Q H (t - τ) (projOpCLM Q H P (P (Ψ τ))) := by
        rw [hkern, intervalIntegral.integral_smul]

/-- Repaired non-Markovian Volterra integro-differential equation for `P (Ψ t)`. -/
theorem feshbach_nonMarkovian_evolution_eq {ℏ : ℝ} (hℏ : ℏ ≠ 0) {H P : E →L[ℂ] E}
    (hP : P ∘L P = P) {Ψ : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hΨ : ∀ s ∈ Set.Icc 0 t, HasDerivAt Ψ ((-(Complex.I / (ℏ : ℂ))) • H (Ψ s)) s)
    (hQ0 : compProjCLM P (Ψ 0) = 0) :
    HasDerivAt (fun s ↦ P (Ψ s)) ((1 / (Complex.I * (ℏ : ℂ))) •
      (projOpCLM P H P (P (Ψ t)) + (1 / (Complex.I * (ℏ : ℂ))) • ∫ τ in (0 : ℝ)..t,
        projOpCLM P H (compProjCLM P) (envPropagator ℏ (compProjCLM P) H (t - τ)
          (projOpCLM (compProjCLM P) H P (P (Ψ τ)))))) t := by
  have hc : Complex.I * (ℏ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hℏ)
  have hsplit := (feshbach_split_tdse hℏ hP (by
    simpa [inv_I_mul_ofReal hℏ] using hΨ t ⟨ht, le_rfl⟩)).1
  have hcont_k : ContinuousOn (fun τ ↦ envPropagator ℏ (compProjCLM P) H (t - τ)
      (projOpCLM (compProjCLM P) H P (P (Ψ τ)))) (Set.Icc 0 t) :=
    ((continuous_envPropagator ℏ (compProjCLM P) H).comp
      (continuous_const.sub continuous_id)).continuousOn.clm_apply
      ((projOpCLM (compProjCLM P) H P ∘L P).continuous.comp_continuousOn fun s hs ↦
        (hΨ s hs).continuousAt.continuousWithinAt)
  have hPHQ_int : projOpCLM P H (compProjCLM P) (compProjCLM P (Ψ t)) =
      (1 / (Complex.I * (ℏ : ℂ))) • ∫ τ in (0 : ℝ)..t, projOpCLM P H (compProjCLM P)
        (envPropagator ℏ (compProjCLM P) H (t - τ)
          (projOpCLM (compProjCLM P) H P (P (Ψ τ)))) := by
    rw [feshbach_Q_duhamel_eq hℏ hP ht hΨ hQ0, map_smul,
      (projOpCLM P H (compProjCLM P)).intervalIntegral_comp_comm
        (hcont_k.intervalIntegrable_of_Icc ht)]
  rw [← hPHQ_int, show (fun s ↦ P (Ψ s)) = fun s ↦
    (1 / (Complex.I * (ℏ : ℂ))) • ((Complex.I * (ℏ : ℂ)) • P (Ψ s)) from
    funext fun s ↦ by rw [smul_smul, one_div_mul_cancel hc, one_smul]]
  exact hsplit.const_smul (1 / (Complex.I * (ℏ : ℂ)))

/-- `i ℏ`-scaled form of the repaired non-Markovian Volterra equation for `P (Ψ t)`. -/
theorem feshbach_nonMarkovian_evolution_ihbar_eq {ℏ : ℝ} (hℏ : ℏ ≠ 0) {H P : E →L[ℂ] E}
    (hP : P ∘L P = P) {Ψ : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hΨ : ∀ s ∈ Set.Icc 0 t, HasDerivAt Ψ ((-(Complex.I / (ℏ : ℂ))) • H (Ψ s)) s)
    (hQ0 : compProjCLM P (Ψ 0) = 0) :
    HasDerivAt (fun s ↦ (Complex.I * (ℏ : ℂ)) • P (Ψ s))
      (projOpCLM P H P (P (Ψ t)) + (1 / (Complex.I * (ℏ : ℂ))) • ∫ τ in (0 : ℝ)..t,
        projOpCLM P H (compProjCLM P) (envPropagator ℏ (compProjCLM P) H (t - τ)
          (projOpCLM (compProjCLM P) H P (P (Ψ τ))))) t := by
  have hc : Complex.I * (ℏ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hℏ)
  have hd := (feshbach_nonMarkovian_evolution_eq hℏ hP ht hΨ hQ0).const_smul (Complex.I * (ℏ : ℂ))
  convert hd using 1; rw [smul_smul, mul_one_div_cancel hc, one_smul]

end DuhamelVolterra

end NonMarkovianEvolution

section ErrataCounterexamples

private theorem toEuclideanLin_of_apply (f : Fin 2 → Fin 2 → ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (Matrix.toEuclideanLin (Matrix.of f)).toContinuousLinearMap v i =
      f i 0 * v 0 + f i 1 * v 1 := by
  change (Matrix.toLpLin 2 2 (Matrix.of f) v) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Orthogonal projection onto the first coordinate in `EuclideanSpace ℂ (Fin 2)`. -/
def counterexampleProj : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0)).toContinuousLinearMap

/-- Defining equation for `counterexampleProj`. -/
theorem counterexampleProj_def : counterexampleProj = (Matrix.toEuclideanLin
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (1 : ℂ) else 0)).toContinuousLinearMap := by rfl

/-- Coordinate action of `counterexampleProj`. -/
@[simp] theorem counterexampleProj_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    counterexampleProj v i = if i = 0 then v 0 else 0 := by
  rw [counterexampleProj_def, toEuclideanLin_of_apply]; fin_cases i <;> simp

/-- `counterexampleProj` is idempotent. -/
theorem counterexampleProj_idempotent :
    counterexampleProj ∘L counterexampleProj = counterexampleProj := by
  ext v i; fin_cases i <;> simp

/-- `counterexampleProj` is self-adjoint on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isSelfAdjoint_counterexampleProj : IsSelfAdjoint counterexampleProj := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Pauli-`X` off-diagonal coupling Hamiltonian on `EuclideanSpace ℂ (Fin 2)`. -/
def counterexampleHam : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1)).toContinuousLinearMap

/-- Defining equation for `counterexampleHam`. -/
theorem counterexampleHam_def : counterexampleHam = (Matrix.toEuclideanLin
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1)).toContinuousLinearMap := by rfl

/-- Coordinate action of `counterexampleHam`. -/
@[simp] theorem counterexampleHam_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    counterexampleHam v i = if i = 0 then v 1 else v 0 := by
  rw [counterexampleHam_def, toEuclideanLin_of_apply]; fin_cases i <;> simp

/-- `counterexampleHam` is self-adjoint on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isSelfAdjoint_counterexampleHam : IsSelfAdjoint counterexampleHam := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, Fin.sum_univ_two,
    counterexampleHam_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [add_comm]

/-- Time-dependent Schrödinger solution `Ψ(t) = (cos t, -i sin t)` for `counterexampleHam`
with `ℏ = 1` and initial state `(1, 0)`. -/
def counterexamplePsi (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦
    if i = 0 then (Real.cos t : ℂ) else -Complex.I * (Real.sin t : ℂ)

/-- Defining equation for `counterexamplePsi`. -/
theorem counterexamplePsi_def (t : ℝ) : counterexamplePsi t =
    (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦
      if i = 0 then (Real.cos t : ℂ) else -Complex.I * (Real.sin t : ℂ) := by rfl

/-- Coordinate evaluation of `counterexamplePsi`. -/
@[simp] theorem counterexamplePsi_apply (t : ℝ) (i : Fin 2) :
    counterexamplePsi t i = if i = 0 then (Real.cos t : ℂ) else -Complex.I * (Real.sin t : ℂ) := by
  rfl

/-- Initial environmental component vanishes: `Q (Ψ 0) = 0`. -/
theorem compProjCLM_counterexamplePsi_zero :
    compProjCLM counterexampleProj (counterexamplePsi 0) = 0 := by
  ext i; fin_cases i <;> simp

/-- `counterexamplePsi` solves the time-dependent Schrödinger equation with `ℏ = 1`. -/
theorem hasDerivAt_counterexamplePsi (t : ℝ) :
    HasDerivAt counterexamplePsi
      ((-(Complex.I / ((1 : ℝ) : ℂ))) • counterexampleHam (counterexamplePsi t)) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)).congr_deriv
      (Complex.ofRealCLM.map_neg _)
  have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (Real.sin s : ℂ))
      (-Complex.I * (Real.cos t : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)).const_mul _
  have hpi : HasDerivAt (fun s : ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then (Real.cos s : ℂ) else -Complex.I * (Real.sin s : ℂ))
      (fun i : Fin 2 ↦ if i = 0 then -(Real.sin t : ℂ) else -Complex.I * (Real.cos t : ℂ)) t :=
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa using h0
      · simpa using h1
  have heq : (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun i : Fin 2 ↦
        if i = 0 then -(Real.sin t : ℂ) else -Complex.I * (Real.cos t : ℂ)) =
      (-(Complex.I / ((1 : ℝ) : ℂ))) • counterexampleHam (counterexamplePsi t) := by
    ext i; by_cases hi : i = 0
    · subst hi; change -(Real.sin t : ℂ) = _
      simp only [PiLp.smul_apply, smul_eq_mul, counterexampleHam_apply, counterexamplePsi_apply,
        ↓reduceIte, one_ne_zero, Complex.ofReal_one, div_one]
      rw [← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
    · have hi1 : i = 1 := by omega
      subst hi1; change -Complex.I * (Real.cos t : ℂ) = _
      simp only [PiLp.smul_apply, smul_eq_mul, counterexampleHam_apply, counterexamplePsi_apply,
        one_ne_zero, ↓reduceIte, Complex.ofReal_one, div_one, neg_mul]
  rw [← heq]
  exact (((EuclideanSpace.equiv (Fin 2) ℂ).symm :
    (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t hpi

private theorem integral_cos_zero_pi_div_two :
    ∫ τ in (0 : ℝ)..(Real.pi / 2), (Real.cos τ : ℂ) = 1 := by
  have hr : ∫ τ in (0 : ℝ)..(Real.pi / 2), Real.cos τ = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable 0 (Real.pi / 2))]
    simp [Real.sin_pi_div_two, Real.sin_zero]
  have hc := Complex.ofRealCLM.intervalIntegral_comp_comm
    (Real.continuous_cos.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
  change ∫ τ in (0 : ℝ)..(Real.pi / 2), Complex.ofRealCLM (Real.cos τ) = 1
  rw [hc, hr]; simp

private theorem neg_I_ne_one : -Complex.I ≠ (1 : ℂ) := fun h ↦ by
  simpa using congr_arg Complex.im h

private theorem counterexample_QHQ_zero :
    projOpCLM (compProjCLM counterexampleProj) counterexampleHam
      (compProjCLM counterexampleProj) = 0 := by ext v i; fin_cases i <;> simp

/-- Concrete counterexample refuting the literal printed Duhamel equation for `Q (Ψ t)`. -/
theorem erratum_eq420_witness :
    compProjCLM counterexampleProj (counterexamplePsi (Real.pi / 2)) ≠
      ∫ τ in (0 : ℝ)..(Real.pi / 2), NormedSpace.exp
        (((Complex.I * (((Real.pi / 2 : ℝ) - τ : ℝ) : ℂ) / ((1 : ℝ) : ℂ))) •
          projOpCLM (compProjCLM counterexampleProj) counterexampleHam
            (compProjCLM counterexampleProj))
        (projOpCLM (compProjCLM counterexampleProj) counterexampleHam counterexampleProj
          (counterexampleProj (counterexamplePsi τ))) := by
  have hQHP : ∀ τ : ℝ, projOpCLM (compProjCLM counterexampleProj) counterexampleHam
      counterexampleProj (counterexampleProj (counterexamplePsi τ)) =
      (Real.cos τ : ℂ) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := fun τ ↦ by
    ext i; fin_cases i <;> simp
  intro h; have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
  simp only [counterexample_QHQ_zero, smul_zero, NormedSpace.exp_zero, one_apply_eq_self,
    hQHP] at hcoord
  rw [intervalIntegral.integral_smul_const, integral_cos_zero_pi_div_two, one_smul] at hcoord
  simp only [compProjCLM_apply, PiLp.sub_apply, counterexamplePsi_apply, Fin.isValue, one_ne_zero,
    ↓reduceIte, counterexampleProj_apply, Real.sin_pi_div_two, Complex.ofReal_one, mul_one,
    sub_zero] at hcoord
  exact neg_I_ne_one hcoord

/-- Universal refutation of the literal printed Duhamel equation for `Q (Ψ t)`. -/
theorem erratum_eq420_false :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (ℏ : ℝ), 0 < ℏ → ∀ (H P : E →L[ℂ] E), P ∘L P = P →
        IsSelfAdjoint P → IsSelfAdjoint H → ∀ (Ψ : ℝ → E) (t : ℝ), 0 ≤ t →
          (∀ s ∈ Set.Icc 0 t, HasDerivAt Ψ ((-(Complex.I / (ℏ : ℂ))) • H (Ψ s)) s) →
          compProjCLM P (Ψ 0) = 0 → compProjCLM P (Ψ t) = ∫ τ in (0 : ℝ)..t, NormedSpace.exp
            (((Complex.I * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ))) •
              projOpCLM (compProjCLM P) H (compProjCLM P))
            (projOpCLM (compProjCLM P) H P (P (Ψ τ))) := fun hall ↦
  erratum_eq420_witness (hall (EuclideanSpace ℂ (Fin 2)) 1 one_pos counterexampleHam
    counterexampleProj counterexampleProj_idempotent isSelfAdjoint_counterexampleProj
    isSelfAdjoint_counterexampleHam counterexamplePsi (Real.pi / 2) (by positivity)
    (fun s _ ↦ hasDerivAt_counterexamplePsi s) compProjCLM_counterexamplePsi_zero)

/-- Concrete counterexample refuting the literal printed non-Markovian Volterra equation for
`P (Ψ t)`. -/
theorem erratum_eq430_witness :
    (Complex.I * ((1 : ℝ) : ℂ)) •
        deriv (fun s ↦ counterexampleProj (counterexamplePsi s)) (Real.pi / 2) ≠
      projOpCLM counterexampleProj counterexampleHam counterexampleProj
          (counterexampleProj (counterexamplePsi (Real.pi / 2))) +
        ∫ τ in (0 : ℝ)..(Real.pi / 2), projOpCLM counterexampleProj counterexampleHam
          (compProjCLM counterexampleProj) (NormedSpace.exp
            (((Complex.I * (((Real.pi / 2 : ℝ) - τ : ℝ) : ℂ) / ((1 : ℝ) : ℂ))) •
              projOpCLM (compProjCLM counterexampleProj) counterexampleHam
                (compProjCLM counterexampleProj))
            (projOpCLM (compProjCLM counterexampleProj) counterexampleHam counterexampleProj
              (counterexampleProj (counterexamplePsi τ)))) := by
  have hPHP : projOpCLM counterexampleProj counterexampleHam counterexampleProj
      (counterexampleProj (counterexamplePsi (Real.pi / 2))) = 0 := by ext i; fin_cases i <;> simp
  have hderiv : HasDerivAt (fun s ↦ counterexampleProj (counterexamplePsi s))
      ((-(Complex.I / ((1 : ℝ) : ℂ))) •
        counterexampleProj (counterexampleHam (counterexamplePsi (Real.pi / 2))))
      (Real.pi / 2) := by
    simpa [map_smul] using
      hasDerivAt_clm_const_apply counterexampleProj (hasDerivAt_counterexamplePsi (Real.pi / 2))
  have hPHQ_QHP : ∀ τ : ℝ, projOpCLM counterexampleProj counterexampleHam
      (compProjCLM counterexampleProj) (projOpCLM (compProjCLM counterexampleProj)
        counterexampleHam counterexampleProj (counterexampleProj (counterexamplePsi τ))) =
      (Real.cos τ : ℂ) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := fun τ ↦ by
    ext i; fin_cases i <;> simp
  intro h; have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
  rw [hderiv.deriv, hPHP, zero_add] at hcoord
  simp only [counterexample_QHQ_zero, smul_zero, NormedSpace.exp_zero, one_apply_eq_self,
    hPHQ_QHP] at hcoord
  rw [intervalIntegral.integral_smul_const, integral_cos_zero_pi_div_two, one_smul] at hcoord
  simp only [PiLp.smul_apply, smul_eq_mul, counterexampleProj_apply, Fin.isValue, ↓reduceIte,
    counterexampleHam_apply, counterexamplePsi_apply, one_ne_zero, Real.sin_pi_div_two,
    Complex.ofReal_one, PiLp.single_apply, mul_one, div_one, mul_neg, neg_mul, neg_neg] at hcoord
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul] at hcoord; exact neg_I_ne_one hcoord

/-- Universal refutation of the literal printed non-Markovian Volterra equation for `P (Ψ t)`. -/
theorem erratum_eq430_false :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (ℏ : ℝ), 0 < ℏ → ∀ (H P : E →L[ℂ] E), P ∘L P = P →
        IsSelfAdjoint P → IsSelfAdjoint H → ∀ (Ψ : ℝ → E) (t : ℝ), 0 ≤ t →
          (∀ s ∈ Set.Icc 0 t, HasDerivAt Ψ ((-(Complex.I / (ℏ : ℂ))) • H (Ψ s)) s) →
          compProjCLM P (Ψ 0) = 0 →
          (Complex.I * (ℏ : ℂ)) • deriv (fun s ↦ P (Ψ s)) t =
            projOpCLM P H P (P (Ψ t)) + ∫ τ in (0 : ℝ)..t, projOpCLM P H (compProjCLM P)
              (NormedSpace.exp (((Complex.I * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ))) •
                  projOpCLM (compProjCLM P) H (compProjCLM P))
                (projOpCLM (compProjCLM P) H P (P (Ψ τ)))) := fun hall ↦
  erratum_eq430_witness (hall (EuclideanSpace ℂ (Fin 2)) 1 one_pos counterexampleHam
    counterexampleProj counterexampleProj_idempotent isSelfAdjoint_counterexampleProj
    isSelfAdjoint_counterexampleHam counterexamplePsi (Real.pi / 2) (by positivity)
    (fun s _ ↦ hasDerivAt_counterexamplePsi s) compProjCLM_counterexamplePsi_zero)

/-- Coupling Hamiltonian with nonzero environmental block `QHQ = Q`. -/
def counterexampleHamEnv : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (0 : ℂ) else 1)).toContinuousLinearMap

/-- Defining equation for `counterexampleHamEnv`. -/
theorem counterexampleHamEnv_def : counterexampleHamEnv = (Matrix.toEuclideanLin
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (0 : ℂ) else 1)).toContinuousLinearMap := by rfl

/-- Coordinate action of `counterexampleHamEnv`. -/
@[simp] theorem counterexampleHamEnv_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    counterexampleHamEnv v i = if i = 0 then v 1 else v 0 + v 1 := by
  rw [counterexampleHamEnv_def, toEuclideanLin_of_apply]; fin_cases i <;> simp

/-- `counterexampleHamEnv` is self-adjoint on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isSelfAdjoint_counterexampleHamEnv : IsSelfAdjoint counterexampleHamEnv := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, Fin.sum_univ_two,
    counterexampleHamEnv_apply, Fin.isValue, ↓reduceIte, one_ne_zero, inner_add_left,
    inner_add_right]
  abel

/-- Even with `1 / (i ℏ)` restored, the printed `+i` exponent sign in the environmental
Duhamel propagator cannot hold for all `t ≥ 0`. -/
theorem erratum_eq420_sign_false :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (ℏ : ℝ), 0 < ℏ → ∀ (H P : E →L[ℂ] E), P ∘L P = P →
        IsSelfAdjoint P → IsSelfAdjoint H → ∀ (Ψ : ℝ → E),
          (∀ s : ℝ, HasDerivAt Ψ ((-(Complex.I / (ℏ : ℂ))) • H (Ψ s)) s) →
          compProjCLM P (Ψ 0) = 0 → ∀ t : ℝ, 0 ≤ t →
            compProjCLM P (Ψ t) = (1 / (Complex.I * (ℏ : ℂ))) • ∫ τ in (0 : ℝ)..t,
              NormedSpace.exp (((Complex.I * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ))) •
                projOpCLM (compProjCLM P) H (compProjCLM P))
                (projOpCLM (compProjCLM P) H P (P (Ψ τ))) := by
  intro hall
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let Ψ : ℝ → EuclideanSpace ℂ (Fin 2) :=
    fun t ↦ NormedSpace.exp (t • ((-(Complex.I / ((1 : ℝ) : ℂ))) • counterexampleHamEnv)) e₀
  have hΨ : ∀ s : ℝ,
      HasDerivAt Ψ ((-(Complex.I / ((1 : ℝ) : ℂ))) • counterexampleHamEnv (Ψ s)) s := fun s ↦ by
    simpa [Ψ, ContinuousLinearMap.mul_def] using hasDerivAt_clm_apply_complex
      (hasDerivAt_exp_smul_const' ((-(Complex.I / ((1 : ℝ) : ℂ))) • counterexampleHamEnv) s)
      (hasDerivAt_const s e₀)
  have hQ0 : compProjCLM counterexampleProj (Ψ 0) = 0 := by
    rw [show Ψ 0 = e₀ by simp [Ψ, NormedSpace.exp_zero]]; ext i; fin_cases i <;> simp [e₀]
  have hwrong := hall (EuclideanSpace ℂ (Fin 2)) 1 one_pos counterexampleHamEnv
    counterexampleProj counterexampleProj_idempotent isSelfAdjoint_counterexampleProj
    isSelfAdjoint_counterexampleHamEnv Ψ hΨ hQ0
  let Q := compProjCLM counterexampleProj
  have hQHQ : projOpCLM Q counterexampleHamEnv Q = Q := by ext v i; fin_cases i <;> simp [Q]
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (Complex.I / ((1 : ℝ) : ℂ)) • Q
  let qhp : ℝ → EuclideanSpace ℂ (Fin 2) :=
    fun τ ↦ projOpCLM Q counterexampleHamEnv counterexampleProj (counterexampleProj (Ψ τ))
  let u : ℝ → EuclideanSpace ℂ (Fin 2) :=
    fun t ↦ ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((-τ) • B) (qhp τ)
  have hqhp_cont : Continuous qhp := (projOpCLM Q counterexampleHamEnv counterexampleProj ∘L
    counterexampleProj).continuous.comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hΨ s).continuousAt)
  have hint_fn : Continuous (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • B) (qhp τ)) :=
    ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_const B s).continuousAt).comp continuous_neg).clm_apply hqhp_cont
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (NormedSpace.exp ((-t) • B) (qhp t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hint_fn.intervalIntegrable 0 t)
      (hint_fn.stronglyMeasurableAtFilter _ _) hint_fn.continuousAt
  have hrhs_eq : ∀ t : ℝ, 0 ≤ t →
      Q (Ψ t) = (1 / (Complex.I * ((1 : ℝ) : ℂ))) • (NormedSpace.exp (t • B) (u t)) := by
    intro t ht; rw [hwrong t ht]; congr 1
    rw [(NormedSpace.exp (t • B)).intervalIntegral_comp_comm
      (hint_fn.intervalIntegrable 0 t) |>.symm]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hexp : ((Complex.I * ((t - τ : ℝ) : ℂ) / ((1 : ℝ) : ℂ))) •
          projOpCLM Q counterexampleHamEnv Q = ((t : ℂ) + ((-τ : ℝ) : ℂ)) • B := by
      simp only [B, hQHQ, smul_smul]; congr 1; push_cast; ring
    have hmul : NormedSpace.exp (t • B) (NormedSpace.exp ((-τ) • B) (qhp τ)) =
        (NormedSpace.exp ((t : ℂ) • B) ∘L NormedSpace.exp (((-τ : ℝ) : ℂ) • B)) (qhp τ) := rfl
    rw [hmul, clm_exp_smul_add, ← hexp]
  have hQ_zero_pos : ∀ t : ℝ, 0 < t → Q (Ψ t) = 0 := fun t ht ↦ by
    have hexp_d := hasDerivAt_exp_smul_const B t
    rw [ContinuousLinearMap.mul_def] at hexp_d
    have hLHS_deriv : HasDerivAt (fun s : ℝ ↦ Q (Ψ s)) ((1 / (Complex.I * ((1 : ℝ) : ℂ))) •
        ((NormedSpace.exp (t • B) ∘L B) (u t) +
          NormedSpace.exp (t • B) (NormedSpace.exp ((-t) • B) (qhp t)))) t :=
      ((hasDerivAt_clm_apply_complex hexp_d (hu_deriv t)).const_smul _).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, Ioi_mem_nhds ht,
          fun s hs ↦ hrhs_eq s hs.le⟩)
    have huniq := hLHS_deriv.unique
      ((hasDerivAt_clm_const_apply Q (hΨ t)).congr_deriv (Q.map_smul _ _))
    have hexp_cancel : NormedSpace.exp (t • B) (NormedSpace.exp ((-t) • B) (qhp t)) = qhp t := by
      change (NormedSpace.exp ((t : ℂ) • B) ∘L NormedSpace.exp (((-t : ℝ) : ℂ) • B)) (qhp t) = _
      rw [clm_exp_smul_add]; push_cast; simp [NormedSpace.exp_zero]
    have hB_comm : NormedSpace.exp (t • B) ∘L B = B ∘L NormedSpace.exp (t • B) := by
      simpa [ContinuousLinearMap.mul_def] using
        (hasDerivAt_exp_smul_const B t).unique (hasDerivAt_exp_smul_const' B t)
    rw [hexp_cancel, hB_comm, ContinuousLinearMap.comp_apply, smul_add] at huniq
    have hB_eval : (1 / (Complex.I * ((1 : ℝ) : ℂ))) • B (NormedSpace.exp (t • B) (u t)) =
        (Complex.I / ((1 : ℝ) : ℂ)) • Q (Ψ t) := by
      rw [show B = (Complex.I / ((1 : ℝ) : ℂ)) • Q from rfl, smul_apply, smul_comm, ← map_smul,
        ← hrhs_eq t ht.le, compProjCLM_idem_apply counterexampleProj_idempotent]
    have hQ_decomp : (-(Complex.I / ((1 : ℝ) : ℂ))) • Q (counterexampleHamEnv (Ψ t)) =
        (-(Complex.I / ((1 : ℝ) : ℂ))) • Q (Ψ t) + (1 / (Complex.I * ((1 : ℝ) : ℂ))) • qhp t := by
      rw [proj_H_decomp counterexampleProj_idempotent Q counterexampleHamEnv (Ψ t), hQHQ,
        compProjCLM_idem_apply counterexampleProj_idempotent, smul_add,
        inv_I_mul_ofReal one_ne_zero]; dsimp only [qhp]; rw [add_comm]
    rw [hB_eval, hQ_decomp] at huniq
    have hsub : ((Complex.I / ((1 : ℝ) : ℂ)) - (-(Complex.I / ((1 : ℝ) : ℂ)))) • Q (Ψ t) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact add_right_cancel huniq
    rw [Complex.ofReal_one, div_one, sub_neg_eq_add, ← two_mul] at hsub
    exact (smul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hQHP_zero : ∀ t : ℝ, 0 < t → qhp t = 0 := fun t ht ↦ by
    have hd0 : HasDerivAt (fun s : ℝ ↦ Q (Ψ s)) 0 t :=
      (hasDerivAt_const t (0 : EuclideanSpace ℂ (Fin 2))).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, Ioi_mem_nhds ht, hQ_zero_pos⟩)
    have hΨ_eq : Ψ t = counterexampleProj (Ψ t) := by
      have := proj_add_compProjCLM_apply counterexampleProj (Ψ t)
      rw [hQ_zero_pos t ht, add_zero] at this; exact this.symm
    have h0' : (-(Complex.I / ((1 : ℝ) : ℂ))) • qhp t = 0 := by
      simpa [qhp, projOpCLM_apply, projCLM_idem_apply counterexampleProj_idempotent, ← hΨ_eq] using
        ((hasDerivAt_clm_const_apply Q (hΨ t)).congr_deriv (Q.map_smul _ _)).unique hd0
    exact (smul_eq_zero.mp h0').resolve_left (by simp [Complex.I_ne_zero])
  have hval0 := tendsto_nhds_unique
    (hqhp_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
    (tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioi 0, self_mem_nhdsWithin, fun t ht ↦ (hQHP_zero t ht).symm⟩))
  dsimp only [qhp] at hval0
  rw [show Ψ 0 = e₀ by simp [Ψ, NormedSpace.exp_zero]] at hval0
  have hcoord1 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hval0
  simp [Q, e₀] at hcoord1

end ErrataCounterexamples

end Papers.arxiv_2106_15068

end

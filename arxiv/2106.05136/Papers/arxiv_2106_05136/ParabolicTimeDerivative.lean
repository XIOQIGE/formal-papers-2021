module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_05136.MultivaluedOperators
public import Papers.arxiv_2106_05136.ParabolicGraphSpace

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Reflexivity, Bochner Duality, Constant Extensions, and Maximal Monotonicity of `∂_t`

This module develops the functional-analytic properties of the Bochner–Sobolev evolution spaces
from Section 5 of Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali, and
Anand Srivastav, *Hemivariational Inequalities on Graphs* (`arXiv:2106.05136v1`, `main.tex`,
lines 637–644 and 671–694):

1. **Hilbert reflexivity and Bochner pairing**: reflexivity of `TimeGraphW0 G T` and the isometric
   embedding `timeDualCLM` of `L²(0, T; W₀*)` into `(L²(0, T; W₀))*` (surjective by Riesz
   representation).
2. **Constant-in-time trajectory `tildePhi0`**: `constTimeGraphW0` and `constTimeGraphM0`
   lifting an initial datum `φ₀ : GraphW0 G` to a constant element of `TimeGraphM0 G T`.
3. **Maximal monotonicity of `L = ∂_t`**: the linear time-derivative operator
   `timeDerivDualOp G hT` on `D(L) = {φ ∈ M₀ | φ(0) = 0}` is maximal monotone via Minty's
   criterion, using smooth compactly supported test functions and dense linear-ramp approximations
   of endpoint traces.

## Main declarations

- `Papers.arxiv_2106_05136.timeGraphW0_surjective_inclusionInDoubleDual`,
  `Papers.arxiv_2106_05136.integral_timeGraphW0_norm_sq`,
  `Papers.arxiv_2106_05136.integral_timeGraphW0_norm_mul_le`: Hilbert reflexivity and
  Bochner Cauchy–Schwarz inequalities on `TimeGraphW0 G T`.
- `Papers.arxiv_2106_05136.timeDualCLM`, `Papers.arxiv_2106_05136.timeDualCLM_apply`,
  `Papers.arxiv_2106_05136.norm_timeDualCLM_eq`,
  `Papers.arxiv_2106_05136.exists_timeDualCLM_eq`: isometric duality between
  `Lp (StrongDual ℝ (GraphW0 G)) 2` and `StrongDual ℝ (TimeGraphW0 G T)`.
- `Papers.arxiv_2106_05136.constTimeGraphW0`, `Papers.arxiv_2106_05136.norm_constTimeGraphW0`,
  `Papers.arxiv_2106_05136.constTimeGraphM0`,
  `Papers.arxiv_2106_05136.m0ToContinuousVertexL2_constTimeGraphM0`: constant-in-time initial
  lift $\tilde\phi_0$ (`main.tex`, line 672).
- `Papers.arxiv_2106_05136.timeDerivSubmodule`, `Papers.arxiv_2106_05136.timeDerivLift`,
  `Papers.arxiv_2106_05136.timeDerivDualOp`,
  `Papers.arxiv_2106_05136.norm_timeDeriv_eq_opNorm_timeDerivDualOp`,
  `Papers.arxiv_2106_05136.nonneg_timeDerivDualOp`,
  `Papers.arxiv_2106_05136.isMaximalMonotoneOp_timeDerivDualOp`: maximal monotonicity of
  $\mathsf{L} = \partial_t$ on $D(\mathsf{L})$ (`main.tex`, lines 690–693).

## Source correspondence

- Section 5 (`main.tex`, line 672): `constTimeGraphW0`, `constTimeGraphM0`.
- Section 5 (`main.tex`, lines 690–693): `timeDerivSubmodule`, `timeDerivDualOp`,
  `nonneg_timeDerivDualOp`, `isMaximalMonotoneOp_timeDerivDualOp`.

## Formalization Notes

Formalization notes:

- In `main.tex` lines 690–693, the domain $D(\mathsf{L}) = \{\phi \in \mathcal{M}_0 \mid
  \phi(0) = 0\}$ is viewed as a dense linear subspace of $\mathcal{W}_0$ via
  `timeDerivSubmodule`, with $\mathsf{L}\phi \in \mathcal{W}_0^*$ realized via the Bochner
  duality pairing `timeDerivDualOp`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Distributions

universe u

namespace Papers.arxiv_2106_05136

section ReflexivityAndDuality

variable {V : Type u} {G : WeightedDigraph V} [Fact G.IsLocallyFinite]

/-- Hilbert reflexivity of `TimeGraphW0 G T`. -/
theorem timeGraphW0_surjective_inclusionInDoubleDual (T : ℝ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (TimeGraphW0 G T)) := by
  intro Φ
  let e0 := InnerProductSpace.toDual ℝ (TimeGraphW0 G T)
  let eL : TimeGraphW0 G T →L[ℝ] StrongDual ℝ (TimeGraphW0 G T) :=
    e0.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨e0.symm (Φ.comp eL), ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  change ξ (e0.symm (Φ.comp eL)) = Φ ξ
  have h1 : ξ (e0.symm (Φ.comp eL)) = ⟪e0.symm ξ, e0.symm (Φ.comp eL)⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply.symm
  rw [h1, real_inner_comm]
  have h2 : ⟪e0.symm (Φ.comp eL), e0.symm ξ⟫_ℝ = (Φ.comp eL) (e0.symm ξ) :=
    InnerProductSpace.toDual_symm_apply
  rw [h2, ContinuousLinearMap.comp_apply]
  change Φ (e0 (e0.symm ξ)) = Φ ξ
  rw [e0.apply_symm_apply]

/-- Identity `∫ t in Set.Ioo 0 T, ‖φ t‖ ^ 2 = ‖φ‖ ^ 2` on `TimeGraphW0 G T`. -/
theorem integral_timeGraphW0_norm_sq {T : ℝ} (φ : TimeGraphW0 G T) :
    ∫ t in Set.Ioo 0 T, ‖φ t‖ ^ 2 = ‖φ‖ ^ 2 := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℝ) φ φ
  rw [real_inner_self_eq_norm_sq] at h
  exact (integral_congr_ae (ae_of_all _ fun t ↦ (real_inner_self_eq_norm_sq (φ t)).symm)).trans
    h.symm

/-- Cauchy–Schwarz product bound `∫ t in Set.Ioo 0 T, ‖φ t‖ * ‖ψ t‖ ≤ ‖φ‖ * ‖ψ‖`
on `TimeGraphW0 G T`. -/
theorem integral_timeGraphW0_norm_mul_le {T : ℝ} (φ ψ : TimeGraphW0 G T) :
    ∫ t in Set.Ioo 0 T, ‖φ t‖ * ‖ψ t‖ ≤ ‖φ‖ * ‖ψ‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (Lp.memLp φ).norm (Lp.memLp ψ).norm
  rw [integral_timeGraphW0_norm_sq φ, integral_timeGraphW0_norm_sq ψ, ← mul_pow] at hcs
  exact (abs_le_of_sq_le_sq' hcs (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ))).2

private lemma integrableOn_dualLp_apply {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {T : ℝ} (d : MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T)))
    (ψ : MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T))) :
    IntegrableOn (fun t ↦ d t (ψ t)) (Set.Ioo 0 T) := by
  have hpair : AEStronglyMeasurable (fun t ↦ (d t, ψ t)) (volume.restrict (Set.Ioo 0 T)) :=
    (Lp.aestronglyMeasurable d).prodMk (Lp.aestronglyMeasurable ψ)
  have hmeas : AEStronglyMeasurable (fun t ↦ d t (ψ t)) (volume.restrict (Set.Ioo 0 T)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable hpair
  refine ((Lp.memLp d).norm.integrable_mul (Lp.memLp ψ).norm).mono' hmeas ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact (d t).le_opNorm (ψ t)

private lemma integral_lp_norm_sq {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (u : MeasureTheory.Lp E 2 (volume.restrict (Set.Ioo 0 T))) :
    ∫ t in Set.Ioo 0 T, ‖u t‖ ^ 2 = ‖u‖ ^ 2 := by
  have he := (Lp.memLp u).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [Lp.norm_def, he, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  conv_rhs =>
    rw [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

private lemma abs_integral_dualLp_apply_le {V₀ : Type*} [NormedAddCommGroup V₀]
    [NormedSpace ℝ V₀] {T : ℝ}
    (d : MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T)))
    (ψ : MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T))) :
    |∫ t in Set.Ioo 0 T, d t (ψ t)| ≤ ‖d‖ * ‖ψ‖ := by
  have hnorm_d : ∫ t in Set.Ioo 0 T, ‖d t‖ ^ 2 = ‖d‖ ^ 2 := integral_lp_norm_sq d
  have hnorm_ψ : ∫ t in Set.Ioo 0 T, ‖ψ t‖ ^ 2 = ‖ψ‖ ^ 2 := integral_lp_norm_sq ψ
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (Lp.memLp d).norm (Lp.memLp ψ).norm
  rw [hnorm_d, hnorm_ψ, ← mul_pow] at hcs
  have hmul := (abs_le_of_sq_le_sq' hcs (mul_nonneg (norm_nonneg d) (norm_nonneg ψ))).2
  calc |∫ t in Set.Ioo 0 T, d t (ψ t)|
      ≤ ∫ t in Set.Ioo 0 T, ‖d t (ψ t)‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t ↦ d t (ψ t))
    _ ≤ ∫ t in Set.Ioo 0 T, ‖d t‖ * ‖ψ t‖ := by
        refine integral_mono_ae (integrableOn_dualLp_apply d ψ).norm
          ((Lp.memLp d).norm.integrable_mul (Lp.memLp ψ).norm) (ae_of_all _ fun t ↦ ?_)
        exact (d t).le_opNorm (ψ t)
    _ ≤ ‖d‖ * ‖ψ‖ := hmul

private def timeDualRow {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] (T : ℝ)
    (d : MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T))) :
    StrongDual ℝ (MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T))) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ t in Set.Ioo 0 T, d t (ψ t)
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← MeasureTheory.integral_add (integrableOn_dualLp_apply d ψ₁)
          (integrableOn_dualLp_apply d ψ₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with t ht
        rw [ht, Pi.add_apply, (d t).map_add]
      map_smul' := fun c ψ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c ψ] with t ht
        rw [ht, Pi.smul_apply, (d t).map_smul, smul_eq_mul] }
    ‖d‖
    fun ψ ↦ by rw [Real.norm_eq_abs]; exact abs_integral_dualLp_apply_le d ψ

/-- Canonical continuous linear embedding of `L²(0, T; V₀*)` into `(L²(0, T; V₀))*`. -/
def timeDualCLM (V₀ : Type*) [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] (T : ℝ) :
    MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T)) →L[ℝ]
      StrongDual ℝ (MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T))) :=
  LinearMap.mkContinuous
    { toFun := timeDualRow T
      map_add' := fun d₁ d₂ ↦ ContinuousLinearMap.ext fun ψ ↦ by
        change (∫ t in Set.Ioo 0 T, (d₁ + d₂) t (ψ t)) =
          (∫ t in Set.Ioo 0 T, d₁ t (ψ t)) + ∫ t in Set.Ioo 0 T, d₂ t (ψ t)
        rw [← MeasureTheory.integral_add (integrableOn_dualLp_apply d₁ ψ)
          (integrableOn_dualLp_apply d₂ ψ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add d₁ d₂] with t ht
        rw [ht, Pi.add_apply, add_apply]
      map_smul' := fun c d ↦ ContinuousLinearMap.ext fun ψ ↦ by
        change (∫ t in Set.Ioo 0 T, (c • d) t (ψ t)) =
          c * ∫ t in Set.Ioo 0 T, d t (ψ t)
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c d] with t ht
        rw [ht, Pi.smul_apply, smul_apply, smul_eq_mul] }
    1
    fun d ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg d)
        (fun ψ ↦ by rw [Real.norm_eq_abs]; exact abs_integral_dualLp_apply_le d ψ)

/-- Evaluation formula for `timeDualCLM`. -/
@[simp] theorem timeDualCLM_apply {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (T : ℝ) (d : MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T)))
    (ψ : MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T))) :
    timeDualCLM V₀ T d ψ = ∫ t in Set.Ioo 0 T, d t (ψ t) := by
  unfold timeDualCLM timeDualRow; rfl

private lemma norm_compLp_linearIsometryEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] {μ : Measure ℝ}
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (u : MeasureTheory.Lp H₁ 2 μ) :
    ‖e.toContinuousLinearEquiv.toContinuousLinearMap.compLp u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp u] with t ht
  rw [ht]
  exact e.norm_map (u t)

/-- Exact isometry `‖timeDualCLM (GraphW0 G) T d‖ = ‖d‖` via Riesz representation. -/
theorem norm_timeDualCLM_eq {T : ℝ}
    (d : MeasureTheory.Lp (StrongDual ℝ (GraphW0 G)) 2 (volume.restrict (Set.Ioo 0 T))) :
    ‖timeDualCLM (GraphW0 G) T d‖ = ‖d‖ := by
  let e := InnerProductSpace.toDual ℝ (GraphW0 G)
  let z : TimeGraphW0 G T := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp d
  have hdual : timeDualCLM (GraphW0 G) T d = InnerProductSpace.toDual ℝ (TimeGraphW0 G T) z := by
    ext ψ
    rw [timeDualCLM_apply, InnerProductSpace.toDual_apply_apply,
      MeasureTheory.L2.inner_def (𝕜 := ℝ) z ψ]
    refine integral_congr_ae ?_
    filter_upwards [e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp d]
      with t ht
    rw [ht]
    change d t (ψ t) = ⟪e.symm (d t), ψ t⟫_ℝ
    have heq : d t = e (e.symm (d t)) := (e.apply_symm_apply (d t)).symm
    conv_lhs => rw [heq]
    rfl
  rw [hdual, LinearIsometryEquiv.norm_map, norm_compLp_linearIsometryEquiv e.symm d]

/-- Riesz surjectivity of `timeDualCLM (GraphW0 G) T`: every
`vStar : StrongDual ℝ (TimeGraphW0 G T)` is represented by an element of
`Lp (StrongDual ℝ (GraphW0 G)) 2 (volume.restrict (Set.Ioo 0 T))`. -/
theorem exists_timeDualCLM_eq {T : ℝ} (vStar : StrongDual ℝ (TimeGraphW0 G T)) :
    ∃ d : MeasureTheory.Lp (StrongDual ℝ (GraphW0 G)) 2 (volume.restrict (Set.Ioo 0 T)),
      timeDualCLM (GraphW0 G) T d = vStar := by
  let e := InnerProductSpace.toDual ℝ (GraphW0 G)
  let z : TimeGraphW0 G T := (InnerProductSpace.toDual ℝ (TimeGraphW0 G T)).symm vStar
  refine ⟨e.toContinuousLinearEquiv.toContinuousLinearMap.compLp z,
    ContinuousLinearMap.ext fun ψ ↦ ?_⟩
  rw [timeDualCLM_apply]
  have hinner : vStar ψ = ⟪z, ψ⟫_ℝ := by
    change vStar ψ = ((InnerProductSpace.toDual ℝ (TimeGraphW0 G T)) z) ψ
    rw [(InnerProductSpace.toDual ℝ (TimeGraphW0 G T)).apply_symm_apply]
  rw [hinner, MeasureTheory.L2.inner_def (𝕜 := ℝ) z ψ]
  refine integral_congr_ae ?_
  filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp z] with t ht
  rw [ht]
  rfl

end ReflexivityAndDuality

section ConstantTrajectory

variable {V : Type u} (G : WeightedDigraph V) [Fact G.IsLocallyFinite]

private lemma memLp_const_Ioo {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (c : E) :
    MemLp (fun _ : ℝ ↦ c) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  exact memLp_const c

/-- Constant-in-time trajectory `tildePhi0` in `TimeGraphW0 G T` (`main.tex`, line 672). -/
def constTimeGraphW0 (T : ℝ) (φ₀ : GraphW0 G) : TimeGraphW0 G T :=
  (memLp_const_Ioo T φ₀).toLp (fun _ : ℝ ↦ φ₀)

/-- Pointwise a.e. equality `(constTimeGraphW0 G T φ₀) t = φ₀` on `(0, T)`. -/
theorem constTimeGraphW0_ae (T : ℝ) (φ₀ : GraphW0 G) :
    constTimeGraphW0 G T φ₀ =ᵐ[volume.restrict (Set.Ioo 0 T)] fun _ ↦ φ₀ :=
  (memLp_const_Ioo T φ₀).coeFn_toLp

/-- Norm formula `‖constTimeGraphW0 G T φ₀‖ = Real.sqrt T * ‖φ₀‖` for `0 ≤ T`. -/
theorem norm_constTimeGraphW0 {T : ℝ} (hT : 0 ≤ T) (φ₀ : GraphW0 G) :
    ‖constTimeGraphW0 G T φ₀‖ = Real.sqrt T * ‖φ₀‖ := by
  have hsq : ‖constTimeGraphW0 G T φ₀‖ ^ 2 = T * ‖φ₀‖ ^ 2 := by
    rw [← integral_timeGraphW0_norm_sq]
    have hcongr : (∫ t in Set.Ioo 0 T, ‖constTimeGraphW0 G T φ₀ t‖ ^ 2) =
        ∫ _ in Set.Ioo (0 : ℝ) T, ‖φ₀‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [constTimeGraphW0_ae G T φ₀] with t ht
      rw [ht]
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT, smul_eq_mul]
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hT, Real.sqrt_sq (norm_nonneg φ₀)] at hsqrt
  exact hsqrt

/-- Constant-in-time trajectory `tildePhi0` in `TimeGraphM0 G T` (`main.tex`, line 672). -/
def constTimeGraphM0 {T : ℝ} (_hT : 0 < T) (φ₀ : GraphW0 G) : TimeGraphM0 G T :=
  GelfandEvolution.ofWeakDeriv (constTimeGraphW0 G T φ₀) 0 <| by
    have hc := TauCeti.hasWeakLineDerivOn_const
      (μ := volume) (Ω := ⟨Set.Ioo 0 T, isOpen_Ioo⟩) (v := (1 : ℝ))
      ((w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G φ₀))
    refine (hc.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [constTimeGraphW0_ae G T φ₀] with t ht
      rw [ht]
    · exact (Lp.coeFn_zero (StrongDual ℝ (GraphW0 G)) 2 (volume.restrict (Set.Ioo 0 T))).symm

/-- Value component of `constTimeGraphM0 G hT φ₀`. -/
@[simp] theorem constTimeGraphM0_value {T : ℝ} (hT : 0 < T) (φ₀ : GraphW0 G) :
    (constTimeGraphM0 G hT φ₀).value = constTimeGraphW0 G T φ₀ :=
  GelfandEvolution.value_ofWeakDeriv _ _ _

/-- Time derivative of `constTimeGraphM0 G hT φ₀` vanishes identically. -/
@[simp] theorem constTimeGraphM0_timeDeriv {T : ℝ} (hT : 0 < T) (φ₀ : GraphW0 G) :
    (constTimeGraphM0 G hT φ₀).timeDeriv = 0 :=
  GelfandEvolution.timeDeriv_ofWeakDeriv _ _ _

/-- Continuous time trace of `constTimeGraphM0 G hT φ₀` is identically `w0ToVertexL2 G φ₀`. -/
@[simp] theorem m0ToContinuousVertexL2_constTimeGraphM0 {T : ℝ} (hT : 0 < T) (φ₀ : GraphW0 G)
    (t : Set.Icc 0 T) :
    m0ToContinuousVertexL2 G hT (constTimeGraphM0 G hT φ₀) t = w0ToVertexL2 G φ₀ := by
  have heq : m0ToContinuousVertexL2 G hT (constTimeGraphM0 G hT φ₀) =
      ContinuousMap.const (Set.Icc 0 T) (w0ToVertexL2 G φ₀) := by
    rw [m0ToContinuousVertexL2_eq_iff]
    filter_upwards [constTimeGraphW0_ae G T φ₀] with s hs
    simp only [constTimeGraphM0_value, hs, ContinuousMap.const_apply]
  rw [heq, ContinuousMap.const_apply]

end ConstantTrajectory

section TimeDerivativeOperator

variable {V : Type u} (G : WeightedDigraph V) [Fact G.IsLocallyFinite]

/-- Domain `D(L) = {φ ∈ M₀ | φ(0) = 0}` embedded as a linear subspace of `TimeGraphW0 G T`
(`main.tex`, line 692). -/
def timeDerivSubmodule {T : ℝ} (hT : 0 < T) : Submodule ℝ (TimeGraphW0 G T) where
  carrier := {φ : TimeGraphW0 G T | ∃ u : TimeGraphM0 G T, u.value = φ ∧
    m0ToContinuousVertexL2 G hT u ⟨0, le_rfl, hT.le⟩ = 0}
  zero_mem' := ⟨0, GelfandEvolution.value_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u₁, rfl, h₁⟩ ⟨u₂, rfl, h₂⟩
    exact ⟨u₁ + u₂, GelfandEvolution.value_add u₁ u₂, by simp [h₁, h₂]⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl, h⟩
    exact ⟨c • u, GelfandEvolution.value_smul c u, by simp [h]⟩

/-- Membership criterion for `timeDerivSubmodule G hT`. -/
@[simp] theorem mem_timeDerivSubmodule_iff {T : ℝ} (hT : 0 < T) (φ : TimeGraphW0 G T) :
    φ ∈ timeDerivSubmodule G hT ↔ ∃ u : TimeGraphM0 G T, u.value = φ ∧
      m0ToContinuousVertexL2 G hT u ⟨0, le_rfl, hT.le⟩ = 0 := Iff.rfl

/-- Canonical lift from `u : timeDerivSubmodule G hT` to `TimeGraphM0 G T`. -/
def timeDerivLift {T : ℝ} (hT : 0 < T) (u : timeDerivSubmodule G hT) : TimeGraphM0 G T :=
  Classical.choose u.2

/-- Value identity `(timeDerivLift G hT u).value = (u : TimeGraphW0 G T)`. -/
@[simp] theorem timeDerivLift_value {T : ℝ} (hT : 0 < T) (u : timeDerivSubmodule G hT) :
    (timeDerivLift G hT u).value = (u : TimeGraphW0 G T) :=
  (Classical.choose_spec u.2).1

/-- Initial-value identity `m0ToContinuousVertexL2 G hT (timeDerivLift G hT u) ⟨0, _⟩ = 0`. -/
@[simp] theorem m0ToContinuousVertexL2_timeDerivLift_zero {T : ℝ} (hT : 0 < T)
    (u : timeDerivSubmodule G hT) :
    m0ToContinuousVertexL2 G hT (timeDerivLift G hT u) ⟨0, le_rfl, hT.le⟩ = 0 :=
  (Classical.choose_spec u.2).2

/-- Any `m : TimeGraphM0 G T` with `m.value = (u : TimeGraphW0 G T)` equals `timeDerivLift G hT u`.
-/
theorem timeDerivLift_eq_of_value {T : ℝ} (hT : 0 < T) (u : timeDerivSubmodule G hT)
    {m : TimeGraphM0 G T} (hm : m.value = (u : TimeGraphW0 G T)) :
    timeDerivLift G hT u = m :=
  GelfandEvolution.ext (by rw [timeDerivLift_value, hm])

@[simp] theorem timeDerivLift_zero {T : ℝ} (hT : 0 < T) :
    timeDerivLift G hT (0 : timeDerivSubmodule G hT) = 0 :=
  GelfandEvolution.ext (by simp)

@[simp] theorem timeDerivLift_add {T : ℝ} (hT : 0 < T) (u v : timeDerivSubmodule G hT) :
    timeDerivLift G hT (u + v) = timeDerivLift G hT u + timeDerivLift G hT v :=
  GelfandEvolution.ext (by simp)

@[simp] theorem timeDerivLift_smul {T : ℝ} (hT : 0 < T) (c : ℝ) (u : timeDerivSubmodule G hT) :
    timeDerivLift G hT (c • u) = c • timeDerivLift G hT u :=
  GelfandEvolution.ext (by simp)

/-- Linear time-derivative operator `L : D(L) →ₗ[ℝ] StrongDual ℝ (TimeGraphW0 G T)` (`main.tex`,
line 692). -/
def timeDerivDualOp {T : ℝ} (hT : 0 < T) :
    timeDerivSubmodule G hT →ₗ[ℝ] StrongDual ℝ (TimeGraphW0 G T) where
  toFun u := timeDualCLM (GraphW0 G) T (timeDerivLift G hT u).timeDeriv
  map_add' u v := by simp [map_add]
  map_smul' c u := by simp [map_smul]

/-- Evaluation formula for `timeDerivDualOp G hT u`. -/
@[simp] theorem timeDerivDualOp_apply {T : ℝ} (hT : 0 < T) (u : timeDerivSubmodule G hT)
    (ψ : TimeGraphW0 G T) :
    timeDerivDualOp G hT u ψ = ∫ t in Set.Ioo 0 T, (timeDerivLift G hT u).timeDeriv t (ψ t) := by
  unfold timeDerivDualOp; simp [timeDualCLM_apply]

/-- Interval-integral evaluation formula for `timeDerivDualOp G hT u`. -/
theorem timeDerivDualOp_apply_interval {T : ℝ} (hT : 0 < T) (u : timeDerivSubmodule G hT)
    (ψ : TimeGraphW0 G T) :
    timeDerivDualOp G hT u ψ =
      ∫ t in (0 : ℝ)..T, (timeDerivLift G hT u).timeDeriv t (ψ t) := by
  rw [timeDerivDualOp_apply, intervalIntegral.integral_of_le hT.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Exact isometric equality `‖(timeDerivLift G hT u).timeDeriv‖ = ‖timeDerivDualOp G hT u‖`. -/
theorem norm_timeDeriv_eq_opNorm_timeDerivDualOp {T : ℝ} (hT : 0 < T)
    (u : timeDerivSubmodule G hT) :
    ‖(timeDerivLift G hT u).timeDeriv‖ = ‖timeDerivDualOp G hT u‖ := by
  unfold timeDerivDualOp
  exact (norm_timeDualCLM_eq (timeDerivLift G hT u).timeDeriv).symm

/-- Nonnegativity `0 ≤ timeDerivDualOp G hT u (u : TimeGraphW0 G T)` on `D(L)`. -/
theorem nonneg_timeDerivDualOp {T : ℝ} (hT : 0 < T) (u : timeDerivSubmodule G hT) :
    0 ≤ timeDerivDualOp G hT u (u : TimeGraphW0 G T) := by
  have h1 : timeDerivDualOp G hT u (u : TimeGraphW0 G T) =
      ∫ r in (0 : ℝ)..T, (timeDerivLift G hT u).timeDeriv r ((timeDerivLift G hT u).value r) := by
    rw [timeDerivDualOp_apply_interval, timeDerivLift_value]
  rw [h1, m0_integral_timeDeriv_self_eq G hT (timeDerivLift G hT u),
    m0ToContinuousVertexL2_timeDerivLift_zero, norm_zero, zero_pow two_ne_zero, sub_zero]
  positivity

private lemma memLp_smul_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {f : ℝ → ℝ} (hf : Continuous f) (w : E) :
    MemLp (fun t : ℝ ↦ f t • w) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t ↦ f t • w) (hf.smul continuous_const).continuousOn
  exact (memLp_top_of_bound (hf.smul continuous_const).aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦
      hC t (Ioo_subset_Icc_self ht)))).mono_exponent (by norm_num)

private def smulScalarToTimeGraphM0 {T : ℝ} {f f' : ℝ → ℝ}
    (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t) (w : GraphW0 G) :
    TimeGraphM0 G T :=
  let uVal : TimeGraphW0 G T := (memLp_smul_Ioo hf w).toLp (fun t ↦ f t • w)
  let cDual : StrongDual ℝ (GraphW0 G) := (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G w)
  let uDeriv : MeasureTheory.Lp (StrongDual ℝ (GraphW0 G)) 2 (volume.restrict (Set.Ioo 0 T)) :=
    (memLp_smul_Ioo hf' cDual).toLp (fun t ↦ f' t • cDual)
  GelfandEvolution.ofWeakDeriv uVal uDeriv <| by
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ f t • cDual) (fun t ↦ f' t • cDual) 1 := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        ((hf.smul continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ioo)
        ((hf'.smul continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ioo)
        fun t ht ↦ ?_
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        ((hderiv t ht).smul_const cDual).hasFDerivAt.hasLineDerivAt 1
    refine (hline.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [(memLp_smul_Ioo hf w).coeFn_toLp] with t ht
      rw [ht]
      simp [cDual]
    · exact (memLp_smul_Ioo hf' cDual).coeFn_toLp.symm

private lemma smulScalarToTimeGraphM0_value {T : ℝ} {f f' : ℝ → ℝ}
    (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t) (w : GraphW0 G) :
    (smulScalarToTimeGraphM0 G hf hf' hderiv w).value =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ f t • w := by
  dsimp [smulScalarToTimeGraphM0]
  rw [GelfandEvolution.value_ofWeakDeriv]
  exact (memLp_smul_Ioo hf w).coeFn_toLp

private lemma smulScalarToTimeGraphM0_timeDeriv {T : ℝ} {f f' : ℝ → ℝ}
    (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t) (w : GraphW0 G) :
    (smulScalarToTimeGraphM0 G hf hf' hderiv w).timeDeriv =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ f' t • (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G w) := by
  dsimp [smulScalarToTimeGraphM0]
  rw [GelfandEvolution.timeDeriv_ofWeakDeriv]
  exact (memLp_smul_Ioo hf' _).coeFn_toLp

private lemma m0ToContinuousVertexL2_smulScalar {T : ℝ} (hT : 0 < T) {f f' : ℝ → ℝ}
    (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t) (w : GraphW0 G) (t : Set.Icc 0 T) :
    m0ToContinuousVertexL2 G hT (smulScalarToTimeGraphM0 G hf hf' hderiv w) t =
      f t.1 • w0ToVertexL2 G w := by
  let path : C(Set.Icc 0 T, VertexL2 G) :=
    ⟨fun s ↦ f s.1 • w0ToVertexL2 G w, (hf.comp continuous_subtype_val).smul continuous_const⟩
  have heq : m0ToContinuousVertexL2 G hT (smulScalarToTimeGraphM0 G hf hf' hderiv w) = path := by
    rw [m0ToContinuousVertexL2_eq_iff]
    filter_upwards [smulScalarToTimeGraphM0_value G hf hf' hderiv w,
      ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
    rw [hs, ContinuousLinearMap.map_smul, ContinuousMap.coe_mk,
      Set.projIcc_of_mem hT.le (Ioo_subset_Icc_self hs_mem)]
  rw [heq]
  rfl

private lemma minty_orthog_of_endpoint_zero {T : ℝ} (hT : 0 < T)
    {v : TimeGraphW0 G T} {vStar : StrongDual ℝ (TimeGraphW0 G T)}
    (hminty : ∀ u : timeDerivSubmodule G hT, 0 ≤ (timeDerivDualOp G hT u - vStar) ((u : _) - v))
    (u : timeDerivSubmodule G hT)
    (huT : m0ToContinuousVertexL2 G hT (timeDerivLift G hT u) ⟨T, hT.le, le_rfl⟩ = 0) :
    timeDerivDualOp G hT u v + vStar (u : TimeGraphW0 G T) = 0 := by
  have h1 : timeDerivDualOp G hT u (u : TimeGraphW0 G T) =
      ∫ t in (0 : ℝ)..T, (timeDerivLift G hT u).timeDeriv t ((timeDerivLift G hT u).value t) := by
    rw [timeDerivDualOp_apply_interval, timeDerivLift_value]
  have hLuu : timeDerivDualOp G hT u (u : TimeGraphW0 G T) = 0 := by
    rw [h1, m0_integral_timeDeriv_self_eq G hT (timeDerivLift G hT u),
      m0ToContinuousVertexL2_timeDerivLift_zero, huT]
    simp
  set a₁ : ℝ := timeDerivDualOp G hT u v
  set a₂ : ℝ := vStar (u : TimeGraphW0 G T)
  set b : ℝ := vStar v
  have hlin (c : ℝ) : 0 ≤ -c * (a₁ + a₂) + b := by
    have hc := hminty (c • u)
    have hLsmul : timeDerivDualOp G hT (c • u) = c • timeDerivDualOp G hT u :=
      (timeDerivDualOp G hT).map_smul c u
    have hu_coe : ((c • u : timeDerivSubmodule G hT) : TimeGraphW0 G T) =
        c • (u : TimeGraphW0 G T) := rfl
    have hev1 : timeDerivDualOp G hT (c • u) (c • (u : TimeGraphW0 G T) - v) =
        -(c * a₁) := by
      rw [hLsmul]
      change c * (timeDerivDualOp G hT u) (c • (u : TimeGraphW0 G T) - v) = -(c * a₁)
      rw [(timeDerivDualOp G hT u).map_sub, (timeDerivDualOp G hT u).map_smul, smul_eq_mul, hLuu]
      change c * (c * 0 - a₁) = -(c * a₁)
      ring
    have hev2 : vStar (c • (u : TimeGraphW0 G T) - v) = c * a₂ - b := by
      rw [vStar.map_sub, vStar.map_smul, smul_eq_mul]
    have hc' : 0 ≤ (timeDerivDualOp G hT (c • u)) (c • (u : TimeGraphW0 G T) - v) -
        vStar (c • (u : TimeGraphW0 G T) - v) := by
      rw [sub_apply, hu_coe] at hc
      exact hc
    rw [hev1, hev2] at hc'
    linarith
  by_contra hAne
  have hstep := hlin ((b + 1) / (a₁ + a₂))
  have hmul : -((b + 1) / (a₁ + a₂)) * (a₁ + a₂) = -(b + 1) := by
    field_simp [hAne]
  linarith

private lemma minty_hasWeakLineDerivOn {T : ℝ} (hT : 0 < T)
    {v : TimeGraphW0 G T} {vStar : StrongDual ℝ (TimeGraphW0 G T)}
    {g : MeasureTheory.Lp (StrongDual ℝ (GraphW0 G)) 2 (volume.restrict (Set.Ioo 0 T))}
    (hg_eq : timeDualCLM (GraphW0 G) T g = vStar)
    (hminty : ∀ u : timeDerivSubmodule G hT, 0 ≤ (timeDerivDualOp G hT u - vStar) ((u : _) - v)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G (v t))) g 1 := by
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have hv_loc : LocallyIntegrableOn
      (fun t ↦ (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G (v t))) (Set.Ioo 0 T) volume :=
    IntegrableOn.locallyIntegrableOn
      (((w0ToVertexL2 G).gelfandDual.comp (w0ToVertexL2 G)).comp_memLp v |>.integrable one_le_two)
  have hg_loc : LocallyIntegrableOn g (Set.Ioo 0 T) volume :=
    IntegrableOn.locallyIntegrableOn ((Lp.memLp g).integrable one_le_two)
  rw [TauCeti.hasWeakLineDerivOn_iff hv_loc hg_loc]
  intro φ hφ _hφc hφs
  have hφ_out : ∀ t ∉ Set.Ioo 0 T, (φ t = 0 ∧ lineDeriv ℝ φ t 1 = 0) := by
    intro t ht
    have ht_ns : t ∉ tsupport φ := fun hmem ↦ ht (hφs hmem)
    have hev : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp ht_ns
    refine ⟨hev.eq_of_nhds, ?_⟩
    have hfd : fderiv ℝ φ t = 0 := by rw [hev.fderiv_eq]; simp
    rw [((hφ.differentiable (by simp)) t).lineDeriv_eq_fderiv, hfd, zero_apply]
  have hφ'_cont : Continuous (fun t ↦ lineDeriv ℝ φ t 1) := by
    have heq : (fun t ↦ lineDeriv ℝ φ t 1) = fun t ↦ (fderiv ℝ φ t) 1 := funext fun t ↦
      ((hφ.differentiable (by simp)) t).lineDeriv_eq_fderiv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp (hφ.continuous_fderiv (by simp))
  have hderiv_φ : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (lineDeriv ℝ φ t 1) t := fun t _ ↦ by
    rw [((hφ.differentiable (by simp)) t).lineDeriv_eq_fderiv]
    exact ((hφ.differentiable (by simp)) t).hasFDerivAt.hasDerivAt
  have hint_lhs : Integrable (fun t ↦ lineDeriv ℝ φ t 1 •
      (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G (v t))) volume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'_cont.continuousOn
    have hint_on : IntegrableOn (fun t ↦ lineDeriv ℝ φ t 1 •
        (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G (v t))) (Set.Ioo 0 T) := by
      have hdom := (((w0ToVertexL2 G).gelfandDual.comp (w0ToVertexL2 G)).comp_memLp v |>.integrable
        one_le_two).norm.const_mul C
      refine hdom.mono' ((hφ'_cont.aestronglyMeasurable.restrict).smul
        (((w0ToVertexL2 G).gelfandDual.comp (w0ToVertexL2 G)).comp_memLp v
          |>.aestronglyMeasurable)) (ae_of_all _ fun t ↦ ?_)
      change ‖lineDeriv ℝ φ t 1 • (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G (v t))‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases ht : t ∈ Set.Icc 0 T
      · exact hC t ht
      · have ht_out : t ∉ Set.Ioo 0 T := fun h ↦ ht (Ioo_subset_Icc_self h)
        rw [(hφ_out t ht_out).2, abs_zero]
        exact (abs_nonneg (lineDeriv ℝ φ 0 1)).trans (hC 0 ⟨le_rfl, hT.le⟩)
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioo (0 : ℝ) T)]
    refine hint_on.union ?_
    exact (integrable_zero _ _ _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo.compl fun t ht ↦ by simp [(hφ_out t ht).2])
  have hint_rhs : Integrable (fun t ↦ φ t • g t) volume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hint_on : IntegrableOn (fun t ↦ φ t • g t) (Set.Ioo 0 T) := by
      have hdom := ((Lp.memLp g).integrable one_le_two).norm.const_mul C
      refine hdom.mono' ((hφ.continuous.aestronglyMeasurable.restrict).smul
        (Lp.aestronglyMeasurable g)) (ae_of_all _ fun t ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases ht : t ∈ Set.Icc 0 T
      · exact hC t ht
      · have ht_out : t ∉ Set.Ioo 0 T := fun h ↦ ht (Ioo_subset_Icc_self h)
        rw [(hφ_out t ht_out).1, abs_zero]
        exact (abs_nonneg (φ 0)).trans (hC 0 ⟨le_rfl, hT.le⟩)
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioo (0 : ℝ) T)]
    refine hint_on.union ?_
    exact (integrable_zero _ _ _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo.compl fun t ht ↦ by simp [(hφ_out t ht).1])
  ext w
  rw [ContinuousLinearMap.integral_apply hint_lhs w, neg_apply,
    ContinuousLinearMap.integral_apply hint_rhs w]
  let m : TimeGraphM0 G T := smulScalarToTimeGraphM0 G hφ.continuous hφ'_cont hderiv_φ w
  have hm0 : m0ToContinuousVertexL2 G hT m ⟨0, le_rfl, hT.le⟩ = 0 := by
    rw [m0ToContinuousVertexL2_smulScalar]
    have h0 : (0 : ℝ) ∉ Set.Ioo 0 T := by simp
    rw [(hφ_out 0 h0).1, zero_smul]
  have hu_mem : m.value ∈ timeDerivSubmodule G hT := ⟨m, rfl, hm0⟩
  have hmT : m0ToContinuousVertexL2 G hT (timeDerivLift G hT ⟨m.value, hu_mem⟩) ⟨T, hT.le, le_rfl⟩ =
      0 := by
    rw [timeDerivLift_eq_of_value G hT ⟨m.value, hu_mem⟩ rfl, m0ToContinuousVertexL2_smulScalar]
    have hT_not : T ∉ Set.Ioo 0 T := by simp
    rw [(hφ_out T hT_not).1, zero_smul]
  have hu_eq := minty_orthog_of_endpoint_zero G hT hminty ⟨m.value, hu_mem⟩ hmT
  have hLu_eq : timeDerivDualOp G hT ⟨m.value, hu_mem⟩ v =
      ∫ t in Set.Ioo 0 T, (lineDeriv ℝ φ t 1 •
        (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G (v t))) w := by
    rw [timeDerivDualOp_apply, timeDerivLift_eq_of_value G hT ⟨m.value, hu_mem⟩ rfl]
    refine integral_congr_ae ?_
    filter_upwards [smulScalarToTimeGraphM0_timeDeriv G hφ.continuous hφ'_cont hderiv_φ w]
      with t ht
    rw [ht, smul_apply, smul_apply, ContinuousLinearMap.gelfandDual_apply,
      ContinuousLinearMap.gelfandDual_apply, real_inner_comm]
  have hvStar_eq : vStar m.value = ∫ t in Set.Ioo 0 T, (φ t • g t) w := by
    rw [← hg_eq, timeDualCLM_apply]
    refine integral_congr_ae ?_
    filter_upwards [smulScalarToTimeGraphM0_value G hφ.continuous hφ'_cont hderiv_φ w]
      with t ht
    rw [ht, smul_apply, (g t).map_smul]
  have hi1 : (∫ t, (lineDeriv ℝ φ t 1 •
        (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G (v t))) w) =
      ∫ t in Set.Ioo 0 T, (lineDeriv ℝ φ t 1 •
        (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G (v t))) w := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [(hφ_out t ht).2, zero_smul, zero_apply]
  have hi2 : (∫ t, (φ t • g t) w) = ∫ t in Set.Ioo 0 T, (φ t • g t) w := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [(hφ_out t ht).1, zero_smul, zero_apply]
  rw [hi1, hi2]
  linarith [hu_eq, hLu_eq, hvStar_eq]

private lemma minty_trace_zero {T : ℝ} (hT : 0 < T)
    {v : TimeGraphW0 G T} {vStar : StrongDual ℝ (TimeGraphW0 G T)}
    {g : MeasureTheory.Lp (StrongDual ℝ (GraphW0 G)) 2 (volume.restrict (Set.Ioo 0 T))}
    (hg_eq : timeDualCLM (GraphW0 G) T g = vStar)
    (hminty : ∀ u : timeDerivSubmodule G hT, 0 ≤ (timeDerivDualOp G hT u - vStar) ((u : _) - v))
    (hv_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (w0ToVertexL2 G).gelfandDual (w0ToVertexL2 G (v t))) g 1) :
    m0ToContinuousVertexL2 G hT (GelfandEvolution.ofWeakDeriv v g hv_weak) ⟨0, le_rfl, hT.le⟩ =
      0 := by
  let v₀ : TimeGraphM0 G T := GelfandEvolution.ofWeakDeriv v g hv_weak
  have hv₀_val : v₀.value = v := GelfandEvolution.value_ofWeakDeriv _ _ _
  have hv₀_deriv : v₀.timeDeriv = g := GelfandEvolution.timeDeriv_ofWeakDeriv _ _ _
  have hnorm0 : ‖m0ToContinuousVertexL2 G hT v₀ ⟨0, le_rfl, hT.le⟩‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp
      (denseRange_w0ToVertexL2 G (m0ToContinuousVertexL2 G hT v₀ ⟨T, hT.le, le_rfl⟩))
      (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    let f : ℝ → ℝ := fun t ↦ t / T
    let f' : ℝ → ℝ := fun _ ↦ 1 / T
    have hf : Continuous f := continuous_id.div_const T
    have hf' : Continuous f' := continuous_const
    have hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t := fun t _ ↦ by
      simpa [f, f', one_div] using (hasDerivAt_id t).div_const T
    let m : TimeGraphM0 G T := smulScalarToTimeGraphM0 G hf hf' hderiv w
    have hm0 : m0ToContinuousVertexL2 G hT m ⟨0, le_rfl, hT.le⟩ = 0 := by
      rw [m0ToContinuousVertexL2_smulScalar]
      simp [f]
    have hmT : m0ToContinuousVertexL2 G hT m ⟨T, hT.le, le_rfl⟩ = w0ToVertexL2 G w := by
      rw [m0ToContinuousVertexL2_smulScalar]
      simp [f, div_self hT.ne']
    have hu_mem : m.value ∈ timeDerivSubmodule G hT := ⟨m, rfl, hm0⟩
    have hmono := hminty ⟨m.value, hu_mem⟩
    have heq_sub : (timeDerivDualOp G hT ⟨m.value, hu_mem⟩ - vStar) (m.value - v) =
        (1 / 2 : ℝ) * (‖m0ToContinuousVertexL2 G hT (m - v₀) ⟨T, hT.le, le_rfl⟩‖ ^ 2 -
          ‖m0ToContinuousVertexL2 G hT (m - v₀) ⟨0, le_rfl, hT.le⟩‖ ^ 2) := by
      rw [sub_apply, timeDerivDualOp_apply_interval,
        timeDerivLift_eq_of_value G hT ⟨m.value, hu_mem⟩ rfl, ← hg_eq, timeDualCLM_apply,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
        ← hv₀_deriv, ← hv₀_val, ← GelfandEvolution.value_sub m v₀,
        ← intervalIntegral.integral_sub
          (GelfandEvolution.intervalIntegrable_timeDeriv_value m (m - v₀)
            ⟨0, le_rfl, hT.le⟩ ⟨T, hT.le, le_rfl⟩)
          (GelfandEvolution.intervalIntegrable_timeDeriv_value v₀ (m - v₀)
            ⟨0, le_rfl, hT.le⟩ ⟨T, hT.le, le_rfl⟩),
        intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : (∫ t in Set.Ioo 0 T, (m.timeDeriv t ((m - v₀).value t) -
            v₀.timeDeriv t ((m - v₀).value t))) =
          ∫ t in (0 : ℝ)..T, (m - v₀).timeDeriv t ((m - v₀).value t) := by
        rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub m.timeDeriv v₀.timeDeriv] with t hdt
        have h1 : (m - v₀).timeDeriv t = m.timeDeriv t - v₀.timeDeriv t := by
          rw [GelfandEvolution.timeDeriv_sub, hdt]; rfl
        rw [h1, sub_apply]
      rw [hcongr, m0_integral_timeDeriv_self_eq G hT (m - v₀)]
    rw [heq_sub] at hmono
    have hdiffT : ‖m0ToContinuousVertexL2 G hT (m - v₀) ⟨T, hT.le, le_rfl⟩‖ ^ 2 < ε := by
      rw [(m0ToContinuousVertexL2 G hT).map_sub, ContinuousMap.sub_apply, hmT]
      rw [dist_comm, dist_eq_norm] at hw
      calc ‖w0ToVertexL2 G w - m0ToContinuousVertexL2 G hT v₀ ⟨T, hT.le, le_rfl⟩‖ ^ 2
          < (Real.sqrt ε) ^ 2 :=
            pow_lt_pow_left₀ hw (norm_nonneg _) (by norm_num)
        _ = ε := Real.sq_sqrt hε.le
    have hdiff0 : m0ToContinuousVertexL2 G hT (m - v₀) ⟨0, le_rfl, hT.le⟩ =
        -m0ToContinuousVertexL2 G hT v₀ ⟨0, le_rfl, hT.le⟩ := by
      rw [(m0ToContinuousVertexL2 G hT).map_sub, ContinuousMap.sub_apply, hm0, zero_sub]
    rw [hdiff0, norm_neg] at hmono
    linarith
  exact norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (m0ToContinuousVertexL2 G hT v₀ ⟨0, le_rfl, hT.le⟩)])
    (norm_nonneg _))

/-- Maximal monotonicity of `L = ∂_t` (`timeDerivDualOp G hT`) on `D(L)` (`timeDerivSubmodule G hT`)
(`main.tex`, lines 690–693). -/
theorem isMaximalMonotoneOp_timeDerivDualOp {T : ℝ} (hT : 0 < T) :
    IsMaximalMonotoneOp (linearSubmoduleOp (timeDerivSubmodule G hT) (timeDerivDualOp G hT)) := by
  refine isMaximalMonotoneOp_linearSubmoduleOp_of_minty (nonneg_timeDerivDualOp G hT) ?_
  intro v vStar hminty
  obtain ⟨g, hg_eq⟩ := exists_timeDualCLM_eq (G := G) (T := T) vStar
  have hv_weak := minty_hasWeakLineDerivOn G hT hg_eq hminty
  have hv₀_zero := minty_trace_zero G hT hg_eq hminty hv_weak
  let v₀ : TimeGraphM0 G T := GelfandEvolution.ofWeakDeriv v g hv_weak
  have hv₀_val : v₀.value = v := GelfandEvolution.value_ofWeakDeriv _ _ _
  have hv₀_deriv : v₀.timeDeriv = g := GelfandEvolution.timeDeriv_ofWeakDeriv _ _ _
  refine ⟨⟨v, ⟨v₀, hv₀_val, hv₀_zero⟩⟩, rfl, ?_⟩
  rw [← hg_eq, ← hv₀_deriv]
  ext ψ
  rw [timeDerivDualOp_apply, timeDerivLift_eq_of_value G hT ⟨v, ⟨v₀, hv₀_val, hv₀_zero⟩⟩ hv₀_val,
    timeDualCLM_apply]

/-- Density of `timeDerivSubmodule G hT` (`D(L)`) inside `TimeGraphW0 G T` (`main.tex`, line 693).
-/
theorem dense_timeDerivSubmodule {T : ℝ} (hT : 0 < T) :
    Dense (timeDerivSubmodule G hT : Set (TimeGraphW0 G T)) :=
  dense_of_isMaximalMonotoneOp_linearSubmoduleOp (isMaximalMonotoneOp_timeDerivDualOp G hT)

/-- Closedness of the graph of `timeDerivDualOp G hT` inside
`TimeGraphW0 G T × StrongDual ℝ (TimeGraphW0 G T)` (`main.tex`, line 693). -/
theorem isClosed_opGraph_timeDerivDualOp {T : ℝ} (hT : 0 < T) :
    IsClosed (opGraph (linearSubmoduleOp (timeDerivSubmodule G hT) (timeDerivDualOp G hT))) :=
  isClosed_opGraph_linearSubmoduleOp (isMaximalMonotoneOp_timeDerivDualOp G hT)

end TimeDerivativeOperator

end Papers.arxiv_2106_05136

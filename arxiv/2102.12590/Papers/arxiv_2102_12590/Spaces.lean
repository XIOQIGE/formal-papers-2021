module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2102_12590.Defs
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

/-!
# Canonical Spatial `L²` and Sobolev Spaces on `(0, L)`

This module defines the spatial `L²(0, L)`, `H¹(0, L)`, and `H²(0, L)` function spaces together
with their Dirichlet, Neumann, and zero-spatial-mean subspaces (`L²_*(0, L)`, `H¹_0(0, L)`,
`H¹_*(0, L)`, `H²(0, L) ∩ H¹_0(0, L)`, `H²_*(0, L)`, `H²_*(0, L) ∩ H¹_*(0, L)`) for the
one-dimensional viscoelastic Bresse system (`arXiv:2102.12590v1`, Section 2), built directly on
`Mathlib.MeasureTheory.Function.L2Space` and `TauCeti.Analysis.Sobolev`.

## Main declarations

- `Papers.«arxiv-2102.12590».SpaceL2`, `Papers.«arxiv-2102.12590».MeanZeroL2`
- `Papers.«arxiv-2102.12590».SpaceH1`, `Papers.«arxiv-2102.12590».DirichletH1`,
  `Papers.«arxiv-2102.12590».MeanZeroH1`
- `Papers.«arxiv-2102.12590».SpaceH2`, `Papers.«arxiv-2102.12590».DirichletH2`,
  `Papers.«arxiv-2102.12590».NeumannH2`, `Papers.«arxiv-2102.12590».MeanZeroNeumannH2`
- `Papers.«arxiv-2102.12590».inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1`
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

/-- Open spatial interval `(0, L)` viewed as an element of `TopologicalSpace.Opens ℝ`. -/
abbrev intervalOpens (L : ℝ) : Opens ℝ := ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩

/-- Canonical `L²(0, L)` Hilbert space. -/
abbrev SpaceL2 (L : ℝ) : Type := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))

/-- Spatial integral functional `w ↦ ∫_{x ∈ (0, L)} w(x) dx` on `L²(0, L)`. -/
noncomputable def spatialMeanLinear (L : ℝ) : SpaceL2 L →ₗ[ℝ] ℝ where
  toFun w := ∫ x in Ioo (0 : ℝ) L, (w : ℝ → ℝ) x
  map_add' u v := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have hu : IntegrableOn (u : ℝ → ℝ) (Ioo 0 L) volume := (Lp.memLp u).integrable one_le_two
    have hv : IntegrableOn (v : ℝ → ℝ) (Ioo 0 L) volume := (Lp.memLp v).integrable one_le_two
    rw [integral_congr_ae (Lp.coeFn_add u v)]
    simpa only [Pi.add_apply] using integral_add hu hv
  map_smul' c u := by
    rw [integral_congr_ae (Lp.coeFn_smul c u)]
    simp [Pi.smul_apply, integral_const_mul]

@[simp]
lemma spatialMeanLinear_apply (L : ℝ) (w : SpaceL2 L) :
    spatialMeanLinear L w = ∫ x in Ioo (0 : ℝ) L, (w : ℝ → ℝ) x := by rfl

/-- For `0 ≤ L`, `spatialMeanLinear L w` agrees with the interval integral `∫ x in 0..L, w x`. -/
theorem spatialMeanLinear_eq_intervalIntegral {L : ℝ} (hL : 0 ≤ L) (w : SpaceL2 L) :
    spatialMeanLinear L w = ∫ x in (0 : ℝ)..L, (w : ℝ → ℝ) x := by
  rw [spatialMeanLinear_apply, intervalIntegral.integral_of_le hL, integral_Ioc_eq_integral_Ioo]

/-- Continuity of `spatialMeanLinear L` on `L²(0, L)`. -/
theorem continuous_spatialMeanLinear (L : ℝ) : Continuous (spatialMeanLinear L) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 L
  have hmem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    memLp_const (1 : ℝ)
  let oneL2 : SpaceL2 L := hmem.toLp (fun _ ↦ (1 : ℝ))
  have heq : (spatialMeanLinear L : SpaceL2 L → ℝ) = fun w ↦ ⟪oneL2, w⟫_ℝ := by
    ext w
    rw [L2.inner_def, spatialMeanLinear_apply]
    refine (integral_congr_ae ?_).symm
    filter_upwards [hmem.coeFn_toLp] with x hx
    have hx' : (oneL2 : ℝ → ℝ) x = 1 := hx
    rw [RCLike.inner_apply, RCLike.conj_to_real, hx', mul_one]
  rw [heq]
  exact continuous_const.inner continuous_id

/-- Subspace `L²_*(0, L)` of `L²(0, L)` functions with zero spatial mean (Section 2). -/
noncomputable def MeanZeroL2 (L : ℝ) : Submodule ℝ (SpaceL2 L) :=
  LinearMap.ker (spatialMeanLinear L)

@[simp]
lemma mem_meanZeroL2_iff {L : ℝ} {w : SpaceL2 L} :
    w ∈ MeanZeroL2 L ↔ ∫ x in Ioo (0 : ℝ) L, (w : ℝ → ℝ) x = 0 := by rfl

/-- Closedness of `MeanZeroL2 L` in `L²(0, L)`. -/
theorem isClosed_meanZeroL2 (L : ℝ) : IsClosed (MeanZeroL2 L : Set (SpaceL2 L)) :=
  isClosed_eq (continuous_spatialMeanLinear L) continuous_const

/-- Canonical first-order Sobolev space `H¹(0, L) = W^{1,2}(0, L)`. -/
abbrev SpaceH1 (L : ℝ) : Type := TauCeti.W1p volume (intervalOpens L) 2

/-- Continuous `L²` value map `u ↦ u` from `H¹(0, L)` to `L²(0, L)`. -/
noncomputable def h1ValL (L : ℝ) : SpaceH1 L →L[ℝ] SpaceL2 L :=
  TauCeti.W1p.valueL

/-- Continuous weak spatial derivative map `u ↦ u_x` from `H¹(0, L)` to `L²(0, L)`. -/
noncomputable def h1DerivL (L : ℝ) : SpaceH1 L →L[ℝ] SpaceL2 L :=
  TauCeti.W1p.gradientL

lemma h1ValL_apply (L : ℝ) (u : SpaceH1 L) :
    h1ValL L u = TauCeti.W1p.value u :=
  TauCeti.W1p.valueL_apply u

lemma h1DerivL_apply (L : ℝ) (u : SpaceH1 L) :
    h1DerivL L u = TauCeti.W1p.gradient u :=
  TauCeti.W1p.gradientL_apply u

/-- Zero-trace Dirichlet Sobolev subspace `H¹_0(0, L) = W^{1,2}_0(0, L)`. -/
noncomputable def DirichletH1 (L : ℝ) : Submodule ℝ (SpaceH1 L) :=
  (TauCeti.w1p0Submodule volume (intervalOpens L) 2).toSubmodule

@[simp]
lemma mem_dirichletH1_iff {L : ℝ} {u : SpaceH1 L} :
    u ∈ DirichletH1 L ↔ u ∈ TauCeti.w1p0Submodule volume (intervalOpens L) 2 := by rfl

/-- Closedness of `DirichletH1 L` in `H¹(0, L)`. -/
theorem isClosed_dirichletH1 (L : ℝ) : IsClosed (DirichletH1 L : Set (SpaceH1 L)) :=
  (TauCeti.w1p0Submodule volume (intervalOpens L) 2).isClosed

/-- Endpoint trace characterization `u ∈ H¹_0(0, L) ↔ (u(0), u(L)) = (0, 0)` for `L > 0`. -/
theorem mem_dirichletH1_iff_trace {L : ℝ} (hL : 0 < L) (u : SpaceH1 L) :
    u ∈ DirichletH1 L ↔ TauCeti.W1p.intervalTraceL hL u = 0 :=
  TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL u

/-- Mean-zero Sobolev subspace `H¹_*(0, L) = H¹(0, L) ∩ L²_*(0, L)` (Section 2). -/
noncomputable def MeanZeroH1 (L : ℝ) : Submodule ℝ (SpaceH1 L) :=
  (MeanZeroL2 L).comap (h1ValL L).toLinearMap

@[simp]
lemma mem_meanZeroH1_iff {L : ℝ} {u : SpaceH1 L} :
    u ∈ MeanZeroH1 L ↔ h1ValL L u ∈ MeanZeroL2 L := by rfl

/-- Closedness of `MeanZeroH1 L` in `H¹(0, L)`. -/
theorem isClosed_meanZeroH1 (L : ℝ) : IsClosed (MeanZeroH1 L : Set (SpaceH1 L)) :=
  (isClosed_meanZeroL2 L).preimage (h1ValL L).continuous

/-- Canonical second-order Sobolev space `H²(0, L) = W^{2,2}(0, L)`. -/
abbrev SpaceH2 (L : ℝ) : Type := TauCeti.Wkp volume (intervalOpens L) 2 2

/-- Continuous inclusion `H²(0, L) →L[ℝ] H¹(0, L)`. -/
noncomputable def h2ToH1L (L : ℝ) : SpaceH2 L →L[ℝ] SpaceH1 L :=
  TauCeti.Wkp.firstOrderL 1

lemma h2ToH1L_apply (L : ℝ) (u : SpaceH2 L) :
    h2ToH1L L u = TauCeti.Wkp.firstOrder 1 u :=
  TauCeti.Wkp.firstOrderL_apply 1 u

/-- Continuous `L²` value map `u ↦ u` on `H²(0, L)`. -/
noncomputable def h2ValL (L : ℝ) : SpaceH2 L →L[ℝ] SpaceL2 L :=
  (h1ValL L).comp (h2ToH1L L)

lemma h2ValL_apply (L : ℝ) (u : SpaceH2 L) :
    h2ValL L u = h1ValL L (h2ToH1L L u) := by rfl

/-- Continuous weak second spatial derivative map `u ↦ u_xx` from `H²(0, L)` to `L²(0, L)`. -/
noncomputable def h2Deriv2L (L : ℝ) : SpaceH2 L →L[ℝ] SpaceL2 L :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
    (volume.restrict (intervalOpens L : Set ℝ))).comp (TauCeti.Wkp.iteratedGradientL 1)

lemma h2Deriv2L_def (L : ℝ) (u : SpaceH2 L) :
    h2Deriv2L L u =
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
        (volume.restrict (intervalOpens L : Set ℝ))) (TauCeti.Wkp.iteratedGradient 1 u) := by
  rw [h2Deriv2L, ContinuousLinearMap.comp_apply, TauCeti.Wkp.iteratedGradientL_apply]

private lemma hasWeakFDerivOn_h1Deriv_h2ToH1 (L : ℝ) (u : SpaceH2 L) :
    TauCeti.HasWeakFDerivOn volume (intervalOpens L)
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))
      (fun x ↦ innerSL ℝ (h2Deriv2L L u x)) := by
  have hbase := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  rw [← TauCeti.Wkp.gradient_firstOrder_one u] at hbase
  refine hbase.congr_ae_deriv ?_
  have hcoe : (h2Deriv2L L u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 := by
    have hcomp : h2Deriv2L L u =
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL (2 : ℝ≥0∞)
          (volume.restrict (intervalOpens L : Set ℝ))) (TauCeti.Wkp.iteratedGradient 1 u) := by
      rw [h2Deriv2L, ContinuousLinearMap.comp_apply, TauCeti.Wkp.iteratedGradientL_apply]
    rw [hcomp]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
      (TauCeti.Wkp.iteratedGradient 1 u)
  filter_upwards [hcoe] with x hx
  refine ContinuousLinearMap.ext fun h ↦ ?_
  have hlin : TauCeti.Wkp.iteratedGradient 1 u x h =
      h * TauCeti.Wkp.iteratedGradient 1 u x 1 := by
    simpa using (TauCeti.Wkp.iteratedGradient 1 u x).map_smul h (1 : ℝ)
  rw [hlin, innerSL_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real,
    RCLike.re_to_real, hx, mul_comm]

private noncomputable def h2DerivH1Raw (L : ℝ) (u : SpaceH2 L) : SpaceH1 L :=
  TauCeti.W1p.mk (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))
    (h2Deriv2L L u) (hasWeakFDerivOn_h1Deriv_h2ToH1 L u)

private lemma value_h2DerivH1Raw (L : ℝ) (u : SpaceH2 L) :
    TauCeti.W1p.value (h2DerivH1Raw L u) = TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) :=
  TauCeti.W1p.value_mk _ _ _

private lemma gradient_h2DerivH1Raw (L : ℝ) (u : SpaceH2 L) :
    TauCeti.W1p.gradient (h2DerivH1Raw L u) = h2Deriv2L L u :=
  TauCeti.W1p.gradient_mk _ _ _

/-- Continuous weak first spatial derivative map `u ↦ u_x` from `H²(0, L)` into `H¹(0, L)`. -/
noncomputable def h2DerivH1L (L : ℝ) : SpaceH2 L →L[ℝ] SpaceH1 L :=
  LinearMap.mkContinuous
    { toFun := h2DerivH1Raw L
      map_add' := fun u v ↦ by
        apply TauCeti.W1p.ext_value
        rw [← TauCeti.W1p.valueL_apply (h2DerivH1Raw L u + h2DerivH1Raw L v), map_add,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_h2DerivH1Raw,
          value_h2DerivH1Raw, value_h2DerivH1Raw, ← TauCeti.Wkp.firstOrderL_apply, map_add,
          TauCeti.W1p.gradient_add, TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrderL_apply]
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext_value
        rw [RingHom.id_apply, ← TauCeti.W1p.valueL_apply (c • h2DerivH1Raw L u), map_smul,
          TauCeti.W1p.valueL_apply, value_h2DerivH1Raw, value_h2DerivH1Raw,
          ← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.W1p.gradientL_apply, map_smul, map_smul,
          TauCeti.W1p.gradientL_apply, TauCeti.Wkp.firstOrderL_apply] }
    1
    (fun u ↦ by
      have hsq : ‖h2DerivH1Raw L u‖ ^ 2 ≤ (1 * ‖u‖) ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
          value_h2DerivH1Raw, gradient_h2DerivH1Raw, one_mul,
          TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u]
        have hfo : ‖TauCeti.Wkp.firstOrder 1 u‖ = ‖TauCeti.Wkp.lowerOrder 1 u‖ :=
          congrArg norm (TauCeti.Wkp.firstOrder_one u)
        have h1 : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ ^ 2 ≤
            ‖TauCeti.Wkp.lowerOrder 1 u‖ ^ 2 := by
          rw [← hfo, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
          linarith [sq_nonneg ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u)‖]
        have h2 : ‖h2Deriv2L L u‖ ≤ ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
          let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
          have hev : ‖ev1‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
              simpa [ev1] using A.le_opNorm (1 : ℝ)
          have hcl : ‖ev1.compLpL (2 : ℝ≥0∞) (volume.restrict (intervalOpens L : Set ℝ))‖ ≤ 1 :=
            (ev1.norm_compLpL_le).trans hev
          have hle :=
            (ev1.compLpL (2 : ℝ≥0∞) (volume.restrict (intervalOpens L : Set ℝ))).le_opNorm
              (TauCeti.Wkp.iteratedGradient 1 u)
          have hdef : h2Deriv2L L u =
              (ev1.compLpL (2 : ℝ≥0∞) (volume.restrict (intervalOpens L : Set ℝ)))
                (TauCeti.Wkp.iteratedGradient 1 u) := by
            rw [h2Deriv2L, ContinuousLinearMap.comp_apply, TauCeti.Wkp.iteratedGradientL_apply]
          rw [hdef]
          exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hcl)
        have h2sq : ‖h2Deriv2L L u‖ ^ 2 ≤ ‖TauCeti.Wkp.iteratedGradient 1 u‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [hsq, norm_nonneg (h2DerivH1Raw L u), norm_nonneg u])

lemma h1ValL_h2DerivH1L (L : ℝ) (u : SpaceH2 L) :
    h1ValL L (h2DerivH1L L u) = h1DerivL L (h2ToH1L L u) := by
  rw [h1ValL_apply, h2DerivH1L, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, value_h2DerivH1Raw, h1DerivL_apply, h2ToH1L_apply]

lemma h1DerivL_h2DerivH1L (L : ℝ) (u : SpaceH2 L) :
    h1DerivL L (h2DerivH1L L u) = h2Deriv2L L u := by
  rw [h1DerivL_apply, h2DerivH1L, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, gradient_h2DerivH1Raw]

/-- Subspace `H²(0, L) ∩ H¹_0(0, L)` of `H²` functions with Dirichlet boundary trace. -/
noncomputable def DirichletH2 (L : ℝ) : Submodule ℝ (SpaceH2 L) :=
  (DirichletH1 L).comap (h2ToH1L L).toLinearMap

lemma mem_dirichletH2_iff {L : ℝ} {u : SpaceH2 L} :
    u ∈ DirichletH2 L ↔ h2ToH1L L u ∈ DirichletH1 L := by rfl

/-- Subspace `H²_*(0, L) = {w ∈ H²(0, L) : w_x(0) = w_x(L) = 0}` (Section 2). -/
noncomputable def NeumannH2 (L : ℝ) : Submodule ℝ (SpaceH2 L) :=
  (DirichletH1 L).comap (h2DerivH1L L).toLinearMap

lemma mem_neumannH2_iff {L : ℝ} {u : SpaceH2 L} :
    u ∈ NeumannH2 L ↔ h2DerivH1L L u ∈ DirichletH1 L := by rfl

/-- Endpoint trace characterization `w ∈ H²_*(0, L) ↔ (w_x(0), w_x(L)) = (0, 0)` for `L > 0`. -/
theorem mem_neumannH2_iff_trace {L : ℝ} (hL : 0 < L) (u : SpaceH2 L) :
    u ∈ NeumannH2 L ↔ TauCeti.W1p.intervalTraceL hL (h2DerivH1L L u) = 0 :=
  mem_dirichletH1_iff_trace hL (h2DerivH1L L u)

/-- Subspace `H²_*(0, L) ∩ H¹_*(0, L)` of mean-zero Neumann `H²` functions. -/
noncomputable def MeanZeroNeumannH2 (L : ℝ) : Submodule ℝ (SpaceH2 L) :=
  NeumannH2 L ⊓ (MeanZeroH1 L).comap (h2ToH1L L).toLinearMap

lemma mem_meanZeroNeumannH2_iff {L : ℝ} {u : SpaceH2 L} :
    u ∈ MeanZeroNeumannH2 L ↔ u ∈ NeumannH2 L ∧ h2ToH1L L u ∈ MeanZeroH1 L := by rfl

/-- Closedness of `DirichletH2 L` in `H²(0, L)`. -/
theorem isClosed_dirichletH2 (L : ℝ) : IsClosed (DirichletH2 L : Set (SpaceH2 L)) :=
  (isClosed_dirichletH1 L).preimage (h2ToH1L L).continuous

/-- Closedness of `NeumannH2 L` in `H²(0, L)`. -/
theorem isClosed_neumannH2 (L : ℝ) : IsClosed (NeumannH2 L : Set (SpaceH2 L)) :=
  (isClosed_dirichletH1 L).preimage (h2DerivH1L L).continuous

/-- Closedness of `MeanZeroNeumannH2 L` in `H²(0, L)`. -/
theorem isClosed_meanZeroNeumannH2 (L : ℝ) : IsClosed (MeanZeroNeumannH2 L : Set (SpaceH2 L)) :=
  (isClosed_neumannH2 L).inter ((isClosed_meanZeroH1 L).preimage (h2ToH1L L).continuous)

/-- One-dimensional Sobolev integration by parts against `z ∈ H¹_0(0, L)` (`L > 0`):
`⟪f_x, z⟫_{L²} = -⟪f, z_x⟫_{L²}`. -/
theorem inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 {L : ℝ} (hL : 0 < L)
    (f : SpaceH1 L) {z : SpaceH1 L} (hz : z ∈ DirichletH1 L) :
    ⟪h1DerivL L f, h1ValL L z⟫_ℝ = -⟪h1ValL L f, h1DerivL L z⟫_ℝ := by
  have htr : TauCeti.W1p.intervalTraceL hL z = 0 :=
    (mem_dirichletH1_iff_trace hL z).mp hz
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hL f z
  rw [htr] at hibp
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self, zero_sub] at hibp
  have hlhs : ⟪h1ValL L f, h1DerivL L z⟫_ℝ =
      ∫ t in (0 : ℝ)..L,
        TauCeti.W1p.intervalRepresentativeL hL f (projIcc 0 L hL.le t) *
          TauCeti.W1p.gradient z t := by
    rw [h1ValL_apply, h1DerivL_apply, L2.inner_def, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL f] with t ht
    simp [ht, mul_comm]
  have hrhs : ⟪h1DerivL L f, h1ValL L z⟫_ℝ =
      ∫ t in (0 : ℝ)..L,
        TauCeti.W1p.gradient f t *
          TauCeti.W1p.intervalRepresentativeL hL z (projIcc 0 L hL.le t) := by
    rw [h1DerivL_apply, h1ValL_apply, L2.inner_def, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL z] with t ht
    simp [ht, mul_comm]
  linarith

end Papers.arxiv_2102_12590
end

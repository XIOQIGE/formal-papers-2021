module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Leng, Xiaochuan Tian, Leszek Demkowicz,
   Hector Gomez, John T. Foster, "A Petrov-Galerkin method for nonlocal convection-dominated
   diffusion problems", arXiv:2107.07080v1, https://arxiv.org/abs/2107.07080v1, DOI:
   https://doi.org/10.1016/j.jcp.2021.110919. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalEnergy.Hilbert
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# One-Dimensional Local-Limit Identity and Approximate Optimal Test Norm

This module formalizes the one-dimensional local-limit identity and approximate optimal test space
norm for the constant-velocity ($b \equiv 1$) nonlocal convection-dominated diffusion problem on
$\Omega = (0, 1)$ in `arXiv:2107.07080v1` under standard Lean axioms:

1. **Unit-interval energy space and mean projections (`Ioo01`, `EnergySpace1D`, `l2Mean1D`,
   `omegaMean1D`, `zeroMeanProj1DCLM`, `zeroMeanL2OmegaCLM`)**: `NonlocalPDE.NonlocalEnergySpace`
   on $\Omega = (0, 1)$ with `NonlocalPDE.constDiffKernel1D` and orthogonal mean-zero projections.
2. **Homogeneous Dirichlet inverse and local-limit identity (`dirichletForm1D`, `dirichletInv1D`,
   `localOptIdentity_w1p`, `localOptIdentity`)**: coercive weak Dirichlet form on $H_0^1(0, 1)$,
   Lax–Milgram inverse, and $(v', (-d^2/dx^2)^{-1} v') = \|v - \overline{v}\|_{L^2(0, 1)}^2$.
3. **Energy and approximate optimal test norms (`energyTestNorm1D`, `approxOptTestNorm`,
   `ApproxOptTestSpace`)**: $\|v\|_{\mathrm{eng}, V}$, $\|v\|_{\mathrm{app}, V}$, Hilbert-space
   completeness, continuous linear equivalence with `EnergySpace1D δ`, and non-vacuity witnesses.

## Source correspondence

* `main.tex` (Section 4.1, lines 674–737):
  Lemma 4.1, Equations (37)–(39).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07080

open _root_.MeasureTheory Set TopologicalSpace NonlocalPDE
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Unit Interval Domain, Energy Space, and Mean Projections -/

section DomainAndMean

/-- The open unit interval $\Omega = (0, 1) \subseteq \mathbb{R}$ as `TopologicalSpace.Opens ℝ`. -/
abbrev Ioo01 : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
/-- Measurability witness for `Set.Ioo (0 : ℝ) 1`. -/
scoped instance instFactMeasurableSetIoo01 : Fact (MeasurableSet (Set.Ioo (0 : ℝ) 1)) :=
  ⟨measurableSet_Ioo⟩
/-- Boundedness witness for `Set.Ioo (0 : ℝ) 1`. -/
scoped instance instFactIsBoundedIoo01 : Fact (Bornology.IsBounded (Set.Ioo (0 : ℝ) 1)) :=
  ⟨Metric.isBounded_Ioo 0 1⟩
/-- Normalized diffusive kernel witness for `NonlocalPDE.constDiffKernel1D`. -/
scoped instance instFactIsNonlocalDiffKernelConst1D :
    Fact (NonlocalPDE.IsNonlocalDiffKernel ℝ NonlocalPDE.constDiffKernel1D) :=
  ⟨NonlocalPDE.isNonlocalDiffKernel_constDiffKernel1D⟩

/-- One-dimensional nonlocal energy space $S_\delta(0, 1)$ equipped with the constant diffusive
kernel `NonlocalPDE.constDiffKernel1D` and its canonical energy norm
$\|v\|_{\mathrm{eng}, V} = \|v\|_{S_\delta(0, 1)}$. -/
abbrev EnergySpace1D (δ : ℝ) : Type :=
  NonlocalPDE.NonlocalEnergySpace ℝ (Set.Ioo (0 : ℝ) 1) δ NonlocalPDE.constDiffKernel1D

private lemma isFiniteMeasure_Ioo01 :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private lemma volume_real_Ioo01 : (volume.restrict (Set.Ioo (0 : ℝ) 1)).real Set.univ = 1 := by
  simp [Measure.real]

private lemma integral_Ioc_zero_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ t in (0 : ℝ)..1, f t) = ∫ t in Set.Ioo (0 : ℝ) 1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Average $\overline{v} = \int_0^1 v(x)\,dx$ of a function in $L^2(0, 1)$. -/
def l2Mean1D (v : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, v x

/-- Definitional formula for `l2Mean1D`. -/
theorem l2Mean1D_def (v : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    l2Mean1D v = ∫ x in Set.Ioo (0 : ℝ) 1, v x := by rfl

/-- Evaluation formula for `l2Mean1D`. -/
@[simp, grind =] theorem l2Mean1D_apply (v : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    l2Mean1D v = ∫ x in Set.Ioo (0 : ℝ) 1, v x := by rfl

/-- Average $\overline{v} = \int_0^1 v(x)\,dx$ of a function in $L^2(\widetilde{\Omega}_\delta)$. -/
def omegaMean1D (δ : ℝ)
    (v : Lp ℝ 2 (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ))) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, v x

/-- Definitional formula for `omegaMean1D`. -/
theorem omegaMean1D_def (δ : ℝ)
    (v : Lp ℝ 2 (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ))) :
    omegaMean1D δ v = ∫ x in Set.Ioo (0 : ℝ) 1, v x := by rfl

/-- Evaluation formula for `omegaMean1D`. -/
@[simp, grind =] theorem omegaMean1D_apply (δ : ℝ)
    (v : Lp ℝ 2 (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ))) :
    omegaMean1D δ v = ∫ x in Set.Ioo (0 : ℝ) 1, v x := by rfl

private theorem l2Mean1D_add (u v : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    l2Mean1D (u + v) = l2Mean1D u + l2Mean1D v := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  simp only [l2Mean1D_apply]; rw [integral_congr_ae (Lp.coeFn_add u v)]
  exact integral_add ((Lp.memLp u).integrable one_le_two) ((Lp.memLp v).integrable one_le_two)

private theorem l2Mean1D_smul (c : ℝ) (u : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    l2Mean1D (c • u) = c * l2Mean1D u := by
  simp only [l2Mean1D_apply]; rw [integral_congr_ae (Lp.coeFn_smul c u)]; exact integral_smul c _

/-- Continuous linear functional $f \mapsto \int_0^1 f$ on $L^2(0, 1)$. -/
def l2Mean1DCLM : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := l2Mean1D, map_add' := l2Mean1D_add,
      map_smul' := fun c u ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using l2Mean1D_smul c u }
    1
    (fun f ↦ by
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs, l2Mean1D_apply]
      calc |∫ x in Set.Ioo (0 : ℝ) 1, f x|
          ≤ ∫ x in Set.Ioo (0 : ℝ) 1, ‖f x‖ := abs_integral_le_integral_abs
        _ ≤ (ENNReal.ofReal (1 - 0) ^ (1 - 1 / (2 : ℝ))).toReal * ‖f‖ :=
            (Lp.integral_norm_le_mul_norm f).trans_eq (by simp)
        _ = ‖f‖ := by norm_num)

/-- Evaluation formula for `l2Mean1DCLM`. -/
@[simp, grind =] theorem l2Mean1DCLM_apply (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    l2Mean1DCLM f = l2Mean1D f := by rfl

private theorem norm_sub_const_l2Mean1D_sq (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
    ‖f - Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (l2Mean1D f)‖ ^ 2 +
      ‖Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (l2Mean1D f)‖ ^ 2 = ‖f‖ ^ 2 := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let c : ℝ := l2Mean1D f
  let g : Lp ℝ 2 μ := Lp.const 2 μ c
  have hinner : ⟪f - g, g⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(f - g) x, g x⟫_ℝ) =ᵐ[μ] fun x ↦ (f x - c) * c := by
      filter_upwards [Lp.coeFn_sub f g, Lp.coeFn_const (2 : ℝ≥0∞) μ c] with x hx1 hx2
      simp only [hx1, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
      rw [hx2, Function.const_apply]; ring
    rw [integral_congr_ae hae, integral_mul_const,
      integral_sub ((Lp.memLp f).integrable one_le_two) (integrable_const c),
      integral_const, smul_eq_mul, volume_real_Ioo01, one_mul, ← l2Mean1D_apply]
    ring
  simpa only [sub_add_cancel, sq] using
    (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f - g) g hinner).symm

/-- Orthogonal projection $f \mapsto f - \overline{f}$ in $L^2(0, 1)$. -/
def zeroMeanProj1DCLM :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  ContinuousLinearMap.id ℝ _ -
    l2Mean1DCLM.smulRight (Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ))

private theorem zeroMeanProj1DCLM_eq_sub_const
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
    zeroMeanProj1DCLM f =
      f - Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (l2Mean1D f) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ := isFiniteMeasure_Ioo01
  change f - l2Mean1D f • Lp.const 2 μ (1 : ℝ) = f - Lp.const 2 μ (l2Mean1D f)
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_smul (l2Mean1D f) (Lp.const 2 μ (1 : ℝ)),
    Lp.coeFn_const (2 : ℝ≥0∞) μ (1 : ℝ),
    Lp.coeFn_const (2 : ℝ≥0∞) μ (l2Mean1D f)] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul, Function.const_apply] at h1 h2 h3
  rw [h1, h2, h3, mul_one]

/-- Almost everywhere evaluation of `zeroMeanProj1DCLM`. -/
theorem zeroMeanProj1DCLM_ae (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    zeroMeanProj1DCLM f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun x ↦ f x - l2Mean1D f := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  rw [zeroMeanProj1DCLM_eq_sub_const]
  filter_upwards [Lp.coeFn_sub f (Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (l2Mean1D f)),
    Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Set.Ioo (0 : ℝ) 1)) (l2Mean1D f)] with x h1 h2
  simp only [h1, h2, Pi.sub_apply, Function.const_apply]

/-- Operator norm bound `‖zeroMeanProj1DCLM f‖ ≤ ‖f‖`. -/
theorem norm_zeroMeanProj1DCLM_le (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖zeroMeanProj1DCLM f‖ ≤ ‖f‖ := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  rw [zeroMeanProj1DCLM_eq_sub_const]
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  linarith [norm_sub_const_l2Mean1D_sq f,
    sq_nonneg ‖Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (l2Mean1D f)‖]

/-- Squared norm identity for `zeroMeanProj1DCLM f`. -/
theorem norm_sq_zeroMeanProj1DCLM (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖zeroMeanProj1DCLM f‖ ^ 2 = ∫ x in Set.Ioo (0 : ℝ) 1, (f x - l2Mean1D f) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (zeroMeanProj1DCLM f)]
  refine integral_congr_ae ((zeroMeanProj1DCLM_ae f).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]

/-- Continuous linear map $v \mapsto (v - \overline{v})|_{\Omega} \in L^2(0, 1)$ on
$S_\delta(0, 1)$. -/
def zeroMeanL2OmegaCLM (δ : ℝ) [Fact (0 < δ)] :
    EnergySpace1D δ →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  zeroMeanProj1DCLM.comp (NonlocalPDE.NonlocalEnergySpace.toL2OmegaCLM ℝ (Set.Ioo (0 : ℝ) 1) δ
    NonlocalPDE.constDiffKernel1D)

/-- Definitional formula for `zeroMeanL2OmegaCLM`. -/
theorem zeroMeanL2OmegaCLM_def (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    zeroMeanL2OmegaCLM δ v = zeroMeanProj1DCLM
      (NonlocalPDE.NonlocalEnergySpace.toL2OmegaCLM ℝ (Set.Ioo (0 : ℝ) 1) δ
        NonlocalPDE.constDiffKernel1D v) := by rfl

/-- Agreement of `l2Mean1D` of the restricted element with `omegaMean1D` on $S_\delta(0, 1)$. -/
@[grind =] theorem l2Mean1D_toL2OmegaCLM (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    l2Mean1D (NonlocalPDE.NonlocalEnergySpace.toL2OmegaCLM ℝ (Set.Ioo (0 : ℝ) 1) δ
      NonlocalPDE.constDiffKernel1D v) = omegaMean1D δ v.toLp := by
  simp only [l2Mean1D_apply, omegaMean1D_apply]
  exact integral_congr_ae (NonlocalPDE.NonlocalEnergySpace.toL2OmegaCLM_ae
    (E := ℝ) (Ω := Set.Ioo (0 : ℝ) 1) (δ := δ) (γ := NonlocalPDE.constDiffKernel1D) v)

/-- Almost everywhere formula `(zeroMeanL2OmegaCLM δ v) x = v.toLp x - omegaMean1D δ v.toLp` on
$(0, 1)$. -/
theorem zeroMeanL2OmegaCLM_ae (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    zeroMeanL2OmegaCLM δ v =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ v.toLp x - omegaMean1D δ v.toLp := by
  have hae1 := zeroMeanProj1DCLM_ae (NonlocalPDE.NonlocalEnergySpace.toL2OmegaCLM ℝ
    (Set.Ioo (0 : ℝ) 1) δ NonlocalPDE.constDiffKernel1D v)
  have hae2 := NonlocalPDE.NonlocalEnergySpace.toL2OmegaCLM_ae
    (E := ℝ) (Ω := Set.Ioo (0 : ℝ) 1) (δ := δ) (γ := NonlocalPDE.constDiffKernel1D) v
  rw [l2Mean1D_toL2OmegaCLM] at hae1
  filter_upwards [hae1, hae2] with x h1 h2
  rw [zeroMeanL2OmegaCLM_def, h1, h2]

/-- Squared norm identity `‖zeroMeanL2OmegaCLM δ v‖ ^ 2 = ∫ x in Ioo 0 1, (v x - v̄) ^ 2`. -/
theorem norm_sq_zeroMeanL2OmegaCLM (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    ‖zeroMeanL2OmegaCLM δ v‖ ^ 2 =
      ∫ x in Set.Ioo (0 : ℝ) 1, (v.toLp x - omegaMean1D δ v.toLp) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (zeroMeanL2OmegaCLM δ v)]
  refine integral_congr_ae ((zeroMeanL2OmegaCLM_ae δ v).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]

/-- Poincaré bound on `‖zeroMeanL2OmegaCLM δ v‖`. -/
theorem norm_zeroMeanL2OmegaCLM_le_poincare (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    ‖zeroMeanL2OmegaCLM δ v‖ ≤
      (Real.sqrt (NonlocalPDE.NonlocalEnergySpace.nonlocalPoincareConst ℝ (Set.Ioo (0 : ℝ) 1) δ
        NonlocalPDE.constDiffKernel1D))⁻¹ * ‖v‖ := by
  calc ‖zeroMeanL2OmegaCLM δ v‖
      ≤ ‖NonlocalPDE.NonlocalEnergySpace.toL2OmegaCLM ℝ (Set.Ioo (0 : ℝ) 1) δ
          NonlocalPDE.constDiffKernel1D v‖ := norm_zeroMeanProj1DCLM_le _
    _ = ‖v.toLp‖ := NonlocalPDE.NonlocalEnergySpace.norm_toL2OmegaCLM_apply _ _ _ _ v
    _ ≤ (Real.sqrt (NonlocalPDE.NonlocalEnergySpace.nonlocalPoincareConst ℝ (Set.Ioo (0 : ℝ) 1) δ
          NonlocalPDE.constDiffKernel1D))⁻¹ * ‖v‖ :=
        NonlocalPDE.NonlocalEnergySpace.norm_toLp_le_poincare ℝ _ _ _ v

end DomainAndMean

/-! ### 2. Homogeneous Dirichlet Inverse `(-d²/dx²)⁻¹` and Local-Limit Identity -/

section LocalOpt

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- One-dimensional Poincaré inequality $\|u\|_{L^2(0, 1)} \le \|u'\|_{L^2(0, 1)}$ for
$u \in H_0^1(0, 1)$. -/
theorem norm_value_le_norm_gradient_w1p0 (u : TauCeti.W1p0 volume Ioo01 2) :
    ‖TauCeti.W1p.value u.1‖ ≤ ‖TauCeti.W1p.gradient u.1‖ := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  have hval := TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule u.2
  have hg_int : IntegrableOn (TauCeti.W1p.gradient u.1) (Set.Ioo (0 : ℝ) 1) :=
    (Lp.memLp (TauCeti.W1p.gradient u.1)).integrable one_le_two
  have hl1 : ∫ s in Set.Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient u.1 s‖ ≤
      ‖TauCeti.W1p.gradient u.1‖ := by
    refine (Lp.integral_norm_le_mul_norm (TauCeti.W1p.gradient u.1)).trans_eq ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
    change (volume (Set.Ioo (0 : ℝ) 1) ^ (1 - 1 / (2 : ℝ))).toReal *
      ‖TauCeti.W1p.gradient u.1‖ = _
    rw [Real.volume_Ioo]; norm_num
  have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (TauCeti.W1p.value u.1 t) ^ 2 ≤ ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have habs : |TauCeti.W1p.value u.1 t| ≤ ‖TauCeti.W1p.gradient u.1‖ :=
      calc |TauCeti.W1p.value u.1 t|
          = ‖∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient u.1 s‖ := by
              rw [← Real.norm_eq_abs]; exact congrArg norm ht
        _ ≤ ∫ s in (0 : ℝ)..t, ‖TauCeti.W1p.gradient u.1 s‖ :=
              intervalIntegral.norm_integral_le_integral_norm htI.1.le
        _ ≤ ∫ s in Set.Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient u.1 s‖ := by
              rw [intervalIntegral.integral_of_le htI.1.le]
              exact setIntegral_mono_set hg_int.norm
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Ioc_subset_Ioo_right htI.2).eventuallySubset
        _ ≤ ‖TauCeti.W1p.gradient u.1‖ := hl1
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
  have hsq : ‖TauCeti.W1p.value u.1‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u.1]
    calc ∫ t in Set.Ioo (0 : ℝ) 1, (TauCeti.W1p.value u.1 t) ^ 2
        ≤ ∫ _t in Set.Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient u.1‖ ^ 2 :=
          integral_mono_ae (Lp.memLp (TauCeti.W1p.value u.1)).integrable_sq
            (integrable_const _) hpt
      _ = ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
          rw [integral_const, smul_eq_mul, volume_real_Ioo01, one_mul]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Weak Dirichlet bilinear form $(g, \varphi) \mapsto \int_0^1 g'(x) \varphi'(x)\,dx$ on
$H_0^1(0, 1)$. -/
def dirichletForm1D :
    TauCeti.W1p0 volume Ioo01 2 →L[ℝ] TauCeti.W1p0 volume Ioo01 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun g ↦
        { toFun := fun φ ↦ ⟪TauCeti.W1p.gradientL g.1, TauCeti.W1p.gradientL φ.1⟫_ℝ
          map_add' := fun φ₁ φ₂ ↦ by rw [Submodule.coe_add, map_add, inner_add_right]
          map_smul' := fun c φ ↦ by rw [Submodule.coe_smul, map_smul, inner_smul_right]; rfl }
      map_add' := fun g₁ g₂ ↦ by ext φ; simp [Submodule.coe_add, map_add, inner_add_left]
      map_smul' := fun c g ↦ by ext φ; simp [map_smul, inner_smul_left] }
    1
    (fun g φ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs,
        TauCeti.W1p.gradientL_apply]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (TauCeti.W1p.norm_gradient_le g.1) (TauCeti.W1p.norm_gradient_le φ.1)
          (norm_nonneg _) (norm_nonneg _)))

/-- Evaluation formula for `dirichletForm1D` as an $L^2(0, 1)$ inner product of weak
derivatives. -/
@[grind =] theorem dirichletForm1D_apply (g φ : TauCeti.W1p0 volume Ioo01 2) :
    dirichletForm1D g φ = ⟪TauCeti.W1p.gradient g.1, TauCeti.W1p.gradient φ.1⟫_ℝ := by
  simp only [dirichletForm1D, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    TauCeti.W1p.gradientL_apply]

/-- Integral formula for `dirichletForm1D`. -/
theorem dirichletForm1D_apply_eq_integral (g φ : TauCeti.W1p0 volume Ioo01 2) :
    dirichletForm1D g φ =
      ∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient g.1 t * TauCeti.W1p.gradient φ.1 t := by
  rw [dirichletForm1D_apply, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    simp only [RCLike.inner_apply, conj_trivial, mul_comm])

/-- Coercivity of `dirichletForm1D` on $H_0^1(0, 1)$ with constant $1 / 2$. -/
theorem dirichletForm1D_isCoercive : IsCoercive dirichletForm1D := by
  refine ⟨1 / 2, by norm_num, fun g ↦ ?_⟩
  have hval := pow_le_pow_left₀ (norm_nonneg _) (norm_value_le_norm_gradient_w1p0 g) 2
  have hnorm : ‖g‖ ^ 2 = ‖TauCeti.W1p.value g.1‖ ^ 2 + ‖TauCeti.W1p.gradient g.1‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq g.1
  rw [dirichletForm1D_apply, real_inner_self_eq_norm_sq]
  nlinarith [show ‖g‖ * ‖g‖ = ‖g‖ ^ 2 from (sq ‖g‖).symm]

/-- Weak forcing functional $\varphi \mapsto \langle w, \varphi \rangle_{L^2(0, 1)}$ on
$H_0^1(0, 1)$ associated to $w \in L^2(0, 1)$. -/
def dirichletRHS1D (w : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    StrongDual ℝ (TauCeti.W1p0 volume Ioo01 2) :=
  (innerSL ℝ w).comp TauCeti.W1p0.valueL

/-- Evaluation formula for `dirichletRHS1D`. -/
@[grind =] theorem dirichletRHS1D_apply (w : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (φ : TauCeti.W1p0 volume Ioo01 2) : dirichletRHS1D w φ = ⟪w, TauCeti.W1p0.valueL φ⟫_ℝ := by rfl

/-- Unique Lax–Milgram weak solution $g = (-d^2/dx^2)^{-1} w \in H_0^1(0, 1)$ of
$-g'' = w$ with homogeneous Dirichlet boundary conditions on $(0, 1)$. -/
def dirichletInv1D (w : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    TauCeti.W1p0 volume Ioo01 2 :=
  dirichletForm1D_isCoercive.solutionOfFunctional (dirichletRHS1D w)

/-- Definitional formula for `dirichletInv1D`. -/
theorem dirichletInv1D_def (w : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    dirichletInv1D w = dirichletForm1D_isCoercive.solutionOfFunctional (dirichletRHS1D w) := by rfl

/-- Variational characterization of `dirichletInv1D w`:
$\langle g', \varphi' \rangle_{L^2(0, 1)} = \langle w, \varphi \rangle_{L^2(0, 1)}$ for all
$\varphi \in H_0^1(0, 1)$. -/
@[simp, grind =] theorem dirichletInv1D_spec (w : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (φ : TauCeti.W1p0 volume Ioo01 2) :
    ⟪TauCeti.W1p.gradient (dirichletInv1D w).1, TauCeti.W1p.gradient φ.1⟫_ℝ =
      ⟪w, TauCeti.W1p0.valueL φ⟫_ℝ := by
  rw [dirichletInv1D_def]
  simpa only [dirichletForm1D_apply, dirichletRHS1D_apply] using
    dirichletForm1D_isCoercive.apply_solutionOfFunctional_eq (dirichletRHS1D w) φ

/-- Uniqueness characterization of `dirichletInv1D w`. -/
theorem eq_dirichletInv1D {w : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))}
    {g : TauCeti.W1p0 volume Ioo01 2}
    (hg : ∀ φ : TauCeti.W1p0 volume Ioo01 2,
      ⟪TauCeti.W1p.gradient g.1, TauCeti.W1p.gradient φ.1⟫_ℝ = ⟪w, TauCeti.W1p0.valueL φ⟫_ℝ) :
    g = dirichletInv1D w :=
  dirichletForm1D_isCoercive.eq_solutionOfFunctional fun φ ↦ by
    simpa only [dirichletForm1D_apply, dirichletRHS1D_apply] using hg φ

private lemma memLp_Ioo01_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq_norm
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hf.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma hasWeakFDerivOn_of_hasWeakLineDerivOn_real {u u' : ℝ → ℝ}
    (h : TauCeti.HasWeakLineDerivOn volume Ioo01 u u' 1) :
    TauCeti.HasWeakFDerivOn volume Ioo01 u (fun x ↦ innerSL ℝ (u' x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro c
  have hc : TauCeti.HasWeakLineDerivOn volume Ioo01 u (c • u') c := by
    simpa only [smul_eq_mul, mul_one] using h.smul_direction c
  exact hc.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by simp [smul_eq_mul])

private lemma integral_W1p_mul_gradient_eq_neg_of_w1p0
    (v : TauCeti.W1p volume Ioo01 2) (φ : TauCeti.W1p0 volume Ioo01 2) :
    ∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.value v t * TauCeti.W1p.gradient φ.1 t =
      - ∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient v t * TauCeti.W1p.value φ.1 t := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) zero_lt_one v φ.1
  have htr : TauCeti.W1p.intervalTraceL (p := (2 : ℝ≥0∞)) zero_lt_one φ.1 = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one φ.2
  rw [show (TauCeti.W1p.intervalTraceL (p := (2 : ℝ≥0∞)) zero_lt_one φ.1).1 = 0 by rw [htr]; rfl,
    show (TauCeti.W1p.intervalTraceL (p := (2 : ℝ≥0∞)) zero_lt_one φ.1).2 = 0 by rw [htr]; rfl,
    mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hv_ae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v
  have hφ_ae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one φ.1
  have hL : (∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.value v t * TauCeti.W1p.gradient φ.1 t) =
      ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one v (projIcc 0 1 zero_le_one t) *
          TauCeti.W1p.gradient φ.1 t := by
    rw [integral_Ioc_zero_one_eq]
    exact integral_congr_ae (hv_ae.mono fun t ht ↦ by dsimp only; rw [ht])
  have hR : (∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient v t * TauCeti.W1p.value φ.1 t) =
      ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.gradient v t *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one φ.1 (projIcc 0 1 zero_le_one t) := by
    rw [integral_Ioc_zero_one_eq]
    exact integral_congr_ae (hφ_ae.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [hL, hR, hibp]

/-- General one-dimensional local-limit identity for all $v \in H^1(0, 1)$:
$(v', (-d^2/dx^2)^{-1} v') = \|v - \overline{v}\|_{L^2(0, 1)}^2$. -/
theorem localOptIdentity_w1p (v : TauCeti.W1p volume Ioo01 2) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient v t *
          TauCeti.W1p.value (dirichletInv1D (TauCeti.W1p.gradient v)).1 t) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (TauCeti.W1p.value v t - l2Mean1D (TauCeti.W1p.value v)) ^ 2 := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  let m : ℝ := l2Mean1D (TauCeti.W1p.value v)
  let u' : ℝ → ℝ := fun t ↦ m - TauCeti.W1p.value v t
  let h₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u' s
  have hv_int : IntegrableOn (TauCeti.W1p.value v) (Set.Ioo (0 : ℝ) 1) :=
    (Lp.memLp (TauCeti.W1p.value v)).integrable one_le_two
  have hu'_int : IntegrableOn u' (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_const measure_Ioo_lt_top.ne).sub hv_int
  have hu'_lp : MemLp u' 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_const m).sub (Lp.memLp (TauCeti.W1p.value v))
  have hh₀_lp : MemLp h₀ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_Ioo01_of_continuousOn
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hu'_int
        (left_mem_Icc.2 zero_le_one))
  have hwf : TauCeti.HasWeakFDerivOn volume Ioo01 h₀ (fun x ↦ innerSL ℝ (u' x)) :=
    hasWeakFDerivOn_of_hasWeakLineDerivOn_real
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hu'_int)
  have hwf_lp : TauCeti.HasWeakFDerivOn volume Ioo01 (hh₀_lp.toLp h₀ : ℝ → ℝ)
      (fun x ↦ innerSL ℝ ((hu'_lp.toLp u' : ℝ → ℝ) x)) :=
    (hwf.congr_ae hh₀_lp.coeFn_toLp.symm).congr_ae_deriv
      (hu'_lp.coeFn_toLp.symm.mono fun _ hx ↦ by dsimp only; rw [hx])
  let g : TauCeti.W1p volume Ioo01 2 := TauCeti.W1p.mk (hh₀_lp.toLp h₀) (hu'_lp.toLp u') hwf_lp
  have hg_val : TauCeti.W1p.value g =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] h₀ := by
    dsimp only [g]; rw [TauCeti.W1p.value_mk]; exact hh₀_lp.coeFn_toLp
  have hg_grad : TauCeti.W1p.gradient g =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] u' := by
    dsimp only [g]; rw [TauCeti.W1p.gradient_mk]; exact hu'_lp.coeFn_toLp
  have hu'_zero : ∫ s in Set.Ioo (0 : ℝ) 1, u' s = 0 := by
    dsimp only [u']
    rw [integral_sub (integrableOn_const measure_Ioo_lt_top.ne) hv_int,
      integral_const, smul_eq_mul, volume_real_Ioo01, one_mul, ← l2Mean1D_apply, sub_self]
  have hg_zero_mean : ∫ s in (0 : ℝ)..1, TauCeti.W1p.gradient g s = 0 := by
    rw [integral_Ioc_zero_one_eq, integral_congr_ae hg_grad, hu'_zero]
  have hg_prim : TauCeti.W1p.value g =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ ∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient g s := by
    filter_upwards [hg_val, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht]; dsimp only [h₀]
    rw [intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le]
    exact integral_congr_ae (Filter.EventuallyEq.symm
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioo_right htI.2) hg_grad))
  let g₀ : TauCeti.W1p0 volume Ioo01 2 :=
    ⟨g, (TauCeti.W1p.mem_w1p0Submodule_Ioo_iff (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
      zero_lt_one g).2 ⟨hg_prim, hg_zero_mean⟩⟩
  have hg_eq : g₀ = dirichletInv1D (TauCeti.W1p.gradient v) := by
    refine eq_dirichletInv1D fun φ ↦ ?_
    rw [L2.inner_def, L2.inner_def]
    change (∫ t in Set.Ioo (0 : ℝ) 1,
        ⟪TauCeti.W1p.gradient g t, TauCeti.W1p.gradient φ.1 t⟫_ℝ) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ⟪TauCeti.W1p.gradient v t, TauCeti.W1p0.valueL φ t⟫_ℝ
    have hL : (∫ t in Set.Ioo (0 : ℝ) 1,
        ⟪TauCeti.W1p.gradient g t, TauCeti.W1p.gradient φ.1 t⟫_ℝ) =
        ∫ t in Set.Ioo (0 : ℝ) 1, u' t * TauCeti.W1p.gradient φ.1 t :=
      integral_congr_ae (hg_grad.mono fun t ht ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; rw [ht, mul_comm])
    have hφ_int : IntegrableOn (TauCeti.W1p.gradient φ.1) (Set.Ioo (0 : ℝ) 1) :=
      (Lp.memLp (TauCeti.W1p.gradient φ.1)).integrable one_le_two
    have hmφ : Integrable (fun t ↦ m * TauCeti.W1p.gradient φ.1 t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hφ_int.const_mul m
    have hvφ : Integrable (fun t ↦ TauCeti.W1p.value v t * TauCeti.W1p.gradient φ.1 t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (Lp.memLp (TauCeti.W1p.value v)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient φ.1))
    have hφ_zero : ∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient φ.1 t = 0 := by
      rw [← integral_Ioc_zero_one_eq]
      exact TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule zero_le_one φ.2
    have hR : (∫ t in Set.Ioo (0 : ℝ) 1,
        ⟪TauCeti.W1p.gradient v t, TauCeti.W1p0.valueL φ t⟫_ℝ) =
        ∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient v t * TauCeti.W1p.value φ.1 t :=
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        simp only [RCLike.inner_apply, conj_trivial, TauCeti.W1p0.valueL_apply, mul_comm])
    rw [hL, show (fun t ↦ u' t * TauCeti.W1p.gradient φ.1 t) =
        fun t ↦ m * TauCeti.W1p.gradient φ.1 t -
          TauCeti.W1p.value v t * TauCeti.W1p.gradient φ.1 t from
        funext fun _ ↦ by dsimp [u']; ring,
      integral_sub hmφ hvφ, integral_const_mul, hφ_zero, mul_zero, zero_sub,
      integral_W1p_mul_gradient_eq_neg_of_w1p0 v φ, neg_neg, hR]
  rw [← hg_eq]
  have hLHS : (∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient v t * TauCeti.W1p.value g t) =
      ∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.value v t * (TauCeti.W1p.value v t - m) := by
    rw [(neg_eq_iff_eq_neg.mpr (integral_W1p_mul_gradient_eq_neg_of_w1p0 v g₀)).symm,
      ← integral_neg]
    exact integral_congr_ae (hg_grad.mono fun t ht ↦ by dsimp only; rw [ht]; dsimp [u']; ring)
  have hvu' : Integrable (fun t ↦ TauCeti.W1p.value v t * (TauCeti.W1p.value v t - m))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hprod := (Lp.memLp (TauCeti.W1p.value v)).integrable_mul hu'_lp
    exact hprod.neg.congr (Filter.Eventually.of_forall fun t ↦ by dsimp [u']; ring)
  rw [hLHS, show (fun t ↦ (TauCeti.W1p.value v t - m) ^ 2) =
      fun t ↦ TauCeti.W1p.value v t * (TauCeti.W1p.value v t - m) + m * u' t from
      funext fun _ ↦ by dsimp [u']; ring,
    integral_add hvu' (hu'_int.const_mul m), integral_const_mul, hu'_zero, mul_zero, add_zero]

/-- One-dimensional local-limit identity for $v \in H_0^1(0, 1)$:
$(v', (-d^2/dx^2)^{-1} v') = \|v - \overline{v}\|_{L^2(0, 1)}^2$. -/
theorem localOptIdentity (v : TauCeti.W1p0 volume Ioo01 2) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient v.1 t *
          TauCeti.W1p.value (dirichletInv1D (TauCeti.W1p.gradient v.1)).1 t) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (TauCeti.W1p.value v.1 t - l2Mean1D (TauCeti.W1p.value v.1)) ^ 2 :=
  localOptIdentity_w1p v.1

/-- Inner-product form of `localOptIdentity` for $v \in H_0^1(0, 1)$. -/
theorem localOptIdentity_inner (v : TauCeti.W1p0 volume Ioo01 2) :
    ⟪TauCeti.W1p.gradient v.1,
        TauCeti.W1p0.valueL (dirichletInv1D (TauCeti.W1p.gradient v.1))⟫_ℝ =
      ‖zeroMeanProj1DCLM (TauCeti.W1p.value v.1)‖ ^ 2 := by
  rw [L2.inner_def, norm_sq_zeroMeanProj1DCLM, ← localOptIdentity v]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    simp only [RCLike.inner_apply, conj_trivial, TauCeti.W1p0.valueL_apply, mul_comm])

end LocalOpt

/-! ### 3. Energy Test Norm, Approximate Optimal Test Norm, and Hilbert Space -/

section ApproxOptNorm

/-- One-dimensional energy test norm $\|v\|_{\mathrm{eng}, V} = \|v\|_{S_\delta(0, 1)}$ on
`EnergySpace1D δ`. -/
def energyTestNorm1D (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) : ℝ := ‖v‖

/-- Definitional formula for `energyTestNorm1D`. -/
theorem energyTestNorm1D_def (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    energyTestNorm1D δ v = ‖v‖ := by rfl

/-- Evaluation formula for `energyTestNorm1D`. -/
@[simp, grind =]
theorem energyTestNorm1D_apply (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    energyTestNorm1D δ v = ‖v‖ := by rfl

/-- Nonnegativity of `energyTestNorm1D`. -/
theorem energyTestNorm1D_nonneg (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    0 ≤ energyTestNorm1D δ v := by rw [energyTestNorm1D_apply]; exact norm_nonneg v

/-- Squared energy test norm formula in terms of `NonlocalPDE.nonlocalEnergyForm`. -/
theorem energyTestNorm1D_sq_eq_nonlocalEnergyForm (δ : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    energyTestNorm1D δ v ^ 2 = NonlocalPDE.nonlocalEnergyForm v v := by
  rw [energyTestNorm1D_apply, NonlocalPDE.NonlocalEnergySpace.norm_sq_eq_nonlocalEnergyForm]

/-- One-dimensional approximate optimal test norm:
$\|v\|_{\mathrm{app}, V} = (\varepsilon^2 \|v\|_{S_\delta(0, 1)}^2 +
\|v - \overline{v}\|_{L^2(0, 1)}^2)^{1/2}$. -/
def approxOptTestNorm (δ ε : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) : ℝ :=
  Real.sqrt (ε ^ 2 * ‖v‖ ^ 2 + ‖zeroMeanL2OmegaCLM δ v‖ ^ 2)

/-- Definitional formula for `approxOptTestNorm`. -/
theorem approxOptTestNorm_def (δ ε : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    approxOptTestNorm δ ε v = Real.sqrt (ε ^ 2 * ‖v‖ ^ 2 + ‖zeroMeanL2OmegaCLM δ v‖ ^ 2) := by rfl

/-- Evaluation formula for `approxOptTestNorm`. -/
@[simp, grind =]
theorem approxOptTestNorm_apply (δ ε : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    approxOptTestNorm δ ε v = Real.sqrt (ε ^ 2 * ‖v‖ ^ 2 + ‖zeroMeanL2OmegaCLM δ v‖ ^ 2) := by rfl

/-- Nonnegativity of `approxOptTestNorm`. -/
theorem approxOptTestNorm_nonneg (δ ε : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    0 ≤ approxOptTestNorm δ ε v := by rw [approxOptTestNorm_apply]; exact Real.sqrt_nonneg _

/-- Squared approximate optimal test norm formula. -/
theorem approxOptTestNorm_sq (δ ε : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    approxOptTestNorm δ ε v ^ 2 = ε ^ 2 * ‖v‖ ^ 2 + ‖zeroMeanL2OmegaCLM δ v‖ ^ 2 := by
  rw [approxOptTestNorm_apply]
  exact Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

/-- Explicit integral formula for `approxOptTestNorm δ ε v ^ 2`. -/
theorem approxOptTestNorm_sq_eq_integral (δ ε : ℝ) [Fact (0 < δ)] (v : EnergySpace1D δ) :
    approxOptTestNorm δ ε v ^ 2 = ε ^ 2 * NonlocalPDE.nonlocalEnergyForm v v +
      ∫ x in Set.Ioo (0 : ℝ) 1, (v.toLp x - omegaMean1D δ v.toLp) ^ 2 := by
  rw [approxOptTestNorm_sq, NonlocalPDE.NonlocalEnergySpace.norm_sq_eq_nonlocalEnergyForm,
    norm_sq_zeroMeanL2OmegaCLM]

/-- Complete Hilbert space carrier equipping $S_\delta(0, 1)$ with the approximate optimal test
inner product $\varepsilon^2 (u, v)_{S_\delta(0, 1)} + (u - \overline{u}, v - \overline{v})$. -/
@[ext]
structure ApproxOptTestSpace (δ ε : ℝ) [Fact (0 < δ)] where of ::
  /-- Underlying element of the nonlocal energy space $S_\delta(0, 1)$. -/
  val : EnergySpace1D δ

namespace ApproxOptTestSpace

variable (δ ε : ℝ) [Fact (0 < δ)]

/-- Injectivity of `ApproxOptTestSpace.val`. -/
theorem val_injective : Function.Injective (ApproxOptTestSpace.val (δ := δ) (ε := ε))
  | ⟨_⟩, ⟨_⟩, h => congrArg of h

/-- Rebuilding an element of `ApproxOptTestSpace` from `x.val` recovers `x`. -/
@[simp, grind =] theorem of_val (x : ApproxOptTestSpace δ ε) : of x.val = x := by rfl

/-- Zero element of `ApproxOptTestSpace δ ε`. -/
instance instZero : Zero (ApproxOptTestSpace δ ε) := ⟨⟨0⟩⟩
/-- Addition on `ApproxOptTestSpace δ ε`. -/
instance instAdd : Add (ApproxOptTestSpace δ ε) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Subtraction on `ApproxOptTestSpace δ ε`. -/
instance instSub : Sub (ApproxOptTestSpace δ ε) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Negation on `ApproxOptTestSpace δ ε`. -/
instance instNeg : Neg (ApproxOptTestSpace δ ε) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Real scalar multiplication on `ApproxOptTestSpace δ ε`. -/
instance instSMul : SMul ℝ (ApproxOptTestSpace δ ε) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

/-- Underlying value of `0 : ApproxOptTestSpace δ ε`. -/
@[simp, grind =] theorem val_zero : (0 : ApproxOptTestSpace δ ε).val = 0 := by rfl
/-- Underlying value of `x + y` in `ApproxOptTestSpace δ ε`. -/
@[simp, grind =] theorem val_add (x y : ApproxOptTestSpace δ ε) : (x + y).val = x.val + y.val := by
  rfl
/-- Underlying value of `-x` in `ApproxOptTestSpace δ ε`. -/
@[simp, grind =] theorem val_neg (x : ApproxOptTestSpace δ ε) : (-x).val = -x.val := by rfl
/-- Underlying value of `x - y` in `ApproxOptTestSpace δ ε`. -/
@[simp, grind =] theorem val_sub (x y : ApproxOptTestSpace δ ε) : (x - y).val = x.val - y.val := by
  rfl
/-- Underlying value of `c • x` in `ApproxOptTestSpace δ ε`. -/
@[simp, grind =] theorem val_smul (c : ℝ) (x : ApproxOptTestSpace δ ε) :
    (c • x).val = c • x.val := by rfl

/-- Additive commutative group structure on `ApproxOptTestSpace δ ε`. -/
instance instAddCommGroup : AddCommGroup (ApproxOptTestSpace δ ε) where
  add_assoc a b c := ApproxOptTestSpace.ext (add_assoc a.val b.val c.val)
  zero_add a := ApproxOptTestSpace.ext (zero_add a.val)
  add_zero a := ApproxOptTestSpace.ext (add_zero a.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := ApproxOptTestSpace.ext (zero_nsmul x.val)
  nsmul_succ n x := ApproxOptTestSpace.ext (succ_nsmul x.val n)
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := ApproxOptTestSpace.ext (zero_zsmul x.val)
  zsmul_succ' n x := ApproxOptTestSpace.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ApproxOptTestSpace.ext (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := ApproxOptTestSpace.ext (neg_add_cancel a.val)
  add_comm a b := ApproxOptTestSpace.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ApproxOptTestSpace.ext (sub_eq_add_neg a.val b.val)

/-- Real module structure on `ApproxOptTestSpace δ ε`. -/
instance instModule : Module ℝ (ApproxOptTestSpace δ ε) where
  one_smul a := ApproxOptTestSpace.ext (one_smul ℝ a.val)
  mul_smul r s a := ApproxOptTestSpace.ext (mul_smul r s a.val)
  smul_zero r := ApproxOptTestSpace.ext (smul_zero r)
  smul_add r a b := ApproxOptTestSpace.ext (smul_add r a.val b.val)
  add_smul r s a := ApproxOptTestSpace.ext (add_smul r s a.val)
  zero_smul a := ApproxOptTestSpace.ext (zero_smul ℝ a.val)

/-- Pre-Hilbert inner-product core on `ApproxOptTestSpace δ ε` for `δ > 0` and `ε > 0`. -/
abbrev innerCore [Fact (0 < ε)] : InnerProductSpace.Core ℝ (ApproxOptTestSpace δ ε) where
  inner x y :=
    ε ^ 2 * ⟪x.val, y.val⟫_ℝ + ⟪zeroMeanL2OmegaCLM δ x.val, zeroMeanL2OmegaCLM δ y.val⟫_ℝ
  conj_inner_symm x y := by simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  definite x hx := by
    have hε : 0 < ε := Fact.out
    simp only [real_inner_self_eq_norm_sq] at hx
    have hzero : ε ^ 2 * ‖x.val‖ ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ‖zeroMeanL2OmegaCLM δ x.val‖])
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rcases mul_eq_zero.mp hzero with hε0 | hx0
    · exact absurd (sq_eq_zero_iff.mp hε0) hε.ne'
    · exact val_injective δ ε ((norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)).trans (val_zero δ ε).symm)
  add_left x y z := by simp only [val_add, map_add, inner_add_left]; ring
  smul_left x y c := by
    simp only [val_smul, map_smul, inner_smul_left, starRingEnd_apply, star_trivial]; ring

/-- Normed additive commutative group structure on `ApproxOptTestSpace δ ε`. -/
instance instNormedAddCommGroup [Fact (0 < ε)] : NormedAddCommGroup (ApproxOptTestSpace δ ε) :=
  fast_instance% (innerCore δ ε).toNormedAddCommGroup

/-- Real inner product space structure on `ApproxOptTestSpace δ ε`. -/
instance instInnerProductSpace [Fact (0 < ε)] : InnerProductSpace ℝ (ApproxOptTestSpace δ ε) :=
  fast_instance% InnerProductSpace.ofCore (innerCore δ ε).toCore

/-- Explicit inner product formula on `ApproxOptTestSpace δ ε`. -/
@[simp, grind =]
theorem inner_eq [Fact (0 < ε)] (x y : ApproxOptTestSpace δ ε) :
    ⟪x, y⟫_ℝ =
      ε ^ 2 * ⟪x.val, y.val⟫_ℝ + ⟪zeroMeanL2OmegaCLM δ x.val, zeroMeanL2OmegaCLM δ y.val⟫_ℝ := by
  rfl

/-- Explicit squared norm formula on `ApproxOptTestSpace δ ε`. -/
@[simp, grind =]
theorem norm_sq_eq [Fact (0 < ε)] (x : ApproxOptTestSpace δ ε) :
    ‖x‖ ^ 2 = ε ^ 2 * ‖x.val‖ ^ 2 + ‖zeroMeanL2OmegaCLM δ x.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Explicit norm identity relating `‖x‖` to `approxOptTestNorm δ ε x.val`. -/
@[grind =]
theorem norm_eq [Fact (0 < ε)] (x : ApproxOptTestSpace δ ε) :
    ‖x‖ = approxOptTestNorm δ ε x.val := by
  rw [approxOptTestNorm_apply, ← Real.sqrt_sq (norm_nonneg x), norm_sq_eq]

/-- Coercive lower norm bound `ε * ‖x.val‖ ≤ ‖x‖`. -/
theorem mul_norm_val_le_norm [Fact (0 < ε)] (x : ApproxOptTestSpace δ ε) :
    ε * ‖x.val‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [norm_sq_eq, mul_pow]
  linarith [sq_nonneg ‖zeroMeanL2OmegaCLM δ x.val‖]

/-- Poincaré upper norm bound `‖x‖ ≤ √(ε² + C_P⁻¹) * ‖x.val‖`. -/
theorem norm_le_sqrt_mul_norm_val [Fact (0 < ε)] (x : ApproxOptTestSpace δ ε) :
    ‖x‖ ≤ Real.sqrt (ε ^ 2 +
      (NonlocalPDE.NonlocalEnergySpace.nonlocalPoincareConst ℝ (Set.Ioo (0 : ℝ) 1) δ
        NonlocalPDE.constDiffKernel1D)⁻¹) * ‖x.val‖ := by
  set C_P := NonlocalPDE.NonlocalEnergySpace.nonlocalPoincareConst ℝ (Set.Ioo (0 : ℝ) 1) δ
    NonlocalPDE.constDiffKernel1D
  have hC_pos : 0 < C_P :=
    NonlocalPDE.NonlocalEnergySpace.nonlocalPoincareConst_pos ℝ (Set.Ioo (0 : ℝ) 1) δ
      NonlocalPDE.constDiffKernel1D
  have hzm : ‖zeroMeanL2OmegaCLM δ x.val‖ ^ 2 ≤ C_P⁻¹ * ‖x.val‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_zeroMeanL2OmegaCLM_le_poincare δ x.val) 2
    rwa [mul_pow, inv_pow, Real.sq_sqrt hC_pos.le] at hsq
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x.val))
  rw [norm_sq_eq, mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg ε) (inv_nonneg.mpr hC_pos.le))]
  nlinarith

/-- Continuous linear equivalence between `ApproxOptTestSpace δ ε` and `EnergySpace1D δ`. -/
def equivEnergy [Fact (0 < ε)] : ApproxOptTestSpace δ ε ≃L[ℝ] EnergySpace1D δ :=
  let e : ApproxOptTestSpace δ ε ≃ₗ[ℝ] EnergySpace1D δ :=
    { toFun := val, invFun := of, left_inv := of_val δ ε, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let C_P := NonlocalPDE.NonlocalEnergySpace.nonlocalPoincareConst ℝ (Set.Ioo (0 : ℝ) 1) δ
    NonlocalPDE.constDiffKernel1D
  let fwdMap : ApproxOptTestSpace δ ε →L[ℝ] EnergySpace1D δ :=
    LinearMap.mkContinuous e.toLinearMap ε⁻¹ fun x ↦ by
      have hε : 0 < ε := Fact.out
      calc ‖e x‖ = ε⁻¹ * (ε * ‖x.val‖) := by change ‖x.val‖ = _; field_simp [hε.ne']
        _ ≤ ε⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left (mul_norm_val_le_norm δ ε x)
            (inv_nonneg.mpr hε.le)
  let invMap : EnergySpace1D δ →L[ℝ] ApproxOptTestSpace δ ε :=
    LinearMap.mkContinuous e.symm.toLinearMap (Real.sqrt (ε ^ 2 + C_P⁻¹)) fun y ↦
      norm_le_sqrt_mul_norm_val δ ε (of y)
  { toLinearEquiv := e, continuous_toFun := fwdMap.continuous,
    continuous_invFun := invMap.continuous }

/-- Evaluation formula for `ApproxOptTestSpace.equivEnergy`. -/
@[simp, grind =]
theorem equivEnergy_apply [Fact (0 < ε)] (x : ApproxOptTestSpace δ ε) :
    equivEnergy δ ε x = x.val := by rfl

/-- Evaluation formula for `(ApproxOptTestSpace.equivEnergy).symm`. -/
@[simp, grind =]
theorem equivEnergy_symm_apply [Fact (0 < ε)] (y : EnergySpace1D δ) :
    (equivEnergy δ ε).symm y = of y := by rfl

/-- Completeness of `ApproxOptTestSpace δ ε` transferred from `EnergySpace1D δ` via
`equivEnergy`. -/
instance instCompleteSpace [Fact (0 < ε)] : CompleteSpace (ApproxOptTestSpace δ ε) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e := equivEnergy δ ε
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  refine ⟨e.symm y, ?_⟩
  have htend : Filter.Tendsto (fun n ↦ e.symm (e (u n))) Filter.atTop (nhds (e.symm y)) :=
    (e.symm.continuous.tendsto y).comp hy
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using htend

/-- `ApproxOptTestSpace δ ε` inherits nontriviality from `EnergySpace1D δ`. -/
instance instNontrivial [h : Nontrivial (EnergySpace1D δ)] :
    Nontrivial (ApproxOptTestSpace δ ε) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨⟨of u, of v, fun heq ↦ huv (congrArg val heq)⟩⟩

end ApproxOptTestSpace

/-- Strict positivity of `approxOptTestNorm δ ε v` for any `ε > 0` and nonzero
`v : EnergySpace1D δ`. -/
theorem approxOptTestNorm_pos_of_ne_zero (δ : ℝ) [Fact (0 < δ)] {ε : ℝ} (hε : 0 < ε)
    {v : EnergySpace1D δ} (hv : v ≠ 0) : 0 < approxOptTestNorm δ ε v := by
  have _ : Fact (0 < ε) := ⟨hε⟩
  rw [← ApproxOptTestSpace.norm_eq δ ε (ApproxOptTestSpace.of v)]
  refine norm_pos_iff.mpr fun h0 ↦ hv ?_
  simpa only [ApproxOptTestSpace.val_zero] using congrArg ApproxOptTestSpace.val h0

/-- Scoped positivity witness `0 < (1 / 2 : ℝ)` for concrete benchmark horizons. -/
scoped instance instFactOneHalfPos : Fact (0 < (1 / 2 : ℝ)) := ⟨by norm_num⟩

/-- Strict positivity of `approxOptTestNorm` on the concrete nonzero element
`NonlocalPDE.indicatorIoo` at horizon `δ = 1 / 2` for every `ε > 0`. -/
theorem approxOptTestNorm_indicatorIoo_pos {ε : ℝ} (hε : 0 < ε) :
    0 < approxOptTestNorm (1 / 2) ε NonlocalPDE.indicatorIoo :=
  approxOptTestNorm_pos_of_ne_zero (1 / 2) hε NonlocalPDE.indicatorIoo_ne_zero

/-- Concrete nontriviality of `ApproxOptTestSpace (1 / 2) ε` for every diffusion parameter `ε`. -/
theorem nontrivial_approxOptTestSpace_half (ε : ℝ) :
    Nontrivial (ApproxOptTestSpace (1 / 2) ε) :=
  let _ : Nontrivial (EnergySpace1D (1 / 2)) := NonlocalPDE.nontrivial_nonlocalEnergySpace_Ioo
  inferInstance

end ApproxOptNorm

end Papers.arxiv_2107_07080

end

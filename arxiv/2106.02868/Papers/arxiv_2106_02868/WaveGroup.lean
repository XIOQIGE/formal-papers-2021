module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Zouhair, Akram Ben Aissa,
   "Qualitative properties for the 1-D Impulsive Wave Equation: Controllability and
   Observability", arXiv:2106.02868, https://arxiv.org/abs/2106.02868. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2106_02868.WaveSpace
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.ProductAnova.UnitIntervalBases
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Energy Space `ℋ = H^1_0(Ω) × L²(Ω)` for the 1-D Wave Equation

Formalizes the real and complex Dirichlet Sobolev spaces $H^1_0(\Omega; \mathbb{R})$ and
$H^1_0(\Omega; \mathbb{C})$ on $\Omega = (0, 1)$, the orthonormal Dirichlet sine basis
$(e_n)_{n \ge 1}$ of $H^1_0(\Omega; \mathbb{R})$, and the wave energy Hilbert space
$$\mathcal{H} = H^1_0(\Omega) \times L^2(\Omega)$$
with inner product
$$\langle (u, v)^\top, (\tilde{u}, \tilde{v})^\top \rangle_{\mathcal{H}}
  = \int_\Omega \frac{\partial u}{\partial x} \overline{\frac{\partial \tilde{u}}{\partial x}}\,dx
  + \int_\Omega v \overline{\tilde{v}}\,dx$$
(Equation `\eqref{classicinnerproduct}` of `arXiv:2106.02868`).

All declarations live strictly inside `namespace Papers.arxiv_2106_02868`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Distributions ENNReal InnerProductSpace Real

namespace Papers.arxiv_2106_02868

/-! ### Dirichlet energy space `H^1_0(Ω)` via `TauCeti.W1p0` -/

/-- Weak spatial derivative `∂_x u ∈ L²(Ω; ℝ)` of `u ∈ RealH10Omega = TauCeti.W1p0`. -/
def realH10DerivL2 (u : RealH10Omega) : RealL2Omega :=
  TauCeti.W1p.gradient (u : TauCeti.W1p volume omegaDomain 2)

/-- Value embedding `u ∈ RealH10Omega ↦ u ∈ L²(Ω; ℝ)`. -/
def realH10ValueL2 (u : RealH10Omega) : RealL2Omega :=
  TauCeti.W1p.value (u : TauCeti.W1p volume omegaDomain 2)

@[simp]
theorem realH10DerivL2_add (u v : RealH10Omega) :
    realH10DerivL2 (u + v) = realH10DerivL2 u + realH10DerivL2 v := by
  rw [realH10DerivL2, realH10DerivL2, realH10DerivL2, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, Submodule.coe_add, map_add]

@[simp]
theorem realH10DerivL2_sub (u v : RealH10Omega) :
    realH10DerivL2 (u - v) = realH10DerivL2 u - realH10DerivL2 v := by
  rw [realH10DerivL2, realH10DerivL2, realH10DerivL2, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, Submodule.coe_sub, map_sub]

@[simp]
theorem realH10DerivL2_neg (u : RealH10Omega) :
    realH10DerivL2 (-u) = -realH10DerivL2 u := by
  rw [realH10DerivL2, realH10DerivL2, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.gradientL_apply, Submodule.coe_neg, map_neg]

@[simp]
theorem realH10DerivL2_smul (c : ℝ) (u : RealH10Omega) :
    realH10DerivL2 (c • u) = c • realH10DerivL2 u := by
  rw [realH10DerivL2, realH10DerivL2, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.gradientL_apply, Submodule.coe_smul_of_tower, map_smul]

@[simp]
theorem realH10DerivL2_zero : realH10DerivL2 0 = 0 := by
  rw [realH10DerivL2, ← TauCeti.W1p.gradientL_apply, ZeroMemClass.coe_zero, map_zero]

/-- Poincaré inequality on `Ω = (0, 1)`: `‖u‖_{L²(Ω)} ≤ ‖∂_x u‖_{L²(Ω)}`. -/
theorem norm_realH10ValueL2_le_norm_deriv (u : RealH10Omega) :
    ‖realH10ValueL2 u‖ ≤ ‖realH10DerivL2 u‖ := by
  let S : Set (TauCeti.W1p volume omegaDomain 2) :=
    {w | ‖TauCeti.W1p.valueL (mu := volume) (Omega := omegaDomain) (p := 2) w‖ ≤
      ‖TauCeti.W1p.gradientL (mu := volume) (Omega := omegaDomain) (p := 2) w‖}
  have hS_closed : IsClosed S :=
    isClosed_le
      (TauCeti.W1p.valueL (mu := volume) (Omega := omegaDomain) (p := 2)).continuous.norm
      (TauCeti.W1p.gradientL (mu := volume) (Omega := omegaDomain) (p := 2)).continuous.norm
  rw [realH10ValueL2, realH10DerivL2, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply]
  exact TauCeti.w1p0Submodule_subset_of_isClosed hS_closed (fun φ => by
  change ‖TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume omegaDomain 2 φ)‖ ≤
    ‖TauCeti.W1p.gradientL (TauCeti.W1p.ofTestFunctionₗ volume omegaDomain 2 φ)‖
  rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.value_ofTestFunctionₗ, TauCeti.W1p.gradient_ofTestFunctionₗ]
  have hφ_diff : ∀ x : ℝ, DifferentiableAt ℝ (φ : ℝ → ℝ) x := fun x =>
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have hderiv_cont : Continuous (deriv (φ : ℝ → ℝ)) :=
    φ.contDiff.continuous_deriv (by simp)
  have hφ0 : (φ : ℝ → ℝ) 0 = 0 := by
    by_contra hne
    have hmem : (0 : ℝ) ∈ Set.Ioo 0 1 := φ.tsupport_subset (subset_tsupport _ hne)
    linarith [hmem.1]
  let C : ℝ := ∫ t in (0 : ℝ)..1, |deriv (φ : ℝ → ℝ) t|
  have hC_nonneg : 0 ≤ C :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
  have hC_sq : C ^ 2 ≤ ∫ t in (0 : ℝ)..1, |deriv (φ : ℝ → ℝ) t| ^ 2 := by
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (|deriv (φ : ℝ → ℝ) t| - C) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
    have hexp : ∀ t : ℝ, (|deriv (φ : ℝ → ℝ) t| - C) ^ 2 =
        |deriv (φ : ℝ → ℝ) t| ^ 2 - 2 * C * |deriv (φ : ℝ → ℝ) t| + C ^ 2 := fun t => by ring
    simp_rw [hexp] at hnonneg
    have hi1 : IntervalIntegrable (fun t => |deriv (φ : ℝ → ℝ) t| ^ 2) volume 0 1 :=
      (hderiv_cont.abs.pow 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => 2 * C * |deriv (φ : ℝ → ℝ) t|) volume 0 1 :=
      (hderiv_cont.abs.const_mul (2 * C)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun _ : ℝ => C ^ 2) volume 0 1 :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
    simp only [sub_zero, one_smul] at hnonneg
    change 0 ≤ (∫ t in (0 : ℝ)..1, |deriv (φ : ℝ → ℝ) t| ^ 2) - 2 * C * C + C ^ 2 at hnonneg
    linarith
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(φ : ℝ → ℝ) x| ^ 2 ≤ C ^ 2 := by
    intro x hx
    have hftc : (φ : ℝ → ℝ) x = ∫ t in (0 : ℝ)..x, deriv (φ : ℝ → ℝ) t := by
      have h := intervalIntegral.integral_deriv_eq_sub
        (fun t _ => hφ_diff t) (hderiv_cont.intervalIntegrable 0 x)
      linarith
    have habs : |(φ : ℝ → ℝ) x| ≤ C := by
      rw [hftc]
      calc
        |∫ t in (0 : ℝ)..x, deriv (φ : ℝ → ℝ) t| ≤ ∫ t in (0 : ℝ)..x, |deriv (φ : ℝ → ℝ) t| :=
          intervalIntegral.abs_integral_le_integral_abs hx.1
        _ ≤ ∫ t in (0 : ℝ)..1, |deriv (φ : ℝ → ℝ) t| := by
          rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le zero_le_one]
          exact setIntegral_mono_set (hderiv_cont.abs.integrableOn_Ioc)
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right hx.2))
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hC_nonneg])
  have hsq_le : ‖TauCeti.testFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ‖ ^ 2 ≤
      ‖TauCeti.gradientTestFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    change (∫ x, ⟪(TauCeti.testFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ : ℝ → ℝ) x,
        (TauCeti.testFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ : ℝ → ℝ) x⟫_ℝ
        ∂omegaMeasure) ≤
      ∫ x, ⟪(TauCeti.gradientTestFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ : ℝ → ℝ) x,
        (TauCeti.gradientTestFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ : ℝ → ℝ) x⟫_ℝ
        ∂omegaMeasure
    have hae1 : (fun x =>
        ⟪(TauCeti.testFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ : ℝ → ℝ) x,
          (TauCeti.testFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ : ℝ → ℝ) x⟫_ℝ) =ᵐ[
          omegaMeasure] fun x => |(φ : ℝ → ℝ) x| ^ 2 := by
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume)
        (Omega := omegaDomain) 2 φ] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq_abs, sq]
    have hae2 : (fun x =>
        ⟪(TauCeti.gradientTestFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ : ℝ → ℝ) x,
          (TauCeti.gradientTestFunctionLp (mu := volume)
            (Omega := omegaDomain) 2 φ : ℝ → ℝ) x⟫_ℝ) =ᵐ[
          omegaMeasure] fun x => |deriv (φ : ℝ → ℝ) x| ^ 2 := by
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := omegaDomain) 2 φ] with x hx
      have hgrad : gradient (φ : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x := by
        have h1 : ⟪gradient (φ : ℝ → ℝ) x, (1 : ℝ)⟫_ℝ = fderiv ℝ (φ : ℝ → ℝ) x 1 := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        rw [RCLike.inner_apply, conj_trivial, one_mul, (hφ_diff x).hasFDerivAt.fderiv] at h1
        simpa using h1
      rw [hx, hgrad, RCLike.inner_apply, conj_trivial, sq_abs, sq]
    rw [integral_congr_ae hae1, integral_congr_ae hae2, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one]
    calc
      ∫ x in (0 : ℝ)..1, |(φ : ℝ → ℝ) x| ^ 2 ≤ ∫ _ in (0 : ℝ)..1, C ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one
          ((φ.contDiff.continuous.abs.pow 2).intervalIntegrable 0 1)
          intervalIntegrable_const hpt
      _ = C ^ 2 := by simp
      _ ≤ ∫ t in (0 : ℝ)..1, |deriv (φ : ℝ → ℝ) t| ^ 2 := hC_sq
  nlinarith [norm_nonneg (TauCeti.testFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ),
    norm_nonneg (TauCeti.gradientTestFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ)])
    u.property

theorem realH10DerivL2_injective : Function.Injective realH10DerivL2 := by
  intro u v huv
  have hsub : realH10DerivL2 (u - v) = 0 := by rw [realH10DerivL2_sub, huv, sub_self]
  have hval0 : realH10ValueL2 (u - v) = 0 := by
    have hle := norm_realH10ValueL2_le_norm_deriv (u - v)
    rw [hsub, norm_zero] at hle
    exact norm_le_zero_iff.mp hle
  have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume omegaDomain 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume omegaDomain 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have hw1p : (u - v : TauCeti.W1p volume omegaDomain 2) = 0 :=
    TauCeti.W1p.ext (hval0.trans hv0.symm) (hsub.trans hg0.symm)
  exact sub_eq_zero.mp (Subtype.ext hw1p)

/-- Real Sobolev space `H^1_0(Ω; ℝ)` (`TauCeti.W1p0`) equipped with the Dirichlet energy inner
product `⟪u, v⟫ = ∫_Ω u_x v_x dx` from Equation `\eqref{classicinnerproduct}`. -/
@[ext]
structure DirichletH10 where
  /-- Underlying `TauCeti.W1p0` Sobolev function on `Ω = (0, 1)`. -/
  val : RealH10Omega

namespace DirichletH10

/-- Componentwise `AddCommGroup` structure on `DirichletH10`. -/
@[instance_reducible]
def preAddCommGroup : AddCommGroup DirichletH10 where
  add u v := ⟨u.val + v.val⟩
  add_assoc u v w := DirichletH10.ext (add_assoc u.val v.val w.val)
  zero := ⟨0⟩
  zero_add u := DirichletH10.ext (zero_add u.val)
  add_zero u := DirichletH10.ext (add_zero u.val)
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := DirichletH10.ext (zero_nsmul u.val)
  nsmul_succ n u := DirichletH10.ext (succ_nsmul u.val n)
  neg u := ⟨-u.val⟩
  zsmul n u := ⟨n • u.val⟩
  zsmul_zero' u := DirichletH10.ext (zero_zsmul u.val)
  zsmul_succ' n u := DirichletH10.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := DirichletH10.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := DirichletH10.ext (neg_add_cancel u.val)
  add_comm u v := DirichletH10.ext (add_comm u.val v.val)

attribute [local instance] preAddCommGroup

/-- Componentwise `ℝ`-`Module` structure on `DirichletH10`. -/
@[instance_reducible]
def preModule : Module ℝ DirichletH10 where
  smul c u := ⟨c • u.val⟩
  one_smul u := DirichletH10.ext (one_smul ℝ u.val)
  mul_smul c d u := DirichletH10.ext (mul_smul c d u.val)
  smul_zero c := DirichletH10.ext (smul_zero c)
  smul_add c u v := DirichletH10.ext (smul_add c u.val v.val)
  add_smul c d u := DirichletH10.ext (add_smul c d u.val)
  zero_smul u := DirichletH10.ext (zero_smul ℝ u.val)

attribute [local instance] preModule

/-- `InnerProductSpace.Core ℝ DirichletH10` induced by `∂_x : H^1_0 → L²(Ω)`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ DirichletH10 where
  inner u v := ⟪realH10DerivL2 u.val, realH10DerivL2 v.val⟫_ℝ
  conj_inner_symm u v := inner_conj_symm _ _
  re_inner_nonneg u := inner_self_nonneg
  add_left u v w := by
    change ⟪realH10DerivL2 (u.val + v.val), realH10DerivL2 w.val⟫_ℝ = _
    rw [realH10DerivL2_add, inner_add_left]
  smul_left u v c := by
    change ⟪realH10DerivL2 (c • u.val), realH10DerivL2 v.val⟫_ℝ = _
    rw [realH10DerivL2_smul, inner_smul_left]
  definite u hu := by
    have h0 : realH10DerivL2 u.val = 0 := inner_self_eq_zero.mp hu
    exact DirichletH10.ext (realH10DerivL2_injective (h0.trans realH10DerivL2_zero.symm))

instance instNormedAddCommGroup : NormedAddCommGroup DirichletH10 :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core)

instance instInnerProductSpace : InnerProductSpace ℝ DirichletH10 :=
  InnerProductSpace.ofCore core.toCore

/-- Linear derivative map `∂_x : DirichletH10 →ₗ[ℝ] RealL2Omega`. -/
def derivLinear : DirichletH10 →ₗ[ℝ] RealL2Omega where
  toFun u := realH10DerivL2 u.val
  map_add' u v := realH10DerivL2_add u.val v.val
  map_smul' c u := realH10DerivL2_smul c u.val

theorem derivLinear_injective : Function.Injective derivLinear := fun _ _ h =>
  DirichletH10.ext (realH10DerivL2_injective h)

/-- `∂_x : DirichletH10 →ₗᵢ[ℝ] RealL2Omega` is a linear isometry onto mean-zero `L²(Ω)`. -/
def derivIsometry : DirichletH10 →ₗᵢ[ℝ] RealL2Omega where
  toLinearMap := derivLinear
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg u), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    rfl

@[simp]
theorem norm_eq_norm_deriv (u : DirichletH10) : ‖u‖ = ‖realH10DerivL2 u.val‖ :=
  (derivIsometry.norm_map u).symm

@[simp]
theorem inner_eq_inner_deriv (u v : DirichletH10) :
    ⟪u, v⟫_ℝ = ⟪realH10DerivL2 u.val, realH10DerivL2 v.val⟫_ℝ := rfl

/-- Graph-norm bound `‖u.val‖_{W^{1,2}} ≤ 2 ‖u‖_{H^1_0}` via Poincaré's inequality. -/
theorem norm_val_le_two_mul_norm (u : DirichletH10) :
    ‖(u.val : TauCeti.W1p volume omegaDomain 2)‖ ≤ 2 * ‖u‖ := by
  have hjet := TauCeti.W1p.norm_le_norm_value_add_norm_gradient
    (u.val : TauCeti.W1p volume omegaDomain 2)
  have hpoinc := norm_realH10ValueL2_le_norm_deriv u.val
  rw [realH10ValueL2, realH10DerivL2] at hpoinc
  rw [norm_eq_norm_deriv, realH10DerivL2]
  linarith

instance instCompleteSpace : CompleteSpace DirichletH10 := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  have hval_cauchy : CauchySeq (fun n => (f n).val) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm] at h
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsub_val : ((f m).val - (f n).val : TauCeti.W1p volume omegaDomain 2) =
        ((f m - f n).val : TauCeti.W1p volume omegaDomain 2) := by
      change ((f m).val : TauCeti.W1p volume omegaDomain 2) -
          ((f n).val : TauCeti.W1p volume omegaDomain 2) =
        (((f m).val + -(f n).val : RealH10Omega) : TauCeti.W1p volume omegaDomain 2)
      rw [Submodule.coe_add, Submodule.coe_neg, sub_eq_add_neg]
    calc
      ‖((f m).val - (f n).val : TauCeti.W1p volume omegaDomain 2)‖ =
          ‖((f m - f n).val : TauCeti.W1p volume omegaDomain 2)‖ := by rw [hsub_val]
      _ ≤ 2 * ‖f m - f n‖ := norm_val_le_two_mul_norm (f m - f n)
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left h two_pos
      _ = ε := mul_div_cancel₀ ε two_ne_zero
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hval_cauchy
  refine ⟨⟨u₀⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hu₀ ⊢
  intro ε hε
  filter_upwards [hu₀ ε hε] with n hn
  rw [dist_eq_norm, norm_eq_norm_deriv]
  have hsub_val : ((f n - ⟨u₀⟩).val : TauCeti.W1p volume omegaDomain 2) =
      ((f n).val - u₀ : TauCeti.W1p volume omegaDomain 2) := by
    change (((f n).val + -u₀ : RealH10Omega) : TauCeti.W1p volume omegaDomain 2) =
      ((f n).val : TauCeti.W1p volume omegaDomain 2) - (u₀ : TauCeti.W1p volume omegaDomain 2)
    rw [Submodule.coe_add, Submodule.coe_neg, sub_eq_add_neg]
  have hsub_eq : (f n - ⟨u₀⟩).val = (f n).val - u₀ := Subtype.ext hsub_val
  rw [hsub_eq, realH10DerivL2_sub]
  have hgrad_le : ‖realH10DerivL2 (f n).val - realH10DerivL2 u₀‖ ≤
      ‖((f n).val - u₀ : TauCeti.W1p volume omegaDomain 2)‖ := by
    rw [← realH10DerivL2_sub, realH10DerivL2]
    exact TauCeti.W1p.norm_gradient_le _
  exact hgrad_le.trans_lt (by simpa [Subtype.dist_eq, dist_eq_norm] using hn)

end DirichletH10

/-! ### Normalized Dirichlet sine modes and `HilbertBasis` of `H^1_0(Ω)` -/

/-- Classical `n`-th Dirichlet eigenfunction `((n * π)⁻¹ √2 sin(n π x))` in `TauCeti.W1p0`. -/
def dirichletSineW1p0 (n : ℕ+) : RealH10Omega := by
  have hnpi : (n : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr n.ne_zero) Real.pi_ne_zero
  let g : ℝ → ℝ := fun x => ((n : ℝ) * Real.pi)⁻¹ * sineModeFun n x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (cosModeFun n x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * Real.pi * t) ((n : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin ((n : ℝ) * Real.pi * t))
        (Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) x :=
      (Real.hasDerivAt_sin _).comp x h1
    have h3 : HasDerivAt g
        (((n : ℝ) * Real.pi)⁻¹ * (Real.sqrt 2 *
          (Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)))) x :=
      (h2.const_mul (Real.sqrt 2)).const_mul ((n : ℝ) * Real.pi)⁻¹
    refine h3.congr_deriv ?_
    rw [cosModeFun_apply]
    field_simp [hnpi]
  have hg_cont : Continuous g := by
    simp only [g, sineModeFun_apply]
    exact continuous_const.mul
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hmem_g : MemLp g 2 (volume.restrict (omegaDomain : Set ℝ)) :=
    (memLp_sineModeFun n).const_mul ((n : ℝ) * Real.pi)⁻¹
  have hfd_eq : fderiv ℝ g =
      fun x : ℝ => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (cosModeFun n x) := by
    funext x
    refine ContinuousLinearMap.ext fun y => ?_
    simp [(hg_deriv x).hasFDerivAt.fderiv]
  have hfd_cont : Continuous (fderiv ℝ g) := by
    rw [hfd_eq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (continuous_cosModeFun n)
  have hw_fd : TauCeti.HasWeakFDerivOn volume omegaDomain g (fderiv ℝ g) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hfd_cont.continuousOn.locallyIntegrableOn isOpen_Ioo.measurableSet)
      (fun x _ => (hg_deriv x).differentiableAt)
  let u : TauCeti.W1p volume omegaDomain 2 :=
    TauCeti.W1p.mk (hmem_g.toLp g) (cosL2R n)
      ((hw_fd.congr_ae (hmem_g.coeFn_toLp.symm)).congr_ae_deriv
        (by
          filter_upwards [coeFn_cosL2R n] with x hx
          ext
          have hx' : (cosL2R n : ℝ → ℝ) x = cosModeFun n x := hx
          rw [hx', hfd_eq]
          simp [innerSL_apply_apply]))
  refine ⟨u, ?_⟩
  refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
    (by
      change Bornology.IsBounded (Set.Ioo (0 : ℝ) 1)
      exact Metric.isBounded_Ioo 0 1)
    hg_cont.continuousOn ?_ (by
      have hu : TauCeti.W1p.value u = hmem_g.toLp g := TauCeti.W1p.value_mk _ _ _
      rw [hu]
      exact hmem_g.coeFn_toLp)
  intro x hx
  change x ∈ frontier (Set.Ioo (0 : ℝ) 1) at hx
  rw [frontier_Ioo zero_lt_one] at hx
  rcases hx with rfl | rfl
  · simp [g, sineModeFun_apply]
  · simp [g, sineModeFun_apply, Real.sin_nat_mul_pi]

@[simp]
theorem realH10ValueL2_dirichletSineW1p0 (n : ℕ+) :
    realH10ValueL2 (dirichletSineW1p0 n) = ((n : ℝ) * Real.pi)⁻¹ • sineL2R n := by
  refine Lp.ext ?_
  have hval : realH10ValueL2 (dirichletSineW1p0 n) =
      (((memLp_sineModeFun n).const_mul ((n : ℝ) * Real.pi)⁻¹)).toLp
        (fun x => ((n : ℝ) * Real.pi)⁻¹ * sineModeFun n x) := by
    unfold realH10ValueL2 dirichletSineW1p0
    exact TauCeti.W1p.value_mk _ _ _
  rw [hval]
  filter_upwards [((memLp_sineModeFun n).const_mul ((n : ℝ) * Real.pi)⁻¹).coeFn_toLp,
    Lp.coeFn_smul (((n : ℝ) * Real.pi)⁻¹) (sineL2R n), coeFn_sineL2R n] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]

@[simp]
theorem realH10DerivL2_dirichletSineW1p0 (n : ℕ+) :
    realH10DerivL2 (dirichletSineW1p0 n) = cosL2R n := by
  unfold realH10DerivL2 dirichletSineW1p0
  exact TauCeti.W1p.gradient_mk _ _ _

/-- Orthonormal Dirichlet sine mode `e_n ∈ DirichletH10` (`n : ℕ+`). -/
def dirichletSineR (n : ℕ+) : DirichletH10 :=
  ⟨dirichletSineW1p0 n⟩

@[simp]
theorem derivLinear_dirichletSineR (n : ℕ+) :
    DirichletH10.derivLinear (dirichletSineR n) = cosL2R n :=
  realH10DerivL2_dirichletSineW1p0 n

theorem inner_dirichletSineR (m n : ℕ+) :
    ⟪dirichletSineR m, dirichletSineR n⟫_ℝ = if m = n then 1 else 0 := by
  rw [DirichletH10.inner_eq_inner_deriv]
  change ⟪realH10DerivL2 (dirichletSineW1p0 m), realH10DerivL2 (dirichletSineW1p0 n)⟫_ℝ = _
  rw [realH10DerivL2_dirichletSineW1p0, realH10DerivL2_dirichletSineW1p0]
  exact inner_cosL2R m n

theorem orthonormal_dirichletSineR : Orthonormal ℝ dirichletSineR :=
  orthonormal_iff_ite.mpr inner_dirichletSineR

/-- Every `u ∈ W^{1,2}_0(0, 1)` has zero average derivative `∫_Ω u_x dx = 0`. -/
theorem integral_realH10DerivL2_eq_zero (u : RealH10Omega) :
    (∫ x, (realH10DerivL2 u : ℝ → ℝ) x ∂omegaMeasure) = 0 := by
  let oneL2 : RealL2Omega := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  have hinner_eq : ∀ g : RealL2Omega,
      ⟪oneL2, g⟫_ℝ = ∫ x, (g : ℝ → ℝ) x ∂omegaMeasure := by
    intro g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_one]
  let L : TauCeti.W1p volume omegaDomain 2 →L[ℝ] ℝ :=
    (innerSL ℝ oneL2).comp
      (TauCeti.W1p.gradientL (mu := volume) (Omega := omegaDomain) (p := 2))
  have hker_closed : IsClosed {w : TauCeti.W1p volume omegaDomain 2 | L w = 0} :=
    isClosed_eq L.continuous continuous_const
  have hsub := TauCeti.w1p0Submodule_subset_of_isClosed hker_closed (fun φ => by
    change L (TauCeti.W1p.ofTestFunctionₗ volume omegaDomain 2 φ) = 0
    dsimp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [hinner_eq, TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_ofTestFunctionₗ]
    have hae : (fun x =>
        (TauCeti.gradientTestFunctionLp (mu := volume) (Omega := omegaDomain) 2 φ :
          ℝ → ℝ) x) =ᵐ[omegaMeasure] fun x => deriv (φ : ℝ → ℝ) x := by
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := omegaDomain) 2 φ] with x hx
      have hgrad : gradient (φ : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x := by
        have h1 : ⟪gradient (φ : ℝ → ℝ) x, (1 : ℝ)⟫_ℝ = fderiv ℝ (φ : ℝ → ℝ) x 1 := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        rw [RCLike.inner_apply, conj_trivial, one_mul,
          (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.fderiv] at h1
        simpa using h1
      rw [hx, hgrad]
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (φ.contDiff.differentiable (by simp)).differentiableAt)
      ((φ.contDiff.continuous_deriv (by simp)).intervalIntegrable 0 1)
    have hφ0 : (φ : ℝ → ℝ) 0 = 0 := by
      by_contra hne
      have hmem : (0 : ℝ) ∈ Set.Ioo 0 1 := φ.tsupport_subset (subset_tsupport _ hne)
      linarith [hmem.1]
    have hφ1 : (φ : ℝ → ℝ) 1 = 0 := by
      by_contra hne
      have hmem : (1 : ℝ) ∈ Set.Ioo 0 1 := φ.tsupport_subset (subset_tsupport _ hne)
      linarith [hmem.2]
    rw [hftc, hφ1, hφ0, sub_zero]) u.property
  change L u.1 = 0 at hsub
  dsimp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hsub
  rw [hinner_eq, TauCeti.W1p.gradientL_apply] at hsub
  exact hsub

/-- Completeness of `dirichletSineR` in `DirichletH10`: if `u` is orthogonal to every
`dirichletSineR n` (`n : ℕ+`), then `u = 0`. -/
theorem orthogonal_dirichletSineR_eq_zero {u : DirichletH10}
    (hu : ∀ n : ℕ+, ⟪dirichletSineR n, u⟫_ℝ = 0) : u = 0 := by
  let g : RealL2Omega := realH10DerivL2 u.val
  have hg_cos : ∀ n : ℕ+, ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * g x = 0 := by
    intro n
    have hinner := hu n
    rw [DirichletH10.inner_eq_inner_deriv] at hinner
    change ⟪realH10DerivL2 (dirichletSineW1p0 n), g⟫_ℝ = 0 at hinner
    rw [realH10DerivL2_dirichletSineW1p0, L2.inner_def] at hinner
    have hae : (fun x => ⟪cosL2R n x, g x⟫_ℝ) =ᵐ[omegaMeasure]
        (fun x => Real.sqrt 2 * (Real.cos ((n : ℝ) * Real.pi * x) * g x)) := by
      filter_upwards [coeFn_cosL2R n] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, cosModeFun_apply]
      ring
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul] at hinner
    exact (mul_eq_zero.mp hinner).resolve_left (Real.sqrt_ne_zero'.mpr two_pos)
  have hg_zero : ∫ x in (0 : ℝ)..1, g x = 0 := by
    have h0 := integral_realH10DerivL2_eq_zero u.val
    rwa [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h0
  have hmp : MeasurePreserving Subtype.val unitInterval.unitUniformMeasure
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    unitInterval.unitUniformMeasure_eq_volume.symm ▸ unitInterval.measurePreserving_coe
  have hg_mem_icc : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hm : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := Lp.memLp g
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hm
  let Gfun : unitInterval → ℂ := fun x => ((g x.1 : ℝ) : ℂ)
  have hG_mem : MemLp Gfun 2 unitInterval.unitUniformMeasure :=
    (hg_mem_icc.comp_measurePreserving hmp).ofReal
  let G : Lp ℂ 2 unitInterval.unitUniformMeasure := hG_mem.toLp Gfun
  have hG_coeff : ∀ k : ℕ, unitInterval.unitCosineBasis.repr G k = 0 := by
    intro k
    rw [unitInterval.unitCosineBasis_repr_eq_integral]
    have hae_G : (G : unitInterval → ℂ) =ᵐ[unitInterval.unitUniformMeasure] Gfun :=
      hG_mem.coeFn_toLp
    have hint_G :
        (∫ x : unitInterval,
            unitInterval.unitCosineFun k x * G x ∂unitInterval.unitUniformMeasure) =
          ∫ x in (0 : ℝ)..1,
            (if k = 0 then (1 : ℂ) else ((Real.sqrt 2 * Real.cos (Real.pi * k * x) : ℝ) : ℂ)) *
              ((g x : ℝ) : ℂ) := by
      have hae_eq :
          (fun x : unitInterval => unitInterval.unitCosineFun k x * G x) =ᵐ[
            unitInterval.unitUniformMeasure]
            (fun x : unitInterval => unitInterval.unitCosineFun k x * Gfun x) := by
        filter_upwards [hae_G] with x hx
        rw [hx]
      rw [integral_congr_ae hae_eq,
        unitInterval.integral_unitUniformMeasure
          (fun x : unitInterval => unitInterval.unitCosineFun k x * Gfun x),
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_fun (E := ℂ) measurableSet_Ioc fun x hx => by
        have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
        rw [unitInterval.unitCosineFun_apply]
        dsimp only [Gfun]
        simp [Set.projIcc_of_mem zero_le_one hxIcc]
    rw [hint_G]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, one_mul]
      rw [intervalIntegral.integral_ofReal, hg_zero, Complex.ofReal_zero]
    · simp only [hk0, ↓reduceIte]
      let n : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk0⟩
      have hcast_eq : ∀ x : ℝ,
          ((Real.sqrt 2 * Real.cos (Real.pi * k * x) : ℝ) : ℂ) * ((g x : ℝ) : ℂ) =
            ((Real.sqrt 2 * (Real.cos ((n : ℝ) * Real.pi * x) * g x) : ℝ) : ℂ) := by
        intro x
        have hmul : Real.pi * (k : ℝ) * x = (n : ℝ) * Real.pi * x := by
          change Real.pi * (k : ℝ) * x = (k : ℝ) * Real.pi * x
          ring
        rw [hmul, ← Complex.ofReal_mul]
        congr 1
        ring
      simp_rw [hcast_eq]
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, hg_cos n,
        mul_zero, Complex.ofReal_zero]
  have hG0 : G = 0 := unitInterval.unitCosineBasis.repr.injective (by ext k; simp [hG_coeff k])
  have hG_ae0 : Gfun =ᵐ[unitInterval.unitUniformMeasure] (0 : unitInterval → ℂ) :=
    hG_mem.coeFn_toLp.symm.trans
      ((Lp.ext_iff.mp hG0).trans (Lp.coeFn_zero ℂ 2 unitInterval.unitUniformMeasure))
  have hg_ae_icc : ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), g x = 0 := by
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable g).measurable measurable_const)]
    filter_upwards [hG_ae0] with x hx
    exact Complex.ofReal_eq_zero.mp hx
  have hg_ae0 : (g : ℝ → ℝ) =ᵐ[omegaMeasure] (0 : ℝ → ℝ) := by
    change (g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (0 : ℝ → ℝ)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hdl0 : DirichletH10.derivLinear u = DirichletH10.derivLinear 0 := by
    rw [map_zero]
    exact Lp.ext (hg_ae0.trans (Lp.coeFn_zero ℝ 2 omegaMeasure).symm)
  exact DirichletH10.derivLinear_injective hdl0

/-- Orthonormal `HilbertBasis` of `DirichletH10` (`H^1_0(Ω; ℝ)`). -/
def dirichletBasisR : HilbertBasis ℕ+ ℝ DirichletH10 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletSineR <| by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [Submodule.mem_orthogonal] at hu
    exact orthogonal_dirichletSineR_eq_zero fun n =>
      hu (dirichletSineR n) (Submodule.subset_span ⟨n, rfl⟩)

/-! ### Complexified `H^1_0(Ω)` and the wave energy space `ℋ = H^1_0(Ω) × L²(Ω)` -/

/-- Complex Sobolev space `H^1_0(Ω; ℂ)` (`re + i im` with `re, im ∈ DirichletH10`), endowed
with the Dirichlet energy inner product `⟪u, ũ⟫ = ∫_Ω u_x \overline{ũ_x} dx`. -/
@[ext]
structure ComplexH10 where
  /-- Real part in `H^1_0(Ω; ℝ)`. -/
  re : DirichletH10
  /-- Imaginary part in `H^1_0(Ω; ℝ)`. -/
  im : DirichletH10

namespace ComplexH10

/-- Componentwise `AddCommGroup` structure on `ComplexH10`. -/
@[instance_reducible]
def preAddCommGroup : AddCommGroup ComplexH10 where
  add u v := ⟨u.re + v.re, u.im + v.im⟩
  add_assoc u v w := ComplexH10.ext (add_assoc u.re v.re w.re) (add_assoc u.im v.im w.im)
  zero := ⟨0, 0⟩
  zero_add u := ComplexH10.ext (zero_add u.re) (zero_add u.im)
  add_zero u := ComplexH10.ext (add_zero u.re) (add_zero u.im)
  nsmul n u := ⟨n • u.re, n • u.im⟩
  nsmul_zero u := ComplexH10.ext (zero_nsmul u.re) (zero_nsmul u.im)
  nsmul_succ n u := ComplexH10.ext (succ_nsmul u.re n) (succ_nsmul u.im n)
  neg u := ⟨-u.re, -u.im⟩
  zsmul n u := ⟨n • u.re, n • u.im⟩
  zsmul_zero' u := ComplexH10.ext (zero_zsmul u.re) (zero_zsmul u.im)
  zsmul_succ' n u :=
    ComplexH10.ext (SubNegMonoid.zsmul_succ' n u.re) (SubNegMonoid.zsmul_succ' n u.im)
  zsmul_neg' n u :=
    ComplexH10.ext (SubNegMonoid.zsmul_neg' n u.re) (SubNegMonoid.zsmul_neg' n u.im)
  neg_add_cancel u := ComplexH10.ext (neg_add_cancel u.re) (neg_add_cancel u.im)
  add_comm u v := ComplexH10.ext (add_comm u.re v.re) (add_comm u.im v.im)

attribute [local instance] preAddCommGroup

/-- Complex scalar multiplication on `ComplexH10` via `(a + i b) • (u + i v)`. -/
def smulAux (c : ℂ) (u : ComplexH10) : ComplexH10 :=
  ⟨c.re • u.re - c.im • u.im, c.re • u.im + c.im • u.re⟩

/-- `SMul ℂ ComplexH10` instance built from `smulAux`. -/
@[instance_reducible]
def preSMul : SMul ℂ ComplexH10 where
  smul := smulAux

attribute [local instance] preSMul

/-- `ℂ`-`Module` structure on `ComplexH10`. -/
@[instance_reducible]
def preModule : Module ℂ ComplexH10 where
  one_smul u := ComplexH10.ext
    (by change (1 : ℂ).re • u.re - (1 : ℂ).im • u.im = u.re
        simp only [Complex.one_re, Complex.one_im]; module)
    (by change (1 : ℂ).re • u.im + (1 : ℂ).im • u.re = u.im
        simp only [Complex.one_re, Complex.one_im]; module)
  mul_smul c d u := ComplexH10.ext
    (by change (c * d).re • u.re - (c * d).im • u.im =
          c.re • (d.re • u.re - d.im • u.im) - c.im • (d.re • u.im + d.im • u.re)
        simp only [Complex.mul_re, Complex.mul_im]; module)
    (by change (c * d).re • u.im + (c * d).im • u.re =
          c.re • (d.re • u.im + d.im • u.re) + c.im • (d.re • u.re - d.im • u.im)
        simp only [Complex.mul_re, Complex.mul_im]; module)
  smul_zero c := ComplexH10.ext
    (by change c.re • (0 : DirichletH10) - c.im • (0 : DirichletH10) = 0
        simp only [smul_zero, sub_self])
    (by change c.re • (0 : DirichletH10) + c.im • (0 : DirichletH10) = 0
        simp only [smul_zero, add_zero])
  smul_add c u v := ComplexH10.ext
    (by change c.re • (u.re + v.re) - c.im • (u.im + v.im) =
          (c.re • u.re - c.im • u.im) + (c.re • v.re - c.im • v.im)
        module)
    (by change c.re • (u.im + v.im) + c.im • (u.re + v.re) =
          (c.re • u.im + c.im • u.re) + (c.re • v.im + c.im • v.re)
        module)
  add_smul c d u := ComplexH10.ext
    (by change (c + d).re • u.re - (c + d).im • u.im =
          (c.re • u.re - c.im • u.im) + (d.re • u.re - d.im • u.im)
        simp only [Complex.add_re, Complex.add_im]; module)
    (by change (c + d).re • u.im + (c + d).im • u.re =
          (c.re • u.im + c.im • u.re) + (d.re • u.im + d.im • u.re)
        simp only [Complex.add_re, Complex.add_im]; module)
  zero_smul u := ComplexH10.ext
    (by change (0 : ℂ).re • u.re - (0 : ℂ).im • u.im = 0
        simp only [Complex.zero_re, Complex.zero_im]; module)
    (by change (0 : ℂ).re • u.im + (0 : ℂ).im • u.re = 0
        simp only [Complex.zero_re, Complex.zero_im]; module)

attribute [local instance] preModule

/-- `InnerProductSpace.Core ℂ ComplexH10` for the complexified Dirichlet inner product. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ ComplexH10 where
  inner u v := ⟨⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ, ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ⟩
  conj_inner_symm u v := by
    apply Complex.ext <;> simp [real_inner_comm]
  re_inner_nonneg u :=
    add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  add_left u v w := by
    apply Complex.ext
    · change ⟪u.re + v.re, w.re⟫_ℝ + ⟪u.im + v.im, w.im⟫_ℝ = _
      rw [Complex.add_re]
      simp only [inner_add_left]
      ring
    · change ⟪u.re + v.re, w.im⟫_ℝ - ⟪u.im + v.im, w.re⟫_ℝ = _
      rw [Complex.add_im]
      simp only [inner_add_left]
      ring
  smul_left u v c := by
    apply Complex.ext
    · change ⟪c.re • u.re - c.im • u.im, v.re⟫_ℝ + ⟪c.re • u.im + c.im • u.re, v.im⟫_ℝ = _
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      ring
    · change ⟪c.re • u.re - c.im • u.im, v.im⟫_ℝ - ⟪c.re • u.im + c.im • u.re, v.re⟫_ℝ = _
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      ring
  definite u h := by
    have hre : ⟪u.re, u.re⟫_ℝ + ⟪u.im, u.im⟫_ℝ = 0 := congrArg Complex.re h
    have h1 : ⟪u.re, u.re⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := u.re), real_inner_self_nonneg (x := u.im)]
    have h2 : ⟪u.im, u.im⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := u.re), real_inner_self_nonneg (x := u.im)]
    exact ComplexH10.ext (inner_self_eq_zero.mp h1) (inner_self_eq_zero.mp h2)

instance instNormedAddCommGroup : NormedAddCommGroup ComplexH10 :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core)

instance instInnerProductSpace : InnerProductSpace ℂ ComplexH10 :=
  InnerProductSpace.ofCore core.toCore

@[simp]
theorem re_inner (u v : ComplexH10) :
    (⟪u, v⟫_ℂ).re = ⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ := rfl

@[simp]
theorem im_inner (u v : ComplexH10) :
    (⟪u, v⟫_ℂ).im = ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ := rfl

theorem norm_sq_eq (u : ComplexH10) : ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (⟪u, u⟫_ℂ).re = _
  rw [re_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem norm_re_le (u : ComplexH10) : ‖u.re‖ ≤ ‖u‖ := by
  have hsq : ‖u.re‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]; linarith [sq_nonneg ‖u.im‖]
  nlinarith [norm_nonneg u.re, norm_nonneg u]

theorem norm_im_le (u : ComplexH10) : ‖u.im‖ ≤ ‖u‖ := by
  have hsq : ‖u.im‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]; linarith [sq_nonneg ‖u.re‖]
  nlinarith [norm_nonneg u.im, norm_nonneg u]

instance instCompleteSpace : CompleteSpace ComplexH10 := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  have hre_c : CauchySeq (fun n => (f n).re) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm] at h ⊢
    exact (norm_re_le (f m - f n)).trans_lt h
  have him_c : CauchySeq (fun n => (f n).im) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm] at h ⊢
    exact (norm_im_le (f m - f n)).trans_lt h
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hre_c
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete him_c
  refine ⟨⟨u₀, v₀⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hu₀ hv₀ ⊢
  intro ε hε
  filter_upwards [hu₀ (ε / 2) (half_pos hε), hv₀ (ε / 2) (half_pos hε)] with n hn1 hn2
  rw [dist_eq_norm] at hn1 hn2 ⊢
  have hre_sub : (f n - ⟨u₀, v₀⟩).re = (f n).re - u₀ := rfl
  have him_sub : (f n - ⟨u₀, v₀⟩).im = (f n).im - v₀ := rfl
  have htri : ‖f n - ⟨u₀, v₀⟩‖ ≤ ‖(f n).re - u₀‖ + ‖(f n).im - v₀‖ := by
    have hsq : ‖f n - ⟨u₀, v₀⟩‖ ^ 2 ≤ (‖(f n).re - u₀‖ + ‖(f n).im - v₀‖) ^ 2 := by
      rw [norm_sq_eq, hre_sub, him_sub]
      nlinarith [norm_nonneg ((f n).re - u₀), norm_nonneg ((f n).im - v₀)]
    nlinarith [norm_nonneg (f n - ⟨u₀, v₀⟩), norm_nonneg ((f n).re - u₀),
      norm_nonneg ((f n).im - v₀)]
  linarith

end ComplexH10

/-- The energy Hilbert space `ℋ = H^1_0(Ω) × L²(Ω)` from Equation `\eqref{classicinnerproduct}`,
endowed with `⟪(u, v), (ũ, ṽ)⟫_ℋ = ⟪u, ũ⟫_{H^1_0} + ⟪v, ṽ⟫_{L²}`. -/
@[ext]
structure WaveEnergySpace where
  /-- Displacement component `u ∈ H^1_0(Ω; ℂ)`. -/
  disp : ComplexH10
  /-- Velocity component `v ∈ L²(Ω; ℂ)`. -/
  vel : ComplexL2Omega

namespace WaveEnergySpace

/-- Componentwise `AddCommGroup` structure on `WaveEnergySpace`. -/
@[instance_reducible]
def preAddCommGroup : AddCommGroup WaveEnergySpace where
  add x y := ⟨x.disp + y.disp, x.vel + y.vel⟩
  add_assoc x y z :=
    WaveEnergySpace.ext (add_assoc x.disp y.disp z.disp) (add_assoc x.vel y.vel z.vel)
  zero := ⟨0, 0⟩
  zero_add x := WaveEnergySpace.ext (zero_add x.disp) (zero_add x.vel)
  add_zero x := WaveEnergySpace.ext (add_zero x.disp) (add_zero x.vel)
  nsmul n x := ⟨n • x.disp, n • x.vel⟩
  nsmul_zero x := WaveEnergySpace.ext (zero_nsmul x.disp) (zero_nsmul x.vel)
  nsmul_succ n x := WaveEnergySpace.ext (succ_nsmul x.disp n) (succ_nsmul x.vel n)
  neg x := ⟨-x.disp, -x.vel⟩
  zsmul n x := ⟨n • x.disp, n • x.vel⟩
  zsmul_zero' x := WaveEnergySpace.ext (zero_zsmul x.disp) (zero_zsmul x.vel)
  zsmul_succ' n x :=
    WaveEnergySpace.ext (SubNegMonoid.zsmul_succ' n x.disp) (SubNegMonoid.zsmul_succ' n x.vel)
  zsmul_neg' n x :=
    WaveEnergySpace.ext (SubNegMonoid.zsmul_neg' n x.disp) (SubNegMonoid.zsmul_neg' n x.vel)
  neg_add_cancel x := WaveEnergySpace.ext (neg_add_cancel x.disp) (neg_add_cancel x.vel)
  add_comm x y := WaveEnergySpace.ext (add_comm x.disp y.disp) (add_comm x.vel y.vel)

attribute [local instance] preAddCommGroup

/-- Componentwise `ℂ`-`Module` structure on `WaveEnergySpace`. -/
@[instance_reducible]
def preModule : Module ℂ WaveEnergySpace where
  smul c x := ⟨c • x.disp, c • x.vel⟩
  one_smul x := WaveEnergySpace.ext (one_smul ℂ x.disp) (one_smul ℂ x.vel)
  mul_smul c d x := WaveEnergySpace.ext (mul_smul c d x.disp) (mul_smul c d x.vel)
  smul_zero c := WaveEnergySpace.ext (smul_zero c) (smul_zero c)
  smul_add c x y :=
    WaveEnergySpace.ext (smul_add c x.disp y.disp) (smul_add c x.vel y.vel)
  add_smul c d x :=
    WaveEnergySpace.ext (add_smul c d x.disp) (add_smul c d x.vel)
  zero_smul x := WaveEnergySpace.ext (zero_smul ℂ x.disp) (zero_smul ℂ x.vel)

attribute [local instance] preModule

/-- `InnerProductSpace.Core ℂ WaveEnergySpace` for Equation `\eqref{classicinnerproduct}`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ WaveEnergySpace where
  inner x y := ⟪x.disp, y.disp⟫_ℂ + ⟪x.vel, y.vel⟫_ℂ
  conj_inner_symm x y := by simp
  re_inner_nonneg x := by
    change 0 ≤ (⟪x.disp, x.disp⟫_ℂ + ⟪x.vel, x.vel⟫_ℂ).re
    rw [Complex.add_re]
    change 0 ≤ RCLike.re ⟪x.disp, x.disp⟫_ℂ + RCLike.re ⟪x.vel, x.vel⟫_ℂ
    exact add_nonneg (inner_self_nonneg (𝕜 := ℂ)) (inner_self_nonneg (𝕜 := ℂ))
  add_left x y z := by
    change ⟪x.disp + y.disp, z.disp⟫_ℂ + ⟪x.vel + y.vel, z.vel⟫_ℂ = _
    simp only [inner_add_left]; ring
  smul_left x y c := by
    change ⟪c • x.disp, y.disp⟫_ℂ + ⟪c • x.vel, y.vel⟫_ℂ = _
    simp only [inner_smul_left]; ring
  definite x h := by
    have hre : RCLike.re ⟪x.disp, x.disp⟫_ℂ + RCLike.re ⟪x.vel, x.vel⟫_ℂ = 0 := by
      simpa [Complex.add_re] using congrArg Complex.re h
    have hd_sq : ‖x.disp‖ ^ 2 = 0 := by
      have h1 := inner_self_nonneg (𝕜 := ℂ) (x := x.disp)
      have h2 := inner_self_nonneg (𝕜 := ℂ) (x := x.vel)
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
      rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at h1 h2
      linarith
    have hv_sq : ‖x.vel‖ ^ 2 = 0 := by
      have h1 := inner_self_nonneg (𝕜 := ℂ) (x := x.disp)
      have h2 := inner_self_nonneg (𝕜 := ℂ) (x := x.vel)
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
      rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at h1 h2
      linarith
    exact WaveEnergySpace.ext
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hd_sq))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq))

instance instNormedAddCommGroup : NormedAddCommGroup WaveEnergySpace :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core)

instance instInnerProductSpace : InnerProductSpace ℂ WaveEnergySpace :=
  InnerProductSpace.ofCore core.toCore

@[simp]
theorem inner_apply (x y : WaveEnergySpace) :
    ⟪x, y⟫_ℂ = ⟪x.disp, y.disp⟫_ℂ + ⟪x.vel, y.vel⟫_ℂ := rfl

theorem norm_sq_eq (x : WaveEnergySpace) : ‖x‖ ^ 2 = ‖x.disp‖ ^ 2 + ‖x.vel‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_apply, map_add,
    inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)]

theorem norm_disp_le (x : WaveEnergySpace) : ‖x.disp‖ ≤ ‖x‖ := by
  have hsq : ‖x.disp‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq]; linarith [sq_nonneg ‖x.vel‖]
  nlinarith [norm_nonneg x.disp, norm_nonneg x]

theorem norm_vel_le (x : WaveEnergySpace) : ‖x.vel‖ ≤ ‖x‖ := by
  have hsq : ‖x.vel‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq]; linarith [sq_nonneg ‖x.disp‖]
  nlinarith [norm_nonneg x.vel, norm_nonneg x]

instance instCompleteSpace : CompleteSpace WaveEnergySpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  have hd_c : CauchySeq (fun n => (f n).disp) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm] at h ⊢
    have hdisp_sub : (f m - f n).disp = (f m).disp - (f n).disp :=
      (sub_eq_add_neg (f m).disp (f n).disp).symm
    rw [← hdisp_sub]
    exact (norm_disp_le (f m - f n)).trans_lt h
  have hv_c : CauchySeq (fun n => (f n).vel) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm] at h ⊢
    have hvel_sub : (f m - f n).vel = (f m).vel - (f n).vel :=
      (sub_eq_add_neg (f m).vel (f n).vel).symm
    rw [← hvel_sub]
    exact (norm_vel_le (f m - f n)).trans_lt h
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hd_c
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hv_c
  refine ⟨⟨u₀, v₀⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hu₀ hv₀ ⊢
  intro ε hε
  filter_upwards [hu₀ (ε / 2) (half_pos hε), hv₀ (ε / 2) (half_pos hε)] with n hn1 hn2
  rw [dist_eq_norm] at hn1 hn2 ⊢
  have hdisp_sub : (f n - ⟨u₀, v₀⟩).disp = (f n).disp - u₀ :=
    (sub_eq_add_neg (f n).disp u₀).symm
  have hvel_sub : (f n - ⟨u₀, v₀⟩).vel = (f n).vel - v₀ :=
    (sub_eq_add_neg (f n).vel v₀).symm
  have htri : ‖f n - ⟨u₀, v₀⟩‖ ≤ ‖(f n).disp - u₀‖ + ‖(f n).vel - v₀‖ := by
    have hsq : ‖f n - ⟨u₀, v₀⟩‖ ^ 2 ≤ (‖(f n).disp - u₀‖ + ‖(f n).vel - v₀‖) ^ 2 := by
      rw [norm_sq_eq, hdisp_sub, hvel_sub]
      nlinarith [norm_nonneg ((f n).disp - u₀), norm_nonneg ((f n).vel - v₀)]
    nlinarith [norm_nonneg (f n - ⟨u₀, v₀⟩), norm_nonneg ((f n).disp - u₀),
      norm_nonneg ((f n).vel - v₀)]
  linarith

end WaveEnergySpace

end Papers.arxiv_2106_02868

end

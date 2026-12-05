module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petr N. Vabishchevich (P.N. Vabishchevich), "Approximate solution of the Cauchy problem for a
first-order integrodifferential equation with solution derivative memory", arXiv:2111.05121
(2021-11-09), https://arxiv.org/abs/2111.05121. Original paper copyright (c) 2021 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.InnerProductSpace.WeightedNorm
public import PaperLib.Analysis.IntegralEquation.PositiveTypeKernel
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod

/-!
# Shared Definitions for Integrodifferential Equations with Solution Derivative Memory

Hilbert-space operator coercivity, Volterra integrodifferential Cauchy problem predicates,
exponential-sum kernel approximations, direct-sum local evolution systems, self-adjoint block
operators, and $\sigma$-weighted two-level operator-difference schemes for first-order evolution
equations with solution time-derivative memory, formulated on general real Hilbert spaces without
finite-dimensionality assumptions.

## Main declarations

* `Papers.arxiv_2111_05121.IsCoerciveSelfAdjoint`,
  `Papers.arxiv_2111_05121.deformedNorm_sq_eq_inner`,
  `Papers.arxiv_2111_05121.inner_le_inner_add_quarter_deformedNorm_inv`:
  self-adjoint coercive bounded operators $D = D^* \ge \nu I$ ($\nu > 0$), inverse coercivity with
  constant $\nu / (\|D\| + 1)^2$, weighted norm $\|x\|_D^2 = \langle D x, x\rangle$, and Young
  energy bound $\langle f, w\rangle \le \langle B w, w\rangle + \frac{1}{4}\|f\|_{B^{-1}}^2$.
* `Papers.arxiv_2111_05121.IsDerivativeMemorySolOn`,
  `Papers.arxiv_2111_05121.IsDerivativeMemorySol`,
  `Papers.arxiv_2111_05121.derivWithin_Icc_eq_Ici`:
  finite-horizon and half-line solution predicates for the nonlocal Volterra integrodifferential
  Cauchy problem with derivative memory.
* `Papers.arxiv_2111_05121.expSumKernel`,
  `Papers.arxiv_2111_05121.DirectSumSpace`,
  `Papers.arxiv_2111_05121.blockVec`,
  `Papers.arxiv_2111_05121.auxMemoryFunc`,
  `Papers.arxiv_2111_05121.IsLocalAuxSystemOn`,
  `Papers.arxiv_2111_05121.IsLocalAuxSystem`,
  `Papers.arxiv_2111_05121.IsLocalTransformedSystemOn`,
  `Papers.arxiv_2111_05121.IsLocalTransformedSystem`,
  `Papers.arxiv_2111_05121.blockOpB`, `Papers.arxiv_2111_05121.blockOpA`,
  `Papers.arxiv_2111_05121.IsVectorCauchySolOn`,
  `Papers.arxiv_2111_05121.IsVectorCauchySol`:
  exponential-sum kernels, direct-sum Hilbert space $H \oplus H^m$, local auxiliary and transformed
  systems, self-adjoint block operators $\mathbf{B} \ge 0$ and $\mathbf{A} > 0$, and vector Cauchy
  problem.
* `Papers.arxiv_2111_05121.sigmaWeight`,
  `Papers.arxiv_2111_05121.IsVectorTwoLevelScheme`,
  `Papers.arxiv_2111_05121.IsComponentTwoLevelScheme`,
  `Papers.arxiv_2111_05121.decoupleChiAux`,
  `Papers.arxiv_2111_05121.decoupleMu`,
  `Papers.arxiv_2111_05121.decoupleChi`:
  $\sigma$-weighted two-level schemes in vector and component forms and decoupling coefficients.

## Source correspondence

Corresponds to Sections 2–4 of `arXiv:2111.05121v1` (`atxiv.tex`):
* Section 2 (equations `2.1`–`2.4`): `IsCoerciveSelfAdjoint`, `deformedNorm_sq_eq_inner`,
  `inner_le_inner_add_quarter_deformedNorm_inv`, `IsDerivativeMemorySolOn`,
  `IsDerivativeMemorySol`, `derivWithin_Icc_eq_Ici`.
* Section 3 (equations `3.1`–`3.13`): `expSumKernel`, `isPositiveTypeKernel_expSumKernel`,
  `DirectSumSpace`, `blockVec`, `auxMemoryFunc`, `IsLocalAuxSystemOn`, `IsLocalAuxSystem`,
  `IsLocalTransformedSystemOn`, `IsLocalTransformedSystem`, `blockOpB`, `blockOpA`,
  `isSelfAdjoint_blockOpB`, `nonneg_blockOpB`, `inner_blockOpB_ge_inner_B`,
  `isSelfAdjoint_blockOpA`, `isCoerciveSelfAdjoint_blockOpA`, `blockOpA_deformedNorm_sq_eq`,
  `IsVectorCauchySolOn`, `IsVectorCauchySol`.
* Section 4 (equations `4.1`–`4.2`, `4.5`–`4.7`, `4.9`–`4.10`): `sigmaWeight`,
  `inner_sub_sigmaWeight`, `IsVectorTwoLevelScheme`, `IsComponentTwoLevelScheme`,
  `decoupleChiAux`, `decoupleMu`, `decoupleChi`.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Interval

namespace Papers.arxiv_2111_05121

/-! ### 1. Coercive Self-Adjoint Operators, Deformed Norms, and Young Estimate -/

section DeformedNormIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a nonnegative operator `D : H →L[ℝ] H` (`0 ≤ D`), `D.deformedNorm x ^ 2 = ⟪D x, x⟫_ℝ`. -/
theorem deformedNorm_sq_eq_inner {D : H →L[ℝ] H} (hD : 0 ≤ D) (x : H) :
    D.deformedNorm x ^ 2 = ⟪D x, x⟫_ℝ := by
  rw [ContinuousLinearMap.sq_deformedNorm hD x, RCLike.re_to_real, real_inner_comm]

end DeformedNormIdentity

section CoerciveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded operator `D : H →L[ℝ] H` on a real Hilbert space is self-adjoint and uniformly
coercive with constant `ν > 0` (`D = D* ≥ ν I`) when `IsSelfAdjoint D`, `0 < ν`, and
`ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ` for all `x : H`. -/
def IsCoerciveSelfAdjoint (D : H →L[ℝ] H) (ν : ℝ) : Prop :=
  IsSelfAdjoint D ∧ 0 < ν ∧ ∀ x : H, ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ

theorem isCoerciveSelfAdjoint_def (D : H →L[ℝ] H) (ν : ℝ) :
    IsCoerciveSelfAdjoint D ν =
      (IsSelfAdjoint D ∧ 0 < ν ∧ ∀ x : H, ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) := rfl

@[simp, grind =]
theorem isCoerciveSelfAdjoint_iff {D : H →L[ℝ] H} {ν : ℝ} :
    IsCoerciveSelfAdjoint D ν ↔
      IsSelfAdjoint D ∧ 0 < ν ∧ ∀ x : H, ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ := Iff.rfl

/-- Self-adjointness extracted from `IsCoerciveSelfAdjoint`. -/
theorem IsCoerciveSelfAdjoint.isSelfAdjoint {D : H →L[ℝ] H} {ν : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) : IsSelfAdjoint D := hD.1

/-- Strict positivity of the coercivity constant `ν` extracted from `IsCoerciveSelfAdjoint`. -/
theorem IsCoerciveSelfAdjoint.pos {D : H →L[ℝ] H} {ν : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) : 0 < ν := hD.2.1

/-- Pointwise quadratic-form lower bound extracted from `IsCoerciveSelfAdjoint`. -/
theorem IsCoerciveSelfAdjoint.coercive {D : H →L[ℝ] H} {ν : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) (x : H) : ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ := hD.2.2 x

/-- Every coercive self-adjoint operator is nonnegative (`0 ≤ D`) in the Loewner order. -/
theorem IsCoerciveSelfAdjoint.nonneg {D : H →L[ℝ] H} {ν : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) : 0 ≤ D := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨hD.isSelfAdjoint, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  exact (mul_nonneg hD.pos.le (sq_nonneg ‖x‖)).trans (hD.coercive x)

/-- The identity operator `1 : H →L[ℝ] H` is coercive and self-adjoint with constant `1`. -/
theorem isCoerciveSelfAdjoint_id : IsCoerciveSelfAdjoint (1 : H →L[ℝ] H) 1 := by
  refine ⟨IsSelfAdjoint.one _, zero_lt_one, fun x ↦ ?_⟩
  rw [one_mul, one_apply_eq_self, real_inner_self_eq_norm_sq]

/-- Any positive scalar multiple `c • 1` (`0 < c`) is coercive and self-adjoint with constant `c`.
-/
theorem isCoerciveSelfAdjoint_smul_id {c : ℝ} (hc : 0 < c) :
    IsCoerciveSelfAdjoint (c • (1 : H →L[ℝ] H)) c := by
  refine ⟨(IsSelfAdjoint.all c).smul (IsSelfAdjoint.one _), hc, fun x ↦ ?_⟩
  rw [smul_apply, one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Adding two coercive self-adjoint operators adds their coercivity constants. -/
theorem isCoerciveSelfAdjoint_add {D₁ D₂ : H →L[ℝ] H} {ν₁ ν₂ : ℝ}
    (h₁ : IsCoerciveSelfAdjoint D₁ ν₁) (h₂ : IsCoerciveSelfAdjoint D₂ ν₂) :
    IsCoerciveSelfAdjoint (D₁ + D₂) (ν₁ + ν₂) := by
  refine ⟨h₁.isSelfAdjoint.add h₂.isSelfAdjoint, add_pos h₁.pos h₂.pos, fun x ↦ ?_⟩
  rw [add_apply, inner_add_left, add_mul]
  exact add_le_add (h₁.coercive x) (h₂.coercive x)

/-- Perturbing a coercive self-adjoint operator by a nonnegative operator preserves its coercivity
constant. -/
theorem IsCoerciveSelfAdjoint.add_nonneg {D E : H →L[ℝ] H} {ν : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) (hE : 0 ≤ E) : IsCoerciveSelfAdjoint (D + E) ν := by
  have hEp := ContinuousLinearMap.nonneg_iff_isPositive.mp hE
  refine ⟨hD.isSelfAdjoint.add hEp.isSelfAdjoint, hD.pos, fun x ↦ ?_⟩
  have hxE : 0 ≤ ⟪E x, x⟫_ℝ := by
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hEp.re_inner_nonneg_left x
  rw [add_apply, inner_add_left]
  linarith [hD.coercive x]

/-- Scaling a coercive self-adjoint operator by `c > 0` scales its coercivity constant by `c`. -/
theorem IsCoerciveSelfAdjoint.smul {D : H →L[ℝ] H} {ν c : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) (hc : 0 < c) :
    IsCoerciveSelfAdjoint (c • D) (c * ν) := by
  refine ⟨(IsSelfAdjoint.all c).smul hD.isSelfAdjoint, mul_pos hc hD.pos, fun x ↦ ?_⟩
  rw [smul_apply, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD.coercive x) hc.le

/-- Every coercive self-adjoint operator on a Hilbert space is strictly positive. -/
theorem IsCoerciveSelfAdjoint.isStrictlyPositive {D : H →L[ℝ] H} {ν : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) : IsStrictlyPositive D :=
  ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨hD.isSelfAdjoint, ν, hD.pos, fun x ↦ by
      rw [RCLike.re_to_real, real_inner_comm]; exact hD.coercive x⟩

/-- Every coercive self-adjoint operator on a Hilbert space is invertible (`IsUnit`). -/
theorem IsCoerciveSelfAdjoint.isUnit {D : H →L[ℝ] H} {ν : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) : IsUnit D :=
  hD.isStrictlyPositive.isUnit

/-- `Ring.inverse D` of a coercive self-adjoint operator on a Hilbert space is strictly positive.
-/
theorem IsCoerciveSelfAdjoint.ringInverse_isStrictlyPositive {D : H →L[ℝ] H} {ν : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) : IsStrictlyPositive (Ring.inverse D) :=
  ContinuousLinearMap.IsStrictlyPositive.ringInverse hD.isStrictlyPositive

/-- `Ring.inverse D` of a coercive self-adjoint operator on a Hilbert space is coercive and
self-adjoint with explicit constant `ν / (‖D‖ + 1) ^ 2`. -/
theorem IsCoerciveSelfAdjoint.ringInverse_isCoercive {D : H →L[ℝ] H} {ν : ℝ}
    (hD : IsCoerciveSelfAdjoint D ν) :
    IsCoerciveSelfAdjoint (Ring.inverse D) (ν / (‖D‖ + 1) ^ 2) := by
  have hν : 0 < ν := hD.pos
  have hinv_sp := hD.ringInverse_isStrictlyPositive
  have hinv_sa : IsSelfAdjoint (Ring.inverse D) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hinv_sp.nonneg).isSelfAdjoint
  set M : ℝ := ‖D‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨hinv_sa, by positivity, fun y ↦ ?_⟩
  set x : H := Ring.inverse D y
  have hDx : D x = y := by
    simpa only [x, mul_apply_eq_comp, one_apply_eq_self] using
      DFunLike.congr_fun (Ring.mul_inverse_cancel D hD.isUnit) y
  have hy_le : ‖y‖ ≤ M * ‖x‖ := by
    rw [← hDx]; exact (D.le_opNorm x).trans (by dsimp only [M]; nlinarith [norm_nonneg x])
  have hy_sq : ‖y‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hinner : ⟪Ring.inverse D y, y⟫_ℝ = ⟪D x, x⟫_ℝ := by
    change ⟪x, y⟫_ℝ = ⟪D x, x⟫_ℝ; rw [← hDx, real_inner_comm]
  rw [hinner]
  calc ν / M ^ 2 * ‖y‖ ^ 2
      ≤ ν / M ^ 2 * (M ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hy_sq (by positivity)
    _ = ν * ‖x‖ ^ 2 := by field_simp [hM.ne']
    _ ≤ ⟪D x, x⟫_ℝ := hD.coercive x

/-- **Weighted Young energy inequality**: for a coercive self-adjoint operator `B` on a real
Hilbert space and any `f, w : H`,
`⟪f, w⟫_ℝ ≤ ⟪B w, w⟫_ℝ + (1 / 4) * (Ring.inverse B).deformedNorm f ^ 2`. -/
theorem inner_le_inner_add_quarter_deformedNorm_inv {B : H →L[ℝ] H} {νB : ℝ}
    (hB : IsCoerciveSelfAdjoint B νB) (f w : H) :
    ⟪f, w⟫_ℝ ≤ ⟪B w, w⟫_ℝ + (1 / 4 : ℝ) * (Ring.inverse B).deformedNorm f ^ 2 := by
  have hBsp : IsStrictlyPositive B := hB.isStrictlyPositive
  have hBinv_nn : 0 ≤ Ring.inverse B := hB.ringInverse_isStrictlyPositive.nonneg
  rw [deformedNorm_sq_eq_inner hBinv_nn f]
  have hf_eq : f = CFC.sqrt B (B.invSqrt f) :=
    (ContinuousLinearMap.cfcSqrt_apply_invSqrt hBsp f).symm
  have h_pair : ⟪f, w⟫_ℝ = ⟪B.invSqrt f, CFC.sqrt B w⟫_ℝ := by
    calc ⟪f, w⟫_ℝ
        = ⟪CFC.sqrt B (B.invSqrt f), w⟫_ℝ := by rw [← hf_eq]
      _ = ⟪B.invSqrt f, (CFC.sqrt B).adjoint w⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪B.invSqrt f, CFC.sqrt B w⟫_ℝ := by rw [ContinuousLinearMap.adjoint_cfcSqrt]
  have hBw : ⟪B w, w⟫_ℝ = ‖CFC.sqrt B w‖ ^ 2 := by
    rw [real_inner_comm, ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hB.nonneg,
      real_inner_self_eq_norm_sq]
  have hBf : ⟪Ring.inverse B f, f⟫_ℝ = ‖B.invSqrt f‖ ^ 2 := by
    rw [← ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hBsp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_invSqrt B, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_invSqrt, real_inner_self_eq_norm_sq]
  have hcs : ⟪B.invSqrt f, CFC.sqrt B w⟫_ℝ ≤ ‖B.invSqrt f‖ * ‖CFC.sqrt B w‖ :=
    real_inner_le_norm _ _
  rw [h_pair, hBw, hBf]
  nlinarith [sq_nonneg (‖CFC.sqrt B w‖ - (1 / 2 : ℝ) * ‖B.invSqrt f‖)]

end CoerciveOperators

/-! ### 2. Volterra Integrodifferential Problem with Solution Derivative Memory -/

section ProblemFormulation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-horizon strong solution predicate on `[0, T]` for the Volterra integrodifferential
Cauchy problem `B u'(t) + ∫_0^t k(t - s) • C u'(s) ds + A u(t) = f(t)` (`t ∈ (0, T]`) with initial
condition `u(0) = u₀`. -/
def IsDerivativeMemorySolOn (B C A : H →L[ℝ] H) (k : ℝ → ℝ) (f : ℝ → H) (u₀ : H) (T : ℝ)
    (u : ℝ → H) : Prop :=
  DifferentiableOn ℝ u (Set.Icc 0 T) ∧ ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    u 0 = u₀ ∧ ∀ t ∈ Set.Ioc 0 T, B (derivWithin u (Set.Icc 0 T) t) +
      (∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Icc 0 T) s)) + A (u t) = f t

theorem isDerivativeMemorySolOn_def (B C A : H →L[ℝ] H) (k : ℝ → ℝ) (f : ℝ → H) (u₀ : H) (T : ℝ)
    (u : ℝ → H) : IsDerivativeMemorySolOn B C A k f u₀ T u = (DifferentiableOn ℝ u (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) ∧ u 0 = u₀ ∧
      ∀ t ∈ Set.Ioc 0 T, B (derivWithin u (Set.Icc 0 T) t) +
        (∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Icc 0 T) s)) + A (u t) = f t) := rfl
@[simp, grind =]
theorem isDerivativeMemorySolOn_iff {B C A : H →L[ℝ] H} {k : ℝ → ℝ} {f : ℝ → H} {u₀ : H} {T : ℝ}
    {u : ℝ → H} : IsDerivativeMemorySolOn B C A k f u₀ T u ↔ (DifferentiableOn ℝ u (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) ∧ u 0 = u₀ ∧
      ∀ t ∈ Set.Ioc 0 T, B (derivWithin u (Set.Icc 0 T) t) +
        (∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Icc 0 T) s)) + A (u t) = f t) :=
  Iff.rfl

/-- Half-line strong solution predicate on `[0, ∞)` for the Volterra integrodifferential Cauchy
problem `B u'(t) + ∫_0^t k(t - s) • C u'(s) ds + A u(t) = f(t)` (`t > 0`) with initial condition
`u(0) = u₀`. -/
def IsDerivativeMemorySol (B C A : H →L[ℝ] H) (k : ℝ → ℝ) (f : ℝ → H) (u₀ : H)
    (u : ℝ → H) : Prop :=
  DifferentiableOn ℝ u (Set.Ici 0) ∧ ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) ∧
    u 0 = u₀ ∧ ∀ t > 0, B (derivWithin u (Set.Ici 0) t) +
      (∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s)) + A (u t) = f t

theorem isDerivativeMemorySol_def (B C A : H →L[ℝ] H) (k : ℝ → ℝ) (f : ℝ → H) (u₀ : H)
    (u : ℝ → H) : IsDerivativeMemorySol B C A k f u₀ u = (DifferentiableOn ℝ u (Set.Ici 0) ∧
      ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) ∧ u 0 = u₀ ∧
      ∀ t > 0, B (derivWithin u (Set.Ici 0) t) +
        (∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s)) + A (u t) = f t) := rfl
@[simp, grind =]
theorem isDerivativeMemorySol_iff {B C A : H →L[ℝ] H} {k : ℝ → ℝ} {f : ℝ → H} {u₀ : H}
    {u : ℝ → H} : IsDerivativeMemorySol B C A k f u₀ u ↔ (DifferentiableOn ℝ u (Set.Ici 0) ∧
      ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) ∧ u 0 = u₀ ∧
      ∀ t > 0, B (derivWithin u (Set.Ici 0) t) +
        (∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s)) + A (u t) = f t) :=
  Iff.rfl

/-- Agreement of `derivWithin` on `[0, T]` and `[0, ∞)` at every point of `[0, T]` when `0 < T`
and `u` is differentiable on `[0, ∞)`. -/
theorem derivWithin_Icc_eq_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {T : ℝ} (hT : 0 < T) (hu : DifferentiableOn ℝ u (Set.Ici 0))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin u (Set.Icc 0 T) t = derivWithin u (Set.Ici 0) t :=
  derivWithin_subset Set.Icc_subset_Ici_self (uniqueDiffOn_Icc hT t ht) (hu t ht.1)

/-- Restriction of a half-line solution `IsDerivativeMemorySol` to any positive finite horizon
`[0, T]` (`0 < T`). -/
theorem IsDerivativeMemorySol.isDerivativeMemorySolOn {B C A : H →L[ℝ] H} {k : ℝ → ℝ}
    {f : ℝ → H} {u₀ : H} {u : ℝ → H} (hsol : IsDerivativeMemorySol B C A k f u₀ u)
    {T : ℝ} (hT : 0 < T) :
    IsDerivativeMemorySolOn B C A k f u₀ T u := by
  rcases hsol with ⟨hu_diff, hu'_cont, hu0, heq⟩
  refine ⟨hu_diff.mono Set.Icc_subset_Ici_self, ?_, hu0, fun t ht ↦ ?_⟩
  · exact (hu'_cont.mono Set.Icc_subset_Ici_self).congr fun t ht ↦
      derivWithin_Icc_eq_Ici hT hu_diff ht
  · have ht_Icc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
    rw [derivWithin_Icc_eq_Ici hT hu_diff ht_Icc]
    have h_int : (∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Icc 0 T) s)) =
        ∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1.le] at hs
      rw [derivWithin_Icc_eq_Ici hT hu_diff ⟨hs.1, hs.2.trans ht.2⟩]
    rw [h_int]; exact heq t ht.1

end ProblemFormulation

/-! ### 3. Exponential-Sum Kernels, Local Auxiliary Systems, and Block Operators -/

section LocalTransformationAndBlockOperators

/-- Exponential-sum kernel approximation `k̃(t) = ∑_{i = 0}^{m - 1} a_i exp(-b_i t)`. -/
def expSumKernel (m : ℕ) (a b : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin m, a i * Real.exp (-b i * t)

theorem expSumKernel_def (m : ℕ) (a b : Fin m → ℝ) (t : ℝ) :
    expSumKernel m a b t = ∑ i : Fin m, a i * Real.exp (-b i * t) := rfl
@[simp, grind =] theorem expSumKernel_apply (m : ℕ) (a b : Fin m → ℝ) (t : ℝ) :
    expSumKernel m a b t = ∑ i : Fin m, a i * Real.exp (-b i * t) := rfl

/-- When `a_i ≥ 0` and `b_i ≥ 0` for all `i`, `expSumKernel m a b` is a positive-type Volterra
convolution kernel on `(0, ∞)`. -/
theorem isPositiveTypeKernel_expSumKernel {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    MeasureTheory.IsPositiveTypeKernel (expSumKernel m a b) :=
  MeasureTheory.isPositiveTypeKernel_expSum fun i ↦ ⟨ha i, hb i⟩

/-- Direct-sum Hilbert space `H ⊕ H^m` realized with the `L^2` product norm as
`WithLp 2 (H × PiLp 2 (fun _ : Fin m ↦ H))`. -/
abbrev DirectSumSpace (H : Type*) (m : ℕ) :=
  WithLp 2 (H × PiLp 2 (fun _ : Fin m ↦ H))

section BlockVecBasic

variable {H : Type*}

/-- Constructs `(v, (v_0, …, v_{m-1}))` in `DirectSumSpace H m` from `v : H` and `vAux`. -/
def blockVec (m : ℕ) (v : H) (vAux : Fin m → H) : DirectSumSpace H m :=
  WithLp.toLp 2 (v, WithLp.toLp 2 vAux)

theorem blockVec_def (m : ℕ) (v : H) (vAux : Fin m → H) :
    blockVec m v vAux = WithLp.toLp 2 (v, WithLp.toLp 2 vAux) := rfl
@[simp, grind =] theorem blockVec_fst (m : ℕ) (v : H) (vAux : Fin m → H) :
    (blockVec m v vAux).fst = v := rfl
@[simp, grind =] theorem blockVec_snd (m : ℕ) (v : H) (vAux : Fin m → H) :
    (blockVec m v vAux).snd = WithLp.toLp 2 vAux := rfl
/-- Coordinate `i` of the auxiliary block of `blockVec m v vAux`. -/
theorem blockVec_snd_apply (m : ℕ) (v : H) (vAux : Fin m → H) (i : Fin m) :
    (blockVec m v vAux).snd i = vAux i := rfl

end BlockVecBasic

section DirectSumNorm

variable {H : Type*} [NormedAddCommGroup H]

@[simp, grind =] theorem blockVec_zero (m : ℕ) : blockVec m (0 : H) (0 : Fin m → H) = 0 := rfl

/-- Squared `L^2` norm of `blockVec m v vAux` in `DirectSumSpace H m`. -/
theorem norm_sq_blockVec (m : ℕ) (v : H) (vAux : Fin m → H) :
    ‖blockVec m v vAux‖ ^ 2 = ‖v‖ ^ 2 + ∑ i : Fin m, ‖vAux i‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, blockVec_fst, blockVec_snd, PiLp.norm_sq_eq_of_L2]

end DirectSumNorm

section DirectSumAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `L^2` inner product of two vectors constructed via `blockVec` in `DirectSumSpace H m`. -/
theorem inner_blockVec (m : ℕ) (v w : H) (vAux wAux : Fin m → H) :
    ⟪blockVec m v vAux, blockVec m w wAux⟫_ℝ = ⟪v, w⟫_ℝ + ∑ i : Fin m, ⟪vAux i, wAux i⟫_ℝ := by
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, blockVec_fst,
    blockVec_snd, PiLp.inner_apply]

/-- Auxiliary memory integral `v_i(t) = ∫_0^t exp(-b_i (t - s)) • derivWithin v S s ds`. -/
def auxMemoryFunc (b_i : ℝ) (v : ℝ → H) (S : Set ℝ) (t : ℝ) : H :=
  ∫ s in (0 : ℝ)..t, Real.exp (-b_i * (t - s)) • derivWithin v S s

theorem auxMemoryFunc_def (b_i : ℝ) (v : ℝ → H) (S : Set ℝ) (t : ℝ) :
    auxMemoryFunc b_i v S t =
      ∫ s in (0 : ℝ)..t, Real.exp (-b_i * (t - s)) • derivWithin v S s := rfl
@[simp, grind =] theorem auxMemoryFunc_apply (b_i : ℝ) (v : ℝ → H) (S : Set ℝ) (t : ℝ) :
    auxMemoryFunc b_i v S t =
      ∫ s in (0 : ℝ)..t, Real.exp (-b_i * (t - s)) • derivWithin v S s := rfl

/-- Finite-horizon solution predicate on `[0, T]` for the local auxiliary evolution system. -/
def IsLocalAuxSystemOn (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H) (u₀ : H)
    (T : ℝ) (v : ℝ → H) (vAux : Fin m → ℝ → H) : Prop :=
  DifferentiableOn ℝ v (Set.Icc 0 T) ∧ ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    (∀ i, DifferentiableOn ℝ (vAux i) (Set.Icc 0 T)) ∧
    (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Icc 0 T)) (Set.Icc 0 T)) ∧
    v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
    (∀ t ∈ Set.Ioc 0 T,
      B (derivWithin v (Set.Icc 0 T) t) + ∑ i : Fin m, a i • C (vAux i t) + A (v t) = f t) ∧
    ∀ i, ∀ t ∈ Set.Ioc 0 T,
      derivWithin (vAux i) (Set.Icc 0 T) t + b i • vAux i t - derivWithin v (Set.Icc 0 T) t = 0

theorem isLocalAuxSystemOn_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H)
    (u₀ : H) (T : ℝ) (v : ℝ → H) (vAux : Fin m → ℝ → H) :
    IsLocalAuxSystemOn B C A m a b f u₀ T v vAux = (DifferentiableOn ℝ v (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧
      (∀ i, DifferentiableOn ℝ (vAux i) (Set.Icc 0 T)) ∧
      (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Icc 0 T)) (Set.Icc 0 T)) ∧
      v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
      (∀ t ∈ Set.Ioc 0 T,
        B (derivWithin v (Set.Icc 0 T) t) + ∑ i : Fin m, a i • C (vAux i t) + A (v t) = f t) ∧
      ∀ i, ∀ t ∈ Set.Ioc 0 T,
        derivWithin (vAux i) (Set.Icc 0 T) t + b i • vAux i t -
          derivWithin v (Set.Icc 0 T) t = 0) :=
  rfl
@[simp, grind =]
theorem isLocalAuxSystemOn_iff {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ} {f : ℝ → H}
    {u₀ : H} {T : ℝ} {v : ℝ → H} {vAux : Fin m → ℝ → H} :
    IsLocalAuxSystemOn B C A m a b f u₀ T v vAux ↔ (DifferentiableOn ℝ v (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧
      (∀ i, DifferentiableOn ℝ (vAux i) (Set.Icc 0 T)) ∧
      (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Icc 0 T)) (Set.Icc 0 T)) ∧
      v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
      (∀ t ∈ Set.Ioc 0 T,
        B (derivWithin v (Set.Icc 0 T) t) + ∑ i : Fin m, a i • C (vAux i t) + A (v t) = f t) ∧
      ∀ i, ∀ t ∈ Set.Ioc 0 T,
        derivWithin (vAux i) (Set.Icc 0 T) t + b i • vAux i t -
          derivWithin v (Set.Icc 0 T) t = 0) :=
  Iff.rfl

/-- Half-line solution predicate on `[0, ∞)` for the local auxiliary evolution system. -/
def IsLocalAuxSystem (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H) (u₀ : H)
    (v : ℝ → H) (vAux : Fin m → ℝ → H) : Prop :=
  DifferentiableOn ℝ v (Set.Ici 0) ∧ ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧
    (∀ i, DifferentiableOn ℝ (vAux i) (Set.Ici 0)) ∧
    (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Ici 0)) (Set.Ici 0)) ∧
    v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
    (∀ t > 0,
      B (derivWithin v (Set.Ici 0) t) + ∑ i : Fin m, a i • C (vAux i t) + A (v t) = f t) ∧
    ∀ i, ∀ t > 0,
      derivWithin (vAux i) (Set.Ici 0) t + b i • vAux i t - derivWithin v (Set.Ici 0) t = 0

theorem isLocalAuxSystem_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H)
    (u₀ : H) (v : ℝ → H) (vAux : Fin m → ℝ → H) :
    IsLocalAuxSystem B C A m a b f u₀ v vAux = (DifferentiableOn ℝ v (Set.Ici 0) ∧
      ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧
      (∀ i, DifferentiableOn ℝ (vAux i) (Set.Ici 0)) ∧
      (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Ici 0)) (Set.Ici 0)) ∧
      v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
      (∀ t > 0,
        B (derivWithin v (Set.Ici 0) t) + ∑ i : Fin m, a i • C (vAux i t) + A (v t) = f t) ∧
      ∀ i, ∀ t > 0,
        derivWithin (vAux i) (Set.Ici 0) t + b i • vAux i t - derivWithin v (Set.Ici 0) t = 0) :=
  rfl
@[simp, grind =]
theorem isLocalAuxSystem_iff {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ} {f : ℝ → H}
    {u₀ : H} {v : ℝ → H} {vAux : Fin m → ℝ → H} :
    IsLocalAuxSystem B C A m a b f u₀ v vAux ↔ (DifferentiableOn ℝ v (Set.Ici 0) ∧
      ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧
      (∀ i, DifferentiableOn ℝ (vAux i) (Set.Ici 0)) ∧
      (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Ici 0)) (Set.Ici 0)) ∧
      v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
      (∀ t > 0,
        B (derivWithin v (Set.Ici 0) t) + ∑ i : Fin m, a i • C (vAux i t) + A (v t) = f t) ∧
      ∀ i, ∀ t > 0,
        derivWithin (vAux i) (Set.Ici 0) t + b i • vAux i t - derivWithin v (Set.Ici 0) t = 0) :=
  Iff.rfl

/-- Finite-horizon solution predicate on `[0, T]` for the transformed symmetric local system. -/
def IsLocalTransformedSystemOn (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H)
    (u₀ : H) (T : ℝ) (v : ℝ → H) (vAux : Fin m → ℝ → H) : Prop :=
  DifferentiableOn ℝ v (Set.Icc 0 T) ∧ ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    (∀ i, DifferentiableOn ℝ (vAux i) (Set.Icc 0 T)) ∧
    (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Icc 0 T)) (Set.Icc 0 T)) ∧
    v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
    (∀ t ∈ Set.Ioc 0 T, (B + ∑ i : Fin m, (a i / b i) • C) (derivWithin v (Set.Icc 0 T) t) -
      (∑ i : Fin m, (a i / b i) • C (derivWithin (vAux i) (Set.Icc 0 T) t)) + A (v t) = f t) ∧
    ∀ i, ∀ t ∈ Set.Ioc 0 T,
      derivWithin (vAux i) (Set.Icc 0 T) t + b i • vAux i t - derivWithin v (Set.Icc 0 T) t = 0

theorem isLocalTransformedSystemOn_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    (f : ℝ → H) (u₀ : H) (T : ℝ) (v : ℝ → H) (vAux : Fin m → ℝ → H) :
    IsLocalTransformedSystemOn B C A m a b f u₀ T v vAux = (DifferentiableOn ℝ v (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧
      (∀ i, DifferentiableOn ℝ (vAux i) (Set.Icc 0 T)) ∧
      (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Icc 0 T)) (Set.Icc 0 T)) ∧
      v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
      (∀ t ∈ Set.Ioc 0 T, (B + ∑ i : Fin m, (a i / b i) • C) (derivWithin v (Set.Icc 0 T) t) -
        (∑ i : Fin m, (a i / b i) • C (derivWithin (vAux i) (Set.Icc 0 T) t)) + A (v t) = f t) ∧
      ∀ i, ∀ t ∈ Set.Ioc 0 T,
        derivWithin (vAux i) (Set.Icc 0 T) t + b i • vAux i t -
          derivWithin v (Set.Icc 0 T) t = 0) :=
  rfl
@[simp, grind =]
theorem isLocalTransformedSystemOn_iff {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ}
    {f : ℝ → H} {u₀ : H} {T : ℝ} {v : ℝ → H} {vAux : Fin m → ℝ → H} :
    IsLocalTransformedSystemOn B C A m a b f u₀ T v vAux ↔ (DifferentiableOn ℝ v (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧
      (∀ i, DifferentiableOn ℝ (vAux i) (Set.Icc 0 T)) ∧
      (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Icc 0 T)) (Set.Icc 0 T)) ∧
      v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
      (∀ t ∈ Set.Ioc 0 T, (B + ∑ i : Fin m, (a i / b i) • C) (derivWithin v (Set.Icc 0 T) t) -
        (∑ i : Fin m, (a i / b i) • C (derivWithin (vAux i) (Set.Icc 0 T) t)) + A (v t) = f t) ∧
      ∀ i, ∀ t ∈ Set.Ioc 0 T,
        derivWithin (vAux i) (Set.Icc 0 T) t + b i • vAux i t -
          derivWithin v (Set.Icc 0 T) t = 0) :=
  Iff.rfl

/-- Half-line solution predicate on `[0, ∞)` for the transformed symmetric local system. -/
def IsLocalTransformedSystem (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H)
    (u₀ : H) (v : ℝ → H) (vAux : Fin m → ℝ → H) : Prop :=
  DifferentiableOn ℝ v (Set.Ici 0) ∧ ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧
    (∀ i, DifferentiableOn ℝ (vAux i) (Set.Ici 0)) ∧
    (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Ici 0)) (Set.Ici 0)) ∧
    v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
    (∀ t > 0, (B + ∑ i : Fin m, (a i / b i) • C) (derivWithin v (Set.Ici 0) t) -
      (∑ i : Fin m, (a i / b i) • C (derivWithin (vAux i) (Set.Ici 0) t)) + A (v t) = f t) ∧
    ∀ i, ∀ t > 0,
      derivWithin (vAux i) (Set.Ici 0) t + b i • vAux i t - derivWithin v (Set.Ici 0) t = 0

theorem isLocalTransformedSystem_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H)
    (u₀ : H) (v : ℝ → H) (vAux : Fin m → ℝ → H) :
    IsLocalTransformedSystem B C A m a b f u₀ v vAux = (DifferentiableOn ℝ v (Set.Ici 0) ∧
      ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧
      (∀ i, DifferentiableOn ℝ (vAux i) (Set.Ici 0)) ∧
      (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Ici 0)) (Set.Ici 0)) ∧
      v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
      (∀ t > 0, (B + ∑ i : Fin m, (a i / b i) • C) (derivWithin v (Set.Ici 0) t) -
        (∑ i : Fin m, (a i / b i) • C (derivWithin (vAux i) (Set.Ici 0) t)) + A (v t) = f t) ∧
      ∀ i, ∀ t > 0,
        derivWithin (vAux i) (Set.Ici 0) t + b i • vAux i t - derivWithin v (Set.Ici 0) t = 0) :=
  rfl
@[simp, grind =]
theorem isLocalTransformedSystem_iff {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ}
    {f : ℝ → H} {u₀ : H} {v : ℝ → H} {vAux : Fin m → ℝ → H} :
    IsLocalTransformedSystem B C A m a b f u₀ v vAux ↔ (DifferentiableOn ℝ v (Set.Ici 0) ∧
      ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧
      (∀ i, DifferentiableOn ℝ (vAux i) (Set.Ici 0)) ∧
      (∀ i, ContinuousOn (derivWithin (vAux i) (Set.Ici 0)) (Set.Ici 0)) ∧
      v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
      (∀ t > 0, (B + ∑ i : Fin m, (a i / b i) • C) (derivWithin v (Set.Ici 0) t) -
        (∑ i : Fin m, (a i / b i) • C (derivWithin (vAux i) (Set.Ici 0) t)) + A (v t) = f t) ∧
      ∀ i, ∀ t > 0,
        derivWithin (vAux i) (Set.Ici 0) t + b i • vAux i t - derivWithin v (Set.Ici 0) t = 0) :=
  Iff.rfl

/-- Self-adjoint operator matrix `𝐁 : DirectSumSpace H m →L[ℝ] DirectSumSpace H m` acting as
`x ↦ (B x.fst + ∑_i (a_i / b_i) • C (x.fst - x.snd i), fun i ↦ (a_i / b_i) • C (x.snd i - x.fst))`.
-/
def blockOpB (B C : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) :
    DirectSumSpace H m →L[ℝ] DirectSumSpace H m :=
  ContinuousLinearMap.blockOp
    (B + ∑ i : Fin m, (a i / b i) • C)
    (-(∑ i : Fin m, ((a i / b i) • C) ∘L PiLp.proj 2 (fun _ : Fin m ↦ H) i))
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi (fun i : Fin m ↦ -((a i / b i) • C)))
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi
        (fun i : Fin m ↦ ((a i / b i) • C) ∘L PiLp.proj 2 (fun _ : Fin m ↦ H) i))

theorem blockOpB_def (B C : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) :
    blockOpB B C m a b = ContinuousLinearMap.blockOp (B + ∑ i : Fin m, (a i / b i) • C)
      (-(∑ i : Fin m, ((a i / b i) • C) ∘L PiLp.proj 2 (fun _ : Fin m ↦ H) i))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi (fun i : Fin m ↦ -((a i / b i) • C)))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi
          (fun i : Fin m ↦ ((a i / b i) • C) ∘L PiLp.proj 2 (fun _ : Fin m ↦ H) i)) := rfl
@[simp, grind =]
theorem blockOpB_apply (B C : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (x : DirectSumSpace H m) :
    blockOpB B C m a b x =
      blockVec m (B x.fst + ∑ i : Fin m, (a i / b i) • C (x.fst - x.snd i))
        (fun i ↦ (a i / b i) • C (x.snd i - x.fst)) := by
  rw [blockOpB_def, ContinuousLinearMap.blockOp_apply, blockVec_def]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [add_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_apply,
      PiLp.proj_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
    abel
  · ext i
    simp only [PiLp.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, neg_apply, smul_apply,
      PiLp.proj_apply, map_sub, smul_sub]
    abel

/-- Explicit first-row matrix representation of `blockOpB`:
`(blockOpB B C m a b x).fst = (B + ∑_i (a_i / b_i) • C) x.fst - ∑_i (a_i / b_i) • C (x.snd i)`. -/
theorem blockOpB_fst_eq (B C : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (x : DirectSumSpace H m) :
    (blockOpB B C m a b x).fst =
      (B + ∑ i : Fin m, (a i / b i) • C) x.fst - ∑ i : Fin m, (a i / b i) • C (x.snd i) := by
  rw [blockOpB_apply, blockVec_fst]
  simp only [add_apply, sum_apply, smul_apply, map_sub, smul_sub, Finset.sum_sub_distrib]; abel

/-- Explicit `(i + 1)`-st row matrix representation of `blockOpB`:
`(blockOpB B C m a b x).snd i = -(a_i / b_i) • C x.fst + (a_i / b_i) • C (x.snd i)`. -/
theorem blockOpB_snd_eq (B C : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (x : DirectSumSpace H m)
    (i : Fin m) :
    (blockOpB B C m a b x).snd i = -(a i / b i) • C x.fst + (a i / b i) • C (x.snd i) := by
  rw [blockOpB_apply, blockVec_snd_apply, map_sub, smul_sub, neg_smul]; abel

/-- Block-diagonal operator `𝐀 = diag(A, a_1 C, …, a_m C)` on `DirectSumSpace H m` acting as
`x ↦ (A x.fst, fun i ↦ a_i • C (x.snd i))`. -/
def blockOpA (A C : H →L[ℝ] H) (m : ℕ) (a : Fin m → ℝ) :
    DirectSumSpace H m →L[ℝ] DirectSumSpace H m :=
  ContinuousLinearMap.blockOp A 0 0
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi (fun i : Fin m ↦ (a i • C) ∘L PiLp.proj 2 (fun _ : Fin m ↦ H) i))

theorem blockOpA_def (A C : H →L[ℝ] H) (m : ℕ) (a : Fin m → ℝ) :
    blockOpA A C m a = ContinuousLinearMap.blockOp A 0 0
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi
          (fun i : Fin m ↦ (a i • C) ∘L PiLp.proj 2 (fun _ : Fin m ↦ H) i)) := rfl
@[simp, grind =]
theorem blockOpA_apply (A C : H →L[ℝ] H) (m : ℕ) (a : Fin m → ℝ) (x : DirectSumSpace H m) :
    blockOpA A C m a x = blockVec m (A x.fst) (fun i ↦ a i • C (x.snd i)) := by
  rw [blockOpA_def, ContinuousLinearMap.blockOp_apply, blockVec_def]
  refine WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by ext i; simp)

/-- Primary coordinate `(blockOpA A C m a x).fst = A x.fst`. -/
theorem blockOpA_fst (A C : H →L[ℝ] H) (m : ℕ) (a : Fin m → ℝ) (x : DirectSumSpace H m) :
    (blockOpA A C m a x).fst = A x.fst := by rw [blockOpA_apply, blockVec_fst]

/-- Auxiliary coordinate `(blockOpA A C m a x).snd i = a_i • C (x.snd i)`. -/
theorem blockOpA_snd_apply (A C : H →L[ℝ] H) (m : ℕ) (a : Fin m → ℝ) (x : DirectSumSpace H m)
    (i : Fin m) : (blockOpA A C m a x).snd i = a i • C (x.snd i) := by
  rw [blockOpA_apply, blockVec_snd_apply]

/-- Quadratic-form expansion of `⟪blockOpB B C m a b x, x⟫_ℝ`:
`⟪B x.fst, x.fst⟫_ℝ + ∑_i (a_i / b_i) * ⟪C (x.fst - x.snd i), x.fst - x.snd i⟫_ℝ`. -/
theorem inner_blockOpB_self (B C : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    (x : DirectSumSpace H m) :
    ⟪blockOpB B C m a b x, x⟫_ℝ =
      ⟪B x.fst, x.fst⟫_ℝ +
        ∑ i : Fin m, (a i / b i) * ⟪C (x.fst - x.snd i), x.fst - x.snd i⟫_ℝ := by
  rw [blockOpB_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, blockVec_fst, blockVec_snd, PiLp.inner_apply]
  rw [inner_add_left, sum_inner, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : x.snd i - x.fst = -(x.fst - x.snd i) := by abel
  rw [hsub, map_neg, smul_neg, real_inner_smul_left, inner_neg_left, real_inner_smul_left,
    inner_sub_right]; ring

/-- If `0 ≤ C` and `0 ≤ a_i / b_i` for every `i`, then
`⟪B x.fst, x.fst⟫_ℝ ≤ ⟪blockOpB B C m a b x, x⟫_ℝ`. -/
theorem inner_blockOpB_ge_inner_B {B C : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ}
    (hC : 0 ≤ C) (hab : ∀ i, 0 ≤ a i / b i) (x : DirectSumSpace H m) :
    ⟪B x.fst, x.fst⟫_ℝ ≤ ⟪blockOpB B C m a b x, x⟫_ℝ := by
  rw [inner_blockOpB_self]
  have hCp := ContinuousLinearMap.nonneg_iff_isPositive.mp hC
  have hsum : 0 ≤ ∑ i : Fin m, (a i / b i) * ⟪C (x.fst - x.snd i), x.fst - x.snd i⟫_ℝ := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hab i) ?_
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using
      hCp.re_inner_nonneg_left (x.fst - x.snd i)
  linarith

private lemma isSymmetric_blockOpB {B C : H →L[ℝ] H}
    (hB : B.IsSymmetric) (hC : C.IsSymmetric) (m : ℕ) (a b : Fin m → ℝ) :
    (blockOpB B C m a b).IsSymmetric := by
  have hBsym : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := hB
  have hCsym : ∀ u v, ⟪C u, v⟫_ℝ = ⟪u, C v⟫_ℝ := hC
  intro x y
  simp only [ContinuousLinearMap.coe_coe, blockOpB_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, blockVec_fst, blockVec_snd, PiLp.inner_apply, inner_add_left, inner_add_right,
    sum_inner, inner_sum]
  rw [add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hBsym x.fst y.fst]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [real_inner_smul_left, real_inner_smul_right, map_sub, inner_sub_left,
    inner_sub_right, hCsym x.fst y.fst, hCsym x.fst (y.snd i), hCsym (x.snd i) y.fst,
    hCsym (x.snd i) (y.snd i)]
  ring

/-- On a complete Hilbert space, if `B` and `C` are self-adjoint, then `blockOpB B C m a b` is
self-adjoint. -/
theorem isSelfAdjoint_blockOpB [CompleteSpace H] {B C : H →L[ℝ] H}
    (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C) (m : ℕ) (a b : Fin m → ℝ) :
    IsSelfAdjoint (blockOpB B C m a b) :=
  (isSymmetric_blockOpB hB.isSymmetric hC.isSymmetric m a b).isSelfAdjoint

/-- If `0 ≤ B`, `0 ≤ C`, and `0 ≤ a_i / b_i` for every `i`, then `0 ≤ blockOpB B C m a b`. -/
theorem nonneg_blockOpB {B C : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hab : ∀ i, 0 ≤ a i / b i) :
    0 ≤ blockOpB B C m a b := by
  have hBp := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  have hCp := ContinuousLinearMap.nonneg_iff_isPositive.mp hC
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  refine ⟨isSymmetric_blockOpB hBp.isSymmetric hCp.isSymmetric m a b, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  have hxB : 0 ≤ ⟪B x.fst, x.fst⟫_ℝ := by
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hBp.re_inner_nonneg_left x.fst
  exact hxB.trans (inner_blockOpB_ge_inner_B hC hab x)

private lemma isSymmetric_blockOpA {A C : H →L[ℝ] H}
    (hA : A.IsSymmetric) (hC : C.IsSymmetric) (m : ℕ) (a : Fin m → ℝ) :
    (blockOpA A C m a).IsSymmetric := by
  have hAsym : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := hA
  have hCsym : ∀ u v, ⟪C u, v⟫_ℝ = ⟪u, C v⟫_ℝ := hC
  intro x y
  simp only [ContinuousLinearMap.coe_coe, blockOpA_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, blockVec_fst, blockVec_snd, PiLp.inner_apply, hAsym x.fst y.fst]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [real_inner_smul_left, real_inner_smul_right, hCsym (x.snd i) (y.snd i)]

/-- On a complete Hilbert space, if `A` and `C` are self-adjoint, then `blockOpA A C m a` is
self-adjoint. -/
theorem isSelfAdjoint_blockOpA [CompleteSpace H] {A C : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hC : IsSelfAdjoint C) (m : ℕ) (a : Fin m → ℝ) :
    IsSelfAdjoint (blockOpA A C m a) :=
  (isSymmetric_blockOpA hA.isSymmetric hC.isSymmetric m a).isSelfAdjoint

/-- On a complete Hilbert space, if `A` and `C` are coercive and self-adjoint and `0 < a_i` for
all `i : Fin m` (including `m = 0`), then `blockOpA A C m a` is coercive and self-adjoint. -/
theorem isCoerciveSelfAdjoint_blockOpA [CompleteSpace H] {A C : H →L[ℝ] H} {νA νC : ℝ}
    {m : ℕ} {a : Fin m → ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hC : IsCoerciveSelfAdjoint C νC) (ha : ∀ i, 0 < a i) :
    ∃ ν > 0, IsCoerciveSelfAdjoint (blockOpA A C m a) ν := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨νA, hA.pos, isSelfAdjoint_blockOpA hA.isSelfAdjoint hC.isSelfAdjoint 0 a, hA.pos,
      fun x ↦ ?_⟩
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_empty, add_zero,
      blockOpA_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, blockVec_fst, blockVec_snd, PiLp.inner_apply,
      Fintype.sum_empty, add_zero]
    exact hA.coercive x.fst
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let amin : ℝ := Finset.univ.inf' hne a
    have hamin_pos : 0 < amin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ ha i
    let ν : ℝ := min νA (amin * νC)
    have hν_pos : 0 < ν := lt_min hA.pos (mul_pos hamin_pos hC.pos)
    refine ⟨ν, hν_pos, isSelfAdjoint_blockOpA hA.isSelfAdjoint hC.isSelfAdjoint m a, hν_pos,
      fun x ↦ ?_⟩
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_add, blockOpA_apply,
      WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, blockVec_fst, blockVec_snd, PiLp.inner_apply]
    refine add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (hA.coercive x.fst)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hai : amin ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
    have hνi : ν ≤ a i * νC :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hai hC.pos.le)
    rw [real_inner_smul_left]
    calc ν * ‖x.snd i‖ ^ 2
        ≤ (a i * νC) * ‖x.snd i‖ ^ 2 := mul_le_mul_of_nonneg_right hνi (sq_nonneg _)
      _ = a i * (νC * ‖x.snd i‖ ^ 2) := by ring
      _ ≤ a i * ⟪C (x.snd i), x.snd i⟫_ℝ :=
          mul_le_mul_of_nonneg_left (hC.coercive (x.snd i)) (ha i).le

/-- Decomposition of the `blockOpA`-weighted squared norm on `DirectSumSpace H m`: for
`0 ≤ A`, `0 ≤ C`, and `0 ≤ a_i`, `(blockOpA A C m a).deformedNorm (blockVec m v vAux) ^ 2`
equals `A.deformedNorm v ^ 2 + ∑_i a_i * C.deformedNorm (vAux i) ^ 2`. -/
theorem blockOpA_deformedNorm_sq_eq {A C : H →L[ℝ] H} {m : ℕ} {a : Fin m → ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : ∀ i, 0 ≤ a i) (v : H) (vAux : Fin m → H) :
    (blockOpA A C m a).deformedNorm (blockVec m v vAux) ^ 2 =
      A.deformedNorm v ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (vAux i) ^ 2 := by
  have hAp := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hCp := ContinuousLinearMap.nonneg_iff_isPositive.mp hC
  have hblk_nn : 0 ≤ blockOpA A C m a := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
    refine ⟨isSymmetric_blockOpA hAp.isSymmetric hCp.isSymmetric m a, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, blockOpA_apply,
      WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, blockVec_fst, blockVec_snd, PiLp.inner_apply]
    have hxA : 0 ≤ ⟪A x.fst, x.fst⟫_ℝ := by
      simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hAp.re_inner_nonneg_left x.fst
    refine add_nonneg hxA (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [real_inner_smul_left]
    refine mul_nonneg (ha i) ?_
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hCp.re_inner_nonneg_left (x.snd i)
  rw [deformedNorm_sq_eq_inner hblk_nn, deformedNorm_sq_eq_inner hA, blockOpA_apply, inner_blockVec]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockVec_snd_apply, real_inner_smul_left, deformedNorm_sq_eq_inner hC]

/-- Finite-horizon solution predicate on `[0, T]` for `𝐁 V'(t) + 𝐀 V(t) = (f(t), 0)`. -/
def IsVectorCauchySolOn (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H) (u₀ : H)
    (T : ℝ) (V : ℝ → DirectSumSpace H m) : Prop :=
  DifferentiableOn ℝ V (Set.Icc 0 T) ∧ ContinuousOn (derivWithin V (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    V 0 = blockVec m u₀ 0 ∧ ∀ t ∈ Set.Ioc 0 T,
      blockOpB B C m a b (derivWithin V (Set.Icc 0 T) t) + blockOpA A C m a (V t) =
        blockVec m (f t) 0

theorem isVectorCauchySolOn_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H)
    (u₀ : H) (T : ℝ) (V : ℝ → DirectSumSpace H m) :
    IsVectorCauchySolOn B C A m a b f u₀ T V = (DifferentiableOn ℝ V (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin V (Set.Icc 0 T)) (Set.Icc 0 T) ∧ V 0 = blockVec m u₀ 0 ∧
      ∀ t ∈ Set.Ioc 0 T, blockOpB B C m a b (derivWithin V (Set.Icc 0 T) t) +
        blockOpA A C m a (V t) = blockVec m (f t) 0) := rfl
@[simp, grind =]
theorem isVectorCauchySolOn_iff {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ} {f : ℝ → H}
    {u₀ : H} {T : ℝ} {V : ℝ → DirectSumSpace H m} :
    IsVectorCauchySolOn B C A m a b f u₀ T V ↔ (DifferentiableOn ℝ V (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin V (Set.Icc 0 T)) (Set.Icc 0 T) ∧ V 0 = blockVec m u₀ 0 ∧
      ∀ t ∈ Set.Ioc 0 T, blockOpB B C m a b (derivWithin V (Set.Icc 0 T) t) +
        blockOpA A C m a (V t) = blockVec m (f t) 0) := Iff.rfl

/-- Half-line solution predicate on `[0, ∞)` for `𝐁 V'(t) + 𝐀 V(t) = (f(t), 0)`. -/
def IsVectorCauchySol (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H) (u₀ : H)
    (V : ℝ → DirectSumSpace H m) : Prop :=
  DifferentiableOn ℝ V (Set.Ici 0) ∧ ContinuousOn (derivWithin V (Set.Ici 0)) (Set.Ici 0) ∧
    V 0 = blockVec m u₀ 0 ∧ ∀ t > 0,
      blockOpB B C m a b (derivWithin V (Set.Ici 0) t) + blockOpA A C m a (V t) =
        blockVec m (f t) 0

theorem isVectorCauchySol_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (f : ℝ → H)
    (u₀ : H) (V : ℝ → DirectSumSpace H m) :
    IsVectorCauchySol B C A m a b f u₀ V = (DifferentiableOn ℝ V (Set.Ici 0) ∧
      ContinuousOn (derivWithin V (Set.Ici 0)) (Set.Ici 0) ∧ V 0 = blockVec m u₀ 0 ∧ ∀ t > 0,
      blockOpB B C m a b (derivWithin V (Set.Ici 0) t) + blockOpA A C m a (V t) =
        blockVec m (f t) 0) := rfl
@[simp, grind =]
theorem isVectorCauchySol_iff {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ} {f : ℝ → H}
    {u₀ : H} {V : ℝ → DirectSumSpace H m} :
    IsVectorCauchySol B C A m a b f u₀ V ↔ (DifferentiableOn ℝ V (Set.Ici 0) ∧
      ContinuousOn (derivWithin V (Set.Ici 0)) (Set.Ici 0) ∧ V 0 = blockVec m u₀ 0 ∧ ∀ t > 0,
      blockOpB B C m a b (derivWithin V (Set.Ici 0) t) + blockOpA A C m a (V t) =
        blockVec m (f t) 0) := Iff.rfl

end DirectSumAnalysis

end LocalTransformationAndBlockOperators

/-! ### 4. Weighted Two-Level Difference Schemes and Explicit Decoupling -/

section TwoLevelSchemes

section SigmaWeight

/-- Weighted two-level combination `y^{n + σ} = σ • b + (1 - σ) • a` expressed via
`NumericalAnalysis.thetaWeight (2 * σ - 1) a b`. -/
def sigmaWeight {E : Type*} [AddCommMonoid E] [Module ℝ E] (σ : ℝ) (a b : E) : E :=
  NumericalAnalysis.thetaWeight (2 * σ - 1) a b

theorem sigmaWeight_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (σ : ℝ) (a b : E) :
    sigmaWeight σ a b = NumericalAnalysis.thetaWeight (2 * σ - 1) a b := rfl

/-- Explicit affine combination `sigmaWeight σ a b = σ • b + (1 - σ) • a`. -/
theorem sigmaWeight_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] (σ : ℝ) (a b : E) :
    sigmaWeight σ a b = σ • b + (1 - σ) • a := by
  rw [sigmaWeight_def, NumericalAnalysis.thetaWeight_def]
  have h1 : (1 + (2 * σ - 1)) / 2 = σ := by ring
  have h2 : (1 - (2 * σ - 1)) / 2 = 1 - σ := by ring
  rw [h1, h2]

@[simp, grind =] theorem sigmaWeight_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (a b : E) :
    sigmaWeight 1 a b = b := by rw [sigmaWeight_eq, one_smul, sub_self, zero_smul, add_zero]
@[simp, grind =] theorem sigmaWeight_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (a b : E) :
    sigmaWeight 0 a b = a := by rw [sigmaWeight_eq, zero_smul, sub_zero, one_smul, zero_add]

/-- Symmetric Crank–Nicolson average `sigmaWeight (1 / 2) a b = (1 / 2) • (a + b)`. -/
theorem sigmaWeight_half {E : Type*} [AddCommMonoid E] [Module ℝ E] (a b : E) :
    sigmaWeight (1 / 2 : ℝ) a b = (1 / 2 : ℝ) • (a + b) := by
  rw [sigmaWeight_def]
  have h : 2 * (1 / 2 : ℝ) - 1 = 0 := by ring
  rw [h, NumericalAnalysis.thetaWeight_zero]

/-- Any `ℝ`-linear map commutes with `sigmaWeight`. -/
theorem map_sigmaWeight {E E' F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid E'] [Module ℝ E'] [FunLike F E E'] [LinearMapClass F ℝ E E']
    (g : F) (σ : ℝ) (a b : E) : g (sigmaWeight σ a b) = sigmaWeight σ (g a) (g b) :=
  NumericalAnalysis.map_thetaWeight g (2 * σ - 1) a b

/-- Exact real inner-product energy identity for `sigmaWeight`:
`⟪b - a, sigmaWeight σ a b⟫_ℝ = (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) + (σ - 1 / 2) * ‖b - a‖ ^ 2`. -/
theorem inner_sub_sigmaWeight {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : ℝ) (a b : H) :
    ⟪b - a, sigmaWeight σ a b⟫_ℝ =
      (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖a‖ ^ 2) + (σ - 1 / 2 : ℝ) * ‖b - a‖ ^ 2 := by
  rw [sigmaWeight_def, NumericalAnalysis.inner_sub_thetaWeight]
  have h : (2 * σ - 1) / 2 = σ - 1 / 2 := by ring
  rw [h]

end SigmaWeight

section DifferenceSchemePredicates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Vector two-level operator-difference scheme with weight `σ` and step `τ` in
`DirectSumSpace H m`. -/
def IsVectorTwoLevelScheme (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (fσ : ℕ → H) (u₀ : H) (Y : ℕ → DirectSumSpace H m) : Prop :=
  Y 0 = blockVec m u₀ 0 ∧ ∀ n : ℕ,
    blockOpB B C m a b ((1 / τ) • (Y (n + 1) - Y n)) +
      blockOpA A C m a (sigmaWeight σ (Y n) (Y (n + 1))) = blockVec m (fσ n) 0

theorem isVectorTwoLevelScheme_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (fσ : ℕ → H) (u₀ : H) (Y : ℕ → DirectSumSpace H m) :
    IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀ Y = (Y 0 = blockVec m u₀ 0 ∧ ∀ n : ℕ,
      blockOpB B C m a b ((1 / τ) • (Y (n + 1) - Y n)) +
        blockOpA A C m a (sigmaWeight σ (Y n) (Y (n + 1))) = blockVec m (fσ n) 0) := rfl
@[simp, grind =]
theorem isVectorTwoLevelScheme_iff {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ}
    {fσ : ℕ → H} {u₀ : H} {Y : ℕ → DirectSumSpace H m} :
    IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀ Y ↔ (Y 0 = blockVec m u₀ 0 ∧ ∀ n : ℕ,
      blockOpB B C m a b ((1 / τ) • (Y (n + 1) - Y n)) +
        blockOpA A C m a (sigmaWeight σ (Y n) (Y (n + 1))) = blockVec m (fσ n) 0) := Iff.rfl

/-- Componentwise two-level operator-difference scheme for `y : ℕ → H` and `yAux : Fin m → ℕ → H`
with weight `σ` and step `τ`. -/
def IsComponentTwoLevelScheme (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (fσ : ℕ → H) (u₀ : H) (y : ℕ → H) (yAux : Fin m → ℕ → H) : Prop :=
  y 0 = u₀ ∧ (∀ i, yAux i 0 = 0) ∧
    (∀ n : ℕ, (B + ∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y (n + 1) - y n)) -
      (∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux i (n + 1) - yAux i n))) +
      A (sigmaWeight σ (y n) (y (n + 1))) = fσ n) ∧
    ∀ i : Fin m, ∀ n : ℕ, (1 / τ) • (yAux i (n + 1) - yAux i n) +
      b i • sigmaWeight σ (yAux i n) (yAux i (n + 1)) - (1 / τ) • (y (n + 1) - y n) = 0

theorem isComponentTwoLevelScheme_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (fσ : ℕ → H) (u₀ : H) (y : ℕ → H) (yAux : Fin m → ℕ → H) :
    IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ y yAux = (y 0 = u₀ ∧ (∀ i, yAux i 0 = 0) ∧
      (∀ n : ℕ, (B + ∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y (n + 1) - y n)) -
        (∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux i (n + 1) - yAux i n))) +
        A (sigmaWeight σ (y n) (y (n + 1))) = fσ n) ∧
      ∀ i : Fin m, ∀ n : ℕ, (1 / τ) • (yAux i (n + 1) - yAux i n) +
        b i • sigmaWeight σ (yAux i n) (yAux i (n + 1)) - (1 / τ) • (y (n + 1) - y n) = 0) := rfl
@[simp, grind =]
theorem isComponentTwoLevelScheme_iff {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ}
    {fσ : ℕ → H} {u₀ : H} {y : ℕ → H} {yAux : Fin m → ℕ → H} :
    IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ y yAux ↔ (y 0 = u₀ ∧ (∀ i, yAux i 0 = 0) ∧
      (∀ n : ℕ, (B + ∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y (n + 1) - y n)) -
        (∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux i (n + 1) - yAux i n))) +
        A (sigmaWeight σ (y n) (y (n + 1))) = fσ n) ∧
      ∀ i : Fin m, ∀ n : ℕ, (1 / τ) • (yAux i (n + 1) - yAux i n) +
        b i • sigmaWeight σ (yAux i n) (yAux i (n + 1)) - (1 / τ) • (y (n + 1) - y n) = 0) :=
  Iff.rfl

/-- Explicit auxiliary shift `χ_i^n = (1 / (1 + σ b_i τ)) • ((1 - (1 - σ) b_i τ) • y_i^n - y^n)`.
-/
def decoupleChiAux (b_i σ τ : ℝ) (y_i y : H) : H :=
  (1 / (1 + σ * b_i * τ)) • ((1 - (1 - σ) * b_i * τ) • y_i - y)

theorem decoupleChiAux_def (b_i σ τ : ℝ) (y_i y : H) :
    decoupleChiAux b_i σ τ y_i y =
      (1 / (1 + σ * b_i * τ)) • ((1 - (1 - σ) * b_i * τ) • y_i - y) := rfl
@[simp, grind =] theorem decoupleChiAux_apply (b_i σ τ : ℝ) (y_i y : H) :
    decoupleChiAux b_i σ τ y_i y =
      (1 / (1 + σ * b_i * τ)) • ((1 - (1 - σ) * b_i * τ) • y_i - y) := rfl

/-- Scalar memory-coupling coefficient `μ = ∑_{i = 0}^{m - 1} a_i / (1 + σ b_i τ)`. -/
def decoupleMu (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ) : ℝ :=
  ∑ i : Fin m, a i / (1 + σ * b i * τ)

theorem decoupleMu_def (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ) :
    decoupleMu m a b σ τ = ∑ i : Fin m, a i / (1 + σ * b i * τ) := rfl
@[simp, grind =] theorem decoupleMu_apply (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ) :
    decoupleMu m a b σ τ = ∑ i : Fin m, a i / (1 + σ * b i * τ) := rfl

/-- Right-hand side `χ^n` of the decoupled time-step equation
`(B + (σ * τ) • (μ • C + A)) y^{n+1} = χ^n`. -/
def decoupleChi (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ) (fσ y : H)
    (yAux : Fin m → H) : H :=
  τ • fσ + (B - ((1 - σ) * τ) • A) y +
    ∑ i : Fin m, (a i / b i) • C (y - yAux i + decoupleChiAux (b i) σ τ (yAux i) y)

theorem decoupleChi_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ) (fσ y : H)
    (yAux : Fin m → H) : decoupleChi B C A m a b σ τ fσ y yAux = τ • fσ +
      (B - ((1 - σ) * τ) • A) y +
      ∑ i : Fin m, (a i / b i) • C (y - yAux i + decoupleChiAux (b i) σ τ (yAux i) y) := rfl
@[simp, grind =]
theorem decoupleChi_apply (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ) (fσ y : H)
    (yAux : Fin m → H) : decoupleChi B C A m a b σ τ fσ y yAux = τ • fσ +
      (B - ((1 - σ) * τ) • A) y +
      ∑ i : Fin m, (a i / b i) • C (y - yAux i + decoupleChiAux (b i) σ τ (yAux i) y) := rfl

end DifferenceSchemePredicates

end TwoLevelSchemes

end Papers.arxiv_2111_05121

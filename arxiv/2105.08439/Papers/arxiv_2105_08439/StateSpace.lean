module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.Poincare
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Ambient Space `X`, Physical State Space `X₀`, and Complexification

This module formalizes the energy-weighted ambient Hilbert space `X`, its closed compatibility
hyperplane `X₀ = {ξ ∈ X : p = u(l₀)}`, and the complexified physical state space `X_{0,ℂ}`
(`arXiv:2105.08439`).

## Main declarations

* `Papers.arxiv_2105_08439.BeamAmbientSpace`: ambient Hilbert space
  `X = \overset{\circ}{H}^2(0, l) × L^2(0, l) × ℝ^2` with energy-weighted inner product and
  isometry `BeamAmbientSpace.weightedEquiv`.
* `Papers.arxiv_2105_08439.compatibilityMap`,
  `Papers.arxiv_2105_08439.compatibilitySubmodule`,
  `Papers.arxiv_2105_08439.BeamStateSpace`: the closed physical compatibility hyperplane
  `X₀ = {ξ ∈ X : p = u(l₀)}`, shown to be a separable infinite-dimensional real Hilbert space
  strictly contained in `X` (`incompatible_lumped_witness_not_mem`).
* `Papers.arxiv_2105_08439.BeamStateComplex`: the complexified Hilbert state space `X_{0,ℂ}`.

## Source correspondence

* `Asymptotic.tex`:
  * Section 3 (`lines 153–171`): `BeamAmbientSpace`, `BeamAmbientSpace.inner_def`,
    `BeamAmbientSpace.norm_sq_def`, `BeamAmbientSpace.weightedEquiv`.
  * Section 3 (`lines 173–187, 238–265`): `compatibilityMap`, `compatibilitySubmodule`,
    `BeamStateSpace`, `BeamStateComplex`.
  * Section 3 (`line 351`): `BeamAmbientSpace.norm_sq_def`.

## Formalization Notes

In `Asymptotic.tex` (Section 3, line 153), the ambient Hilbert space
`X = \overset{\circ}{H}^2(0, l) × L^2(0, l) × ℝ^2` omits the compatibility constraint `p = u(l₀)`.
Every vector in `D(\tilde{A})` (lines 173–187) and in the range of the constructed inverses
(lines 238–265, 399–424) satisfies `p = u(l₀)`, defining a proper closed hyperplane
`X₀ = compatibilitySubmodule P ⊊ X` (witnessed by
`(⟨0, 0, 1, 0⟩ : BeamAmbientSpace P) ∉ compatibilitySubmodule P`).
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2105_08439

open TauCeti

/-! ### Section 3: Ambient Hilbert space `X`, physical subspace `X₀`, and complexification -/

section StateSpaces

@[expose] public section

/-- Ambient Hilbert state space `X = \overset{\circ}{H}^2(0, l) × L^2(0, l) × ℝ^2`, representing
beam deflection `u`, beam velocity `v`, shaker displacement `p`, and shaker velocity `q`. -/
@[ext]
structure BeamAmbientSpace {k : ℕ} (P : BeamShaker k) where
  /-- Beam cross-sectional deflection `u ∈ \overset{\circ}{H}^2(0, l)`. -/
  u : BeamDeflection P.l
  /-- Beam cross-sectional velocity `v ∈ L^2(0, l)`. -/
  v : L2Interval P.l
  /-- Shaker displacement `p ∈ ℝ`. -/
  p : ℝ
  /-- Shaker velocity `q ∈ ℝ`. -/
  q : ℝ

end

public section

instance {k : ℕ} (P : BeamShaker k) : Zero (BeamAmbientSpace P) := ⟨⟨0, 0, 0, 0⟩⟩
instance {k : ℕ} (P : BeamShaker k) : Add (BeamAmbientSpace P) :=
  ⟨fun x y ↦ ⟨x.u + y.u, x.v + y.v, x.p + y.p, x.q + y.q⟩⟩
instance {k : ℕ} (P : BeamShaker k) : Neg (BeamAmbientSpace P) :=
  ⟨fun x ↦ ⟨-x.u, -x.v, -x.p, -x.q⟩⟩
instance {k : ℕ} (P : BeamShaker k) : Sub (BeamAmbientSpace P) :=
  ⟨fun x y ↦ ⟨x.u - y.u, x.v - y.v, x.p - y.p, x.q - y.q⟩⟩
instance {k : ℕ} (P : BeamShaker k) : SMul ℕ (BeamAmbientSpace P) :=
  ⟨fun n x ↦ ⟨n • x.u, n • x.v, n • x.p, n • x.q⟩⟩
instance {k : ℕ} (P : BeamShaker k) : SMul ℤ (BeamAmbientSpace P) :=
  ⟨fun z x ↦ ⟨z • x.u, z • x.v, z • x.p, z • x.q⟩⟩
instance {k : ℕ} (P : BeamShaker k) : SMul ℝ (BeamAmbientSpace P) :=
  ⟨fun c x ↦ ⟨c • x.u, c • x.v, c • x.p, c • x.q⟩⟩

instance {k : ℕ} (P : BeamShaker k) : AddCommGroup (BeamAmbientSpace P) :=
  Function.Injective.addCommGroup
    (fun x : BeamAmbientSpace P ↦ (x.u, x.v, x.p, x.q))
    (fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact BeamAmbientSpace.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {k : ℕ} (P : BeamShaker k) : Module ℝ (BeamAmbientSpace P) :=
  Function.Injective.module ℝ
    { toFun := fun x : BeamAmbientSpace P ↦ (x.u, x.v, x.p, x.q)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦
      BeamAmbientSpace.ext (congrArg Prod.fst h) (congrArg (fun t ↦ t.2.1) h)
        (congrArg (fun t ↦ t.2.2.1) h) (congrArg (fun t ↦ t.2.2.2) h))
    (fun _ _ ↦ rfl)

@[simp] theorem BeamAmbientSpace.u_zero {k : ℕ} (P : BeamShaker k) :
    (0 : BeamAmbientSpace P).u = 0 := rfl
@[simp] theorem BeamAmbientSpace.v_zero {k : ℕ} (P : BeamShaker k) :
    (0 : BeamAmbientSpace P).v = 0 := rfl
@[simp] theorem BeamAmbientSpace.p_zero {k : ℕ} (P : BeamShaker k) :
    (0 : BeamAmbientSpace P).p = 0 := rfl
@[simp] theorem BeamAmbientSpace.q_zero {k : ℕ} (P : BeamShaker k) :
    (0 : BeamAmbientSpace P).q = 0 := rfl
@[simp] theorem BeamAmbientSpace.u_add {k : ℕ} {P : BeamShaker k} (x y : BeamAmbientSpace P) :
    (x + y).u = x.u + y.u := rfl
@[simp] theorem BeamAmbientSpace.v_add {k : ℕ} {P : BeamShaker k} (x y : BeamAmbientSpace P) :
    (x + y).v = x.v + y.v := rfl
@[simp] theorem BeamAmbientSpace.p_add {k : ℕ} {P : BeamShaker k} (x y : BeamAmbientSpace P) :
    (x + y).p = x.p + y.p := rfl
@[simp] theorem BeamAmbientSpace.q_add {k : ℕ} {P : BeamShaker k} (x y : BeamAmbientSpace P) :
    (x + y).q = x.q + y.q := rfl
@[simp] theorem BeamAmbientSpace.u_neg {k : ℕ} {P : BeamShaker k} (x : BeamAmbientSpace P) :
    (-x).u = -x.u := rfl
@[simp] theorem BeamAmbientSpace.v_neg {k : ℕ} {P : BeamShaker k} (x : BeamAmbientSpace P) :
    (-x).v = -x.v := rfl
@[simp] theorem BeamAmbientSpace.p_neg {k : ℕ} {P : BeamShaker k} (x : BeamAmbientSpace P) :
    (-x).p = -x.p := rfl
@[simp] theorem BeamAmbientSpace.q_neg {k : ℕ} {P : BeamShaker k} (x : BeamAmbientSpace P) :
    (-x).q = -x.q := rfl
@[simp] theorem BeamAmbientSpace.u_sub {k : ℕ} {P : BeamShaker k} (x y : BeamAmbientSpace P) :
    (x - y).u = x.u - y.u := rfl
@[simp] theorem BeamAmbientSpace.v_sub {k : ℕ} {P : BeamShaker k} (x y : BeamAmbientSpace P) :
    (x - y).v = x.v - y.v := rfl
@[simp] theorem BeamAmbientSpace.p_sub {k : ℕ} {P : BeamShaker k} (x y : BeamAmbientSpace P) :
    (x - y).p = x.p - y.p := rfl
@[simp] theorem BeamAmbientSpace.q_sub {k : ℕ} {P : BeamShaker k} (x y : BeamAmbientSpace P) :
    (x - y).q = x.q - y.q := rfl
@[simp] theorem BeamAmbientSpace.u_smul {k : ℕ} {P : BeamShaker k} (c : ℝ)
    (x : BeamAmbientSpace P) : (c • x).u = c • x.u := rfl
@[simp] theorem BeamAmbientSpace.v_smul {k : ℕ} {P : BeamShaker k} (c : ℝ)
    (x : BeamAmbientSpace P) : (c • x).v = c • x.v := rfl
@[simp] theorem BeamAmbientSpace.p_smul {k : ℕ} {P : BeamShaker k} (c : ℝ)
    (x : BeamAmbientSpace P) : (c • x).p = c * x.p := rfl
@[simp] theorem BeamAmbientSpace.q_smul {k : ℕ} {P : BeamShaker k} (c : ℝ)
    (x : BeamAmbientSpace P) : (c • x).q = c * x.q := rfl

@[no_expose] instance {k : ℕ} (P : BeamShaker k) :
    InnerProductSpace.Core ℝ (BeamAmbientSpace P) where
  inner x y :=
    P.E * P.I * ⟪x.u, y.u⟫_ℝ + P.rho * ⟪x.v, y.v⟫_ℝ + P.kappa * (x.p * y.p) + P.m * (x.q * y.q)
  conj_inner_symm x y := by
    simp only [conj_trivial, real_inner_comm]
    ring
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    have hEI : 0 ≤ P.E * P.I := (mul_pos P.E_pos P.I_pos).le
    have hu : 0 ≤ ⟪x.u, x.u⟫_ℝ := real_inner_self_nonneg
    have hv : 0 ≤ ⟪x.v, x.v⟫_ℝ := real_inner_self_nonneg
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hEI hu) (mul_nonneg P.rho_pos.le hv))
      (mul_nonneg P.kappa_pos.le (mul_self_nonneg _)))
      (mul_nonneg P.m_pos.le (mul_self_nonneg _))
  add_left x y z := by
    simp only [BeamAmbientSpace.u_add, BeamAmbientSpace.v_add, BeamAmbientSpace.p_add,
      BeamAmbientSpace.q_add, inner_add_left]
    ring
  smul_left x y c := by
    simp only [BeamAmbientSpace.u_smul, BeamAmbientSpace.v_smul, BeamAmbientSpace.p_smul,
      BeamAmbientSpace.q_smul, real_inner_smul_left, conj_trivial]
    ring
  definite x h := by
    have hEI : 0 < P.E * P.I := mul_pos P.E_pos P.I_pos
    have hu : 0 ≤ P.E * P.I * ⟪x.u, x.u⟫_ℝ := mul_nonneg hEI.le real_inner_self_nonneg
    have hv : 0 ≤ P.rho * ⟪x.v, x.v⟫_ℝ := mul_nonneg P.rho_pos.le real_inner_self_nonneg
    have hp : 0 ≤ P.kappa * (x.p * x.p) := mul_nonneg P.kappa_pos.le (mul_self_nonneg _)
    have hq : 0 ≤ P.m * (x.q * x.q) := mul_nonneg P.m_pos.le (mul_self_nonneg _)
    have hu0 : ⟪x.u, x.u⟫_ℝ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hEI.ne'
    have hv0 : ⟪x.v, x.v⟫_ℝ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left P.rho_pos.ne'
    have hp0 : x.p * x.p = 0 := (mul_eq_zero.mp (by linarith)).resolve_left P.kappa_pos.ne'
    have hq0 : x.q * x.q = 0 := (mul_eq_zero.mp (by linarith)).resolve_left P.m_pos.ne'
    exact BeamAmbientSpace.ext
      ((inner_self_eq_zero (E := BeamDeflection P.l)).mp hu0)
      ((inner_self_eq_zero (E := L2Interval P.l)).mp hv0)
      (mul_self_eq_zero.mp hp0) (mul_self_eq_zero.mp hq0)

instance {k : ℕ} (P : BeamShaker k) : NormedAddCommGroup (BeamAmbientSpace P) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance {k : ℕ} (P : BeamShaker k) : InnerProductSpace ℝ (BeamAmbientSpace P) :=
  InnerProductSpace.ofCore _

/-- Weighted inner product formula on `BeamAmbientSpace P`. -/
theorem BeamAmbientSpace.inner_def {k : ℕ} (P : BeamShaker k) (x y : BeamAmbientSpace P) :
    ⟪x, y⟫_ℝ =
      P.E * P.I * ⟪x.u, y.u⟫_ℝ + P.rho * ⟪x.v, y.v⟫_ℝ +
        P.kappa * (x.p * y.p) + P.m * (x.q * y.q) := (rfl)

/-- Weighted squared energy norm formula on `BeamAmbientSpace P`. -/
theorem BeamAmbientSpace.norm_sq_def {k : ℕ} (P : BeamShaker k) (x : BeamAmbientSpace P) :
    ‖x‖ ^ 2 =
      P.E * P.I * ‖x.u‖ ^ 2 + P.rho * ‖x.v‖ ^ 2 + P.kappa * x.p ^ 2 + P.m * x.q ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, BeamAmbientSpace.inner_def]
  simp only [real_inner_self_eq_norm_sq, sq]

/-- Linear isometric equivalence between `BeamAmbientSpace P` and the weighted `L^2` product
`L^2(0, l) × L^2(0, l) × ℝ^2`. -/
def BeamAmbientSpace.weightedEquiv {k : ℕ} (P : BeamShaker k) :
    BeamAmbientSpace P ≃ₗᵢ[ℝ]
      WithLp 2 (L2Interval P.l × WithLp 2 (L2Interval P.l × WithLp 2 (ℝ × ℝ))) where
  toFun x := WithLp.toLp 2
    (Real.sqrt (P.E * P.I) • x.u.secondDeriv,
      WithLp.toLp 2 (Real.sqrt P.rho • x.v,
        WithLp.toLp 2 (Real.sqrt P.kappa * x.p, Real.sqrt P.m * x.q)))
  invFun w :=
    { u := (BeamDeflection.secondDerivEquiv P.l_pos).symm ((Real.sqrt (P.E * P.I))⁻¹ • w.fst)
      v := (Real.sqrt P.rho)⁻¹ • w.snd.fst
      p := (Real.sqrt P.kappa)⁻¹ * w.snd.snd.fst
      q := (Real.sqrt P.m)⁻¹ * w.snd.snd.snd }
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [smul_add]
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · simp [smul_add]
      · apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [mul_add]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change Real.sqrt (P.E * P.I) • (c • x.u).secondDeriv =
        c • (Real.sqrt (P.E * P.I) • x.u.secondDeriv)
      rw [BeamDeflection.secondDeriv_smul, smul_comm]
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change Real.sqrt P.rho • (c • x.v) = c • (Real.sqrt P.rho • x.v)
        exact smul_comm (Real.sqrt P.rho) c x.v
      · apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [smul_eq_mul, mul_left_comm]
  left_inv x := by
    have hsEI : Real.sqrt (P.E * P.I) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos P.E_pos P.I_pos)).ne'
    have hsrho : Real.sqrt P.rho ≠ 0 := (Real.sqrt_pos.mpr P.rho_pos).ne'
    have hskappa : Real.sqrt P.kappa ≠ 0 := (Real.sqrt_pos.mpr P.kappa_pos).ne'
    have hsm : Real.sqrt P.m ≠ 0 := (Real.sqrt_pos.mpr P.m_pos).ne'
    apply BeamAmbientSpace.ext
    · apply BeamDeflection.secondDeriv_injective P.l
      simp [smul_smul, inv_mul_cancel₀ hsEI]
    · simp [smul_smul, inv_mul_cancel₀ hsrho]
    · simp [inv_mul_cancel_left₀ hskappa]
    · simp [inv_mul_cancel_left₀ hsm]
  right_inv w := by
    have hsEI : Real.sqrt (P.E * P.I) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos P.E_pos P.I_pos)).ne'
    have hsrho : Real.sqrt P.rho ≠ 0 := (Real.sqrt_pos.mpr P.rho_pos).ne'
    have hskappa : Real.sqrt P.kappa ≠ 0 := (Real.sqrt_pos.mpr P.kappa_pos).ne'
    have hsm : Real.sqrt P.m ≠ 0 := (Real.sqrt_pos.mpr P.m_pos).ne'
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [smul_smul, mul_inv_cancel₀ hsEI]
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · simp [smul_smul, mul_inv_cancel₀ hsrho]
      · apply WithLp.ofLp_injective 2
        apply Prod.ext
        · simp [mul_inv_cancel_left₀ hskappa]
        · simp [mul_inv_cancel_left₀ hsm]
  norm_map' x := by
    change ‖WithLp.toLp 2 (Real.sqrt (P.E * P.I) • x.u.secondDeriv,
      WithLp.toLp 2 (Real.sqrt P.rho • x.v,
        WithLp.toLp 2 (Real.sqrt P.kappa * x.p, Real.sqrt P.m * x.q)))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), BeamAmbientSpace.norm_sq_def]
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (mul_pos P.E_pos P.I_pos).le,
      Real.sq_sqrt P.rho_pos.le, Real.sq_sqrt P.kappa_pos.le, Real.sq_sqrt P.m_pos.le,
      BeamDeflection.norm_def]
    ring

/-- Evaluation formula for `BeamAmbientSpace.weightedEquiv`. -/
theorem BeamAmbientSpace.weightedEquiv_apply {k : ℕ} (P : BeamShaker k)
    (x : BeamAmbientSpace P) :
    BeamAmbientSpace.weightedEquiv P x = WithLp.toLp 2
      (Real.sqrt (P.E * P.I) • x.u.secondDeriv,
        WithLp.toLp 2 (Real.sqrt P.rho • x.v,
          WithLp.toLp 2 (Real.sqrt P.kappa * x.p, Real.sqrt P.m * x.q))) := (rfl)

instance {k : ℕ} (P : BeamShaker k) : CompleteSpace (BeamAmbientSpace P) :=
  (BeamAmbientSpace.weightedEquiv P).toIsometryEquiv.completeSpace

instance {k : ℕ} (P : BeamShaker k) : SecondCountableTopology (BeamAmbientSpace P) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact (BeamAmbientSpace.weightedEquiv P).isometry.isEmbedding.secondCountableTopology

private lemma le_inv_sqrt_mul_of_mul_sq_le_sq {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c * a ^ 2 ≤ b ^ 2) : a ≤ (Real.sqrt c)⁻¹ * b := by
  have hle : a ^ 2 ≤ ((Real.sqrt c)⁻¹ * b) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hc.le, inv_mul_eq_div]
    exact (le_div_iff₀' hc).mpr h
  calc
    a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ Real.sqrt (((Real.sqrt c)⁻¹ * b) ^ 2) := Real.sqrt_le_sqrt hle
    _ = (Real.sqrt c)⁻¹ * b := Real.sqrt_sq (by positivity)

/-- Component projection `x ↦ x.u` as a continuous linear map. -/
def BeamAmbientSpace.projU {k : ℕ} (P : BeamShaker k) :
    BeamAmbientSpace P →L[ℝ] BeamDeflection P.l :=
  LinearMap.mkContinuous
    { toFun := BeamAmbientSpace.u
      map_add' := BeamAmbientSpace.u_add
      map_smul' := BeamAmbientSpace.u_smul }
    (Real.sqrt (P.E * P.I))⁻¹
    fun x ↦ le_inv_sqrt_mul_of_mul_sq_le_sq (mul_pos P.E_pos P.I_pos) (norm_nonneg _)
      (norm_nonneg _) (by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [BeamAmbientSpace.norm_sq_def]
        have h1 : 0 ≤ P.rho * ‖x.v‖ ^ 2 := mul_nonneg P.rho_pos.le (sq_nonneg _)
        have h2 : 0 ≤ P.kappa * x.p ^ 2 := mul_nonneg P.kappa_pos.le (sq_nonneg _)
        have h3 : 0 ≤ P.m * x.q ^ 2 := mul_nonneg P.m_pos.le (sq_nonneg _)
        linarith)

/-- Component projection `x ↦ x.v` as a continuous linear map. -/
def BeamAmbientSpace.projV {k : ℕ} (P : BeamShaker k) :
    BeamAmbientSpace P →L[ℝ] L2Interval P.l :=
  LinearMap.mkContinuous
    { toFun := BeamAmbientSpace.v
      map_add' := BeamAmbientSpace.v_add
      map_smul' := BeamAmbientSpace.v_smul }
    (Real.sqrt P.rho)⁻¹
    fun x ↦ le_inv_sqrt_mul_of_mul_sq_le_sq P.rho_pos (norm_nonneg _) (norm_nonneg _) (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [BeamAmbientSpace.norm_sq_def]
      have h1 : 0 ≤ P.E * P.I * ‖x.u‖ ^ 2 := mul_nonneg (mul_pos P.E_pos P.I_pos).le (sq_nonneg _)
      have h2 : 0 ≤ P.kappa * x.p ^ 2 := mul_nonneg P.kappa_pos.le (sq_nonneg _)
      have h3 : 0 ≤ P.m * x.q ^ 2 := mul_nonneg P.m_pos.le (sq_nonneg _)
      linarith)

/-- Component projection `x ↦ x.p` as a continuous linear functional. -/
def BeamAmbientSpace.projP {k : ℕ} (P : BeamShaker k) :
    BeamAmbientSpace P →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := BeamAmbientSpace.p
      map_add' := BeamAmbientSpace.p_add
      map_smul' := BeamAmbientSpace.p_smul }
    (Real.sqrt P.kappa)⁻¹
    fun x ↦ le_inv_sqrt_mul_of_mul_sq_le_sq P.kappa_pos (norm_nonneg _) (norm_nonneg _) (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [BeamAmbientSpace.norm_sq_def, Real.norm_eq_abs, sq_abs]
      have h1 : 0 ≤ P.E * P.I * ‖x.u‖ ^ 2 := mul_nonneg (mul_pos P.E_pos P.I_pos).le (sq_nonneg _)
      have h2 : 0 ≤ P.rho * ‖x.v‖ ^ 2 := mul_nonneg P.rho_pos.le (sq_nonneg _)
      have h3 : 0 ≤ P.m * x.q ^ 2 := mul_nonneg P.m_pos.le (sq_nonneg _)
      linarith)

/-- Component projection `x ↦ x.q` as a continuous linear functional. -/
def BeamAmbientSpace.projQ {k : ℕ} (P : BeamShaker k) :
    BeamAmbientSpace P →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := BeamAmbientSpace.q
      map_add' := BeamAmbientSpace.q_add
      map_smul' := BeamAmbientSpace.q_smul }
    (Real.sqrt P.m)⁻¹
    fun x ↦ le_inv_sqrt_mul_of_mul_sq_le_sq P.m_pos (norm_nonneg _) (norm_nonneg _) (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [BeamAmbientSpace.norm_sq_def, Real.norm_eq_abs, sq_abs]
      have h1 : 0 ≤ P.E * P.I * ‖x.u‖ ^ 2 := mul_nonneg (mul_pos P.E_pos P.I_pos).le (sq_nonneg _)
      have h2 : 0 ≤ P.rho * ‖x.v‖ ^ 2 := mul_nonneg P.rho_pos.le (sq_nonneg _)
      have h3 : 0 ≤ P.kappa * x.p ^ 2 := mul_nonneg P.kappa_pos.le (sq_nonneg _)
      linarith)

@[simp] theorem BeamAmbientSpace.projU_apply {k : ℕ} (P : BeamShaker k)
    (x : BeamAmbientSpace P) : BeamAmbientSpace.projU P x = x.u := (rfl)
@[simp] theorem BeamAmbientSpace.projV_apply {k : ℕ} (P : BeamShaker k)
    (x : BeamAmbientSpace P) : BeamAmbientSpace.projV P x = x.v := (rfl)
@[simp] theorem BeamAmbientSpace.projP_apply {k : ℕ} (P : BeamShaker k)
    (x : BeamAmbientSpace P) : BeamAmbientSpace.projP P x = x.p := (rfl)
@[simp] theorem BeamAmbientSpace.projQ_apply {k : ℕ} (P : BeamShaker k)
    (x : BeamAmbientSpace P) : BeamAmbientSpace.projQ P x = x.q := (rfl)

/-- `BeamAmbientSpace P` is infinite-dimensional. -/
theorem BeamAmbientSpace.not_finiteDimensional {k : ℕ} (P : BeamShaker k) :
    ¬ FiniteDimensional ℝ (BeamAmbientSpace P) := by
  intro hfin
  have hsurj : Function.Surjective (BeamAmbientSpace.projU P).toLinearMap :=
    fun u ↦ ⟨⟨u, 0, 0, 0⟩, rfl⟩
  exact BeamDeflection.not_finiteDimensional P.l_pos
    ((BeamAmbientSpace.projU P).toLinearMap.finiteDimensional_of_surjective
      (LinearMap.range_eq_top.mpr hsurj))

end

@[expose] public section

/-- Continuous linear compatibility functional `x ↦ p - u(l₀)` on `BeamAmbientSpace P`. -/
def compatibilityMap {k : ℕ} (P : BeamShaker k) : BeamAmbientSpace P →L[ℝ] ℝ :=
  BeamAmbientSpace.projP P -
    (BeamDeflection.evalAt P.l_pos ⟨P.l₀, P.l₀_pos.le, P.l₀_lt_l.le⟩).comp
      (BeamAmbientSpace.projU P)

/-- Closed compatibility submodule `X₀ = {ξ ∈ X : p = u(l₀)}` inside `BeamAmbientSpace P`. -/
def compatibilitySubmodule {k : ℕ} (P : BeamShaker k) : Submodule ℝ (BeamAmbientSpace P) :=
  LinearMap.ker (compatibilityMap P).toLinearMap

/-- The physical Hilbert state space `X₀ = {ξ ∈ X : p = u(l₀)}` of compatible beam-shaker
states. -/
abbrev BeamStateSpace {k : ℕ} (P : BeamShaker k) := ↥(compatibilitySubmodule P)

/-- The complexified physical Hilbert state space `X_{0,ℂ}`. -/
abbrev BeamStateComplex {k : ℕ} (P : BeamShaker k) :=
  WithLp 2 (TauCeti.Complexification (BeamStateSpace P))

end

public section

@[simp]
theorem compatibilityMap_apply {k : ℕ} (P : BeamShaker k) (x : BeamAmbientSpace P) :
    compatibilityMap P x =
      x.p - x.u.evalAt P.l_pos ⟨P.l₀, P.l₀_pos.le, P.l₀_lt_l.le⟩ := (rfl)

@[simp]
theorem mem_compatibilitySubmodule_iff {k : ℕ} (P : BeamShaker k) (x : BeamAmbientSpace P) :
    x ∈ compatibilitySubmodule P ↔
      x.p = x.u.evalAt P.l_pos ⟨P.l₀, P.l₀_pos.le, P.l₀_lt_l.le⟩ := by
  simp only [compatibilitySubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    compatibilityMap_apply, sub_eq_zero]

/-- The compatibility hyperplane `X₀` is closed in `BeamAmbientSpace P`. -/
theorem isClosed_compatibilitySubmodule {k : ℕ} (P : BeamShaker k) :
    IsClosed (compatibilitySubmodule P : Set (BeamAmbientSpace P)) :=
  isClosed_eq (compatibilityMap P).continuous continuous_const

instance {k : ℕ} (P : BeamShaker k) : CompleteSpace (BeamStateSpace P) :=
  (isClosed_compatibilitySubmodule P).completeSpace_coe

instance {k : ℕ} (P : BeamShaker k) : SecondCountableTopology (BeamStateSpace P) :=
  inferInstance

/-- `BeamStateSpace P` is infinite-dimensional. -/
theorem BeamStateSpace.not_finiteDimensional {k : ℕ} (P : BeamShaker k) :
    ¬ FiniteDimensional ℝ (BeamStateSpace P) := by
  intro hfin
  let ι : L2Interval P.l →ₗ[ℝ] BeamStateSpace P :=
    { toFun := fun v ↦ ⟨⟨0, v, 0, 0⟩, by
        rw [mem_compatibilitySubmodule_iff]
        simp only [map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  have hinj : Function.Injective ι := fun _ _ h ↦ congrArg (fun x : BeamStateSpace P ↦ x.1.v) h
  exact L2Interval.not_finiteDimensional P.l_pos
    (LinearEquiv.ofInjective ι hinj).symm.finiteDimensional

/-- The pure-shaker state `(0, 0, 1, 0) ∈ BeamAmbientSpace P` is nonzero. -/
theorem incompatible_lumped_witness_ne_zero {k : ℕ} (P : BeamShaker k) :
    (⟨0, 0, 1, 0⟩ : BeamAmbientSpace P) ≠ 0 := by
  intro h
  have hp : (1 : ℝ) = 0 := congrArg BeamAmbientSpace.p h
  norm_num at hp

/-- The pure-shaker state `(0, 0, 1, 0) ∈ BeamAmbientSpace P` violates `p = u(l₀)`, showing that
`BeamStateSpace P` is a proper subspace of `BeamAmbientSpace P`. -/
theorem incompatible_lumped_witness_not_mem {k : ℕ} (P : BeamShaker k) :
    (⟨0, 0, 1, 0⟩ : BeamAmbientSpace P) ∉ compatibilitySubmodule P := by
  rw [mem_compatibilitySubmodule_iff]
  simp only [map_zero, one_ne_zero, not_false_eq_true]

/-- `compatibilitySubmodule P` is a proper submodule of `BeamAmbientSpace P`. -/
theorem compatibilitySubmodule_ne_top {k : ℕ} (P : BeamShaker k) :
    compatibilitySubmodule P ≠ ⊤ := by
  intro htop
  exact incompatible_lumped_witness_not_mem P (htop.symm ▸ Submodule.mem_top)

/-- `BeamStateSpace P` contains non-degenerate elements with nontrivial beam deflection `u ≠ 0`
coupled to `p = u(l₀) ≠ 0`. -/
theorem exists_beamStateSpace_u_ne_zero {k : ℕ} (P : BeamShaker k) :
    ∃ ξ : BeamStateSpace P, ξ.1.u ≠ 0 ∧ ξ.1.p ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_beamDeflection_evalAt_ne_zero P.l_pos ⟨P.l₀_pos, P.l₀_lt_l⟩
  let l₀pt : Icc 0 P.l := ⟨P.l₀, P.l₀_pos.le, P.l₀_lt_l.le⟩
  refine ⟨⟨⟨u, 0, u.evalAt P.l_pos l₀pt, 0⟩, (mem_compatibilitySubmodule_iff P _).mpr rfl⟩,
    ?_, hu⟩
  intro h0
  dsimp only at h0
  apply hu
  change u.evalAt P.l_pos l₀pt = 0
  rw [h0, map_zero]

instance {k : ℕ} (P : BeamShaker k) : SecondCountableTopology (BeamStateComplex P) :=
  (WithLp.complexificationEquivProd (BeamStateSpace P)).isometry.isEmbedding.secondCountableTopology

/-- The complexified state space `BeamStateComplex P` is infinite-dimensional over `ℂ`. -/
theorem BeamStateComplex.not_finiteDimensional {k : ℕ} (P : BeamShaker k) :
    ¬ FiniteDimensional ℂ (BeamStateComplex P) := by
  intro hfin
  have hreal : FiniteDimensional ℝ (BeamStateComplex P) :=
    Module.Finite.trans ℂ (BeamStateComplex P)
  have hprod : FiniteDimensional ℝ (WithLp 2 (BeamStateSpace P × BeamStateSpace P)) :=
    (WithLp.complexificationEquivProd (BeamStateSpace P)).toLinearEquiv.finiteDimensional
  let ι : BeamStateSpace P →ₗ[ℝ] WithLp 2 (BeamStateSpace P × BeamStateSpace P) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; simp
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; simp }
  have hinj : Function.Injective ι :=
    fun _ _ h ↦ congrArg (fun w : WithLp 2 (BeamStateSpace P × BeamStateSpace P) ↦ w.fst) h
  exact BeamStateSpace.not_finiteDimensional P
    (LinearEquiv.ofInjective ι hinj).symm.finiteDimensional

end

end StateSpaces

end Papers.arxiv_2105_08439

end

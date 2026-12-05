module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youjun Deng, Yan Jiang, Hongyu Liu, Kai
   Zhang, "On new surface-localized transmission eigenmodes", arXiv:2103.08415v1,
   https://arxiv.org/abs/2103.08415. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.BallDirichletModes
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Zeros
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Definitions and Setup for Surface-Localized Transmission Eigenmodes

This module formalizes the geometric domain setup, the interior transmission eigenvalue problem
(Equation (1.1)), Definition 2.1 (surface-localized functions and eigenmode sequences), Remark 2.1
(localizing radius), Remark 2.2 (refractive-index inversion duality between `n > 1` and
`0 < n < 1`, Equation (2.4)), and the Bessel characteristic determinant functions `f_m(k)`
(Equation (2.8)) and `f_{m+1/2}(k)` (Equation (2.31)) from Youjun Deng, Yan Jiang, Hongyu Liu,
and Kai Zhang, *On new surface-localized transmission eigenmodes* (`arXiv:2103.08415v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2103_08415

/-! ### Geometric setup: unit ball `Ω`, concentric sub-ball `Ω_τ`, and boundary `∂Ω` -/

/-- The unit ball domain `Ω = {x ∈ ℝ^N : ‖x‖ < 1}` in `ℝ^N = EuclideanSpace ℝ (Fin N)`. -/
def unitBall (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1

/-- Unfolding lemma for `unitBall`. -/
lemma unitBall_def (N : ℕ) :
    unitBall N = Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by rfl

/-- Membership characterization for `unitBall N`. -/
@[simp]
theorem mem_unitBall {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ unitBall N ↔ ‖x‖ < 1 := by
  simp [unitBall]

/-- The concentric interior sub-ball `Ω_τ = {x ∈ ℝ^N : ‖x‖ < τ}` (Equation (2.1)). -/
def subBall (N : ℕ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ

/-- Unfolding lemma for `subBall`. -/
lemma subBall_def (N : ℕ) (τ : ℝ) :
    subBall N τ = Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ := by rfl

/-- Membership characterization for `subBall N τ`. -/
@[simp]
theorem mem_subBall {N : ℕ} {τ : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ subBall N τ ↔ ‖x‖ < τ := by
  simp [subBall]

/-- For `τ = 1`, `subBall N 1` coincides with `unitBall N`. -/
@[simp]
theorem subBall_one (N : ℕ) : subBall N 1 = unitBall N := by rfl

/-- For `τ ≤ 1`, `Ω_τ ⊆ Ω`. -/
theorem subBall_subset_unitBall {N : ℕ} {τ : ℝ} (hτ : τ ≤ 1) :
    subBall N τ ⊆ unitBall N :=
  Metric.ball_subset_ball hτ

/-- The unit sphere boundary `∂Ω = {x ∈ ℝ^N : ‖x‖ = 1}` of the unit ball `Ω`. -/
def unitSphere (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1

/-- Unfolding lemma for `unitSphere`. -/
lemma unitSphere_def (N : ℕ) :
    unitSphere N = Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by rfl

/-- Membership characterization for `unitSphere N`. -/
@[simp]
theorem mem_unitSphere {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ unitSphere N ↔ ‖x‖ = 1 := by
  simp [unitSphere]

/-- The localizing radius `1 - τ` around the surface `∂Ω` (Remark 2.1). -/
def localizingRadius (τ : ℝ) : ℝ := 1 - τ

/-- Unfolding lemma for `localizingRadius`. -/
@[simp]
theorem localizingRadius_apply (τ : ℝ) : localizingRadius τ = 1 - τ := by rfl

/-- For `τ ∈ (0, 1)`, the localizing radius `1 - τ` lies in `(0, 1)`. -/
theorem localizingRadius_mem_Ioo {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    localizingRadius τ ∈ Ioo (0 : ℝ) 1 := by
  simp only [localizingRadius, mem_Ioo]
  exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

/-! ### Exterior normal derivative and interior transmission eigenvalue problem (1.1) -/

/-- Exterior radial/normal derivative `∂u/∂ν(x) = Df(x)(x)` on the unit sphere `∂Ω = {‖x‖ = 1}`,
where the exterior unit normal vector at `x ∈ ∂Ω` is `ν(x) = x`. -/
def normalDeriv {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderiv ℝ u x x

/-- Unfolding lemma for `normalDeriv`. -/
@[simp]
theorem normalDeriv_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    normalDeriv u x = fderiv ℝ u x x := by rfl

/-- Linearity of `normalDeriv` under scalar multiplication for differentiable functions. -/
theorem normalDeriv_const_mul {N : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : DifferentiableAt ℝ u x) :
    normalDeriv (fun y ↦ c * u y) x = c * normalDeriv u x := by
  simp [normalDeriv, fderiv_const_mul hu]

/-- **Interior transmission eigenfunction pair** `(w, v)` on the unit ball `Ω ⊂ ℝ^N` for constant
refractive index `n` and wavenumber `k > 0` (Equation (1.1)):
`w, v` are smooth (`C²` up to the boundary, hence in `H¹(Ω)` and `L²(Ω)`), non-trivial in
`L²(Ω)`, solve the interior Helmholtz equations `Δ w + k² n² w = 0` and `Δ v + k² v = 0` in `Ω`,
and satisfy the Cauchy transmission conditions `w = v` and `∂w/∂ν = ∂v/∂ν` on `∂Ω`. -/
structure IsTransmissionEigenpair (N : ℕ) (n k : ℝ)
    (w v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop where
  /-- Wavenumber positivity `k ∈ ℝ_+`. -/
  k_pos : 0 < k
  /-- Global `C²` regularity of `w` across `Ω` and `∂Ω`. -/
  contDiff_w : ContDiff ℝ 2 w
  /-- Global `C²` regularity of `v` across `Ω` and `∂Ω`. -/
  contDiff_v : ContDiff ℝ 2 v
  /-- Interior Helmholtz equation `Δ w + k² n² w = 0` in `Ω`. -/
  helmholtz_w : ∀ x ∈ unitBall N, Laplacian.laplacian w x + k ^ 2 * n ^ 2 * w x = 0
  /-- Interior Helmholtz equation `Δ v + k² v = 0` in `Ω`. -/
  helmholtz_v : ∀ x ∈ unitBall N, Laplacian.laplacian v x + k ^ 2 * v x = 0
  /-- Dirichlet transmission boundary condition `w = v` on `∂Ω`. -/
  boundary_val : ∀ x ∈ unitSphere N, w x = v x
  /-- Neumann transmission boundary condition `∂w/∂ν = ∂v/∂ν` on `∂Ω`. -/
  boundary_normalDeriv : ∀ x ∈ unitSphere N, normalDeriv w x = normalDeriv v x
  /-- Non-triviality of `w` in `L²(Ω)`. -/
  l2_pos_w : 0 < ∫ x in unitBall N, w x ^ 2
  /-- Non-triviality of `v` in `L²(Ω)`. -/
  l2_pos_v : 0 < ∫ x in unitBall N, v x ^ 2

/-- A positive wavenumber `k > 0` is a **transmission eigenvalue** on the unit ball `Ω ⊂ ℝ^N`
for refractive index `n` if there exists a non-trivial transmission eigenfunction pair `(w, v)`
solving Equation (1.1). -/
def IsTransmissionEigenvalue (N : ℕ) (n k : ℝ) : Prop :=
  ∃ w v : EuclideanSpace ℝ (Fin N) → ℝ, IsTransmissionEigenpair N n k w v

/-- Unfolding characterization of `IsTransmissionEigenvalue`. -/
theorem isTransmissionEigenvalue_iff (N : ℕ) (n k : ℝ) :
    IsTransmissionEigenvalue N n k ↔
      ∃ w v : EuclideanSpace ℝ (Fin N) → ℝ, IsTransmissionEigenpair N n k w v := by rfl

/-- Every transmission eigenvalue is strictly positive (`k ∈ ℝ_+`). -/
theorem IsTransmissionEigenvalue.pos {N : ℕ} {n k : ℝ}
    (hk : IsTransmissionEigenvalue N n k) : 0 < k := by
  rcases hk with ⟨w, v, hwv⟩
  exact hwv.k_pos

/-! ### Definition 2.1: `L²` energy ratio and surface-localized eigenmodes -/

/-- Squared `L²` norm `‖ψ‖²_{L²(Ω_r)} = ∫_{Ω_r} ψ(x)² dx` on the ball of radius `r`. -/
def ballEnergySq {N : ℕ} (r : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ x in subBall N r, ψ x ^ 2

/-- Unfolding lemma for `ballEnergySq`. -/
@[simp]
theorem ballEnergySq_apply {N : ℕ} (r : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    ballEnergySq r ψ = ∫ x in subBall N r, ψ x ^ 2 := by rfl

/-- `L²` norm `‖ψ‖_{L²(Ω_r)} = √(∫_{Ω_r} ψ(x)² dx)` on the ball of radius `r`. -/
def ballL2Norm {N : ℕ} (r : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  Real.sqrt (ballEnergySq r ψ)

/-- Unfolding lemma for `ballL2Norm`. -/
@[simp]
theorem ballL2Norm_apply {N : ℕ} (r : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    ballL2Norm r ψ = Real.sqrt (∫ x in subBall N r, ψ x ^ 2) := by rfl

/-- `ballEnergySq r ψ` is always nonnegative. -/
theorem ballEnergySq_nonneg {N : ℕ} (r : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    0 ≤ ballEnergySq r ψ :=
  setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _

/-- `ballL2Norm r ψ` is always nonnegative. -/
theorem ballL2Norm_nonneg {N : ℕ} (r : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    0 ≤ ballL2Norm r ψ :=
  Real.sqrt_nonneg _

/-- Squared `L²` localization ratio `‖ψ‖²_{L²(Ω_τ)} / ‖ψ‖²_{L²(Ω)}`. -/
def energyRatioSq {N : ℕ} (τ : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ballEnergySq τ ψ / ballEnergySq 1 ψ

/-- Unfolding lemma for `energyRatioSq`. -/
lemma energyRatioSq_def {N : ℕ} (τ : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    energyRatioSq τ ψ = (∫ x in subBall N τ, ψ x ^ 2) / (∫ x in unitBall N, ψ x ^ 2) := by rfl

/-- The `L²` localization ratio `‖ψ‖_{L²(Ω_τ)} / ‖ψ‖_{L²(Ω)}` from Definition 2.1 (Equation (2.2))
and Theorem 2.1 (Equation (2.3)). -/
def energyRatio {N : ℕ} (τ : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ballL2Norm τ ψ / ballL2Norm 1 ψ

/-- Unfolding lemma for `energyRatio`. -/
lemma energyRatio_def {N : ℕ} (τ : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    energyRatio τ ψ =
      Real.sqrt (∫ x in subBall N τ, ψ x ^ 2) /
        Real.sqrt (∫ x in unitBall N, ψ x ^ 2) := by rfl

/-- `energyRatio τ ψ` is always nonnegative. -/
theorem energyRatio_nonneg {N : ℕ} (τ : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    0 ≤ energyRatio τ ψ :=
  div_nonneg (ballL2Norm_nonneg τ ψ) (ballL2Norm_nonneg 1 ψ)

/-- `energyRatio τ ψ` equals `√(energyRatioSq τ ψ)`. -/
theorem energyRatio_eq_sqrt_energyRatioSq {N : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    energyRatio τ ψ = Real.sqrt (energyRatioSq τ ψ) := by
  rw [energyRatio, ballL2Norm, ballL2Norm, energyRatioSq,
    Real.sqrt_div (ballEnergySq_nonneg τ ψ)]

/-- If `energyRatioSq τ (ψ m) → 0` as `m → ∞`, then `energyRatio τ (ψ m) → 0` as `m → ∞`. -/
theorem tendsto_energyRatio_zero_of_sq {N : ℕ} (τ : ℝ)
    {ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (h : Tendsto (fun m ↦ energyRatioSq τ (ψ m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ energyRatio τ (ψ m)) atTop (𝓝 0) := by
  simp_rw [energyRatio_eq_sqrt_energyRatioSq]
  have h0 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h0
  exact h0

/-- **Definition 2.1 (`def:1`, Equation (2.2))**: Quantitative threshold surface-localization of a
non-trivial `L²(Ω)` function `ψ` at threshold `ε > 0` and interior radius `τ₀ ∈ (0, 1)`.
Requiring `0 < ballEnergySq 1 ψ` guarantees both `ψ ∈ L²(Ω)` (non-integrable functions have
Bochner integral `0`) and a strictly positive denominator in `energyRatio τ₀ ψ`. -/
def IsSurfaceLocalizedAt {N : ℕ} (τ₀ ε : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  τ₀ ∈ Ioo (0 : ℝ) 1 ∧ 0 < ε ∧ 0 < ballEnergySq 1 ψ ∧ energyRatio τ₀ ψ < ε

/-- Unfolding characterization of `IsSurfaceLocalizedAt`. -/
@[simp]
theorem isSurfaceLocalizedAt_iff {N : ℕ} (τ₀ ε : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsSurfaceLocalizedAt τ₀ ε ψ ↔
      τ₀ ∈ Ioo (0 : ℝ) 1 ∧ 0 < ε ∧ 0 < ballEnergySq 1 ψ ∧ energyRatio τ₀ ψ < ε := by rfl

/-- **Asymptotic surface-localization of a sequence `{ψ_m}_{m ∈ ℕ}`** (Definition 2.1 and
Equation (2.3)): every `ψ_m` has strictly positive `L²(Ω)` energy (hence `ψ_m ∈ L²(Ω)` and
`‖ψ_m‖_{L²(Ω)} > 0`), and for every `τ ∈ (0, 1)`,
`lim_{m → ∞} ‖ψ_m‖_{L²(Ω_τ)} / ‖ψ_m‖_{L²(Ω)} = 0`. -/
def IsSurfaceLocalizedSeq {N : ℕ} (ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ m, 0 < ballEnergySq 1 (ψ m)) ∧
    ∀ τ ∈ Ioo (0 : ℝ) 1, Tendsto (fun m ↦ energyRatio τ (ψ m)) atTop (𝓝 0)

/-- Unfolding characterization of `IsSurfaceLocalizedSeq`. -/
theorem isSurfaceLocalizedSeq_iff {N : ℕ} (ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsSurfaceLocalizedSeq ψ ↔
      (∀ m, 0 < ballEnergySq 1 (ψ m)) ∧
        ∀ τ ∈ Ioo (0 : ℝ) 1, Tendsto (fun m ↦ energyRatio τ (ψ m)) atTop (𝓝 0) := by rfl

/-- **Remark 2.1**: Any asymptotically surface-localized sequence `{ψ_m}` satisfies Definition 2.1
(`IsSurfaceLocalizedAt τ₀ ε (ψ_m)`) for every `τ₀ ∈ (0, 1)` (arbitrarily close to `1`) and every
threshold `ε > 0` once `m` is sufficiently large. -/
theorem IsSurfaceLocalizedSeq.eventually_isSurfaceLocalizedAt {N : ℕ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSurfaceLocalizedSeq ψ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, IsSurfaceLocalizedAt τ₀ ε (ψ m) := by
  filter_upwards [(hψ.2 τ₀ hτ₀).eventually (gt_mem_nhds hε)] with m hm
  exact ⟨hτ₀, hε, hψ.1 m, hm⟩

/-! ### Remark 2.2: Duality between `n > 1` and `0 < n < 1` (Equation (2.4)) -/

/-- **Remark 2.2 (`eq:trans11`, Equation (2.4), lines 272–284)**: If `(w̃, ṽ)` is a transmission
eigenpair for the reciprocal refractive index `n⁻¹` and wavenumber `k̃ > 0` (where `n > 0`), then
`(ṽ, w̃)` is a transmission eigenpair for `(n, k̃ / n)`. -/
theorem IsTransmissionEigenpair.swap_of_inv {N : ℕ} {n k : ℝ} (hn : 0 < n)
    {w v : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsTransmissionEigenpair N n⁻¹ k w v) :
    IsTransmissionEigenpair N n (k / n) v w where
  k_pos := div_pos h.k_pos hn
  contDiff_w := h.contDiff_v
  contDiff_v := h.contDiff_w
  helmholtz_w x hx := by
    have hv := h.helmholtz_v x hx
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne')]
    exact hv
  helmholtz_v x hx := by
    have hw := h.helmholtz_w x hx
    rw [inv_pow, ← div_eq_mul_inv] at hw
    rw [div_pow]
    exact hw
  boundary_val x hx := (h.boundary_val x hx).symm
  boundary_normalDeriv x hx := (h.boundary_normalDeriv x hx).symm
  l2_pos_w := h.l2_pos_v
  l2_pos_v := h.l2_pos_w

/-- **Remark 2.2 reduction of Theorem 2.1**: If for a refractive index `n⁻¹ > 1` (where
`0 < n < 1`) and `τ ∈ (0, 1)` there exists a sequence of transmission eigenpairs `(w̃_m, ṽ_m)`
with eigenvalues `k̃_m → ∞` such that both `w̃_m` and `ṽ_m` have `L²(Ω_τ) / L²(Ω) → 0`, then
setting `(w_m, v_m) = (ṽ_m, w̃_m)` and `k_m = k̃_m / n` yields a surface-localized sequence of
transmission eigenpairs for `n` with `k_m → ∞`. -/
theorem exists_surfaceLocalized_of_inv_gt_one {N : ℕ} {n τ : ℝ} (hn0 : 0 < n)
    {k_tilde : ℕ → ℝ} {w_tilde v_tilde : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (heig : ∀ m, IsTransmissionEigenpair N n⁻¹ (k_tilde m) (w_tilde m) (v_tilde m))
    (hk : Tendsto k_tilde atTop atTop)
    (hw : Tendsto (fun m ↦ energyRatio τ (w_tilde m)) atTop (𝓝 0))
    (hv : Tendsto (fun m ↦ energyRatio τ (v_tilde m)) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℝ) (w v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ m, IsTransmissionEigenpair N n (k m) (w m) (v m)) ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun m ↦ energyRatio τ (w m)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ energyRatio τ (v m)) atTop (𝓝 0) :=
  ⟨fun m ↦ k_tilde m / n, v_tilde, w_tilde,
    fun m ↦ (heig m).swap_of_inv hn0,
    hk.atTop_div_const hn0, hv, hw⟩

/-! ### Transmission characteristic determinant `f_ν(k)` (Equations (2.8) and (2.31)) -/

/-- General real-order radial transmission characteristic function
`f_ν(n, k) = J_{ν - 1}(k) J_ν(k n) - n J_ν(k) J_{ν - 1}(k n)`, unifying the 2D integer-order
function `f_m(k)` (Equation (2.8), `ν = m`) and the 3D half-integer-order function `f_{m+1/2}(k)`
(Equation (2.31), `ν = m + 1/2`). -/
def transCharFun (ν n k : ℝ) : ℝ :=
  besselJ (ν - 1) k * besselJ ν (k * n) - n * besselJ ν k * besselJ (ν - 1) (k * n)

/-- Unfolding lemma for `transCharFun`. -/
@[simp]
theorem transCharFun_apply (ν n k : ℝ) :
    transCharFun ν n k =
      besselJ (ν - 1) k * besselJ ν (k * n) - n * besselJ ν k * besselJ (ν - 1) (k * n) := by rfl

/-- The two-dimensional transmission characteristic function `f_m(k)` (Equation (2.8)). -/
def transCharFun2D (m : ℕ) (n k : ℝ) : ℝ :=
  transCharFun (m : ℝ) n k

/-- Unfolding lemma for `transCharFun2D`. -/
@[simp]
theorem transCharFun2D_apply (m : ℕ) (n k : ℝ) :
    transCharFun2D m n k = transCharFun (m : ℝ) n k := by rfl

/-- For `m ≥ 1`, `transCharFun2D m n k` matches Equation (2.8) with `J_{m-1}` and `J_m`. -/
theorem transCharFun2D_eq_sub_one {m : ℕ} (hm : 1 ≤ m) (n k : ℝ) :
    transCharFun2D m n k =
      besselJ ((m - 1 : ℕ) : ℝ) k * besselJ (m : ℝ) (k * n) -
        n * besselJ (m : ℝ) k * besselJ ((m - 1 : ℕ) : ℝ) (k * n) := by
  simp only [transCharFun2D, transCharFun, Nat.cast_sub hm, Nat.cast_one]

/-- The three-dimensional transmission characteristic function `f_{m+1/2}(k)` (Equation (2.31),
Section 2.2, line 690). -/
def transCharFun3D (m : ℕ) (n k : ℝ) : ℝ :=
  transCharFun ((m : ℝ) + 1 / 2) n k

/-- Unfolding lemma for `transCharFun3D`. -/
@[simp]
theorem transCharFun3D_apply (m : ℕ) (n k : ℝ) :
    transCharFun3D m n k = transCharFun ((m : ℝ) + 1 / 2) n k := by rfl

/-- Explicit expansion of `transCharFun3D m n k` in terms of `J_{m - 1/2}` and `J_{m + 1/2}`. -/
theorem transCharFun3D_eq (m : ℕ) (n k : ℝ) :
    transCharFun3D m n k =
      besselJ ((m : ℝ) - 1 / 2) k * besselJ ((m : ℝ) + 1 / 2) (k * n) -
        n * besselJ ((m : ℝ) + 1 / 2) k * besselJ ((m : ℝ) - 1 / 2) (k * n) := by
  simp only [transCharFun3D, transCharFun]
  rw [show (m : ℝ) + 1 / 2 - 1 = (m : ℝ) - 1 / 2 by ring]

/-- Continuity of `transCharFun ν n` on `(0, ∞)`. -/
theorem continuousOn_transCharFun (ν n : ℝ) (hn : 0 < n) :
    ContinuousOn (transCharFun ν n) (Ioi 0) := by
  have hmul : MapsTo (fun k : ℝ ↦ k * n) (Ioi 0) (Ioi 0) :=
    fun k hk ↦ mul_pos hk hn
  have h1 : ContinuousOn (besselJ (ν - 1)) (Ioi 0) := (contDiffOn_besselJ (ν - 1)).continuousOn
  have h2 : ContinuousOn (besselJ ν) (Ioi 0) := (contDiffOn_besselJ ν).continuousOn
  have h3 : ContinuousOn (fun k : ℝ ↦ besselJ ν (k * n)) (Ioi 0) :=
    h2.comp (continuous_id.mul continuous_const).continuousOn hmul
  have h4 : ContinuousOn (fun k : ℝ ↦ besselJ (ν - 1) (k * n)) (Ioi 0) :=
    h1.comp (continuous_id.mul continuous_const).continuousOn hmul
  exact (h1.mul h3).sub ((continuousOn_const.mul h2).mul h4)

end Papers.arxiv_2103_08415

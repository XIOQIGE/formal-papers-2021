module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.UniformImplicit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2104_12328.ControlFlow
public import Papers.arxiv_2104_12328.Gramian
public import Papers.arxiv_2104_12328.Observability
public import Papers.arxiv_2104_12328.Persistence
public import Papers.arxiv_2104_12328.PerturbedObjective
public import Papers.arxiv_2104_12328.ProcessNoiseFlow
public import Papers.arxiv_2104_12328.RegularGramian
public import Papers.arxiv_2104_12328.VariationalFlow

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Perturbed MHE Robustness under Weak and Weak Regular Persistence

Formalizes Section 4.4 and Appendices G, H, and I of `arXiv:2104.12328` under standard Lean
axioms: Lemma H.1 (`inverse_operator_norm_le_iff`), Proposition 4.24
(`uniform_implicit_function_banach`, `uniform_implicit_function_banach_ball`), boundary-attainment
and minus-sign bridges (`uniform_implicit_boundary_attainment`,
`uniform_implicit_minus_sign_witness`), coercive isomorphism
(`exists_continuousLinearEquiv_of_coercive`), Theorem 4.23
(`weak_persistence_perturbed_mhe_robustness`), Theorem 4.25 & Remark 4.27
(`weak_regular_persistence_perturbed_mhe_robustness`), non-vacuity witness
(`weak_reg_per_robustness_witness`), and `g₃` counterexample
(`weak_reg_per_robustness_g3_zero_counterexample`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Papers.arxiv_2104_12328.MHE

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "WNS[" n_y ", " n_x ", " t ", " T "]" => WindowNoiseSpace n_y n_x t T
local notation "GNS[" n_y ", " n_x "]" => GlobalNoiseSpace n_y n_x
local notation "PN[" n_x ", " t "]" => ProcNoiseLp n_x t
local notation "rT[" f ", " u ", " x₀ ", " t ", " T "]" => refTraj f u x₀ (t - T)
local notation "rB[" f ", " u ", " x₀ ", " t ", " T ", " R "]" => closedBall rT[f, u, x₀, t, T] R
local notation "pErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  perturbedCumError f h u x₀ t T ξ η
local notation "gErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  globalPerturbedCumError f h u x₀ t T ξ η
local notation "dPErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  fderiv ℝ (fun ξ' ↦ perturbedCumError f h u x₀ t T ξ' η) ξ
local notation "dGErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  fderiv ℝ (fun ξ' ↦ globalPerturbedCumError f h u x₀ t T ξ' η) ξ
local notation "hPErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  fderiv ℝ (fderiv ℝ (fun ξ' ↦ perturbedCumError f h u x₀ t T ξ' η)) ξ
local notation "hGErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  fderiv ℝ (fderiv ℝ (fun ξ' ↦ globalPerturbedCumError f h u x₀ t T ξ' η)) ξ

/-! ## 1. Lemma H.1, Proposition 4.24, Repair Bridges, and Coercive Isomorphism -/

/-- Lemma H.1 (`lem:inverse_operator`): bounded-below characterization of a continuous linear
inverse on `LinearMap.range A` of norm at most `c⁻¹`. -/
theorem inverse_operator_norm_le_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) {c : ℝ} (hc : 0 < c) :
    (∃ B : LinearMap.range (A : X →ₗ[ℝ] Y) →L[ℝ] X,
      (∀ x : X, B ⟨A x, LinearMap.mem_range_self (A : X →ₗ[ℝ] Y) x⟩ = x) ∧
      (∀ y : LinearMap.range (A : X →ₗ[ℝ] Y), A (B y) = y.1) ∧ ‖B‖ ≤ c⁻¹) ↔
      ∀ x : X, c * ‖x‖ ≤ ‖A x‖ :=
  ContinuousLinearMap.exists_range_inverse_norm_le_iff A hc

section UniformIFT
variable {J X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Ω : Set (X × Y)} {F : J → X × Y → Z} {x₀ : J → X} {y₀ : J → Y} {δ ε L α : ℝ}
  {g₁ : ℝ → ℝ → ℝ} {g₂ : ℝ → ℝ} (hΩ : IsOpen Ω) (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 < L)
  (hα : α < 1) (hS : ∀ t : J, ball (x₀ t) δ ×ˢ closedBall (y₀ t) ε ⊆ Ω)
  (hF0 : ∀ t : J, F t (x₀ t, y₀ t) = 0) (hF_diff : ∀ t : J, ContDiffOn ℝ 1 (F t) Ω)
  (L₀ : J → Y ≃L[ℝ] Z)
  (hL₀ : ∀ t : J, (L₀ t : Y →L[ℝ] Z) = fderiv ℝ (fun y ↦ F t (x₀ t, y)) (y₀ t))
  (hL₀_norm : ∀ t : J, ‖((L₀ t).symm : Z →L[ℝ] Y)‖ ≤ L)
  (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ →
    0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
  (hg₁ : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε,
    ‖fderiv ℝ (fun y' ↦ F t (x, y')) y - fderiv ℝ (fun y' ↦ F t (x₀ t, y')) (y₀ t)‖ ≤
      g₁ ‖x - x₀ t‖ ‖y - y₀ t‖)
  (hg₂_mono : ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → g₂ r₁ ≤ g₂ r₂)
  (hg₂ : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, ‖F t (x, y₀ t)‖ ≤ g₂ ‖x - x₀ t‖)
  (hLg₁ : L * g₁ δ ε ≤ α)
include hΩ hδ hε hL hα hS hF0 hF_diff L₀ hL₀ hL₀_norm hg₁_mono hg₁ hg₂_mono hg₂ hLg₁

/-- Proposition 4.24 (`prop:uni_implicit_function_th`): quantitative uniform implicit function
theorem on real Banach spaces with explicit closed-ball target `closedBall (y₀ t) ε`. -/
theorem uniform_implicit_function_banach (hLg₂ : L * g₂ δ ≤ ε * (1 - α)) :
    ∃ φ : J → X → Y, (∀ t : J, ∀ x ∈ ball (x₀ t) δ, φ t x ∈ closedBall (y₀ t) ε) ∧
      (∀ t : J, φ t (x₀ t) = y₀ t) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε, F t (x, y) = 0 ↔ y = φ t x) ∧
      (∀ t : J, ContDiffOn ℝ 1 (φ t) (ball (x₀ t) δ)) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∃ E : Y ≃L[ℝ] Z,
        (E : Y →L[ℝ] Z) = fderiv ℝ (fun y ↦ F t (x, y)) (φ t x) ∧
        ‖(E.symm : Z →L[ℝ] Y)‖ ≤ L / (1 - L * g₁ δ ε) ∧
        HasFDerivAt (φ t) (-(E.symm : Z →L[ℝ] Y).comp (fderiv ℝ (fun x' ↦ F t (x', φ t x)) x)) x ∧
        fderiv ℝ (φ t) x =
          -(E.symm : Z →L[ℝ] Y).comp (fderiv ℝ (fun x' ↦ F t (x', φ t x)) x)) := by
  obtain ⟨φ, h1, h2, h3, -, h4, h5⟩ := ContDiffOn.exists_uniform_implicit_function
    hΩ hδ hε hL hα hS hF0 hF_diff L₀ hL₀ hL₀_norm hg₁_mono hg₁ hg₂_mono hg₂ hLg₁ hLg₂
  exact ⟨φ, h1, h2, h3, h4, h5⟩

/-- Strict open-ball refinement of Proposition 4.24 under `L * g₂ δ < ε * (1 - α)`. -/
theorem uniform_implicit_function_banach_ball (hLg₂_lt : L * g₂ δ < ε * (1 - α)) :
    ∃ φ : J → X → Y, (∀ t : J, ∀ x ∈ ball (x₀ t) δ, φ t x ∈ ball (y₀ t) ε) ∧
      (∀ t : J, φ t (x₀ t) = y₀ t) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε, F t (x, y) = 0 ↔ y = φ t x) ∧
      (∀ t : J, ContDiffOn ℝ 1 (φ t) (ball (x₀ t) δ)) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∃ E : Y ≃L[ℝ] Z,
        (E : Y →L[ℝ] Z) = fderiv ℝ (fun y ↦ F t (x, y)) (φ t x) ∧
        ‖(E.symm : Z →L[ℝ] Y)‖ ≤ L / (1 - L * g₁ δ ε) ∧
        HasFDerivAt (φ t) (-(E.symm : Z →L[ℝ] Y).comp (fderiv ℝ (fun x' ↦ F t (x', φ t x)) x)) x ∧
        fderiv ℝ (φ t) x =
          -(E.symm : Z →L[ℝ] Y).comp (fderiv ℝ (fun x' ↦ F t (x', φ t x)) x)) :=
  ContDiffOn.exists_uniform_implicit_function_ball hΩ hδ hε hL hα hS hF0 hF_diff L₀ hL₀
    hL₀_norm hg₁_mono hg₁ hg₂_mono hg₂ hLg₁ hLg₂_lt
end UniformIFT

/-- Boundary-attainment bridge: under non-strict `L * g₂ δ = ε * (1 - α)`, the implicit
solution in Proposition 4.24 can attain `‖φ 1 - 0‖ = 1` and escape open `ball 0 1`. -/
theorem uniform_implicit_boundary_attainment :
    let ψ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * x) ^ 2
    let F : ℝ × ℝ → ℝ := fun p ↦ (1 - ψ p.1) * p.2 - ψ p.1
    ∃ φ : ℝ → ℝ, (∀ x ∈ ball (0 : ℝ) 2, φ x ∈ closedBall (0 : ℝ) 1) ∧ φ 0 = 0 ∧
      (∀ x ∈ ball (0 : ℝ) 2, ∀ y ∈ closedBall (0 : ℝ) 1, F (x, y) = 0 ↔ y = φ x) ∧
      ContDiffOn ℝ 1 φ (ball (0 : ℝ) 2) ∧
      (1 : ℝ) ∈ ball (0 : ℝ) 2 ∧ φ 1 = 1 ∧ ‖φ 1 - 0‖ = 1 ∧ φ 1 ∉ ball (0 : ℝ) 1 :=
  ContDiffOn.exists_uniform_implicit_boundary_attainment

/-- Minus-sign bridge: the implicit derivative formula in Proposition 4.24(c) carries a mandatory
leading minus sign `D φ_t(x) = -(D_y F)⁻¹ ∘ D_x F`. -/
theorem uniform_implicit_minus_sign_witness :
    let F : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    ∃ (φ : ℝ → ℝ) (E : ℝ ≃L[ℝ] ℝ), (∀ x ∈ ball (0 : ℝ) (1 / 2), φ x = -x ∧ F (x, φ x) = 0) ∧
      (E : ℝ →L[ℝ] ℝ) = fderiv ℝ (fun y ↦ F (0, y)) (φ 0) ∧
      fderiv ℝ φ 0 = -(E.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ (fun x' ↦ F (x', φ 0)) 0) ∧
      fderiv ℝ φ 0 1 = -1 ∧
      fderiv ℝ φ 0 ≠ (E.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ (fun x' ↦ F (x', φ 0)) 0) :=
  ContDiffOn.exists_uniform_implicit_minus_sign_witness

/-- Coercive bilinear form isomorphism on `EuclideanSpace ℝ (Fin n_x)` (for every `n_x : ℕ`,
including `0`): if `μ * ‖v‖ ^ 2 ≤ B v v` (`0 < μ`), then `B` is a topological linear isomorphism
`Euc[n_x] ≃L[ℝ] (Euc[n_x] →L[ℝ] ℝ)` with inverse norm at most `μ⁻¹`. -/
theorem exists_continuousLinearEquiv_of_coercive {n_x : ℕ}
    (B : Euc[n_x] →L[ℝ] Euc[n_x] →L[ℝ] ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hB : ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ B v v) :
    ∃ e : Euc[n_x] ≃L[ℝ] (Euc[n_x] →L[ℝ] ℝ),
      (e : Euc[n_x] →L[ℝ] (Euc[n_x] →L[ℝ] ℝ)) = B ∧
      ‖(e.symm : (Euc[n_x] →L[ℝ] ℝ) →L[ℝ] Euc[n_x])‖ ≤ μ⁻¹ := by
  have hcoerc : ∀ v : Euc[n_x], μ * ‖v‖ ≤ ‖B v‖ := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : B v v ≤ ‖B v‖ * ‖v‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((B v).le_opNorm v))
      nlinarith [hB v]
  have hinj : Function.Injective (B : Euc[n_x] →ₗ[ℝ] (Euc[n_x] →L[ℝ] ℝ)) := fun v₁ v₂ hEq ↦ by
    have h0 : B (v₁ - v₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hEq
    have hnorm := hcoerc (v₁ - v₂); rw [h0, norm_zero] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (v₁ - v₂)]))
  have hsurj : Function.Surjective (B : Euc[n_x] →ₗ[ℝ] (Euc[n_x] →L[ℝ] ℝ)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (InnerProductSpace.toDual ℝ Euc[n_x]).toLinearEquiv.finrank_eq).mp hinj
  let eLin := LinearEquiv.ofBijective (B : Euc[n_x] →ₗ[ℝ] (Euc[n_x] →L[ℝ] ℝ)) ⟨hinj, hsurj⟩
  let e : Euc[n_x] ≃L[ℝ] (Euc[n_x] →L[ℝ] ℝ) :=
    { eLin with continuous_toFun := B.continuous
                continuous_invFun := eLin.symm.continuous_of_finiteDimensional }
  refine ⟨e, ContinuousLinearMap.ext fun _ ↦ rfl,
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hμ.le) fun φ ↦ ?_⟩
  have hle := hcoerc (e.symm φ); rw [show B (e.symm φ) = φ from e.apply_symm_apply φ] at hle
  exact (le_inv_mul_iff₀ hμ).mpr hle

/-! ## 2. Unified Hessian Coercivity & Uniform Implicit Minimizer Pipeline -/

private lemma exists_coercive_of_pos_def {n_x : ℕ} (B : Euc[n_x] →L[ℝ] Euc[n_x] →L[ℝ] ℝ)
    (hpos : ∀ v : Euc[n_x], v ≠ 0 → 0 < B v v) :
    ∃ μ > 0, ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ B v v := by
  rcases subsingleton_or_nontrivial Euc[n_x] with _ | _
  · exact ⟨1, one_pos, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  · obtain ⟨w, hw⟩ := exists_ne (0 : Euc[n_x])
    have hSne : (sphere (0 : Euc[n_x]) 1).Nonempty :=
      ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : Euc[n_x]) 1).exists_isMinOn hSne
      (isBoundedBilinearMap_apply.continuous.comp
        (B.continuous.prodMk continuous_id)).continuousOn
    refine ⟨B u₀ u₀, hpos u₀ (fun h0 ↦ by simp [h0] at hu₀), fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h : B u₀ u₀ ≤ (‖v‖ ^ 2)⁻¹ * B v v := by
        have h1 := hmin (by simp [norm_smul, inv_mul_cancel₀ hnv.ne'] : ‖v‖⁻¹ • v ∈ sphere 0 1)
        simpa [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sq, mul_inv_rev,
          mul_assoc] using h1
      have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv
      exact (mul_le_mul_of_nonneg_right h hnv2.le).trans_eq (by field_simp [hnv2.ne'])

private lemma strictLocalMinSol_and_unique_of_hessian_coercive {n_x : ℕ} {g : Euc[n_x] → ℝ}
    {c ξStar : Euc[n_x]} {R R_outer c_pos : ℝ} (hg : ContDiff ℝ 2 g) (hRR : R < R_outer)
    (hc_pos : 0 < c_pos) (hξStar_mem : ξStar ∈ closedBall c R) (hcrit : fderiv ℝ g ξStar = 0)
    (hcoerc : ∀ ζ ∈ ball c R_outer, ∀ v : Euc[n_x],
      c_pos * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) ζ v v) :
    IsStrictLocalMinSol g ξStar ∧ (∀ ξ ∈ closedBall c R, IsLocalMinSol g ξ ↔ ξ = ξStar) ∧
      (∀ ξ ∈ closedBall c R, ξ ≠ ξStar → g ξStar < g ξ) := by
  have hsub : closedBall c R ⊆ ball c R_outer := closedBall_subset_ball hRR
  have hξStar_ball : ξStar ∈ ball c R_outer := hsub hξStar_mem
  have hlt_ball : ∀ ξ ∈ ball c R_outer, ξ ≠ ξStar → g ξStar < g ξ := fun ξ hξ hne ↦ by
    have hrem := Convex.quadratic_le_taylorRemainder_of_convex isOpen_univ hg.contDiffOn
      (convex_ball c R_outer) (subset_univ _) hcoerc hξ hξStar_ball
    rw [Convex.taylorRemainder_def, hcrit, zero_apply, sub_zero] at hrem
    linarith [mul_pos (half_pos hc_pos) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]
  have hstrict : IsStrictLocalMinSol g ξStar :=
    ⟨ball c R_outer, isOpen_ball.mem_nhds hξStar_ball, hlt_ball⟩
  refine ⟨hstrict, fun ξ hξ ↦ ⟨fun ⟨V, hV, hminV⟩ ↦ ?_, fun hEq ↦ hEq ▸ hstrict.isLocalMinSol⟩,
    fun ξ hξ hne ↦ hlt_ball ξ (hsub hξ) hne⟩
  by_contra hne
  let γ : ℝ → Euc[n_x] := fun s ↦ ξStar + s • (ξ - ξStar)
  have hpre : γ ⁻¹' V ∈ 𝓝 (1 : ℝ) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa [γ] using hV)
  obtain ⟨δ, hδ, hball_pre⟩ := Metric.mem_nhds_iff.mp hpre
  let s : ℝ := max 0 (1 - δ / 2); have hs1 : s < 1 := max_lt zero_lt_one (by linarith)
  have hγs_mem : γ s ∈ V := hball_pre (mem_ball.mpr <| by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs1)]; linarith [le_max_right (0 : ℝ) (1 - δ / 2)])
  have hray := Convex.taylorRemainder_ray_lt_of_hessian_pos isOpen_ball (convex_ball c R_outer)
    hg.contDiffOn (fun ζ hζ v hv ↦ (mul_pos hc_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      (hcoerc ζ hζ v)) (hsub hξ) hξStar_ball hne (le_max_left 0 _) hs1
  rw [Convex.taylorRemainder_def, Convex.taylorRemainder_def, hcrit, zero_apply, zero_apply,
    sub_zero, sub_zero] at hray
  linarith [hminV (γ s) hγs_mem]

private lemma hessian_coercive_of_norm_sub_le {n_x : ℕ}
    {H H₀ : Euc[n_x] →L[ℝ] Euc[n_x] →L[ℝ] ℝ} {μ : ℝ}
    (hH₀ : ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ H₀ v v) (hsub : ‖H - H₀‖ ≤ μ / 2) :
    ∀ v : Euc[n_x], (μ / 2) * ‖v‖ ^ 2 ≤ H v v := fun v ↦ by
  have hnv := norm_nonneg v
  have hdiff : |(H - H₀) v v| ≤ (μ / 2) * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖(H - H₀) v v‖ ≤ ‖(H - H₀) v‖ * ‖v‖ := ((H - H₀) v).le_opNorm v
      _ ≤ (‖H - H₀‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right ((H - H₀).le_opNorm v) hnv
      _ ≤ ((μ / 2) * ‖v‖) * ‖v‖ := by gcongr
      _ = (μ / 2) * ‖v‖ ^ 2 := by ring
  rw [sub_apply, sub_apply] at hdiff
  linarith [hH₀ v, (neg_sub (H v v) (H₀ v v) ▸ neg_le_abs _).trans hdiff]

private lemma exists_mhe_minimizer_of_uniform_ift {n_x : ℕ} {J X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {obj : J → Euc[n_x] → X → ℝ} {c : J → Euc[n_x]}
    {ν R R_outer μ α M_x : ℝ} {g₁ : ℝ → ℝ → ℝ} {g₂ : ℝ → ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hRR : R < R_outer) (hμ : 0 < μ) (hα : α < 1)
    (hobj_c2 : ∀ t η, ContDiff ℝ 2 (fun ξ ↦ obj t ξ η))
    (hF_c1 : ∀ t, ContDiffOn ℝ 1 (fun p : X × Euc[n_x] ↦ fderiv ℝ (fun ξ ↦ obj t ξ p.1) p.2) univ)
    (hcrit0 : ∀ t, fderiv ℝ (fun ξ ↦ obj t ξ 0) (c t) = 0)
    (hH₀_coerc : ∀ t v, μ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun ξ ↦ obj t ξ 0)) (c t) v v)
    (hH_outer : ∀ t, ∀ ζ ∈ ball (c t) R_outer, ∀ η ∈ ball (0 : X) ν,
      ‖fderiv ℝ (fderiv ℝ (fun ξ ↦ obj t ξ η)) ζ -
        fderiv ℝ (fderiv ℝ (fun ξ ↦ obj t ξ 0)) (c t)‖ ≤ μ / 2)
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ ν →
      0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ R → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ t, ∀ η ∈ ball (0 : X) ν, ∀ ξ ∈ closedBall (c t) R,
      ‖fderiv ℝ (fderiv ℝ (fun ξ' ↦ obj t ξ' η)) ξ -
        fderiv ℝ (fderiv ℝ (fun ξ' ↦ obj t ξ' 0)) (c t)‖ ≤ g₁ ‖η‖ ‖ξ - c t‖)
    (hg₂_mono : ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ ν → g₂ r₁ ≤ g₂ r₂)
    (hg₂ : ∀ t, ∀ η ∈ ball (0 : X) ν, ‖fderiv ℝ (fun ξ ↦ obj t ξ η) (c t)‖ ≤ g₂ ‖η‖)
    (hLg₁ : μ⁻¹ * g₁ ν R ≤ α) (hLg₂ : μ⁻¹ * g₂ ν ≤ R * (1 - α))
    (hDη_le : ∀ t, ∀ ξ ∈ closedBall (c t) R, ∀ η ∈ ball (0 : X) ν,
      ‖fderiv ℝ (fun η' ↦ fderiv ℝ (fun ξ' ↦ obj t ξ' η') ξ) η‖ ≤ M_x) :
    ∃ φ : J → X → Euc[n_x], ∀ t,
      ContDiffOn ℝ 1 (φ t) (ball (0 : X) ν) ∧ φ t 0 = c t ∧
      ∀ η ∈ ball (0 : X) ν, φ t η ∈ closedBall (c t) R ∧
        IsStrictLocalMinSol (fun ξ ↦ obj t ξ η) (φ t η) ∧
        (∀ ξ ∈ closedBall (c t) R, IsLocalMinSol (fun ξ' ↦ obj t ξ' η) ξ ↔ ξ = φ t η) ∧
        (∀ ξ ∈ closedBall (c t) R, ξ ≠ φ t η → obj t (φ t η) η < obj t ξ η) ∧
        ‖φ t η - c t‖ ≤ (μ⁻¹ * M_x / (1 - μ⁻¹ * g₁ ν R)) * ‖η‖ := by
  let F : J → X × Euc[n_x] → (Euc[n_x] →L[ℝ] ℝ) := fun t p ↦ fderiv ℝ (fun ξ ↦ obj t ξ p.1) p.2
  have hL₀_ex : ∀ t : J, ∃ e : Euc[n_x] ≃L[ℝ] (Euc[n_x] →L[ℝ] ℝ),
      (e : Euc[n_x] →L[ℝ] (Euc[n_x] →L[ℝ] ℝ)) = fderiv ℝ (fun ξ' ↦ F t (0, ξ')) (c t) ∧
      ‖(e.symm : (Euc[n_x] →L[ℝ] ℝ) →L[ℝ] Euc[n_x])‖ ≤ μ⁻¹ :=
    fun t ↦ exists_continuousLinearEquiv_of_coercive _ hμ (hH₀_coerc t)
  let L₀ : J → Euc[n_x] ≃L[ℝ] (Euc[n_x] →L[ℝ] ℝ) := fun t ↦ (hL₀_ex t).choose
  obtain ⟨φ, hφ_mem, hφ_base, hφ_iff, -, hφ_c1, -⟩ :=
    ContDiffOn.exists_uniform_implicit_function (J := J) (Ω := univ) isOpen_univ
      (F := F) (x₀ := fun _ ↦ 0) (y₀ := c) (δ := ν) (ε := R) (L := μ⁻¹) (α := α)
      hν hR (inv_pos.mpr hμ) hα (fun _ ↦ subset_univ _) hcrit0 hF_c1 L₀
      (fun t ↦ (hL₀_ex t).choose_spec.1) (fun t ↦ (hL₀_ex t).choose_spec.2) (g₁ := g₁) (g₂ := g₂)
      hg₁_mono (fun t η hη ξ hξ ↦ by rw [sub_zero]; exact hg₁ t η hη ξ hξ) hg₂_mono
      (fun t η hη ↦ by rw [sub_zero]; exact hg₂ t η hη) hLg₁ hLg₂
  refine ⟨φ, fun t ↦ ⟨hφ_c1 t, hφ_base t, fun η hη ↦ ?_⟩⟩
  obtain ⟨hstrict, huniq, hglob⟩ := strictLocalMinSol_and_unique_of_hessian_coercive
    (hobj_c2 t η) hRR (half_pos hμ) (hφ_mem t η hη)
    ((hφ_iff t η hη (φ t η) (hφ_mem t η hη)).mpr rfl)
    (fun ζ hζ ↦ hessian_coercive_of_norm_sub_le (hH₀_coerc t) (hH_outer t ζ hζ η hη))
  have hlip := ContDiffOn.norm_uniform_implicit_sub_base_le (Ω := univ) isOpen_univ (hF_c1 t)
    hν hR (inv_pos.mpr hμ) hα (subset_univ _) (hcrit0 t) (L₀ t) (hL₀_ex t).choose_spec.1
    (hL₀_ex t).choose_spec.2 hg₁_mono
    (fun η' hη' ξ hξ ↦ by rw [sub_zero]; exact hg₁ t η' hη' ξ hξ)
    hLg₁ (hφ_mem t) (fun η' hη' ↦ (hφ_iff t η' hη' (φ t η') (hφ_mem t η' hη')).mpr rfl)
    (M_x := M_x) (fun η' hη' ↦ hDη_le t (φ t η') (hφ_mem t η' hη') η' hη') hη
  rw [sub_zero] at hlip
  exact ⟨hφ_mem t η hη, hstrict, huniq, hglob, hlip⟩

/-! ## 3. Theorem 4.23: Local Perturbed MHE Robustness under Weak Persistence -/

section PerturbedMHERobustness

variable {n_x n_u n_y : ℕ} {f : Euc[n_x] × Euc[n_u] → Euc[n_x]}
  {h : Euc[n_x] × Euc[n_u] → Euc[n_y]} {u : ℝ → Euc[n_u]} {U : Set Euc[n_u]}

/-- **Theorem 4.23 (`th_weak_per_robustness`, Appendix G)**: under `C²` dynamics and output,
weak persistence with finite sensitivity at `x₀` yields `T > 0` such that at each `t ≥ T`, for
small window noise `η ∈ ball 0 ν_t`, `perturbedCumError` admits a `C¹` map `ξStar` of unique local
(and strict local) minimizers on `closedBall (refTraj f u x₀ (t - T)) R_t` with
`‖ξStar η - refTraj f u x₀ (t - T)‖ ≤ K_t * ‖η‖`. -/
theorem weak_persistence_perturbed_mhe_robustness (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) {x₀ : Euc[n_x]}
    (hwp : IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀) :
    ∃ T > 0, ∀ t ≥ T, ∃ ν_t > 0, ∃ R_t > 0, ∃ K_t > 0,
      ∃ ξStar : WNS[n_y, n_x, t, T] → Euc[n_x],
        ContDiffOn ℝ 1 ξStar (ball (0 : WNS[n_y, n_x, t, T]) ν_t) ∧
        ξStar 0 = rT[f, u, x₀, t, T] ∧
        ∀ η ∈ ball (0 : WNS[n_y, n_x, t, T]) ν_t,
          ξStar η ∈ rB[f, u, x₀, t, T, R_t] ∧
          IsStrictLocalMinSol (fun ξ ↦ pErr[f, h, u, x₀, t, T, ξ, η]) (ξStar η) ∧
          (∀ ξ ∈ rB[f, u, x₀, t, T, R_t],
            IsLocalMinSol (fun ξ' ↦ pErr[f, h, u, x₀, t, T, ξ', η]) ξ ↔ ξ = ξStar η) ∧
          (∀ ξ ∈ rB[f, u, x₀, t, T, R_t], ξ ≠ ξStar η →
            pErr[f, h, u, x₀, t, T, ξStar η, η] < pErr[f, h, u, x₀, t, T, ξ, η]) ∧
          ‖ξStar η - rT[f, u, x₀, t, T]‖ ≤ K_t * ‖η‖ := by
  have ⟨hf1, hh1⟩ : ContDiff ℝ 1 f ∧ ContDiff ℝ 1 h := ⟨hf.of_le one_le_two, hh.of_le one_le_two⟩
  have hflow := hpflow.hasGlobalControlFlow
  obtain ⟨T, hT, hgram⟩ :=
    exists_obsGramian_pos_of_isWeaklyPersistentWithFiniteSensitivityAt hf hh hu hflow hwp
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT.le⟩
  let c := rT[f, u, x₀, t, T]; let H₀ := hPErr[f, h, u, x₀, t, T, c, 0]
  obtain ⟨μ_t, hμ_t, hH₀_coerc⟩ := exists_coercive_of_pos_def H₀ fun v hv ↦ by
    rw [show H₀ v v = 2 * ⟪obsGramian f h u t T c v, v⟫_ℝ from
      fderiv_two_perturbedCumError_xi_ref_zero hf hh hu hflow hT ht v v]
    exact mul_pos two_pos (hgram t ht v hv)
  have hH_cont := (continuous_fderiv_two_perturbedCumError_xi (x₀ := x₀) hf hh hu hpflow hT.le
    ht).continuousAt (x := (c, (0 : WNS[n_y, n_x, t, T])))
  obtain ⟨ρ, hρ, hH_near⟩ := Metric.continuousAt_iff.mp hH_cont (μ_t / 2) (half_pos hμ_t)
  let R_t := ρ / 3; let R_outer := 2 * R_t; let ν₁ := ρ / 2
  have ⟨hR_t, hν₁⟩ : 0 < R_t ∧ 0 < ν₁ := ⟨by positivity, by positivity⟩
  have hH_ball : ∀ ξ ∈ ball c R_outer, ∀ η ∈ ball (0 : WNS[n_y, n_x, t, T]) ν₁,
      ‖hPErr[f, h, u, x₀, t, T, ξ, η] - H₀‖ ≤ μ_t / 2 := fun ξ hξ η hη ↦ by
    have hdist : dist (ξ, η) (c, (0 : WNS[n_y, n_x, t, T])) < ρ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.mp hξ).trans (by dsimp only [R_outer, R_t]; linarith),
        (mem_ball.mp hη).trans (by dsimp only [ν₁]; linarith)⟩
    exact (show ‖hPErr[f, h, u, x₀, t, T, ξ, η] - H₀‖ < μ_t / 2 by
      simpa only [dist_eq_norm] using hH_near hdist).le
  obtain ⟨Ru, _, hRu⟩ := hu.bddAbove_norm_Icc hs₁ hs₁₂
  let Γ := controlFlowPath f u (t - T) t hf1 hu hflow hs₁ hs₁₂
  have hΓ_c1 : ContDiff ℝ 1 Γ := contDiff_controlFlowPath le_rfl hf1 hu hflow hs₁ hs₁₂
  obtain ⟨Rx₀, hRx₀⟩ :=
    (isCompact_closedBall c R_t).exists_bound_of_continuousOn hΓ_c1.continuous.continuousOn
  obtain ⟨MΦ₀, hMΦ₀⟩ := (isCompact_closedBall c R_t).exists_bound_of_continuousOn
    (hΓ_c1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨Mx, _, hMx⟩ := exists_bound_perturbedRefTraj_window (x₀ := x₀) hf1 hu hpflow hT ht hν₁
  obtain ⟨Mw, hMw, hMw_b⟩ :=
    exists_bound_fderiv_perturbedRefTraj_window (x₀ := x₀) hf1 hu hpflow hT ht hν₁
  let Rx := max (max Rx₀ Mx) 1; let MΦ := max MΦ₀ 1
  obtain ⟨MH₀, hMH₀⟩ := ((isCompact_closedBall (0 : Euc[n_x]) Rx).prod
    (isCompact_closedBall (0 : Euc[n_u]) Ru)).exists_bound_of_continuousOn
      (contDiff_outputJac (m := 0) hh1).continuous.continuousOn
  let M_H := max MH₀ 1; let M_s := M_H * MΦ; let C_t := max (2 * T * M_s * (1 + M_H * Mw)) 1
  have hC_t : 0 < C_t := lt_max_of_lt_right zero_lt_one
  have hDη_le : ∀ ξ ∈ closedBall c R_t, ∀ η : WNS[n_y, n_x, t, T], ‖η‖ ≤ ν₁ →
      ‖fderiv ℝ (fun η' ↦ dPErr[f, h, u, x₀, t, T, ξ, η']) η‖ ≤ C_t := fun ξ hξ η hη ↦ by
    refine (norm_fderiv_eta_fderiv_perturbedCumError_xi_le (x₀ := x₀) hf1 hh1 hu hpflow hT.le ht
      (by positivity) (by positivity) hMw.le ξ η ?_ ?_
      (fun s hs ↦ hMw_b s hs η.2 ((norm_snd_le η).trans hη))).trans (le_max_left _ _)
    · intro s hs
      have hJ_le : ‖outputJac h (controlFlow f u s (t - T) ξ) (u s)‖ ≤ M_H :=
        (hMH₀ (controlFlow f u s (t - T) ξ, u s)
          ⟨mem_closedBall_zero_iff.mpr (((ContinuousMap.norm_coe_le_norm (Γ ξ) ⟨s, hs⟩).trans
            (hRx₀ ξ hξ)).trans ((le_max_left _ _).trans (le_max_left _ _))),
           mem_closedBall_zero_iff.mpr (hRu s hs)⟩).trans (le_max_left _ _)
      have hfd_eq : flowDeriv f u s (t - T) ξ =
          (ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc (t - T) t)).comp (fderiv ℝ Γ ξ) := by
        rw [flowDeriv_def]
        exact ((ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc (t - T) t)).hasFDerivAt.comp ξ
          (hΓ_c1.differentiable one_ne_zero ξ).hasFDerivAt).fderiv
      have hΦ_le : ‖flowDeriv f u s (t - T) ξ‖ ≤ MΦ :=
        (flowDeriv f u s (t - T) ξ).opNorm_le_bound (by positivity) fun v ↦ by
          rw [hfd_eq, ContinuousLinearMap.comp_apply]
          exact ((ContinuousMap.norm_coe_le_norm (fderiv ℝ Γ ξ v) ⟨s, hs⟩).trans
            ((fderiv ℝ Γ ξ).le_opNorm v)).trans
              (mul_le_mul_of_nonneg_right ((hMΦ₀ ξ hξ).trans (le_max_left _ _)) (norm_nonneg v))
      rw [outputSens_def]
      exact ((outputJac h _ _).opNorm_comp_le _).trans
        (mul_le_mul hJ_le hΦ_le (norm_nonneg _) (by positivity))
    · intro s hs
      exact (hMH₀ (perturbedRefTraj f u x₀ η.2 s, u s)
        ⟨mem_closedBall_zero_iff.mpr ((hMx s hs η.2 ((norm_snd_le η).trans hη)).trans
          ((le_max_right _ _).trans (le_max_left _ _))),
         mem_closedBall_zero_iff.mpr (hRu s hs)⟩).trans (le_max_left _ _)
  let ν_t := min ν₁ (R_t * μ_t / (2 * C_t))
  have hν_t : 0 < ν_t := lt_min hν₁ (by positivity); have hν_t_le : ν_t ≤ ν₁ := min_le_left _ _
  obtain ⟨φ, hφ⟩ := exists_mhe_minimizer_of_uniform_ift (J := Unit)
    (obj := fun _ ξ η ↦ pErr[f, h, u, x₀, t, T, ξ, η]) (c := fun _ ↦ c) (ν := ν_t) (R := R_t)
    (R_outer := R_outer) (μ := μ_t) (α := 1 / 2) (M_x := C_t) (g₁ := fun _ _ ↦ μ_t / 2)
    (g₂ := fun r ↦ C_t * r) hν_t hR_t (by dsimp only [R_outer]; linarith) hμ_t (by norm_num)
    (fun _ η ↦ contDiff_perturbedCumError_xi (x₀ := x₀) one_le_two hf hh hu hpflow hT.le ht η)
    (fun _ ↦ ((contDiff_one_fderiv_perturbedCumError_xi (x₀ := x₀) hf hh hu hpflow hT.le ht).comp
      (contDiff_snd.prodMk contDiff_fst)).contDiffOn)
    (fun _ ↦ fderiv_perturbedCumError_xi_ref_zero hf1 hu hflow hT.le ht) (fun _ ↦ hH₀_coerc)
    (fun _ ζ hζ η hη ↦ hH_ball ζ hζ η (ball_subset_ball hν_t_le hη))
    (fun _ _ _ _ _ _ _ _ _ _ ↦ le_rfl)
    (fun _ η hη ξ hξ ↦ hH_ball ξ (closedBall_subset_ball (by dsimp only [R_outer]; linarith) hξ)
      η (ball_subset_ball hν_t_le hη))
    (fun _ _ _ hr _ ↦ mul_le_mul_of_nonneg_left hr hC_t.le)
    (fun _ η hη ↦ norm_fderiv_perturbedCumError_xi_ref_le (x₀ := x₀) hf1 hh1 hu hpflow hT.le ht
      hν₁.le (fun η' hη' ↦ hDη_le c (mem_closedBall_self hR_t.le) η' hη')
      ((mem_ball_zero_iff.mp hη).le.trans hν_t_le))
    (by field_simp [hμ_t.ne']; norm_num)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_t.le)
      (inv_nonneg.mpr hμ_t.le)).trans_eq (by field_simp [hμ_t.ne', hC_t.ne']; ring))
    (fun _ ξ hξ η hη ↦ hDη_le ξ hξ η ((mem_ball_zero_iff.mp hη).le.trans hν_t_le))
  obtain ⟨hc1, hbase, hall⟩ := hφ ()
  refine ⟨ν_t, hν_t, R_t, hR_t, 2 * C_t / μ_t, by positivity, φ (), hc1, hbase, fun η hη ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall η hη
  rw [show μ_t⁻¹ * C_t / (1 - μ_t⁻¹ * (μ_t / 2)) = 2 * C_t / μ_t by
    field_simp [hμ_t.ne']; ring] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## 4. Theorem 4.25: Time-Uniform Perturbed MHE Robustness under Weak Regular Persistence -/

private lemma exists_uniform_perturbed_hessian_and_grad_bounds (hf : ContDiff ℝ 3 f)
    (hh : ContDiff ℝ 3 h) (hU : IsCompact U) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) {x₀ : Euc[n_x]} {T : ℝ} (hT : 0 < T)
    (hderiv : HasUniformBoundedProcessNoiseDeriv f u x₀) (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ R₁ > 0, ∃ ν₁ > 0, ∃ a₁ > 0, ∃ a₂ > 0,
      (∀ t ≥ T, ∀ ξ ∈ rB[f, u, x₀, t, T, R₁], ∀ η : GNS[n_y, n_x], ‖η‖ ≤ ν₁ →
        ‖hGErr[f, h, u, x₀, t, T, ξ, η] - hGErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], 0]‖ ≤
          a₁ * (‖η‖ + ‖ξ - rT[f, u, x₀, t, T]‖)) ∧
      (∀ t ≥ T, ∀ ξ ∈ rB[f, u, x₀, t, T, R₁], ∀ η : GNS[n_y, n_x], ‖η‖ ≤ ν₁ →
        ‖fderiv ℝ (fun η' ↦ dGErr[f, h, u, x₀, t, T, ξ, η']) η‖ ≤ a₂) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hflow := hpflow.hasGlobalControlFlow
  obtain ⟨R_s, hR_s, _, _, _, _, M_s, hM_s, _, _, _, _, hsens⟩ :=
    hreg.exists_bound_outputSens_two hT hf hh hU hu hflow
  obtain ⟨R_l, hR_l, _, _, M₁, hM₁, M₂, hM₂, M₃, hM₃, hOutB⟩ :=
    hreg.exists_bound_outputLp_two hT hf hh hU hu hflow
  obtain ⟨M_ref, _, href_b⟩ := hreg.exists_bound_refTraj hT hf1 hu hflow
  obtain ⟨ν_d, hν_d, M_w, hM_w, hderiv_b⟩ := hderiv.exists_bound_fderiv_procNoiseLp hf1 hu hpflow
  obtain ⟨ν_x, hν_x, M_x, _, hptraj_b⟩ :=
    exists_uniform_bound_perturbedRefTraj_procNoiseLp hf1 hu hpflow hderiv ⟨M_ref, href_b⟩
  obtain ⟨B_H, hB_H⟩ := ((isCompact_closedBall (0 : Euc[n_x]) M_x).prod
    hU).exists_bound_of_continuousOn (contDiff_outputJac (m := 0) hh1).continuous.continuousOn
  let M_H := max B_H 1; let R₁ := min R_s R_l; let ν₁ := min ν_d ν_x
  have hM_H : 0 < M_H := lt_max_of_lt_right zero_lt_one
  have hR₁ : 0 < R₁ := lt_min hR_s hR_l; have hν₁ : 0 < ν₁ := lt_min hν_d hν_x
  let C_ξ := 2 * T * (3 * M₁ * M₂ + M₃ * (M₁ * R₁ + (1 + M_H * M_w) * ν₁))
  let C_η := 2 * T * M₂ * (1 + M_H * M_w)
  let a₁ := max (max C_ξ C_η) 1; let a₂ := max (2 * T * M_s * (1 + M_H * M_w)) 1
  have hH_box : ∀ t ≥ T, ∀ w' : PN[n_x, t], ‖w'‖ ≤ ν₁ → ∀ s ∈ Icc (t - T) t,
      ‖outputJac h (perturbedRefTraj f u x₀ w' s) (u s)‖ ≤ M_H := fun t ht w' hw' s hs ↦
    (hB_H (perturbedRefTraj f u x₀ w' s, u s)
      ⟨mem_closedBall_zero_iff.mpr (hptraj_b t (hT.le.trans ht) s
          ⟨(sub_nonneg.mpr ht).trans hs.1, hs.2⟩ w' (hw'.trans (min_le_right _ _))),
        hu.1 s ((sub_nonneg.mpr ht).trans hs.1)⟩).trans (le_max_left _ _)
  have hw_box : ∀ t ≥ T, ∀ w' : PN[n_x, t], ‖w'‖ ≤ ν₁ → ∀ s ∈ Icc (t - T) t,
      ‖fderiv ℝ (fun w'' : PN[n_x, t] ↦ perturbedRefTraj f u x₀ w'' s) w'‖ ≤ M_w :=
    fun t ht w' hw' s hs ↦ hderiv_b t (hT.le.trans ht) s
      ⟨(sub_nonneg.mpr ht).trans hs.1, hs.2⟩ w' (hw'.trans (min_le_left _ _))
  refine ⟨R₁, hR₁, ν₁, hν₁, a₁, lt_max_of_lt_right zero_lt_one, a₂,
    lt_max_of_lt_right zero_lt_one, fun t ht ξ hξ η hη ↦ ?_, fun t ht ξ hξ η hη ↦ ?_⟩
  · obtain ⟨hOnorm, hOlip⟩ := hOutB t ht (sub_nonneg.mpr ht) (sub_le_self t hT.le)
    have hsub_R : ∀ ζ ∈ rB[f, u, x₀, t, T, R₁], ζ ∈ rB[f, u, x₀, t, T, R_l] :=
      closedBall_subset_closedBall (min_le_right _ _)
    have hosc := norm_fderiv_two_globalPerturbedCumError_sub_le_of_bounds (x₀ := x₀)
      hf2 hh2 hu hpflow hT.le ht hR₁.le hν₁.le hM₁.le hM₂.le hM₃.le hM_H.le hM_w.le
      (fun ζ hζ ↦ (hOnorm ζ (hsub_R ζ hζ)).2.1) (hOnorm _ (mem_closedBall_self hR_l.le)).2.2
      (fun ζ hζ ↦ (hOlip _ (mem_closedBall_self hR_l.le) ζ (hsub_R ζ hζ)).2.1)
      (fun ζ hζ ↦ (hOlip _ (mem_closedBall_self hR_l.le) ζ (hsub_R ζ hζ)).2.2)
      (hH_box t ht) (hw_box t ht) hξ hη
    have hCξ_le : C_ξ ≤ a₁ := (le_max_left _ _).trans (le_max_left _ _)
    have hCη_le : C_η ≤ a₁ := (le_max_right _ _).trans (le_max_left _ _)
    dsimp only [C_ξ, C_η] at hCξ_le hCη_le
    nlinarith [norm_nonneg (ξ - rT[f, u, x₀, t, T]), norm_nonneg η]
  · have hw_norm :
        ‖restrictLpCLM Euc[n_x] (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0) η.2‖ ≤ ν₁ :=
      (norm_restrictLpCLM_apply_le _ η.2).trans ((norm_snd_le η).trans hη)
    refine (norm_fderiv_eta_fderiv_globalPerturbedCumError_xi_le (x₀ := x₀) hf1 hh1 hu hpflow
      hT.le ht hM_s.le hM_H.le hM_w.le ξ η
      (fun s hs ↦ (hsens t ht s hs ξ (closedBall_subset_closedBall (min_le_left _ _) hξ)).2.2.1)
      (fun s hs ↦ by
        rw [← perturbedRefTraj_restrictLpCLM hf1 hu (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
          (Icc_subset_Icc_right hs.2) x₀ η.2]
        exact hH_box t ht _ hw_norm s hs)
      (fun s hs ↦ hw_box t ht _ hw_norm s hs)).trans (le_max_left _ _)

/-- **Theorem 4.25 (`th_weak_reg_per_robustness`, Remark 4.27, Appendix I)**: under `C³` dynamics
and output, compact `U`, uniform process-noise derivative stability, regular boundedness, and weak
regular persistence with finite sensitivity at horizon `T`, there exist time-independent constants
`μ, R', ν' > 0` and monotone functions `g₁(ν, R) = a₁ (ν + R)`, `g₂(ν) = a₂ ν`, `g₃(ν, R) = a₂`
such that for all admissible `(ν, R, α)` satisfying `\eqref{eq:conditions_neigh_th_weak_reg}` and
all `t ≥ T`, `globalPerturbedCumError` has a `C¹` map `ξStar` of unique local (and strict local)
minimizers in `closedBall (refTraj f u x₀ (t - T)) R` satisfying the time-uniform bound
`‖ξStar η - refTraj f u x₀ (t - T)‖ ≤ (g₃ ν R / (μ - g₁ ν R)) * ‖η‖`. -/
theorem weak_regular_persistence_perturbed_mhe_robustness (hf : ContDiff ℝ 3 f)
    (hh : ContDiff ℝ 3 h) (hU : IsCompact U) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) {x₀ : Euc[n_x]} {T : ℝ}
    (hderiv : HasUniformBoundedProcessNoiseDeriv f u x₀)
    (hwrp : IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T)
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ μ > 0, ∃ R' > 0, ∃ ν' > 0,
      ∃ (g₁ : ℝ → ℝ → ℝ) (g₂ : ℝ → ℝ) (g₃ : ℝ → ℝ → ℝ),
        (∀ r ≥ 0, ∀ s ≥ 0, 0 ≤ g₁ r s ∧ 0 ≤ g₃ r s) ∧
        (∀ r ≥ 0, 0 ≤ g₂ r) ∧
        (∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → 0 ≤ s₁ → s₁ ≤ s₂ →
          g₁ r₁ s₁ ≤ g₁ r₂ s₂ ∧ g₃ r₁ s₁ ≤ g₃ r₂ s₂) ∧
        (∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → g₂ r₁ ≤ g₂ r₂) ∧
        g₁ 0 0 = 0 ∧ g₂ 0 = 0 ∧
        Tendsto (fun p : ℝ × ℝ ↦ g₁ p.1 p.2) (𝓝 (0, 0)) (𝓝 0) ∧
        Tendsto g₂ (𝓝 0) (𝓝 0) ∧
        (∃ a₁ > 0, ∃ a₂ > 0,
          (∀ r s, g₁ r s = a₁ * (r + s)) ∧ (∀ r, g₂ r = a₂ * r) ∧ (∀ r s, g₃ r s = a₂)) ∧
        ∀ ⦃ν R α : ℝ⦄, 0 < ν → ν < ν' → 0 < R → R < R' → 0 < α → α < 1 →
          g₁ ν R / μ ≤ α → g₂ ν / μ ≤ R * (1 - α) →
          ∀ t ≥ T, ∃ ξStar : GNS[n_y, n_x] → Euc[n_x],
            ContDiffOn ℝ 1 ξStar (ball (0 : GNS[n_y, n_x]) ν) ∧
            ξStar 0 = rT[f, u, x₀, t, T] ∧
            ∀ η ∈ ball (0 : GNS[n_y, n_x]) ν,
              ξStar η ∈ rB[f, u, x₀, t, T, R] ∧
              IsStrictLocalMinSol (fun ξ ↦ gErr[f, h, u, x₀, t, T, ξ, η]) (ξStar η) ∧
              (∀ ξ ∈ rB[f, u, x₀, t, T, R],
                IsLocalMinSol (fun ξ' ↦ gErr[f, h, u, x₀, t, T, ξ', η]) ξ ↔ ξ = ξStar η) ∧
              (∀ ξ ∈ rB[f, u, x₀, t, T, R], ξ ≠ ξStar η →
                gErr[f, h, u, x₀, t, T, ξStar η, η] < gErr[f, h, u, x₀, t, T, ξ, η]) ∧
              ‖ξStar η - rT[f, u, x₀, t, T]‖ ≤ (g₃ ν R / (μ - g₁ ν R)) * ‖η‖ := by
  have hT : 0 < T := (isWeaklyRegularlyPersistentWithFiniteSensitivityAt_iff.mp hwrp).1
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hflow := hpflow.hasGlobalControlFlow
  obtain ⟨μ₀, hμ₀, hgram⟩ :=
    exists_obsGramian_lower_bound_of_isWeaklyRegularlyPersistentWithFiniteSensitivityAt
      hf hh hU hu hflow hwrp hreg
  let μ := 2 * μ₀; have hμ : 0 < μ := mul_pos two_pos hμ₀
  obtain ⟨R₁, hR₁, ν₁, hν₁, a₁, ha₁, a₂, ha₂, hH_osc, hDη_unif⟩ :=
    exists_uniform_perturbed_hessian_and_grad_bounds hf hh hU hu hpflow hT hderiv hreg
  let g₁ : ℝ → ℝ → ℝ := fun r s ↦ a₁ * (r + s)
  let g₂ : ℝ → ℝ := fun r ↦ a₂ * r; let g₃ : ℝ → ℝ → ℝ := fun _ _ ↦ a₂
  let R' := min R₁ (μ / (4 * a₁)); let ν' := min ν₁ (μ / (4 * a₁))
  have hR' : 0 < R' := lt_min hR₁ (by positivity); have hν' : 0 < ν' := lt_min hν₁ (by positivity)
  have hlim1 : Tendsto (fun p : ℝ × ℝ ↦ g₁ p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × ℝ ↦ a₁ * (p.1 + p.2) := by fun_prop
    simpa [g₁] using hc.tendsto ((0 : ℝ), (0 : ℝ))
  have hlim2 : Tendsto g₂ (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun r : ℝ ↦ a₂ * r := by fun_prop
    simpa [g₂] using hc.tendsto (0 : ℝ)
  refine ⟨μ, hμ, R', hR', ν', hν', g₁, g₂, g₃,
    fun r hr s hs ↦ ⟨by dsimp only [g₁]; positivity, ha₂.le⟩,
    fun r hr ↦ by dsimp only [g₂]; positivity,
    fun r₁ r₂ s₁ s₂ _ hr _ hs ↦ ⟨by dsimp only [g₁]; nlinarith, le_rfl⟩,
    fun r₁ r₂ _ hr ↦ by dsimp only [g₂]; nlinarith, by simp [g₁], by simp [g₂], hlim1, hlim2,
    ⟨a₁, ha₁, a₂, ha₂, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
  intro ν R α hν hν_lt hR hR_lt _ hα_lt hg₁_cond hg₂_cond
  obtain ⟨φ, hφ⟩ := exists_mhe_minimizer_of_uniform_ift (J := {t : ℝ // T ≤ t})
    (obj := fun t ξ η ↦ gErr[f, h, u, x₀, t.1, T, ξ, η]) (c := fun t ↦ rT[f, u, x₀, t.1, T])
    (ν := ν) (R := R) (R_outer := R') (μ := μ) (α := α) (M_x := a₂) (g₁ := g₁) (g₂ := g₂)
    hν hR hR_lt hμ hα_lt
    (fun t η ↦ (contDiff_globalPerturbedCumError (x₀ := x₀) one_le_two hf2 hh2 hu hpflow
      hT.le t.2).comp (contDiff_id.prodMk contDiff_const))
    (fun t ↦ ((contDiff_one_fderiv_globalPerturbedCumError_xi (x₀ := x₀) hf2 hh2 hu hpflow
      hT.le t.2).comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn)
    (fun t ↦ fderiv_globalPerturbedCumError_xi_ref_zero hf1 hu hflow hT.le t.2)
    (fun t v ↦ by
      rw [fderiv_two_globalPerturbedCumError_xi_ref_zero hf2 hh2 hu hflow hT t.2 v v]
      dsimp only [μ]; linarith [hgram t.1 t.2 v])
    (fun t ζ hζ η hη ↦
      (hH_osc t.1 t.2 ζ (closedBall_subset_closedBall (min_le_left _ _)
        (ball_subset_closedBall hζ)) η
        ((mem_ball_zero_iff.mp hη).le.trans (hν_lt.le.trans (min_le_left _ _)))).trans <|
          (mul_le_mul_of_nonneg_left (add_le_add
            (((mem_ball_zero_iff.mp hη).le.trans hν_lt.le).trans (min_le_right _ _))
            ((mem_ball_iff_norm.mp hζ).le.trans (min_le_right _ _))) ha₁.le).trans_eq
              (by field_simp [ha₁.ne']; ring))
    (fun r₁ r₂ s₁ s₂ _ hr _ _ hs _ ↦ by dsimp only [g₁]; nlinarith)
    (fun t η hη ξ hξ ↦ hH_osc t.1 t.2 ξ
      (closedBall_subset_closedBall (hR_lt.le.trans (min_le_left _ _)) hξ) η
      ((mem_ball_zero_iff.mp hη).le.trans (hν_lt.le.trans (min_le_left _ _))))
    (fun r₁ r₂ _ hr _ ↦ by dsimp only [g₂]; nlinarith)
    (fun t η hη ↦ norm_fderiv_globalPerturbedCumError_xi_ref_le (x₀ := x₀) hf1 hh1 hu hpflow
      hT.le t.2 hν₁.le (fun η' hη' ↦ hDη_unif t.1 t.2 _ (mem_closedBall_self hR₁.le) η' hη')
      ((mem_ball_zero_iff.mp hη).le.trans (hν_lt.le.trans (min_le_left _ _))))
    (by rwa [inv_mul_eq_div]) (by rwa [inv_mul_eq_div])
    (fun t ξ hξ η hη ↦ hDη_unif t.1 t.2 ξ
      (closedBall_subset_closedBall (hR_lt.le.trans (min_le_left _ _)) hξ) η
      ((mem_ball_zero_iff.mp hη).le.trans (hν_lt.le.trans (min_le_left _ _))))
  intro t ht
  obtain ⟨hc1, hbase, hall⟩ := hφ ⟨t, ht⟩
  have hden_pos : 0 < μ - g₁ ν R := sub_pos.mpr ((div_lt_one hμ).mp (hg₁_cond.trans_lt hα_lt))
  refine ⟨φ ⟨t, ht⟩, hc1, hbase, fun η hη ↦ ?_⟩
  obtain ⟨hmem, hstrict, huniq, hglob, hlip⟩ := hall η hη
  rw [show μ⁻¹ * a₂ / (1 - μ⁻¹ * g₁ ν R) = g₃ ν R / (μ - g₁ ν R) by
    dsimp only [g₃]; field_simp [hμ.ne', hden_pos.ne']] at hlip
  exact ⟨hmem, hstrict, huniq, hglob, hlip⟩

end PerturbedMHERobustness

/-! ## 5. Linear Damped System: Joint Non-Vacuity Witness and Erratum 6 Counterexample -/

private lemma isPerturbedControlSol_damped {d : ℕ} {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂) (ξ : Euc[d])
    (w : Lp Euc[d] ∞ (volume.restrict (Icc s₁ s₂))) :
    IsPerturbedControlSol (fun p : Euc[d] × Euc[d] ↦ -p.1 + p.2) (fun _ ↦ 0) w s₁ s₂ ξ
      (fun s ↦ Real.exp (-(s - s₁)) • ξ + Real.exp (-s) • ∫ τ in s₁..s, Real.exp τ • w τ) := by
  let g : ℝ → Euc[d] := fun τ ↦ Real.exp τ • w τ
  have hg_mem : MemLp g ∞ (volume.restrict (Icc s₁ s₂)) :=
    memLp_top_of_bound (Real.continuous_exp.aestronglyMeasurable.smul (Lp.aestronglyMeasurable w))
      (Real.exp s₂ * ‖w‖) <| by
        filter_upwards [ae_norm_le_lp_top w, ae_restrict_mem measurableSet_Icc] with τ hw hτ
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le]
        exact mul_le_mul (Real.exp_le_exp.mpr hτ.2) hw (norm_nonneg _) (Real.exp_pos s₂).le
  let I : ℝ → Euc[d] := fun s ↦ ∫ τ in s₁..s, g τ
  let γ : ℝ → Euc[d] := fun s ↦ Real.exp (-(s - s₁)) • ξ + Real.exp (-s) • I s
  have hI_cont : ContinuousOn I (Icc s₁ s₂) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_primitive_lp_top hs₁₂ (hg_mem.toLp g)).congr fun s ↦
        intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae_restrict_of_subset
          (uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2))
          hg_mem.coeFn_toLp))
  refine ⟨((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).continuousOn.smul
      continuousOn_const).add
      ((Real.continuous_exp.comp continuous_neg).continuousOn.smul hI_cont), fun s hs ↦ ?_⟩
  have hg_int : IntervalIntegrable g volume s₁ s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (IntegrableOn.mono_set (MemLp.integrable le_top hg_mem) (Icc_subset_Icc_right hs.2))
  have hγ_ac : AbsolutelyContinuousOnInterval γ s₁ s :=
    (((Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg).smul
      contDiff_const).contDiffOn.absolutelyContinuousOnInterval).add
      (((Real.contDiff_exp.comp contDiff_neg).contDiffOn.absolutelyContinuousOnInterval).smul
        (hg_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc))
  have hγ_deriv : ∀ᵐ τ, τ ∈ uIoc s₁ s → HasDerivAt γ (-γ τ + w τ) τ := by
    filter_upwards [hg_int.ae_hasDerivAt_integral] with τ hτ_ld hmem
    have h1 := (((hasDerivAt_id' τ).sub_const s₁).neg.exp).smul (hasDerivAt_const τ ξ)
    have h2 := ((hasDerivAt_id' τ).neg.exp).smul (hτ_ld (uIoc_subset_uIcc hmem) s₁ left_mem_uIcc)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [γ, g]
    simp only [Pi.neg_apply, smul_zero, zero_add, mul_neg, mul_one, smul_smul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_smul, neg_smul, neg_add_rev]; abel
  have hftc := hγ_ac.integral_eq_sub_of_ae_hasDerivAt hγ_deriv
  simp only [add_zero]; rw [hftc, show γ s₁ = ξ by simp [γ, I], add_sub_cancel]

private lemma controlFlow_damped {d : ℕ} {s₁ s : ℝ} (hs₁ : 0 ≤ s₁) (hs₁s : s₁ ≤ s) (ξ : Euc[d]) :
    controlFlow (fun p : Euc[d] × Euc[d] ↦ -p.1 + p.2) (fun _ ↦ 0) s s₁ ξ =
      Real.exp (-(s - s₁)) • ξ := by
  let γ : ℝ → Euc[d] := fun τ ↦ Real.exp (-(τ - s₁)) • ξ
  have hγ_cont : Continuous γ :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).smul continuous_const
  have hsol : IsControlSol (fun p : Euc[d] × Euc[d] ↦ -p.1 + p.2) (fun _ ↦ 0) s₁ s ξ γ :=
    ⟨hγ_cont.continuousOn, fun τ _ ↦ by
      have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := γ)
        (f' := fun r ↦ -γ r + (0 : Euc[d])) (fun r _ ↦
          ((((hasDerivAt_id' r).sub_const s₁).neg.exp).smul (hasDerivAt_const r ξ)).congr_deriv
            (by simp [γ]))
        ((hγ_cont.neg.add continuous_const).intervalIntegrable s₁ τ)
      dsimp only; rw [hInt]; simp [γ]⟩
  exact controlFlow_eq_of_isControlSol (contDiff_fst.neg.add contDiff_snd)
    (isPiecewiseContinuousInput_const (mem_closedBall_self zero_le_one)) hs₁ hsol s ⟨hs₁s, le_rfl⟩

private lemma damped_system_all_hypotheses (d : ℕ) [NeZero d] (x₀ : Euc[d]) :
    let f : Euc[d] × Euc[d] → Euc[d] := fun p ↦ -p.1 + p.2
    let h : Euc[d] × Euc[d] → Euc[d] := fun p ↦ p.1
    let u : ℝ → Euc[d] := fun _ ↦ 0; let U : Set Euc[d] := closedBall 0 1
    ContDiff ℝ 3 f ∧ ContDiff ℝ 3 h ∧ IsCompact U ∧ IsPiecewiseContinuousInput u U ∧
      HasGlobalPerturbedFlow f u ∧ HasUniformBoundedProcessNoiseDeriv f u x₀ ∧
      IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ 1 ∧
      IsRegularlyBoundedAt f u x₀ 1 := by
  intro f h u U
  let L_f : Euc[d] × Euc[d] →L[ℝ] Euc[d] :=
    -(ContinuousLinearMap.fst ℝ Euc[d] Euc[d]) + ContinuousLinearMap.snd ℝ Euc[d] Euc[d]
  have hf3 : ContDiff ℝ 3 f := contDiff_fst.neg.add contDiff_snd
  have hf1 : ContDiff ℝ 1 f := hf3.of_le (by norm_num)
  have hu : IsPiecewiseContinuousInput u U :=
    isPiecewiseContinuousInput_const (mem_closedBall_self zero_le_one)
  have hpflow : HasGlobalPerturbedFlow f u := fun _ _ _ hs₁₂ ξ w ↦
    ⟨_, isPerturbedControlSol_damped hs₁₂ ξ w⟩
  have hderiv : HasUniformBoundedProcessNoiseDeriv f u x₀ := by
    rw [hasUniformBoundedProcessNoiseDeriv_iff_procNoiseLp]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht w_t _ ↦
      (fderiv ℝ (fun w' : PN[d, t] ↦ perturbedRefTraj f u x₀ w' t) w_t).opNorm_le_bound
        zero_le_one fun Δw ↦ ?_⟩
    have hsol := isPerturbedControlSol_damped ht 0 Δw
    have hz_eq := eqOn_fderiv_perturbedRefTraj_of_integral (x₀ := x₀) hf1 hu hpflow ht w_t Δw
      (by simpa only [smul_zero, zero_add] using hsol.1) fun s hs ↦ by
        simpa only [show f = L_f from rfl, L_f.fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, L_f, add_apply, neg_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', add_zero, smul_zero, zero_add] using hsol.2 s hs
    have hval : fderiv ℝ (fun w' : PN[d, t] ↦ perturbedRefTraj f u x₀ w' t) w_t Δw =
        Real.exp (-t) • ∫ τ in (0 : ℝ)..t, Real.exp τ • Δw τ := (hz_eq ⟨ht, le_rfl⟩).symm
    rw [hval, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos (-t)).le]
    have hae : ∀ᵐ τ ∂volume, τ ∈ Ioc 0 t → ‖Real.exp τ • Δw τ‖ ≤ Real.exp τ * ‖Δw‖ :=
      ae_imp_of_ae_restrict ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
        (ae_norm_le_lp_top Δw)).mono fun τ hw ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le]; gcongr)
    have hint : ‖∫ τ in (0 : ℝ)..t, Real.exp τ • Δw τ‖ ≤ (Real.exp t - 1) * ‖Δw‖ :=
      (intervalIntegral.norm_integral_le_of_norm_le ht hae
        ((Real.continuous_exp.mul continuous_const).intervalIntegrable 0 t)).trans_eq
        ((intervalIntegral.integral_mul_const _ _).trans (by
          rw [show ∫ τ in (0 : ℝ)..t, Real.exp τ = Real.exp t - 1 by
            simpa only [Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun x _ ↦ Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable 0 t)]))
    have h1 := mul_le_mul_of_nonneg_left hint (Real.exp_pos (-t)).le
    have h2 : Real.exp (-t) * ((Real.exp t - 1) * ‖Δw‖) = (1 - Real.exp (-t)) * ‖Δw‖ := by
      linear_combination ‖Δw‖ * (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] :
        Real.exp (-t) * Real.exp t = 1)
    nlinarith [Real.exp_pos (-t), norm_nonneg Δw]
  have hwrp : IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ 1 := by
    rw [isWeaklyRegularlyPersistentWithFiniteSensitivityAt_iff]
    refine ⟨one_pos, 1, one_pos, fun r ↦ Real.exp (-2) * r ^ 2,
      hasFiniteSensitivity_iff_exists_quadratic_le.mpr
        ⟨(ODE.isClassK_pow (by decide)).const_mul (Real.exp_pos (-2)),
          1, one_pos, Real.exp (-2), Real.exp_pos (-2), fun _ _ ↦ le_rfl⟩,
      fun t ht ξ₁ _ ξ₂ _ ↦ ?_⟩
    dsimp only
    rw [cumOutputError_def, show ∫ s in (t - 1)..t, ‖h (controlFlow f u s (t - 1) ξ₁, u s) -
        h (controlFlow f u s (t - 1) ξ₂, u s)‖ ^ 2 =
        ∫ s in (t - 1)..t, (Real.exp (-(s - (t - 1))) * ‖ξ₁ - ξ₂‖) ^ 2 from
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by linarith)] at hs; dsimp only [h]
        rw [controlFlow_damped (sub_nonneg.mpr ht) hs.1 ξ₁,
          controlFlow_damped (sub_nonneg.mpr ht) hs.1 ξ₂, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le],
      show Real.exp (-2) * ‖ξ₁ - ξ₂‖ ^ 2 = ∫ _s in (t - 1)..t, Real.exp (-2) * ‖ξ₁ - ξ₂‖ ^ 2 by
        rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul, one_mul]]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).mul
        continuous_const).pow 2).intervalIntegrable _ _) fun s hs ↦ ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by push_cast; linarith [hs.1, hs.2]))
      (sq_nonneg _)
  have hreg : IsRegularlyBoundedAt f u x₀ 1 := by
    refine ⟨1, one_pos, ‖x₀‖ + 1, by positivity, fun t ht s hs ξ hξ ↦ ?_⟩
    rw [controlFlow_damped (sub_nonneg.mpr ht) hs.1 ξ, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have href : ‖rT[f, u, x₀, t, 1]‖ ≤ ‖x₀‖ := by
      rw [refTraj_def, controlFlow_damped le_rfl (sub_nonneg.mpr ht) x₀, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, sub_zero]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith))
        (norm_nonneg x₀)).trans_eq (one_mul _)
    have htri := norm_sub_le_norm_sub_add_norm_sub ξ rT[f, u, x₀, t, 1] 0
    simp only [sub_zero] at htri
    have hd : ‖ξ - rT[f, u, x₀, t, 1]‖ ≤ 1 := by
      simpa only [dist_eq_norm] using mem_closedBall.mp hξ
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [hs.1])) (by linarith) (norm_nonneg ξ)
      zero_le_one).trans_eq (one_mul _)
  exact ⟨hf3, contDiff_fst, isCompact_closedBall 0 1, hu, hpflow, hderiv, hwrp, hreg⟩

private lemma integral_exp_neg_mul {a : ℝ} (ha : a ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.exp (-a * s) = (1 - Real.exp (-a)) / a := by
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ -(1 / a) * Real.exp (-a * s)) (f' := fun s : ℝ ↦ Real.exp (-a * s))
    (fun x _ ↦ (((hasDerivAt_id' x).const_mul (-a)).exp.const_mul (-(1 / a))).congr_deriv
      (by field_simp [ha]))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  rw [hInt]; simp only [mul_zero, mul_one, Real.exp_zero]; field_simp [ha]; ring

/-- **Joint intended-domain non-vacuity witness** for Theorem 4.25 on `EuclideanSpace ℝ (Fin d)`
(`[NeZero d]`) with `x₀ = EuclideanSpace.single 0 1 ≠ 0`, `T = 1`, `f(x, u) = -x + u`,
`h(x, u) = x`, `U = closedBall 0 1`, and `u = 0`. -/
theorem weak_reg_per_robustness_witness (d : ℕ) [NeZero d] :
    let f : Euc[d] × Euc[d] → Euc[d] := fun p ↦ -p.1 + p.2
    let h : Euc[d] × Euc[d] → Euc[d] := fun p ↦ p.1
    let u : ℝ → Euc[d] := fun _ ↦ 0; let U : Set Euc[d] := closedBall 0 1
    let x₀ : Euc[d] := EuclideanSpace.single 0 1
    ContDiff ℝ 3 f ∧ ContDiff ℝ 3 h ∧ IsCompact U ∧ IsPiecewiseContinuousInput u U ∧
      HasGlobalPerturbedFlow f u ∧ HasUniformBoundedProcessNoiseDeriv f u x₀ ∧
      IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ 1 ∧
      IsRegularlyBoundedAt f u x₀ 1 ∧ x₀ ≠ 0 := by
  intro f h u U x₀
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := damped_system_all_hypotheses d x₀
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun h0 ↦ by
    have hnorm : ‖x₀‖ = 1 := by simp [x₀]
    rw [h0, norm_zero] at hnorm; norm_num at hnorm⟩

/-- **Counterexample (`th_weak_reg_per_robustness`, Theorem 4.25)**: on `f(x, u) = -x + u`,
`h(x, u) = x`, `U = closedBall 0 1`, `u = 0`, `x₀ = 0`, `T = 1`, all Theorem 4.25 hypotheses hold,
yet NO `g₁, g₂, g₃ → 0` at the origin satisfy `(4.28)`–`(4.29)` (`v ≡ c` yields `‖ξ*‖ > ‖η‖`). -/
theorem weak_reg_per_robustness_g3_zero_counterexample :
    let f : Euc[1] × Euc[1] → Euc[1] := fun p ↦ -p.1 + p.2
    let h : Euc[1] × Euc[1] → Euc[1] := fun p ↦ p.1
    let u : ℝ → Euc[1] := fun _ ↦ 0; let U : Set Euc[1] := closedBall 0 1; let x₀ : Euc[1] := 0
    ContDiff ℝ 3 f ∧ ContDiff ℝ 3 h ∧ IsCompact U ∧ IsPiecewiseContinuousInput u U ∧
      HasGlobalPerturbedFlow f u ∧ HasUniformBoundedProcessNoiseDeriv f u x₀ ∧
      IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ 1 ∧
      IsRegularlyBoundedAt f u x₀ 1 ∧
      ¬ ∃ μ > 0, ∃ R' > 0, ∃ ν' > 0, ∃ (g₁ : ℝ → ℝ → ℝ) (g₂ : ℝ → ℝ) (g₃ : ℝ → ℝ → ℝ),
          Tendsto (fun p : ℝ × ℝ ↦ g₁ p.1 p.2) (𝓝 (0, 0)) (𝓝 0) ∧
          Tendsto g₂ (𝓝 0) (𝓝 0) ∧
          Tendsto (fun p : ℝ × ℝ ↦ g₃ p.1 p.2) (𝓝 (0, 0)) (𝓝 0) ∧
          ∀ ⦃ν R α : ℝ⦄, 0 < ν → ν < ν' → 0 < R → R < R' → 0 < α → α < 1 →
            g₁ ν R / μ ≤ α → g₂ ν / μ ≤ R * (1 - α) →
            ∀ t ≥ (1 : ℝ), ∀ η ∈ ball (0 : GNS[1, 1]) ν,
              ∃ ξStar ∈ rB[f, u, x₀, t, 1, R],
                (∀ ξ ∈ rB[f, u, x₀, t, 1, R],
                  IsLocalMinSol (fun ξ' ↦ gErr[f, h, u, x₀, t, 1, ξ', η]) ξ ↔ ξ = ξStar) ∧
                ‖ξStar - rT[f, u, x₀, t, 1]‖ ≤ (g₃ ν R / (μ - g₁ ν R)) * ‖η‖ := by
  intro f h u U x₀
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := damped_system_all_hypotheses 1 x₀
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  rintro ⟨μ, hμ, R', hR', ν', hν', g₁, g₂, g₃, hg₁_lim, hg₂_lim, hg₃_lim, hmain⟩
  obtain ⟨ρ₁, hρ₁, hρ₁_b⟩ := Metric.tendsto_nhds_nhds.mp hg₁_lim (μ / 2) (half_pos hμ)
  obtain ⟨ρ₃, hρ₃, hρ₃_b⟩ := Metric.tendsto_nhds_nhds.mp hg₃_lim (μ / 2) (half_pos hμ)
  let ρ := min (min ρ₁ ρ₃) (min R' ν')
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₃) (lt_min hR' hν')
  let R := ρ / 2; have hR : 0 < R := half_pos hρ
  obtain ⟨ρ₂, hρ₂, hρ₂_b⟩ := Metric.tendsto_nhds_nhds.mp hg₂_lim (μ * R / 2) (by positivity)
  let ν := min (ρ / 2) (ρ₂ / 2); have hν : 0 < ν := lt_min (half_pos hρ) (half_pos hρ₂)
  have hdist_νR : ∀ {r₀ : ℝ}, ρ ≤ r₀ → dist (ν, R) ((0 : ℝ), (0 : ℝ)) < r₀ := fun hr₀ ↦ by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_pos hν, abs_of_pos hR]
    exact (max_lt ((min_le_left _ _).trans_lt (half_lt_self hρ)) (half_lt_self hρ)).trans_le hr₀
  have hg₁_lt : g₁ ν R < μ / 2 := (le_abs_self _).trans_lt <| by
    simpa only [Real.dist_eq, sub_zero] using hρ₁_b (hdist_νR ((min_le_left _ _).trans
      (min_le_left _ _)))
  have hg₃_lt : g₃ ν R < μ / 2 := (le_abs_self _).trans_lt <| by
    simpa only [Real.dist_eq, sub_zero] using hρ₃_b (hdist_νR ((min_le_left _ _).trans
      (min_le_right _ _)))
  have hg₂_le : g₂ ν ≤ μ * R / 2 := (le_abs_self _).trans (show |g₂ ν| < μ * R / 2 by
    simpa only [Real.dist_eq, sub_zero] using hρ₂_b (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hν]
      exact (min_le_right _ _).trans_lt (half_lt_self hρ₂))).le
  let c_val := min (ν / 2) (R / 4)
  have hc_pos : 0 < c_val := lt_min (half_pos hν) (by positivity)
  let e₀ : Euc[1] := EuclideanSpace.single 0 1; have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_ce : ‖c_val • e₀‖ = c_val := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, he₀, mul_one]
  have hv_mem : MemLp (fun _ : ℝ ↦ c_val • e₀) ∞ (volume.restrict (Ici (0 : ℝ))) :=
    memLp_top_of_bound continuous_const.aestronglyMeasurable c_val
      (Eventually.of_forall fun _ ↦ hnorm_ce.le)
  let η : GNS[1, 1] := (hv_mem.toLp (fun _ ↦ c_val • e₀), 0)
  have hη_le : ‖η‖ ≤ c_val := by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact norm_lp_top_le_of_ae _ hc_pos.le
      (hv_mem.coeFn_toLp.mono fun _ hτ ↦ by rw [hτ, hnorm_ce])
  obtain ⟨ξStar, _, huniq, hbound⟩ := hmain (α := 1 / 2) hν
    (((min_le_left _ _).trans_lt (half_lt_self hρ)).trans_le ((min_le_right _ _).trans
      (min_le_right _ _))) hR
    ((half_lt_self hρ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (by norm_num) (by norm_num) (by rw [div_le_iff₀ hμ]; linarith)
    (by rw [div_le_iff₀ hμ]; linarith) 1 le_rfl η
    (mem_ball_zero_iff.mpr (hη_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hν))))
  let A : ℝ := (1 - Real.exp (-2)) / 2; let B : ℝ := 1 - Real.exp (-1)
  have hexp1 : 0 < Real.exp (-1) ∧ Real.exp (-1) < 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hB_pos : 0 < B := sub_pos.mpr hexp1.2
  have hA_eq : A = B * (1 + Real.exp (-1)) / 2 := by
    dsimp only [A, B]; rw [show Real.exp (-2) = (Real.exp (-1)) ^ 2 by
      rw [sq, ← Real.exp_add]; norm_num]; ring
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hBA_eq : B / A = 2 / (1 + Real.exp (-1)) := by
    rw [hA_eq, div_div_eq_mul_div, mul_div_mul_left _ _ hB_pos.ne']
  have hBA_gt : 1 < B / A := by rw [hBA_eq, one_lt_div (by linarith)]; linarith
  have hBA_lt : B / A < 2 := by rw [hBA_eq, div_lt_iff₀ (by linarith)]; linarith
  let r_opt : ℝ := (B / A) * c_val; let ξ_opt : Euc[1] := r_opt • e₀
  have hcost_eq : ∀ ξ : Euc[1], gErr[f, h, u, x₀, 1, 1, ξ, η] =
      A * (ξ 0 - r_opt) ^ 2 + (c_val ^ 2 - A * r_opt ^ 2) := fun ξ ↦ by
    rw [globalPerturbedCumError_def, sub_self]
    have hae : (fun s ↦ ‖h (perturbedRefTraj f u x₀ η.2 s, u s) + η.1 s -
          h (controlFlow f u s 0 ξ, u s)‖ ^ 2) =ᵐ[volume.restrict (Icc 0 1)]
        fun s ↦ c_val ^ 2 - 2 * c_val * (ξ 0) * Real.exp (-1 * s) +
          (ξ 0) ^ 2 * Real.exp (-2 * s) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hv_mem.coeFn_toLp,
        ae_restrict_mem measurableSet_Icc] with s hv hs
      have hp0 : perturbedRefTraj f u x₀ (0 : GlobalProcNoiseLp 1) s = 0 := by
        rw [perturbedRefTraj_congr_ae (h1.of_le (by norm_num)) h4 hs.2
          (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self (Lp.coeFn_zero _ _ _)) x₀,
          perturbedRefTraj_zero, refTraj_def, controlFlow_damped le_rfl hs.1 x₀]; simp [x₀]
      have hnsq : ‖c_val • e₀ - Real.exp (-s) • ξ‖ ^ 2 = (c_val - Real.exp (-s) * ξ 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [e₀, Real.norm_eq_abs, sq_abs]
      have hv' : η.1 s = c_val • e₀ := hv; dsimp only [h]
      rw [show η.2 = (0 : GlobalProcNoiseLp 1) from rfl, hp0, zero_add, hv',
        show controlFlow f u s 0 ξ = Real.exp (-s) • ξ by
          simpa only [sub_zero] using controlFlow_damped le_rfl hs.1 ξ, hnsq,
        show (-1 : ℝ) * s = -s by ring,
        show Real.exp (-2 * s) = (Real.exp (-s)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
      ring
    rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae_restrict_of_subset
      (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Ioc_subset_Icc_self) hae)]
    have hexp_int (c a : ℝ) : IntervalIntegrable (fun s : ℝ ↦ c * Real.exp (-a * s)) volume 0 1 :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hI2 : ∫ s in (0 : ℝ)..1, Real.exp (-2 * s) = A :=
      integral_exp_neg_mul (a := 2) two_ne_zero
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (hexp_int _ 1))
        (hexp_int _ 2), intervalIntegral.integral_sub intervalIntegrable_const (hexp_int _ 1),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show ∫ s in (0 : ℝ)..1, Real.exp (-1 * s) = B by
        rw [integral_exp_neg_mul (a := 1) one_ne_zero, div_one], hI2]
    dsimp only [r_opt]; field_simp [hA_pos.ne']; ring
  have href0 : rT[f, u, x₀, 1, 1] = 0 := by simp [x₀]
  have hξ_opt_norm : ‖ξ_opt‖ = r_opt := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  have hξ_opt_mem : ξ_opt ∈ rB[f, u, x₀, 1, 1, R] := by
    rw [href0, mem_closedBall_zero_iff, hξ_opt_norm]
    dsimp only [r_opt]; nlinarith [min_le_right (ν / 2) (R / 4)]
  have hξ_opt_min : IsLocalMinSol (fun ξ' ↦ gErr[f, h, u, x₀, 1, 1, ξ', η]) ξ_opt :=
    ⟨univ, univ_mem, fun ξ _ ↦ by
      dsimp only; rw [hcost_eq ξ_opt, hcost_eq ξ, show ξ_opt 0 = r_opt by simp [ξ_opt, e₀],
        sub_self, zero_pow two_ne_zero, mul_zero, zero_add]; nlinarith [sq_nonneg (ξ 0 - r_opt)]⟩
  rw [← (huniq ξ_opt hξ_opt_mem).mp hξ_opt_min, href0, sub_zero, hξ_opt_norm] at hbound
  have hle_c : (g₃ ν R / (μ - g₁ ν R)) * ‖η‖ ≤ c_val :=
    ((mul_le_mul_of_nonneg_right ((div_lt_one (by linarith)).mpr (by linarith)).le
      (norm_nonneg η)).trans_eq (one_mul _)).trans hη_le
  dsimp only [r_opt] at hbound; nlinarith

end Papers.arxiv_2104_12328.MHE

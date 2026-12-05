module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Ergodic
   Capacity of IRS-Assisted MIMO Systems with Correlation and Practical Phase-Shift Modeling",
   arXiv:2112.02311 (v1), https://arxiv.org/abs/2112.02311. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2112_02311.CapacityBounds
public import Papers.arxiv_2112_02311.MarginalEigenvaluePDF

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# IRS Reflecting Beamforming Optimization and Marginal PDF Phase Derivative

Formalization (under standard Lean axioms) of the continuous phase-shift optimization problem
`(P1)` on `[-π, π]^q`, global maximum attainment via compactness and dominated convergence,
projected gradient ascent updates and Euclidean optimality on both `[-π, π]^q` and the complex
unit torus `(S^1)^q`, Jacobi's Vandermonde determinant derivative identity, the exact phase
derivative of the marginal eigenvalue PDF, and a formal counterexample resolving the missing `1 / 2`
Bessel-$K$ derivative factor in Lemma 2 (eq. (21)) of Anastasios Papazafeiropoulos, *"Ergodic
Capacity of IRS-Assisted MIMO Systems with Correlation and Practical Phase-Shift Modeling"*
(`arXiv:2112.02311v1`).

## Main declarations

* `Papers.arxiv_2112_02311.phaseBox`, `Papers.arxiv_2112_02311.nonempty_phaseBox`,
  `Papers.arxiv_2112_02311.convex_phaseBox`, `Papers.arxiv_2112_02311.isCompact_phaseBox`,
  `Papers.arxiv_2112_02311.phaseGainProfile`, `Papers.arxiv_2112_02311.phaseOptObjective`,
  `Papers.arxiv_2112_02311.continuous_phaseOptObjective`,
  `Papers.arxiv_2112_02311.exists_isMaxOn_phaseOptObjective`: feasible box `[-π, π]^q`,
  phase-dependent effective gain profile, SVD-reduced capacity optimization objective `(P1)`,
  continuity, and existence of a global maximizer.
* `Papers.arxiv_2112_02311.phaseGradientStep`, `Papers.arxiv_2112_02311.clampPi`,
  `Papers.arxiv_2112_02311.phaseBoxProj`, `Papers.arxiv_2112_02311.phaseBoxProj_optimal`,
  `Papers.arxiv_2112_02311.unitCircleSet`, `Papers.arxiv_2112_02311.unitCircleProj`,
  `Papers.arxiv_2112_02311.unitCircleProj_optimal`: projected gradient ascent step and exact
  Euclidean projections onto `[-π, π]^q` and `{z : Fin q → ℂ | ∀ n, ‖z n‖ = 1}`.
* `Papers.arxiv_2112_02311.vandermondeDeriv`,
  `Papers.arxiv_2112_02311.hasDerivAt_det_vandermonde_update`,
  `Papers.arxiv_2112_02311.trace_inv_vandermonde_mul_vandermondeDeriv`: entrywise derivative of
  the Vandermonde matrix `V(γ)`, Jacobi's determinant derivative formula, and the explicit
  reciprocal-difference trace formula `tr(V(γ)⁻¹ ∂V/∂γ_n) = ∑_{i ≠ n} 1 / (γ_n - γ_i)`.
* `Papers.arxiv_2112_02311.paperMarginalPdfDeriv`,
  `Papers.arxiv_2112_02311.repairedPaperMarginalPdfDeriv`,
  `Papers.arxiv_2112_02311.hasDerivAt_paperMarginalPdf_phi`,
  `Papers.arxiv_2112_02311.repairedScalarMarginalPdfDeriv`,
  `Papers.arxiv_2112_02311.hasDerivAt_repairedMarginalPdf_one_left_phi`,
  `Papers.arxiv_2112_02311.paperMarginalPdfDeriv_counterexample`: the paper's Lemma 2 derivative
  formula, the repaired exact phase derivatives of `paperMarginalPdf` and
  `repairedMarginalPdf 1 M p 1`, and a formal counterexample at `(q, M, p, s) = (1, 1, 1, 1)`
  showing that `paperMarginalPdfDeriv` evaluates to `4 * Real.besselK 1 2` instead of the true
  derivative `2 * Real.besselK 1 2`.

## Source correspondence

* `CapacityIRS.tex`, Section III.B:
  - Eq. (18): `phaseBox`, `phaseGainProfile`, `phaseOptObjective`, and
    `exists_isMaxOn_phaseOptObjective`.
  - Eqs. (19)--(20) (`\label{sol1}`--`\label{sol2}`): `phaseGradientStep`, `phaseBoxProj`,
    `phaseBoxProj_optimal`, `unitCircleProj`, and `unitCircleProj_optimal`.
  - Lemma 2 (`\label{Prop:optimPhase}`, eq. (21)):
    `vandermondeDeriv`, `hasDerivAt_det_vandermonde_update`,
    `trace_inv_vandermonde_mul_vandermondeDeriv`, `paperMarginalPdfDeriv`,
    `repairedPaperMarginalPdfDeriv`, and `hasDerivAt_paperMarginalPdf_phi`.

## Formalization Notes

* **Missing `1 / 2` factor in Bessel-$K$ derivative (`CapacityIRS.tex`, Section III.B, Lemma 2,
  eq. (21))**: Differentiating
  `K_{\bar{p}}(2\sqrt{\hat{\lambda}/\gamma_n})` with respect to `γ_n` combines
  `K_ν'(u) = -(K_{ν - 1}(u) + K_{ν + 1}(u)) / 2` with
  `d(2\sqrt{\hat{\lambda}/\gamma_n})/d\gamma_n = -\gamma_n^{-1}\sqrt{\hat{\lambda}/\gamma_n}`
  to yield
  `+(2\gamma_n)^{-1}\sqrt{\hat{\lambda}/\gamma_n}(K_{\bar{p} - 1}(u) + K_{\bar{p} + 1}(u))`.
  Eq. (21) omits this `1 / 2` factor, writing `-\frac{1}{\gamma_n}\sqrt{\hat{\lambda}/\gamma_n}`
  inside the negated bracket. At `(q, M, p, s) = (1, 1, 1, 1)` with `p_0 = 4`,
  `λ_{T_1,0} = λ_{R_1,0} = λ_{T_2,0} = 1`, `κ_min = 0`, `ξ = 1`, `ϑ = 0`, `φ_0 = 0`, and `λ = 1`,
  `paperMarginalPdfDeriv_counterexample` proves that `paperMarginalPdfDeriv` gives
  `4 * Real.besselK 1 2`, whereas the true derivative is `2 * Real.besselK 1 2`.
* **Phase-vector vs. unit-modulus phasor notation in projected gradient ascent (`CapacityIRS.tex`,
  Section III.B, eqs. (19)--(20), `\label{sol1}`--`\label{sol2}`)**: Eq. (19) updates the real
  phase vector `\mathbf{s}^i = [\phi_1^i, \ldots, \phi_q^i]^T \in [-\pi, \pi]^q` via
  `\tilde{\mathbf{s}}^{i+1} = \mathbf{s}^i + \mu \mathbf{q}^i`, whereas eq. (20) applies
  `\exp(j \arg(\tilde{\mathbf{s}}^{i+1}))` and describes the projection over `|\phi_n| = 1`.
  For real `\tilde{\mathbf{s}}^{i+1}`, `\exp(j \arg(\tilde{\mathbf{s}}^{i+1})) \in \{\pm 1\}^q`
  lies on the complex unit torus `(S^1)^q` rather than in `[-\pi, \pi]^q`. Both the real box
  projection `phaseBoxProj` onto `[-π, π]^q` and the complex unit-torus projection `unitCircleProj`
  onto `{z : Fin q → ℂ | ∀ n, ‖z n‖ = 1}` are formalized with their exact optimality theorems.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2112_02311

/-! ### Private calculus, matrix, and continuity helpers -/

section PrivateHelpers

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {α β ι : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma one_le_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma hasDerivAt_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have ha' : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := ha'.mul hs'
    convert hmul using 1
    · ext t; exact Finset.prod_insert ha
    · rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have ha_er : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha_er]
      ring

private lemma hasDerivAt_rpow_neg_half_mul_besselK (β ν : ℝ) {lam x₀ : ℝ}
    (hlam : 0 < lam) (hx₀ : 0 < x₀) :
    HasDerivAt (fun x : ℝ ↦ x ^ (-β / 2) * Real.besselK ν (2 * Real.sqrt (lam / x)))
      (x₀ ^ (-β / 2) * (-(β / (2 * x₀)) * Real.besselK ν (2 * Real.sqrt (lam / x₀)) +
        (1 / (2 * x₀)) * Real.sqrt (lam / x₀) *
          (Real.besselK (ν - 1) (2 * Real.sqrt (lam / x₀)) +
           Real.besselK (ν + 1) (2 * Real.sqrt (lam / x₀))))) x₀ := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (-β / 2))
      ((-β / 2) * x₀ ^ (-β / 2 - 1)) x₀ :=
    Real.hasDerivAt_rpow_const (Or.inl hx₀.ne')
  have hdiv : HasDerivAt (fun x : ℝ ↦ lam / x) (-lam / x₀ ^ 2) x₀ :=
    ((hasDerivAt_const x₀ lam).div (hasDerivAt_id x₀) hx₀.ne').congr_deriv
      (by simp only [id_eq]; ring)
  have hdiv_pos : 0 < lam / x₀ := div_pos hlam hx₀
  have hsqrt : HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt (lam / x))
      (-(1 / x₀) * Real.sqrt (lam / x₀)) x₀ := by
    refine (((Real.hasDerivAt_sqrt hdiv_pos.ne').comp x₀ hdiv).const_mul (2 : ℝ)).congr_deriv ?_
    have hsq : Real.sqrt (lam / x₀) ^ 2 = lam / x₀ := Real.sq_sqrt hdiv_pos.le
    have hsqrt_ne : Real.sqrt (lam / x₀) ≠ 0 := (Real.sqrt_pos.mpr hdiv_pos).ne'
    field_simp [hx₀.ne', hsqrt_ne]
    rw [hsq]
    field_simp [hx₀.ne']
  have hu_pos : 0 < 2 * Real.sqrt (lam / x₀) := by positivity
  have hbes : HasDerivAt (fun x : ℝ ↦ Real.besselK ν (2 * Real.sqrt (lam / x)))
      ((1 / (2 * x₀)) * Real.sqrt (lam / x₀) *
        (Real.besselK (ν - 1) (2 * Real.sqrt (lam / x₀)) +
         Real.besselK (ν + 1) (2 * Real.sqrt (lam / x₀)))) x₀ :=
    ((Real.hasDerivAt_besselK ν hu_pos).comp x₀ hsqrt).congr_deriv (by ring)
  refine (hpow.mul hbes).congr_deriv ?_
  have hrpow_split : x₀ ^ (-β / 2 - 1) = x₀ ^ (-β / 2) * x₀⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx₀, Real.rpow_neg_one]
  rw [hrpow_split]
  field_simp [hx₀.ne']

private lemma deriv_quot_sum_helper {K_s det tr S₁ S₂ dγ : ℝ} (hdet : det ≠ 0) :
    K_s * ((-(det * tr) / det ^ 2) * S₁ + det⁻¹ * (-S₂)) * dγ =
      -(dγ * K_s / det) * (tr * S₁ + S₂) := by
  field_simp [hdet]
  ring

end PrivateHelpers

/-! ### Phase-shift feasible box, effective gain profile, and problem `(P1)` -/

section PhaseOptimizationProblem

/-- Feasible phase-shift hypercube `[-π, π]^q`. -/
def phaseBox (q : ℕ) : Set (Fin q → ℝ) :=
  {φ : Fin q → ℝ | ∀ n, -Real.pi ≤ φ n ∧ φ n ≤ Real.pi}

/-- Definitional expansion of `phaseBox`. -/
theorem phaseBox_def (q : ℕ) :
    phaseBox q = {φ : Fin q → ℝ | ∀ n, -Real.pi ≤ φ n ∧ φ n ≤ Real.pi} :=
  (rfl)

/-- Membership characterization for `phaseBox`. -/
theorem mem_phaseBox_iff {q : ℕ} {φ : Fin q → ℝ} :
    φ ∈ phaseBox q ↔ ∀ n, -Real.pi ≤ φ n ∧ φ n ≤ Real.pi :=
  Iff.rfl

/-- `phaseBox q` as a product of closed intervals `[-π, π]`. -/
theorem phaseBox_eq_univ_pi (q : ℕ) :
    phaseBox q = Set.univ.pi (fun _ : Fin q ↦ Set.Icc (-Real.pi) Real.pi) := by
  ext φ; constructor <;> intro h n <;> simpa using h n

/-- `phaseBox q` is nonempty for every `q : ℕ`. -/
theorem nonempty_phaseBox (q : ℕ) : (phaseBox q).Nonempty :=
  ⟨fun _ ↦ 0, fun _ ↦ ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩⟩

/-- `phaseBox q` is convex in `Fin q → ℝ`. -/
theorem convex_phaseBox (q : ℕ) : Convex ℝ (phaseBox q) := by
  rw [phaseBox_eq_univ_pi]
  exact convex_pi fun _ _ ↦ convex_Icc (-Real.pi) Real.pi

/-- `phaseBox q` is compact in `Fin q → ℝ`. -/
theorem isCompact_phaseBox (q : ℕ) : IsCompact (phaseBox q) := by
  rw [phaseBox_eq_univ_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `phaseBox q` is closed in `Fin q → ℝ`. -/
theorem isClosed_phaseBox (q : ℕ) : IsClosed (phaseBox q) :=
  (isCompact_phaseBox q).isClosed

/-- Phase-dependent effective channel gain profile
`γ_n(φ_n) = p_n α_n(φ_n)^2 λ_{T_1,n} λ_{R_1,n} λ_{T_2,n}`. -/
def phaseGainProfile {q : ℕ} (p lamT1 lamR1 lamT2 : Fin q → ℝ)
    (κ_min ξ ϑ : ℝ) (φ : Fin q → ℝ) : Fin q → ℝ :=
  fun n ↦ p n * (practicalAmplitude κ_min ξ ϑ (φ n)) ^ 2 * lamT1 n * lamR1 n * lamT2 n

/-- Definitional expansion of `phaseGainProfile`. -/
theorem phaseGainProfile_def {q : ℕ} (p lamT1 lamR1 lamT2 : Fin q → ℝ)
    (κ_min ξ ϑ : ℝ) (φ : Fin q → ℝ) :
    phaseGainProfile p lamT1 lamR1 lamT2 κ_min ξ ϑ φ =
      fun n ↦ p n * (practicalAmplitude κ_min ξ ϑ (φ n)) ^ 2 * lamT1 n * lamR1 n * lamT2 n :=
  (rfl)

/-- Every coordinate of `phaseGainProfile` is nonnegative under nonnegative power, correlation
eigenvalues, `0 ≤ κ_min`, and `0 ≤ ξ`. -/
theorem phaseGainProfile_nonneg {q : ℕ} {p lamT1 lamR1 lamT2 : Fin q → ℝ}
    (hp : ∀ n, 0 ≤ p n) (hT1 : ∀ n, 0 ≤ lamT1 n) (hR1 : ∀ n, 0 ≤ lamR1 n)
    (hT2 : ∀ n, 0 ≤ lamT2 n) {κ_min ξ : ℝ} (hκ : 0 ≤ κ_min) (hξ : 0 ≤ ξ)
    (ϑ : ℝ) (φ : Fin q → ℝ) (n : Fin q) :
    0 ≤ phaseGainProfile p lamT1 lamR1 lamT2 κ_min ξ ϑ φ n := by
  rw [phaseGainProfile_def]
  have hα : 0 ≤ practicalAmplitude κ_min ξ ϑ (φ n) := practicalAmplitude_nonneg hκ hξ
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp n) (sq_nonneg _)) (hT1 n)) (hR1 n))
    (hT2 n)

/-- Under `0 ≤ κ_min ≤ 1` and `0 ≤ ξ`, `phaseGainProfile` is bounded above by the ideal
unit-amplitude gain product `p_n λ_{T_1,n} λ_{R_1,n} λ_{T_2,n}`. -/
theorem phaseGainProfile_le_ideal {q : ℕ} {p lamT1 lamR1 lamT2 : Fin q → ℝ}
    (hp : ∀ n, 0 ≤ p n) (hT1 : ∀ n, 0 ≤ lamT1 n) (hR1 : ∀ n, 0 ≤ lamR1 n)
    (hT2 : ∀ n, 0 ≤ lamT2 n) {κ_min ξ : ℝ} (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1)
    (hξ : 0 ≤ ξ) (ϑ : ℝ) (φ : Fin q → ℝ) (n : Fin q) :
    phaseGainProfile p lamT1 lamR1 lamT2 κ_min ξ ϑ φ n ≤
      p n * lamT1 n * lamR1 n * lamT2 n := by
  rw [phaseGainProfile_def]
  have hmem := practicalAmplitude_mem_unitInterval (ϑ := ϑ) (φ := φ n) hκ₀ hκ₁ hξ
  have hsq : practicalAmplitude κ_min ξ ϑ (φ n) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
  have h1 : p n * practicalAmplitude κ_min ξ ϑ (φ n) ^ 2 ≤ p n := by
    simpa using mul_le_mul_of_nonneg_left hsq (hp n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hT1 n)) (hR1 n)) (hT2 n)

/-- Continuity of `phaseGainProfile` in the phase vector `φ` for `0 ≤ ξ`. -/
theorem continuous_phaseGainProfile {q : ℕ} (p lamT1 lamR1 lamT2 : Fin q → ℝ)
    (κ_min : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (ϑ : ℝ) :
    Continuous (phaseGainProfile p lamT1 lamR1 lamT2 κ_min ξ ϑ) := by
  refine continuous_pi fun n ↦ ?_
  change Continuous fun φ : Fin q → ℝ ↦
    p n * (practicalAmplitude κ_min ξ ϑ (φ n)) ^ 2 * lamT1 n * lamR1 n * lamT2 n
  have hα : Continuous fun φ : Fin q → ℝ ↦ practicalAmplitude κ_min ξ ϑ (φ n) :=
    (continuous_practicalAmplitude κ_min hξ ϑ).comp (continuous_apply n)
  exact (((continuous_const.mul (hα.pow 2)).mul continuous_const).mul continuous_const).mul
    continuous_const

/-- Coordinate derivative of `phaseGainProfile` with respect to `φ n`. -/
theorem hasDerivAt_phaseGainProfile_coord {q : ℕ} (p lamT1 lamR1 lamT2 : Fin q → ℝ)
    (κ_min ξ ϑ : ℝ) (φ : Fin q → ℝ) (n : Fin q)
    (h : Real.sin (φ n - ϑ) + 1 ≠ 0 ∨ 1 ≤ ξ) :
    HasDerivAt
      (fun ψ : ℝ ↦ phaseGainProfile p lamT1 lamR1 lamT2 κ_min ξ ϑ (Function.update φ n ψ) n)
      (p n * practicalAmplitude κ_min ξ ϑ (φ n) * lamT1 n * lamR1 n * lamT2 n *
        (1 - κ_min) * ξ * Real.cos (φ n - ϑ) *
        ((Real.sin (φ n - ϑ) + 1) / 2) ^ (ξ - 1)) (φ n) := by
  have heq : (fun ψ : ℝ ↦
        phaseGainProfile p lamT1 lamR1 lamT2 κ_min ξ ϑ (Function.update φ n ψ) n) =
      fun ψ : ℝ ↦
        (p n * lamT1 n * lamR1 n * lamT2 n) * (practicalAmplitude κ_min ξ ϑ ψ) ^ 2 := by
    ext ψ
    simp only [phaseGainProfile_def, Function.update_self]
    ring
  rw [heq]
  have hd := (hasDerivAt_practicalAmplitude_sq κ_min ξ ϑ (φ n) h).const_mul
    (p n * lamT1 n * lamR1 n * lamT2 n)
  convert hd using 1
  ring

/-- Ergodic capacity phase-optimization objective expressed via `svdReducedCapacity` and
`phaseGainProfile`. -/
def phaseOptObjective (K N M : ℕ) (snr : ℝ) (p lamT1 lamR1 lamT2 : Fin (min M N) → ℝ)
    (κ_min ξ ϑ : ℝ) (φ : Fin (min M N) → ℝ) : ℝ :=
  svdReducedCapacity (K := K) (N := N) (M := M) snr
    (phaseGainProfile p lamT1 lamR1 lamT2 κ_min ξ ϑ φ)

/-- Definitional expansion of `phaseOptObjective`. -/
theorem phaseOptObjective_def (K N M : ℕ) (snr : ℝ) (p lamT1 lamR1 lamT2 : Fin (min M N) → ℝ)
    (κ_min ξ ϑ : ℝ) (φ : Fin (min M N) → ℝ) :
    phaseOptObjective K N M snr p lamT1 lamR1 lamT2 κ_min ξ ϑ φ =
      svdReducedCapacity (K := K) (N := N) (M := M) snr
        (phaseGainProfile p lamT1 lamR1 lamT2 κ_min ξ ϑ φ) :=
  (rfl)

/-- Nonnegativity of `phaseOptObjective` for `0 ≤ snr` and nonnegative system parameters. -/
theorem phaseOptObjective_nonneg (K N M : ℕ) {snr : ℝ} (hsnr : 0 ≤ snr)
    {p lamT1 lamR1 lamT2 : Fin (min M N) → ℝ} (hp : ∀ n, 0 ≤ p n) (hT1 : ∀ n, 0 ≤ lamT1 n)
    (hR1 : ∀ n, 0 ≤ lamR1 n) (hT2 : ∀ n, 0 ≤ lamT2 n) {κ_min ξ : ℝ} (hκ₀ : 0 ≤ κ_min)
    (hξ : 0 ≤ ξ) (ϑ : ℝ) (φ : Fin (min M N) → ℝ) :
    0 ≤ phaseOptObjective K N M snr p lamT1 lamR1 lamT2 κ_min ξ ϑ φ :=
  svdReducedCapacity_nonneg hsnr (phaseGainProfile_nonneg hp hT1 hR1 hT2 hκ₀ hξ ϑ φ)

/-- Ideal unit-amplitude upper bound for `phaseOptObjective`. -/
theorem phaseOptObjective_le_ideal (K N M : ℕ) {snr : ℝ} (hsnr : 0 ≤ snr)
    {p lamT1 lamR1 lamT2 : Fin (min M N) → ℝ} (hp : ∀ n, 0 ≤ p n) (hT1 : ∀ n, 0 ≤ lamT1 n)
    (hR1 : ∀ n, 0 ≤ lamR1 n) (hT2 : ∀ n, 0 ≤ lamT2 n) {κ_min ξ : ℝ} (hκ₀ : 0 ≤ κ_min)
    (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (ϑ : ℝ) (φ : Fin (min M N) → ℝ) :
    phaseOptObjective K N M snr p lamT1 lamR1 lamT2 κ_min ξ ϑ φ ≤
      svdReducedCapacity (K := K) (N := N) (M := M) snr
        (fun n ↦ p n * lamT1 n * lamR1 n * lamT2 n) :=
  svdReducedCapacity_mono_gains (K := K) hsnr
    (fun n ↦ phaseGainProfile_nonneg hp hT1 hR1 hT2 hκ₀ hξ ϑ φ n)
    (fun n ↦ phaseGainProfile_le_ideal hp hT1 hR1 hT2 hκ₀ hκ₁ hξ ϑ φ n)

private lemma continuous_matrix_det_complex (K : ℕ) :
    Continuous (Matrix.det : Matrix (Fin K) (Fin K) ℂ → ℂ) := by
  have heq : (Matrix.det : Matrix (Fin K) (Fin K) ℂ → ℂ) = fun M ↦
      ∑ σ : Equiv.Perm (Fin K), Equiv.Perm.sign σ • ∏ i : Fin K, M (σ i) i :=
    funext Matrix.det_apply
  rw [heq]
  exact continuous_sum_finset Finset.univ fun σ _ ↦ continuous_const.smul
    (continuous_prod_finset Finset.univ fun i _ ↦
      (continuous_apply i).comp ((continuous_apply (σ i)).comp continuous_id))

private lemma continuous_svdReducedDetRe_gain {K N M : ℕ} (c : ℝ)
    (X₁ : Matrix (Fin N) (Fin M) ℂ) (X₂ : Matrix (Fin K) (Fin (min M N)) ℂ) :
    Continuous fun γ : Fin (min M N) → ℝ ↦
      (1 + (c : ℂ) • (X₂ * svdReducedDiag γ X₁ * X₂ᴴ)).det.re := by
  have hD : Continuous fun γ : Fin (min M N) → ℝ ↦ svdReducedDiag γ X₁ := by
    simp_rw [svdReducedDiag_def]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact Complex.continuous_ofReal.comp ((continuous_apply i).mul continuous_const)
    · exact continuous_const
  have hmul1 : Continuous fun γ : Fin (min M N) → ℝ ↦ X₂ * svdReducedDiag γ X₁ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_sum_finset Finset.univ fun k _ ↦
        continuous_const.mul ((continuous_apply j).comp ((continuous_apply k).comp hD))
  have hgram : Continuous fun γ : Fin (min M N) → ℝ ↦ X₂ * svdReducedDiag γ X₁ * X₂ᴴ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_sum_finset Finset.univ fun k _ ↦
        ((continuous_apply k).comp ((continuous_apply i).comp hmul1)).mul continuous_const
  have hmat : Continuous fun γ : Fin (min M N) → ℝ ↦
      (1 : Matrix (Fin K) (Fin K) ℂ) + (c : ℂ) • (X₂ * svdReducedDiag γ X₁ * X₂ᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.add (continuous_const.mul
        ((continuous_apply j).comp ((continuous_apply i).comp hgram)))
  exact Complex.continuous_re.comp ((continuous_matrix_det_complex K).comp hmat)

private lemma one_le_svdReducedDetRe {K N M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {γ : Fin (min M N) → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    (X₁ : Matrix (Fin N) (Fin M) ℂ) (X₂ : Matrix (Fin K) (Fin (min M N)) ℂ) :
    1 ≤ (1 + (c : ℂ) • (X₂ * svdReducedDiag γ X₁ * X₂ᴴ)).det.re := by
  have hpsd_d : (svdReducedDiag γ X₁).PosSemidef := by
    rw [svdReducedDiag_def, Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast mul_nonneg (hγ i) (wishartIncreasingEigenvalues_nonneg X₁ i)
  have hpsd := hpsd_d.mul_mul_conjTranspose_same X₂
  rw [det_one_add_smul_isHermitian_eq_prod hpsd.isHermitian c,
    ← Complex.ofReal_prod, Complex.ofReal_re]
  exact one_le_prod_finset Finset.univ fun k _ ↦ by
    linarith [mul_nonneg hc (hpsd.eigenvalues₀_nonneg k)]

private lemma svdReducedIntegrand_le_of_le {K N M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {γ₁ γ₂ : Fin (min M N) → ℝ} (hγ₁ : ∀ i, 0 ≤ γ₁ i) (hγ₂ : ∀ i, 0 ≤ γ₂ i)
    (hle : ∀ i, γ₁ i ≤ γ₂ i) (X₁ : Matrix (Fin N) (Fin M) ℂ)
    (X₂ : Matrix (Fin K) (Fin (min M N)) ℂ) :
    Real.logb 2 ((1 + (c : ℂ) • (X₂ * svdReducedDiag γ₁ X₁ * X₂ᴴ)).det.re) ≤
      Real.logb 2 ((1 + (c : ℂ) • (X₂ * svdReducedDiag γ₂ X₁ * X₂ᴴ)).det.re) := by
  have hd_le : svdReducedDiag γ₁ X₁ ≤ svdReducedDiag γ₂ X₁ := by
    rw [Matrix.le_iff, svdReducedDiag_def, svdReducedDiag_def, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro i; rw [← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (hle i) (wishartIncreasingEigenvalues_nonneg X₁ i))
  have hgram_le : X₂ * svdReducedDiag γ₁ X₁ * X₂ᴴ ≤ X₂ * svdReducedDiag γ₂ X₁ * X₂ᴴ := by
    rw [Matrix.le_iff] at hd_le ⊢
    rw [show X₂ * svdReducedDiag γ₂ X₁ * X₂ᴴ - X₂ * svdReducedDiag γ₁ X₁ * X₂ᴴ =
        X₂ * (svdReducedDiag γ₂ X₁ - svdReducedDiag γ₁ X₁) * X₂ᴴ by
      rw [Matrix.mul_sub, Matrix.sub_mul]]
    exact hd_le.mul_mul_conjTranspose_same X₂
  have hpsd₁ : (svdReducedDiag γ₁ X₁).PosSemidef := by
    rw [svdReducedDiag_def, Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast mul_nonneg (hγ₁ i) (wishartIncreasingEigenvalues_nonneg X₁ i)
  have hpsd₂ : (svdReducedDiag γ₂ X₁).PosSemidef := by
    rw [svdReducedDiag_def, Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast mul_nonneg (hγ₂ i) (wishartIncreasingEigenvalues_nonneg X₁ i)
  exact logb_det_one_add_smul_mono hc
    (hpsd₁.mul_mul_conjTranspose_same X₂) (hpsd₂.mul_mul_conjTranspose_same X₂) hgram_le

private lemma continuous_logb_two_of_one_le {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) (h1 : ∀ a, 1 ≤ f a) : Continuous fun a ↦ Real.logb 2 (f a) := by
  simp_rw [Real.logb]
  exact (continuous_iff_continuousAt.mpr fun a ↦
    (Real.continuousAt_log (lt_of_lt_of_le zero_lt_one (h1 a)).ne').comp
      (hf.continuousAt (x := a))).div_const (Real.log 2)

private lemma continuous_svdReducedIntegrand {K N M : ℕ} {α : Type*} [TopologicalSpace α]
    {snr : ℝ} (hsnr : 0 ≤ snr) {g : α → Fin (min M N) → ℝ} (hg : Continuous g)
    (hg_nn : ∀ a i, 0 ≤ g a i)
    (pair : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ) :
    Continuous fun a : α ↦ Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
      (pair.2 * svdReducedDiag (g a) pair.1 * pair.2ᴴ)).det.re) :=
  continuous_logb_two_of_one_le
    ((continuous_svdReducedDetRe_gain (snr / (M : ℝ)) pair.1 pair.2).comp hg)
    (fun a ↦ one_le_svdReducedDetRe (div_nonneg hsnr (Nat.cast_nonneg M)) (hg_nn a) pair.1 pair.2)

private lemma continuous_svdReducedCapacity_comp_of_bounded {K N M : ℕ} {α : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] {snr : ℝ} (hsnr : 0 ≤ snr)
    {g : α → Fin (min M N) → ℝ} {w : Fin (min M N) → ℝ} (hg : Continuous g)
    (hg_nn : ∀ a i, 0 ≤ g a i) (hw : ∀ i, 0 ≤ w i) (hle : ∀ a i, g a i ≤ w i) :
    Continuous fun a : α ↦ svdReducedCapacity (K := K) (N := N) (M := M) snr (g a) := by
  have hc : 0 ≤ snr / (M : ℝ) := div_nonneg hsnr (Nat.cast_nonneg M)
  have heq : (fun a : α ↦ svdReducedCapacity (K := K) (N := N) (M := M) snr (g a)) =
      fun a : α ↦ ∫ pair : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ,
        Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (pair.2 * svdReducedDiag (g a) pair.1 * pair.2ᴴ)).det.re)
        ∂((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K (min M N))) := by
    ext a; rw [svdReducedCapacity_def]
  rw [heq]
  exact MeasureTheory.continuous_of_dominated
    (fun a ↦ (integrable_svdReducedCapacity hsnr (hg_nn a)).aestronglyMeasurable)
    (fun a ↦ Eventually.of_forall fun pair ↦ by
      rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num)
        (one_le_svdReducedDetRe hc (hg_nn a) pair.1 pair.2))]
      exact svdReducedIntegrand_le_of_le hc (hg_nn a) hw (hle a) pair.1 pair.2)
    (integrable_svdReducedCapacity hsnr hw)
    (Eventually.of_forall fun pair ↦ continuous_svdReducedIntegrand hsnr hg hg_nn pair)

/-- Continuity of `phaseOptObjective` with respect to the phase-shift vector `φ`. -/
theorem continuous_phaseOptObjective (K N M : ℕ) {snr : ℝ} (hsnr : 0 ≤ snr)
    {p lamT1 lamR1 lamT2 : Fin (min M N) → ℝ} (hp : ∀ n, 0 ≤ p n) (hT1 : ∀ n, 0 ≤ lamT1 n)
    (hR1 : ∀ n, 0 ≤ lamR1 n) (hT2 : ∀ n, 0 ≤ lamT2 n) {κ_min ξ : ℝ} (hκ₀ : 0 ≤ κ_min)
    (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (ϑ : ℝ) :
    Continuous (phaseOptObjective K N M snr p lamT1 lamR1 lamT2 κ_min ξ ϑ) := by
  have heq : phaseOptObjective K N M snr p lamT1 lamR1 lamT2 κ_min ξ ϑ =
      fun φ ↦ svdReducedCapacity (K := K) (N := N) (M := M) snr
        (phaseGainProfile p lamT1 lamR1 lamT2 κ_min ξ ϑ φ) := by
    ext φ; rw [phaseOptObjective_def]
  rw [heq]
  exact continuous_svdReducedCapacity_comp_of_bounded hsnr
    (continuous_phaseGainProfile p lamT1 lamR1 lamT2 κ_min hξ ϑ)
    (phaseGainProfile_nonneg hp hT1 hR1 hT2 hκ₀ hξ ϑ)
    (fun n ↦ mul_nonneg (mul_nonneg (mul_nonneg (hp n) (hT1 n)) (hR1 n)) (hT2 n))
    (phaseGainProfile_le_ideal hp hT1 hR1 hT2 hκ₀ hκ₁ hξ ϑ)

/-- Existence of a global maximizer for `phaseOptObjective` on the compact hypercube
`phaseBox (min M N)`. -/
theorem exists_isMaxOn_phaseOptObjective (K N M : ℕ) {snr : ℝ} (hsnr : 0 ≤ snr)
    {p lamT1 lamR1 lamT2 : Fin (min M N) → ℝ} (hp : ∀ n, 0 ≤ p n) (hT1 : ∀ n, 0 ≤ lamT1 n)
    (hR1 : ∀ n, 0 ≤ lamR1 n) (hT2 : ∀ n, 0 ≤ lamT2 n) {κ_min ξ : ℝ} (hκ₀ : 0 ≤ κ_min)
    (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (ϑ : ℝ) :
    ∃ φ_opt ∈ phaseBox (min M N),
      IsMaxOn (phaseOptObjective K N M snr p lamT1 lamR1 lamT2 κ_min ξ ϑ)
        (phaseBox (min M N)) φ_opt :=
  (isCompact_phaseBox (min M N)).exists_isMaxOn (nonempty_phaseBox (min M N))
    (continuous_phaseOptObjective K N M hsnr hp hT1 hR1 hT2 hκ₀ hκ₁ hξ ϑ).continuousOn

end PhaseOptimizationProblem

/-! ### Projected gradient ascent step and Euclidean projections -/

section ProjectedGradientAscent

/-- Unconstrained gradient ascent step `s̃^{i+1} = s^i + μ q^i`. -/
def phaseGradientStep {q : ℕ} (φ grad : Fin q → ℝ) (μ : ℝ) : Fin q → ℝ :=
  fun n ↦ φ n + μ * grad n

/-- Definitional expansion of `phaseGradientStep`. -/
theorem phaseGradientStep_def {q : ℕ} (φ grad : Fin q → ℝ) (μ : ℝ) :
    phaseGradientStep φ grad μ = fun n ↦ φ n + μ * grad n :=
  (rfl)

/-- Scalar clamping onto `[-π, π]`. -/
def clampPi (x : ℝ) : ℝ :=
  max (-Real.pi) (min Real.pi x)

/-- Definitional expansion of `clampPi`. -/
theorem clampPi_def (x : ℝ) : clampPi x = max (-Real.pi) (min Real.pi x) :=
  (rfl)

/-- Coordinatewise Euclidean projection onto `phaseBox q = [-π, π]^q`. -/
def phaseBoxProj {q : ℕ} (x : Fin q → ℝ) : Fin q → ℝ :=
  fun n ↦ clampPi (x n)

/-- Definitional expansion of `phaseBoxProj`. -/
theorem phaseBoxProj_def {q : ℕ} (x : Fin q → ℝ) :
    phaseBoxProj x = fun n ↦ clampPi (x n) :=
  (rfl)

/-- `phaseBoxProj x` always lies in `phaseBox q`. -/
theorem phaseBoxProj_mem_phaseBox {q : ℕ} (x : Fin q → ℝ) :
    phaseBoxProj x ∈ phaseBox q := by
  intro n
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp only [phaseBoxProj_def, clampPi_def]
  exact ⟨le_max_left _ _, max_le hpi (min_le_left _ _)⟩

/-- `phaseBoxProj` fixes points already in `phaseBox q`. -/
theorem phaseBoxProj_eq_self_of_mem {q : ℕ} {φ : Fin q → ℝ} (hφ : φ ∈ phaseBox q) :
    phaseBoxProj φ = φ := by
  ext n
  obtain ⟨hlo, hhi⟩ := hφ n
  simp only [phaseBoxProj_def, clampPi_def, min_eq_right hhi, max_eq_right hlo]

/-- Variational inequality characterizing `phaseBoxProj` as the Euclidean projection onto
`phaseBox q`. -/
theorem phaseBoxProj_variational {q : ℕ} (x : Fin q → ℝ) {ψ : Fin q → ℝ}
    (hψ : ψ ∈ phaseBox q) :
    ∑ n : Fin q, (x n - phaseBoxProj x n) * (ψ n - phaseBoxProj x n) ≤ 0 := by
  refine Finset.sum_nonpos fun n _ ↦ ?_
  obtain ⟨hlo, hhi⟩ := hψ n
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp only [phaseBoxProj_def, clampPi_def]
  rcases le_total (x n) (-Real.pi) with hx_lo | hx_lo
  · have hmin : min Real.pi (x n) = x n := min_eq_right (hx_lo.trans hpi)
    rw [hmin, max_eq_left hx_lo]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx_lo) (sub_nonneg.mpr hlo)
  · rcases le_total (x n) Real.pi with hx_hi | hx_hi
    · rw [min_eq_right hx_hi, max_eq_right hx_lo]
      simp
    · rw [min_eq_left hx_hi, max_eq_right hpi]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx_hi) (sub_nonpos.mpr hhi)

/-- Global Euclidean projection optimality of `phaseBoxProj` on `phaseBox q`. -/
theorem phaseBoxProj_optimal {q : ℕ} (x : Fin q → ℝ) {ψ : Fin q → ℝ}
    (hψ : ψ ∈ phaseBox q) :
    ∑ n : Fin q, (x n - phaseBoxProj x n) ^ 2 ≤ ∑ n : Fin q, (x n - ψ n) ^ 2 := by
  have hvar := phaseBoxProj_variational x hψ
  have hid : ∑ n : Fin q, (x n - ψ n) ^ 2 =
      ∑ n : Fin q, (x n - phaseBoxProj x n) ^ 2 +
      ∑ n : Fin q, (ψ n - phaseBoxProj x n) ^ 2 -
      2 * ∑ n : Fin q, (x n - phaseBoxProj x n) * (ψ n - phaseBoxProj x n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hsq : 0 ≤ ∑ n : Fin q, (ψ n - phaseBoxProj x n) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Complex unit-torus constraint set `{z : Fin q → ℂ | ∀ n, ‖z n‖ = 1}`. -/
def unitCircleSet (q : ℕ) : Set (Fin q → ℂ) :=
  {z : Fin q → ℂ | ∀ n, ‖z n‖ = 1}

/-- Definitional expansion of `unitCircleSet`. -/
theorem unitCircleSet_def (q : ℕ) :
    unitCircleSet q = {z : Fin q → ℂ | ∀ n, ‖z n‖ = 1} :=
  (rfl)

/-- Membership characterization for `unitCircleSet`. -/
theorem mem_unitCircleSet_iff {q : ℕ} {z : Fin q → ℂ} :
    z ∈ unitCircleSet q ↔ ∀ n, ‖z n‖ = 1 :=
  Iff.rfl

/-- Elementwise phase-angle projection `exp(j arg(w_n))` onto the complex unit torus. -/
def unitCircleProj {q : ℕ} (w : Fin q → ℂ) : Fin q → ℂ :=
  fun n ↦ Complex.exp ((Complex.arg (w n) : ℂ) * Complex.I)

/-- Definitional expansion of `unitCircleProj`. -/
theorem unitCircleProj_def {q : ℕ} (w : Fin q → ℂ) :
    unitCircleProj w = fun n ↦ Complex.exp ((Complex.arg (w n) : ℂ) * Complex.I) :=
  (rfl)

/-- `unitCircleProj w` lies on the complex unit torus `unitCircleSet q`. -/
theorem unitCircleProj_mem_unitCircleSet {q : ℕ} (w : Fin q → ℂ) :
    unitCircleProj w ∈ unitCircleSet q := by
  intro n
  rw [unitCircleProj_def]
  exact Complex.norm_exp_ofReal_mul_I (Complex.arg (w n))

/-- The principal arguments of `unitCircleProj w` lie in `phaseBox q = [-π, π]^q`. -/
theorem arg_unitCircleProj_mem_phaseBox {q : ℕ} (w : Fin q → ℂ) :
    (fun n ↦ Complex.arg (unitCircleProj w n)) ∈ phaseBox q := by
  intro n
  exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

/-- Global Euclidean projection optimality of `unitCircleProj w = exp(j arg(w))` over the complex
unit torus `unitCircleSet q`. -/
theorem unitCircleProj_optimal {q : ℕ} (w : Fin q → ℂ) {z : Fin q → ℂ}
    (hz : z ∈ unitCircleSet q) :
    ∑ n : Fin q, ‖w n - unitCircleProj w n‖ ^ 2 ≤ ∑ n : Fin q, ‖w n - z n‖ ^ 2 := by
  refine Finset.sum_le_sum fun n _ ↦ ?_
  set u : ℂ := unitCircleProj w n
  have hu_norm : ‖u‖ = 1 := unitCircleProj_mem_unitCircleSet w n
  have hz_norm : ‖z n‖ = 1 := hz n
  have hns_sub : ∀ a b : ℂ, ‖a - b‖ ^ 2 =
      Complex.normSq a + Complex.normSq b - 2 * (a * star b).re := by
    intro a b
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hns_sub (w n) u, hns_sub (w n) (z n), Complex.normSq_eq_norm_sq u,
    Complex.normSq_eq_norm_sq (z n), hu_norm, hz_norm]
  suffices hre : (w n * star (z n)).re ≤ (w n * star u).re by linarith
  by_cases hw : w n = 0
  · simp [hw]
  · have hw_pol : w n = (‖w n‖ : ℂ) * u := (Complex.norm_mul_exp_arg_mul_I (w n)).symm
    have h1 : (w n * star u).re = ‖w n‖ := by
      have hu_mul : u * star u = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
        norm_num
      conv_lhs => rw [hw_pol]
      rw [mul_assoc, hu_mul, mul_one, Complex.ofReal_re]
    have h2 : (w n * star (z n)).re ≤ ‖w n‖ := by
      conv_lhs => rw [hw_pol]
      rw [mul_assoc]
      have hre_mul : ((‖w n‖ : ℂ) * (u * star (z n))).re = ‖w n‖ * (u * star (z n)).re := by
        simp [Complex.mul_re]
      rw [hre_mul]
      have hre_le : (u * star (z n)).re ≤ ‖u * star (z n)‖ := Complex.re_le_norm _
      have hnorm_prod : ‖u * star (z n)‖ = 1 := by
        rw [norm_mul, norm_star, hu_norm, hz_norm, mul_one]
      nlinarith [norm_nonneg (w n)]
    linarith

end ProjectedGradientAscent

/-! ### Vandermonde determinant derivative and Jacobi trace identity -/

section VandermondeJacobi

open scoped Matrix.Norms.Operator

/-- Entrywise derivative `∂V / ∂γ_n` of the Vandermonde matrix `V_{i, j} = γ_i^j` with respect
to `γ_n`. -/
def vandermondeDeriv {q : ℕ} (γ : Fin q → ℝ) (n : Fin q) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if i = n then (j.val : ℝ) * (γ n) ^ (j.val - 1) else 0

/-- Definitional expansion of `vandermondeDeriv`. -/
theorem vandermondeDeriv_def {q : ℕ} (γ : Fin q → ℝ) (n : Fin q) :
    vandermondeDeriv γ n =
      Matrix.of fun i j ↦ if i = n then (j.val : ℝ) * (γ n) ^ (j.val - 1) else 0 :=
  (rfl)

/-- Entrywise evaluation of `vandermondeDeriv`. -/
@[simp]
theorem vandermondeDeriv_apply {q : ℕ} (γ : Fin q → ℝ) (n i j : Fin q) :
    vandermondeDeriv γ n i j = if i = n then (j.val : ℝ) * (γ n) ^ (j.val - 1) else 0 :=
  (rfl)

/-- Jacobi's determinant derivative formula applied to the Vandermonde matrix `Matrix.vandermonde`
along the `n`-th coordinate. -/
theorem hasDerivAt_det_vandermonde_update {q : ℕ} {γ : Fin q → ℝ}
    (hγ : Function.Injective γ) (n : Fin q) :
    HasDerivAt (fun t : ℝ ↦ (Matrix.vandermonde (Function.update γ n t)).det)
      ((Matrix.vandermonde γ).det *
        Matrix.trace ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n)) (γ n) := by
  let rowsToMatrix : (Fin q → Fin q → ℝ) →L[ℝ] Matrix (Fin q) (Fin q) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin q → Fin q → ℝ ↦ M)).matrixOf }
  let G : ℝ → Fin q → Fin q → ℝ := fun t i j ↦ (Function.update γ n t i) ^ j.val
  let dG : Fin q → Fin q → ℝ :=
    fun i j ↦ if i = n then (j.val : ℝ) * (γ n) ^ (j.val - 1) else 0
  have hG : HasDerivAt G dG (γ n) := by
    have hG_fderiv : HasFDerivAt G
        (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dG i j)) (γ n) := by
      rw [hasFDerivAt_pi]
      intro i
      rw [hasFDerivAt_pi]
      intro j
      by_cases hin : i = n
      · subst hin
        have hd : HasDerivAt (fun t : ℝ ↦ (Function.update γ i t i) ^ j.val) (dG i j) (γ i) := by
          simp only [dG, Function.update_self, ↓reduceIte]
          exact hasDerivAt_pow j.val (γ i)
        exact hd.hasFDerivAt
      · have hfun : (fun t : ℝ ↦ (Function.update γ n t i) ^ j.val) = fun _ ↦ γ i ^ j.val := by
          ext t; rw [Function.update_of_ne hin]
        have hd : HasDerivAt (fun t : ℝ ↦ (Function.update γ n t i) ^ j.val) (dG i j) (γ n) := by
          rw [hfun]
          simpa only [dG, hin, ↓reduceIte] using hasDerivAt_const (γ n) (γ i ^ j.val)
        exact hd.hasFDerivAt
    refine hG_fderiv.hasDerivAt.congr_deriv ?_
    ext i j
    simp
  have hF_deriv : HasDerivAt (fun t : ℝ ↦ Matrix.vandermonde (Function.update γ n t))
      (vandermondeDeriv γ n) (γ n) :=
    rowsToMatrix.hasFDerivAt.comp_hasDerivAt (γ n) hG
  have hunit : IsUnit (Matrix.vandermonde γ).det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr hγ).isUnit
  have hcomp := (Matrix.hasFDerivAt_det hunit).comp_hasDerivAt_of_eq (γ n) hF_deriv
    (by simp only [Function.update_eq_self])
  refine hcomp.congr_deriv ?_
  change (Matrix.vandermonde γ).det •
      Matrix.traceLinearMap (Fin q) ℝ ℝ ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n) = _
  rw [Matrix.traceLinearMap_apply, smul_eq_mul]

private lemma hasDerivAt_det_vandermonde_prod {q : ℕ} (γ : Fin q → ℝ) (n : Fin q) :
    let S : Finset (Fin q × Fin q) :=
      (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.1 < p.2)
    let d : Fin q × Fin q → ℝ := fun p ↦ if p.2 = n then 1 else if p.1 = n then -1 else 0
    HasDerivAt (fun t : ℝ ↦ (Matrix.vandermonde (Function.update γ n t)).det)
      (∑ p ∈ S, d p * ∏ r ∈ S.erase p, (γ r.2 - γ r.1)) (γ n) := by
  dsimp only
  let S : Finset (Fin q × Fin q) :=
    (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.1 < p.2)
  let d : Fin q × Fin q → ℝ := fun p ↦ if p.2 = n then 1 else if p.1 = n then -1 else 0
  have hprod_eq : ∀ v : Fin q → ℝ, (Matrix.vandermonde v).det = ∏ p ∈ S, (v p.2 - v p.1) := by
    intro v
    rw [Matrix.det_vandermonde]
    have hsigma : (∏ p ∈ (Finset.univ : Finset (Fin q)).sigma (fun i ↦ Finset.Ioi i),
          (v p.2 - v p.1)) = ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (v j - v i) :=
      Finset.prod_sigma Finset.univ (fun i ↦ Finset.Ioi i) (fun p ↦ v p.2 - v p.1)
    rw [← hsigma]
    refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      exact Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)
    · intro ⟨a, b⟩ hab
      have hlt : a < b := (Finset.mem_filter.mp hab).2
      exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a, Finset.mem_Ioi.mpr hlt⟩, rfl⟩
  have heq : (fun t : ℝ ↦ (Matrix.vandermonde (Function.update γ n t)).det) =
      fun t ↦ ∏ p ∈ S, (Function.update γ n t p.2 - Function.update γ n t p.1) :=
    funext fun t ↦ hprod_eq (Function.update γ n t)
  rw [heq]
  have h := hasDerivAt_prod S (x := γ n)
    (f := fun p t ↦ Function.update γ n t p.2 - Function.update γ n t p.1)
    (f' := d) fun p hp ↦ ?_
  · refine h.congr_deriv ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ by simp only [Function.update_eq_self]
  · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    dsimp only [d]
    by_cases hp2 : p.2 = n
    · have hp1 : p.1 ≠ n := by rw [← hp2]; exact hlt.ne
      rw [ite_eq_left hp2]
      have hfun : (fun t : ℝ ↦ Function.update γ n t p.2 - Function.update γ n t p.1) =
          fun t : ℝ ↦ t - γ p.1 := by
        ext t; rw [hp2, Function.update_self, Function.update_of_ne hp1]
      rw [hfun]; exact (hasDerivAt_id (γ n)).sub_const (γ p.1)
    · rw [ite_eq_right hp2]
      by_cases hp1 : p.1 = n
      · rw [ite_eq_left hp1]
        have hfun : (fun t : ℝ ↦ Function.update γ n t p.2 - Function.update γ n t p.1) =
            fun t : ℝ ↦ γ p.2 - t := by
          ext t; rw [hp1, Function.update_self, Function.update_of_ne hp2]
        rw [hfun]
        exact ((hasDerivAt_const (γ n) (γ p.2)).sub (hasDerivAt_id (γ n))).congr_deriv (by ring)
      · rw [ite_eq_right hp1]
        have hfun : (fun t : ℝ ↦ Function.update γ n t p.2 - Function.update γ n t p.1) =
            fun _ : ℝ ↦ γ p.2 - γ p.1 := by
          ext t; rw [Function.update_of_ne hp2, Function.update_of_ne hp1]
        rw [hfun]; exact hasDerivAt_const (γ n) (γ p.2 - γ p.1)

/-- Explicit reciprocal-difference formula for Jacobi's Vandermonde trace term:
`tr(V(γ)⁻¹ ∂V/∂γ_n) = ∑_{i ≠ n} 1 / (γ_n - γ_i)` whenever `γ` is injective. -/
theorem trace_inv_vandermonde_mul_vandermondeDeriv {q : ℕ} {γ : Fin q → ℝ}
    (hγ : Function.Injective γ) (n : Fin q) :
    Matrix.trace ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n) =
      ∑ i ∈ Finset.univ.erase n, 1 / (γ n - γ i) := by
  let S : Finset (Fin q × Fin q) :=
    (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.1 < p.2)
  let d : Fin q × Fin q → ℝ :=
    fun p ↦ if p.2 = n then 1 else if p.1 = n then -1 else 0
  have hprod_eq : (Matrix.vandermonde γ).det = ∏ p ∈ S, (γ p.2 - γ p.1) := by
    rw [Matrix.det_vandermonde]
    have hsigma : (∏ p ∈ (Finset.univ : Finset (Fin q)).sigma (fun i ↦ Finset.Ioi i),
          (γ p.2 - γ p.1)) = ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i) :=
      Finset.prod_sigma Finset.univ (fun i ↦ Finset.Ioi i) (fun p ↦ γ p.2 - γ p.1)
    rw [← hsigma]
    refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      exact Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)
    · intro ⟨a, b⟩ hab
      exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
        Finset.mem_Ioi.mpr (Finset.mem_filter.mp hab).2⟩, rfl⟩
  have huniq := (hasDerivAt_det_vandermonde_update hγ n).unique
    (hasDerivAt_det_vandermonde_prod γ n)
  have hdet_ne : (Matrix.vandermonde γ).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hγ
  have hsum_eq : (∑ p ∈ S, d p * ∏ r ∈ S.erase p, (γ r.2 - γ r.1)) =
      (∏ r ∈ S, (γ r.2 - γ r.1)) * ∑ p ∈ S, d p / (γ p.2 - γ p.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hsub_ne : γ p.2 - γ p.1 ≠ 0 := sub_ne_zero.mpr (hγ.ne hlt.ne')
    rw [← Finset.prod_erase_mul S (fun r ↦ γ r.2 - γ r.1) hp]
    field_simp [hsub_ne]
  rw [hsum_eq, ← hprod_eq] at huniq
  have htr : Matrix.trace ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n) =
      ∑ p ∈ S, d p / (γ p.2 - γ p.1) :=
    mul_left_cancel₀ hdet_ne huniq
  rw [htr]
  have hsplit : (∑ p ∈ S, d p / (γ p.2 - γ p.1)) =
      (∑ p ∈ S.filter (fun p ↦ p.2 = n), (1 : ℝ) / (γ n - γ p.1)) +
      (∑ p ∈ S.filter (fun p ↦ p.1 = n), (1 : ℝ) / (γ n - γ p.2)) := by
    have h1 : ∀ p ∈ S, d p / (γ p.2 - γ p.1) =
        (if p.2 = n then (1 : ℝ) / (γ n - γ p.1) else 0) +
        (if p.1 = n then (1 : ℝ) / (γ n - γ p.2) else 0) := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      dsimp only [d]
      by_cases hp2 : p.2 = n
      · have hp1 : p.1 ≠ n := by rw [← hp2]; exact hlt.ne
        rw [ite_eq_left hp2, ite_eq_left hp2, ite_eq_right hp1, hp2, add_zero]
      · rw [ite_eq_right hp2, ite_eq_right hp2, zero_add]
        by_cases hp1 : p.1 = n
        · rw [ite_eq_left hp1, ite_eq_left hp1, hp1]
          have hsub : γ p.2 - γ n ≠ 0 := sub_ne_zero.mpr (hγ.ne (hp1 ▸ hlt).ne')
          have hsub' : γ n - γ p.2 ≠ 0 := sub_ne_zero.mpr (hγ.ne (hp1 ▸ hlt).ne)
          field_simp [hsub, hsub']; ring
        · rw [ite_eq_right hp1, ite_eq_right hp1, zero_div]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.2 = n),
        Finset.sum_eq_zero fun p hp ↦ ite_eq_right (Finset.mem_filter.mp hp).2, add_zero]
      exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2
    · rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 = n),
        Finset.sum_eq_zero fun p hp ↦ ite_eq_right (Finset.mem_filter.mp hp).2, add_zero]
      exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2
  rw [hsplit]
  have hleft : (∑ p ∈ S.filter (fun p ↦ p.2 = n), (1 : ℝ) / (γ n - γ p.1)) =
      ∑ i ∈ (Finset.univ.erase n).filter (fun i ↦ i < n), 1 / (γ n - γ i) := by
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp'.1).2
      rw [hp'.2] at hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_univ _⟩, hlt⟩
    · intro p₁ hp₁ p₂ hp₂ h
      exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    · intro i hi
      exact ⟨(i, n), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩, rfl⟩
  have hright : (∑ p ∈ S.filter (fun p ↦ p.1 = n), (1 : ℝ) / (γ n - γ p.2)) =
      ∑ i ∈ (Finset.univ.erase n).filter (fun i ↦ ¬ i < n), 1 / (γ n - γ i) := by
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp'.1).2
      rw [hp'.2] at hlt
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩, not_lt.mpr hlt.le⟩
    · intro p₁ hp₁ p₂ hp₂ h
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
    · intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hgt : n < i := lt_of_le_of_ne (not_lt.mp hi'.2) (Finset.mem_erase.mp hi'.1).1.symm
      exact ⟨(n, i), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩, rfl⟩
  rw [hleft, hright, Finset.sum_filter_add_sum_filter_not]

end VandermondeJacobi

/-! ### Phase derivative of the marginal eigenvalue PDF and Lemma 2 counterexample -/

section MarginalPDFDerivative

/-- Verbatim marginal-PDF phase derivative formula omitting the `1 / 2` factor in the Bessel-$K$
derivative term. -/
def paperMarginalPdfDeriv (q M p s : ℕ) (p_vec lamT1 lamR1 lamT2 : Fin q → ℝ)
    (κ_min ξ ϑ : ℝ) (φ : Fin q → ℝ) (n : Fin q) (lam : ℝ) : ℝ :=
  let γ := phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ;
  let p_bar : ℝ := (p : ℝ) - (M : ℝ) + (n.val : ℝ);
  -(p_vec n * practicalAmplitude κ_min ξ ϑ (φ n) * lamT1 n * lamR1 n * lamT2 n *
      wishartNormConst p q / ((s : ℝ) * ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i))) *
    (1 - κ_min) * ξ * Real.cos (φ n - ϑ) *
    ((Real.sin (φ n - ϑ) + 1) / 2) ^ (ξ - 1) *
    (Matrix.trace ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n) *
      (∑ l : Fin q, ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
        lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (l.val : ℝ)) / 2) /
          (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
            (γ l) ^ (((p : ℝ) - (M : ℝ) + (l.val : ℝ)) / 2)) *
          Real.besselK ((p : ℝ) - (M : ℝ) + (l.val : ℝ)) (2 * Real.sqrt (lam / γ l)) *
          gammaMomentCofactor p q l k) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
      lam ^ ((2 * (M : ℝ) + p_bar - 2 * (q : ℝ) + 2 * (k.val : ℝ)) / 2) /
        (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) * (γ n) ^ (p_bar / 2)) *
        gammaMomentCofactor p q n k *
        ((p_bar / (2 * γ n)) * Real.besselK p_bar (2 * Real.sqrt (lam / γ n)) -
          (1 / γ n) * Real.sqrt (lam / γ n) *
            (Real.besselK (p_bar - 1) (2 * Real.sqrt (lam / γ n)) +
             Real.besselK (p_bar + 1) (2 * Real.sqrt (lam / γ n)))))

/-- Definitional expansion of `paperMarginalPdfDeriv`. -/
theorem paperMarginalPdfDeriv_def (q M p s : ℕ) (p_vec lamT1 lamR1 lamT2 : Fin q → ℝ)
    (κ_min ξ ϑ : ℝ) (φ : Fin q → ℝ) (n : Fin q) (lam : ℝ) :
    paperMarginalPdfDeriv q M p s p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ n lam =
      let γ := phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ;
      let p_bar : ℝ := (p : ℝ) - (M : ℝ) + (n.val : ℝ);
      -(p_vec n * practicalAmplitude κ_min ξ ϑ (φ n) * lamT1 n * lamR1 n * lamT2 n *
          wishartNormConst p q / ((s : ℝ) * ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i))) *
        (1 - κ_min) * ξ * Real.cos (φ n - ϑ) *
        ((Real.sin (φ n - ϑ) + 1) / 2) ^ (ξ - 1) *
        (Matrix.trace ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n) *
          (∑ l : Fin q, ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
            lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (l.val : ℝ)) / 2) /
              (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
                (γ l) ^ (((p : ℝ) - (M : ℝ) + (l.val : ℝ)) / 2)) *
              Real.besselK ((p : ℝ) - (M : ℝ) + (l.val : ℝ)) (2 * Real.sqrt (lam / γ l)) *
              gammaMomentCofactor p q l k) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
          lam ^ ((2 * (M : ℝ) + p_bar - 2 * (q : ℝ) + 2 * (k.val : ℝ)) / 2) /
            (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) * (γ n) ^ (p_bar / 2)) *
            gammaMomentCofactor p q n k *
            ((p_bar / (2 * γ n)) * Real.besselK p_bar (2 * Real.sqrt (lam / γ n)) -
              (1 / γ n) * Real.sqrt (lam / γ n) *
                (Real.besselK (p_bar - 1) (2 * Real.sqrt (lam / γ n)) +
                 Real.besselK (p_bar + 1) (2 * Real.sqrt (lam / γ n))))) :=
  (rfl)

/-- Repaired phase derivative of `paperMarginalPdf` restoring the `1 / 2` factor in front of
`\frac{1}{\gamma_n}\sqrt{\hat{\lambda}/\gamma_n}(K_{\bar{p}-1}(2\sqrt{\hat{\lambda}/\gamma_n}) +
K_{\bar{p}+1}(2\sqrt{\hat{\lambda}/\gamma_n}))`. -/
def repairedPaperMarginalPdfDeriv (q M p s : ℕ) (p_vec lamT1 lamR1 lamT2 : Fin q → ℝ)
    (κ_min ξ ϑ : ℝ) (φ : Fin q → ℝ) (n : Fin q) (lam : ℝ) : ℝ :=
  let γ := phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ;
  let p_bar : ℝ := (p : ℝ) - (M : ℝ) + (n.val : ℝ);
  -(p_vec n * practicalAmplitude κ_min ξ ϑ (φ n) * lamT1 n * lamR1 n * lamT2 n *
      wishartNormConst p q / ((s : ℝ) * ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i))) *
    (1 - κ_min) * ξ * Real.cos (φ n - ϑ) *
    ((Real.sin (φ n - ϑ) + 1) / 2) ^ (ξ - 1) *
    (Matrix.trace ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n) *
      (∑ l : Fin q, ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
        lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (l.val : ℝ)) / 2) /
          (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
            (γ l) ^ (((p : ℝ) - (M : ℝ) + (l.val : ℝ)) / 2)) *
          Real.besselK ((p : ℝ) - (M : ℝ) + (l.val : ℝ)) (2 * Real.sqrt (lam / γ l)) *
          gammaMomentCofactor p q l k) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
      lam ^ ((2 * (M : ℝ) + p_bar - 2 * (q : ℝ) + 2 * (k.val : ℝ)) / 2) /
        (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) * (γ n) ^ (p_bar / 2)) *
        gammaMomentCofactor p q n k *
        ((p_bar / (2 * γ n)) * Real.besselK p_bar (2 * Real.sqrt (lam / γ n)) -
          (1 / (2 * γ n)) * Real.sqrt (lam / γ n) *
            (Real.besselK (p_bar - 1) (2 * Real.sqrt (lam / γ n)) +
             Real.besselK (p_bar + 1) (2 * Real.sqrt (lam / γ n)))))

/-- Definitional expansion of `repairedPaperMarginalPdfDeriv`. -/
theorem repairedPaperMarginalPdfDeriv_def (q M p s : ℕ) (p_vec lamT1 lamR1 lamT2 : Fin q → ℝ)
    (κ_min ξ ϑ : ℝ) (φ : Fin q → ℝ) (n : Fin q) (lam : ℝ) :
    repairedPaperMarginalPdfDeriv q M p s p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ n lam =
      let γ := phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ;
      let p_bar : ℝ := (p : ℝ) - (M : ℝ) + (n.val : ℝ);
      -(p_vec n * practicalAmplitude κ_min ξ ϑ (φ n) * lamT1 n * lamR1 n * lamT2 n *
          wishartNormConst p q / ((s : ℝ) * ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i))) *
        (1 - κ_min) * ξ * Real.cos (φ n - ϑ) *
        ((Real.sin (φ n - ϑ) + 1) / 2) ^ (ξ - 1) *
        (Matrix.trace ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n) *
          (∑ l : Fin q, ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
            lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (l.val : ℝ)) / 2) /
              (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
                (γ l) ^ (((p : ℝ) - (M : ℝ) + (l.val : ℝ)) / 2)) *
              Real.besselK ((p : ℝ) - (M : ℝ) + (l.val : ℝ)) (2 * Real.sqrt (lam / γ l)) *
              gammaMomentCofactor p q l k) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
          lam ^ ((2 * (M : ℝ) + p_bar - 2 * (q : ℝ) + 2 * (k.val : ℝ)) / 2) /
            (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) * (γ n) ^ (p_bar / 2)) *
            gammaMomentCofactor p q n k *
            ((p_bar / (2 * γ n)) * Real.besselK p_bar (2 * Real.sqrt (lam / γ n)) -
              (1 / (2 * γ n)) * Real.sqrt (lam / γ n) *
                (Real.besselK (p_bar - 1) (2 * Real.sqrt (lam / γ n)) +
                 Real.besselK (p_bar + 1) (2 * Real.sqrt (lam / γ n))))) :=
  (rfl)

private lemma hasDerivAt_paperMarginalPdf_gain (q M p s : ℕ) (γ : Fin q → ℝ) (n : Fin q)
    {lam : ℝ} (hlam : 0 < lam) (hγn : 0 < γ n) (hinj : Function.Injective γ) :
    let filt := Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val)
    let p_bar : ℝ := (p : ℝ) - (M : ℝ) + (n.val : ℝ)
    let S₁ : ℝ := ∑ l : Fin q, ∑ k ∈ filt,
      lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (l.val : ℝ)) / 2) /
        (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
          (γ l) ^ (((p : ℝ) - (M : ℝ) + (l.val : ℝ)) / 2)) *
        Real.besselK ((p : ℝ) - (M : ℝ) + (l.val : ℝ)) (2 * Real.sqrt (lam / γ l)) *
        gammaMomentCofactor p q l k
    let S₂ : ℝ := ∑ k ∈ filt,
      lam ^ ((2 * (M : ℝ) + p_bar - 2 * (q : ℝ) + 2 * (k.val : ℝ)) / 2) /
        (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) * (γ n) ^ (p_bar / 2)) *
        gammaMomentCofactor p q n k *
        ((p_bar / (2 * γ n)) * Real.besselK p_bar (2 * Real.sqrt (lam / γ n)) -
          (1 / (2 * γ n)) * Real.sqrt (lam / γ n) *
            (Real.besselK (p_bar - 1) (2 * Real.sqrt (lam / γ n)) +
             Real.besselK (p_bar + 1) (2 * Real.sqrt (lam / γ n))))
    HasDerivAt (fun t : ℝ ↦ paperMarginalPdf q M p s (Function.update γ n t) lam)
      ((wishartNormConst p q / (s : ℝ)) *
        ((-((Matrix.vandermonde γ).det *
            Matrix.trace ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n)) /
          (Matrix.vandermonde γ).det ^ 2) * S₁ + ((Matrix.vandermonde γ).det)⁻¹ * (-S₂)))
      (γ n) := by
  dsimp only
  let filt := Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val)
  let term : Fin q → ℝ → ℝ := fun l x ↦
    ∑ k ∈ filt,
      lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (l.val : ℝ)) / 2) /
        (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
          x ^ (((p : ℝ) - (M : ℝ) + (l.val : ℝ)) / 2)) *
        Real.besselK ((p : ℝ) - (M : ℝ) + (l.val : ℝ)) (2 * Real.sqrt (lam / x)) *
        gammaMomentCofactor p q l k
  let p_bar : ℝ := (p : ℝ) - (M : ℝ) + (n.val : ℝ)
  let S₂ : ℝ := ∑ k ∈ filt,
    lam ^ ((2 * (M : ℝ) + p_bar - 2 * (q : ℝ) + 2 * (k.val : ℝ)) / 2) /
      (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) * (γ n) ^ (p_bar / 2)) *
      gammaMomentCofactor p q n k *
      ((p_bar / (2 * γ n)) * Real.besselK p_bar (2 * Real.sqrt (lam / γ n)) -
        (1 / (2 * γ n)) * Real.sqrt (lam / γ n) *
          (Real.besselK (p_bar - 1) (2 * Real.sqrt (lam / γ n)) +
           Real.besselK (p_bar + 1) (2 * Real.sqrt (lam / γ n))))
  have hterm_n : HasDerivAt (term n) (-S₂) (γ n) := by
    have hneg : -S₂ = ∑ k ∈ filt,
        lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (n.val : ℝ)) / 2) /
          (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) * (γ n) ^ (p_bar / 2)) *
          gammaMomentCofactor p q n k *
          (-(p_bar / (2 * γ n)) * Real.besselK p_bar (2 * Real.sqrt (lam / γ n)) +
            (1 / (2 * γ n)) * Real.sqrt (lam / γ n) *
              (Real.besselK (p_bar - 1) (2 * Real.sqrt (lam / γ n)) +
               Real.besselK (p_bar + 1) (2 * Real.sqrt (lam / γ n)))) := by
      dsimp only [S₂]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 * (M : ℝ) + p_bar - 2 * (q : ℝ) + 2 * (k.val : ℝ) =
            (M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (n.val : ℝ) by
          dsimp only [p_bar]; ring]
      ring
    rw [hneg]; dsimp only [term]
    refine hasDerivAt_sum filt fun k _ ↦ ?_
    let c_k : ℝ :=
      lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (n.val : ℝ)) / 2) /
        Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) * gammaMomentCofactor p q n k
    have hev_k : (fun x : ℝ ↦
          lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (n.val : ℝ)) / 2) /
            (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
              x ^ (((p : ℝ) - (M : ℝ) + (n.val : ℝ)) / 2)) *
            Real.besselK ((p : ℝ) - (M : ℝ) + (n.val : ℝ)) (2 * Real.sqrt (lam / x)) *
            gammaMomentCofactor p q n k) =ᶠ[𝓝 (γ n)]
        fun x : ℝ ↦ c_k * (x ^ (-p_bar / 2) * Real.besselK p_bar (2 * Real.sqrt (lam / x))) := by
      filter_upwards [eventually_gt_nhds hγn] with x hx
      dsimp only [c_k, p_bar]
      rw [show -((p : ℝ) - (M : ℝ) + (n.val : ℝ)) / 2 =
            -(((p : ℝ) - (M : ℝ) + (n.val : ℝ)) / 2) by ring, Real.rpow_neg hx.le]
      simp only [div_eq_mul_inv, mul_inv]; ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev_k
    have hd := (hasDerivAt_rpow_neg_half_mul_besselK p_bar p_bar hlam hγn).const_mul c_k
    refine hd.congr_deriv ?_
    dsimp only [c_k, p_bar]
    rw [show -((p : ℝ) - (M : ℝ) + (n.val : ℝ)) / 2 =
          -(((p : ℝ) - (M : ℝ) + (n.val : ℝ)) / 2) by ring, Real.rpow_neg hγn.le]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦ ∑ l : Fin q, term l (Function.update γ n t l))
      (-S₂) (γ n) := by
    have h := hasDerivAt_sum (Finset.univ : Finset (Fin q))
      (f := fun l t ↦ term l (Function.update γ n t l))
      (f' := fun l ↦ if l = n then -S₂ else 0) (x := γ n) fun l _ ↦ ?_
    · refine h.congr_deriv ?_; rw [Finset.sum_ite_eq' Finset.univ n (fun _ ↦ -S₂)]; simp
    · by_cases hln : l = n
      · subst hln; rw [ite_eq_left rfl]; simpa using hterm_n
      · rw [ite_eq_right hln]
        have hconst : (fun t : ℝ ↦ term l (Function.update γ n t l)) = fun _ ↦ term l (γ l) := by
          ext t; rw [Function.update_of_ne hln]
        rw [hconst]; exact hasDerivAt_const (γ n) (term l (γ l))
  let detFn : ℝ → ℝ := fun t ↦ (Matrix.vandermonde (Function.update γ n t)).det
  have hdet0 : detFn (γ n) = (Matrix.vandermonde γ).det := by simp [detFn]
  have hdet0_ne : detFn (γ n) ≠ 0 := by
    rw [hdet0]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hinv_det : HasDerivAt (fun t : ℝ ↦ (detFn t)⁻¹)
      (-((Matrix.vandermonde γ).det *
          Matrix.trace ((Matrix.vandermonde γ)⁻¹ * vandermondeDeriv γ n)) /
        (Matrix.vandermonde γ).det ^ 2) (γ n) :=
    ((hasDerivAt_det_vandermonde_update hinj n).inv hdet0_ne).congr_deriv (by simp)
  have heq_t : (fun t : ℝ ↦ paperMarginalPdf q M p s (Function.update γ n t) lam) =
      fun t : ℝ ↦ (wishartNormConst p q / (s : ℝ)) *
        ((detFn t)⁻¹ * ∑ l : Fin q, term l (Function.update γ n t l)) := by
    ext t
    rw [paperMarginalPdf_def, ← Matrix.det_vandermonde]
    change (wishartNormConst p q / ((s : ℝ) * detFn t)) *
        ∑ l : Fin q, term l (Function.update γ n t l) =
      (wishartNormConst p q / (s : ℝ)) *
        ((detFn t)⁻¹ * ∑ l : Fin q, term l (Function.update γ n t l))
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq_t]
  refine ((hinv_det.mul hsum_deriv).const_mul (wishartNormConst p q / (s : ℝ))).congr_deriv ?_
  have hupd0 : (∑ l : Fin q, term l (Function.update γ n (γ n) l)) = ∑ l : Fin q, term l (γ l) := by
    simp
  rw [hupd0, hdet0]

/-- **Exact phase derivative of `paperMarginalPdf`**: for `1 ≤ s`, `0 < lam`, positive `n`-th
effective gain `γ_n > 0`, pairwise distinct gains `γ`, and `sin(φ_n - ϑ) + 1 ≠ 0 ∨ 1 ≤ ξ`,
`paperMarginalPdf` is differentiable with respect to `φ_n` with derivative
`repairedPaperMarginalPdfDeriv`. -/
theorem hasDerivAt_paperMarginalPdf_phi (q M p s : ℕ) (hs : 1 ≤ s)
    (p_vec lamT1 lamR1 lamT2 : Fin q → ℝ) (κ_min ξ ϑ : ℝ) (φ : Fin q → ℝ) (n : Fin q)
    {lam : ℝ} (hlam : 0 < lam)
    (hγn : 0 < phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ n)
    (hinj : Function.Injective (phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ))
    (hpow : Real.sin (φ n - ϑ) + 1 ≠ 0 ∨ 1 ≤ ξ) :
    HasDerivAt
      (fun ψ : ℝ ↦
        paperMarginalPdf q M p s
          (phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ (Function.update φ n ψ)) lam)
      (repairedPaperMarginalPdfDeriv q M p s p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ n lam)
      (φ n) := by
  let γ : Fin q → ℝ := phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ
  let γ_fn : ℝ → ℝ :=
    fun ψ ↦ phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ (Function.update φ n ψ) n
  have hγ_upd : ∀ ψ : ℝ,
      phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ (Function.update φ n ψ) =
        Function.update γ n (γ_fn ψ) := by
    intro ψ; ext i
    by_cases hin : i = n
    · subst hin; simp [γ, γ_fn]
    · simp [γ, phaseGainProfile_def, Function.update_of_ne hin]
  have hγfn0 : γ_fn (φ n) = γ n := by simp [γ_fn, γ]
  have hpdf_t := hasDerivAt_paperMarginalPdf_gain q M p s γ n hlam hγn hinj
  have hγ_deriv := hasDerivAt_phaseGainProfile_coord p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ φ n hpow
  have hcomp := (hγfn0 ▸ hpdf_t).comp (φ n) hγ_deriv
  have heq_phi : (fun ψ : ℝ ↦
        paperMarginalPdf q M p s
          (phaseGainProfile p_vec lamT1 lamR1 lamT2 κ_min ξ ϑ (Function.update φ n ψ)) lam) =
      (fun t : ℝ ↦ paperMarginalPdf q M p s (Function.update γ n t) lam) ∘ γ_fn := by
    ext ψ; simp [hγ_upd ψ]
  rw [heq_phi]
  refine hcomp.congr_deriv ?_
  rw [repairedPaperMarginalPdfDeriv_def]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdet_vand : (Matrix.vandermonde γ).det =
      ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i) := Matrix.det_vandermonde γ
  have hdet_ne : (Matrix.vandermonde γ).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hvand_ne : (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i)) ≠ 0 := by rwa [← hdet_vand]
  dsimp only
  rw [deriv_quot_sum_helper hdet_ne, hdet_vand, hγfn0]
  congr 1
  set a := p_vec n * practicalAmplitude κ_min ξ ϑ (φ n) * lamT1 n * lamR1 n * lamT2 n
  set b := (1 - κ_min) * ξ * Real.cos (φ n - ϑ) * ((Real.sin (φ n - ϑ) + 1) / 2) ^ (ξ - 1)
  set K := wishartNormConst p q
  set D := ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i)
  have h1 : -(a * b * (K / (s : ℝ)) / D) = -(a * K / ((s : ℝ) * D)) * b := by
    field_simp [hs_ne, hvand_ne]
  simpa only [a, b, K, D, mul_assoc] using h1

/-- Repaired phase derivative of `repairedMarginalPdf 1 M p 1` in the scalar (`q = 1, s = 1`)
case. -/
def repairedScalarMarginalPdfDeriv (M p : ℕ) (p₀ lamT1₀ lamR1₀ lamT2₀ κ_min ξ ϑ φ₀ lam : ℝ) :
    ℝ :=
  let γ₀ : ℝ := p₀ * (practicalAmplitude κ_min ξ ϑ φ₀) ^ 2 * lamT1₀ * lamR1₀ * lamT2₀
  let dγ₀ : ℝ := p₀ * practicalAmplitude κ_min ξ ϑ φ₀ * lamT1₀ * lamR1₀ * lamT2₀ *
    (1 - κ_min) * ξ * Real.cos (φ₀ - ϑ) * ((Real.sin (φ₀ - ϑ) + 1) / 2) ^ (ξ - 1)
  let ν : ℝ := (p : ℝ) - (M : ℝ)
  dγ₀ * (2 * lam ^ (((M : ℝ) + (p : ℝ)) / 2 - 1) /
      (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ) * γ₀ ^ (((M : ℝ) + (p : ℝ)) / 2))) *
    (-(((M : ℝ) + (p : ℝ)) / (2 * γ₀)) * Real.besselK ν (2 * Real.sqrt (lam / γ₀)) +
      (1 / (2 * γ₀)) * Real.sqrt (lam / γ₀) *
        (Real.besselK (ν - 1) (2 * Real.sqrt (lam / γ₀)) +
         Real.besselK (ν + 1) (2 * Real.sqrt (lam / γ₀))))

/-- Definitional expansion of `repairedScalarMarginalPdfDeriv`. -/
theorem repairedScalarMarginalPdfDeriv_def (M p : ℕ)
    (p₀ lamT1₀ lamR1₀ lamT2₀ κ_min ξ ϑ φ₀ lam : ℝ) :
    repairedScalarMarginalPdfDeriv M p p₀ lamT1₀ lamR1₀ lamT2₀ κ_min ξ ϑ φ₀ lam =
      let γ₀ : ℝ := p₀ * (practicalAmplitude κ_min ξ ϑ φ₀) ^ 2 * lamT1₀ * lamR1₀ * lamT2₀
      let dγ₀ : ℝ := p₀ * practicalAmplitude κ_min ξ ϑ φ₀ * lamT1₀ * lamR1₀ * lamT2₀ *
        (1 - κ_min) * ξ * Real.cos (φ₀ - ϑ) * ((Real.sin (φ₀ - ϑ) + 1) / 2) ^ (ξ - 1)
      let ν : ℝ := (p : ℝ) - (M : ℝ)
      dγ₀ * (2 * lam ^ (((M : ℝ) + (p : ℝ)) / 2 - 1) /
          (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ) * γ₀ ^ (((M : ℝ) + (p : ℝ)) / 2))) *
        (-(((M : ℝ) + (p : ℝ)) / (2 * γ₀)) * Real.besselK ν (2 * Real.sqrt (lam / γ₀)) +
          (1 / (2 * γ₀)) * Real.sqrt (lam / γ₀) *
            (Real.besselK (ν - 1) (2 * Real.sqrt (lam / γ₀)) +
             Real.besselK (ν + 1) (2 * Real.sqrt (lam / γ₀)))) :=
  (rfl)

/-- Exact phase derivative of `repairedMarginalPdf 1 M p 1` for `1 ≤ M`, `1 ≤ p`, `0 < lam`,
and positive effective gain `0 < γ₀`. -/
theorem hasDerivAt_repairedMarginalPdf_one_left_phi {M p : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p)
    (p₀ lamT1₀ lamR1₀ lamT2₀ κ_min ξ ϑ φ₀ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hγ₀ : 0 < p₀ * (practicalAmplitude κ_min ξ ϑ φ₀) ^ 2 * lamT1₀ * lamR1₀ * lamT2₀)
    (hpow : Real.sin (φ₀ - ϑ) + 1 ≠ 0 ∨ 1 ≤ ξ) :
    HasDerivAt
      (fun ψ : ℝ ↦
        repairedMarginalPdf 1 M p 1
          (fun _ ↦ p₀ * (practicalAmplitude κ_min ξ ϑ ψ) ^ 2 * lamT1₀ * lamR1₀ * lamT2₀) lam)
      (repairedScalarMarginalPdfDeriv M p p₀ lamT1₀ lamR1₀ lamT2₀ κ_min ξ ϑ φ₀ lam) φ₀ := by
  let γ_fn : ℝ → ℝ :=
    fun ψ ↦ p₀ * (practicalAmplitude κ_min ξ ϑ ψ) ^ 2 * lamT1₀ * lamR1₀ * lamT2₀
  have hγ_deriv : HasDerivAt γ_fn
      (p₀ * practicalAmplitude κ_min ξ ϑ φ₀ * lamT1₀ * lamR1₀ * lamT2₀ *
        (1 - κ_min) * ξ * Real.cos (φ₀ - ϑ) * ((Real.sin (φ₀ - ϑ) + 1) / 2) ^ (ξ - 1)) φ₀ := by
    have hd := (hasDerivAt_practicalAmplitude_sq κ_min ξ ϑ φ₀ hpow).const_mul
      (p₀ * lamT1₀ * lamR1₀ * lamT2₀)
    have heq : (fun ψ ↦ (p₀ * lamT1₀ * lamR1₀ * lamT2₀) *
        (practicalAmplitude κ_min ξ ϑ ψ) ^ 2) = γ_fn := by
      ext ψ; dsimp only [γ_fn]; ring
    rw [heq] at hd
    refine hd.congr_deriv ?_
    ring
  let c₀ : ℝ :=
    2 * lam ^ (((M : ℝ) + (p : ℝ)) / 2 - 1) / (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ))
  let α_sum : ℝ := (M : ℝ) + (p : ℝ)
  let ν : ℝ := (p : ℝ) - (M : ℝ)
  have hev : (fun ψ ↦ repairedMarginalPdf 1 M p 1 (fun _ ↦ γ_fn ψ) lam) =ᶠ[𝓝 φ₀]
      fun ψ ↦ c₀ * ((γ_fn ψ) ^ (-α_sum / 2) * Real.besselK ν (2 * Real.sqrt (lam / γ_fn ψ))) := by
    filter_upwards [hγ_deriv.continuousAt.eventually (eventually_gt_nhds hγ₀)] with ψ hψ
    rw [repairedMarginalPdf_one_left hM hp hψ hlam,
      show -α_sum / 2 = -(((M : ℝ) + (p : ℝ)) / 2) by dsimp only [α_sum]; ring,
      Real.rpow_neg hψ.le]
    dsimp only [c₀, ν]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hg_deriv : HasDerivAt
      (fun x : ℝ ↦ c₀ * (x ^ (-α_sum / 2) * Real.besselK ν (2 * Real.sqrt (lam / x))))
      (c₀ * ((γ_fn φ₀) ^ (-α_sum / 2) *
        (-(α_sum / (2 * γ_fn φ₀)) * Real.besselK ν (2 * Real.sqrt (lam / γ_fn φ₀)) +
          (1 / (2 * γ_fn φ₀)) * Real.sqrt (lam / γ_fn φ₀) *
            (Real.besselK (ν - 1) (2 * Real.sqrt (lam / γ_fn φ₀)) +
             Real.besselK (ν + 1) (2 * Real.sqrt (lam / γ_fn φ₀)))))) (γ_fn φ₀) :=
    (hasDerivAt_rpow_neg_half_mul_besselK α_sum ν hlam hγ₀).const_mul c₀
  have hcomp := hg_deriv.comp φ₀ hγ_deriv
  refine hcomp.congr_deriv ?_
  rw [repairedScalarMarginalPdfDeriv_def]
  dsimp only [c₀, α_sum, ν, γ_fn]
  have hγ_neg : (p₀ * (practicalAmplitude κ_min ξ ϑ φ₀) ^ 2 * lamT1₀ * lamR1₀ * lamT2₀) ^
      (-((M : ℝ) + (p : ℝ)) / 2) =
      ((p₀ * (practicalAmplitude κ_min ξ ϑ φ₀) ^ 2 * lamT1₀ * lamR1₀ * lamT2₀) ^
        (((M : ℝ) + (p : ℝ)) / 2))⁻¹ := by
    rw [show -((M : ℝ) + (p : ℝ)) / 2 = -(((M : ℝ) + (p : ℝ)) / 2) by ring,
      Real.rpow_neg hγ₀.le]
  rw [hγ_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma counterexample_gain_zero :
    phaseGainProfile ![4] ![1] ![1] ![1] 0 1 0 ![0] 0 = 1 := by
  simp only [phaseGainProfile_def, practicalAmplitude_def, Matrix.cons_val_zero]
  norm_num

/-- At `(q, M, p, s) = (1, 1, 1, 1)` with `p_0 = 4`, `λ_{T_1,0} = λ_{R_1,0} = λ_{T_2,0} = 1`,
`κ_min = 0`, `ξ = 1`, `ϑ = 0`, `φ_0 = 0`, and `λ = 1`, `repairedPaperMarginalPdfDeriv` evaluates
to `2 * Real.besselK 1 2`. -/
theorem repairedPaperMarginalPdfDeriv_counterexample_val :
    repairedPaperMarginalPdfDeriv 1 1 1 1 ![4] ![1] ![1] ![1] 0 1 0 ![0] 0 1 =
      2 * Real.besselK 1 2 := by
  rw [repairedPaperMarginalPdfDeriv_def]
  have hγ : phaseGainProfile ![4] ![1] ![1] ![1] 0 1 0 ![0] = fun _ : Fin 1 ↦ (1 : ℝ) := by
    ext i; fin_cases i; exact counterexample_gain_zero
  have hα : practicalAmplitude 0 1 0 (![0] (0 : Fin 1)) = 1 / 2 := by
    simp only [practicalAmplitude_def, Matrix.cons_val_zero]; norm_num
  have hK : wishartNormConst 1 1 = 1 := by
    rw [wishartNormConst_def, Fin.prod_univ_one]; simp [Real.Gamma_one]
  have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; fin_cases j; simp
  have hfilt : Finset.univ.filter (fun k : Fin 1 ↦ 1 - 1 ≤ k.val) = Finset.univ := by
    ext k; fin_cases k; simp
  have htr : Matrix.trace
      ((Matrix.vandermonde (phaseGainProfile ![4] ![1] ![1] ![1] 0 1 0 ![0]))⁻¹ *
        vandermondeDeriv (phaseGainProfile ![4] ![1] ![1] ![1] 0 1 0 ![0]) 0) = 0 := by
    rw [trace_inv_vandermonde_mul_vandermondeDeriv (Function.injective_of_subsingleton _) 0]
    simp
  dsimp only
  rw [htr, hγ, hα, hK, Fin.prod_univ_one, hIoi, Finset.prod_empty, hfilt]
  simp only [Fin.sum_univ_one, gammaMomentCofactor_fin_one, Matrix.cons_val_zero, Fin.val_zero,
    Nat.cast_one, CharP.cast_eq_zero]
  norm_num [Real.Gamma_one, Real.besselK_neg_left]
  ring

/-- At the same parameters `(q, M, p, s) = (1, 1, 1, 1)` with `p_0 = 4`,
`λ_{T_1,0} = λ_{R_1,0} = λ_{T_2,0} = 1`, `κ_min = 0`, `ξ = 1`, `ϑ = 0`, `φ_0 = 0`, and `λ = 1`,
`paperMarginalPdfDeriv` evaluates to `4 * Real.besselK 1 2`. -/
theorem paperMarginalPdfDeriv_counterexample_val :
    paperMarginalPdfDeriv 1 1 1 1 ![4] ![1] ![1] ![1] 0 1 0 ![0] 0 1 =
      4 * Real.besselK 1 2 := by
  rw [paperMarginalPdfDeriv_def]
  have hγ : phaseGainProfile ![4] ![1] ![1] ![1] 0 1 0 ![0] = fun _ : Fin 1 ↦ (1 : ℝ) := by
    ext i; fin_cases i; exact counterexample_gain_zero
  have hα : practicalAmplitude 0 1 0 (![0] (0 : Fin 1)) = 1 / 2 := by
    simp only [practicalAmplitude_def, Matrix.cons_val_zero]; norm_num
  have hK : wishartNormConst 1 1 = 1 := by
    rw [wishartNormConst_def, Fin.prod_univ_one]; simp [Real.Gamma_one]
  have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; fin_cases j; simp
  have hfilt : Finset.univ.filter (fun k : Fin 1 ↦ 1 - 1 ≤ k.val) = Finset.univ := by
    ext k; fin_cases k; simp
  have htr : Matrix.trace
      ((Matrix.vandermonde (phaseGainProfile ![4] ![1] ![1] ![1] 0 1 0 ![0]))⁻¹ *
        vandermondeDeriv (phaseGainProfile ![4] ![1] ![1] ![1] 0 1 0 ![0]) 0) = 0 := by
    rw [trace_inv_vandermonde_mul_vandermondeDeriv (Function.injective_of_subsingleton _) 0]
    simp
  dsimp only
  rw [htr, hγ, hα, hK, Fin.prod_univ_one, hIoi, Finset.prod_empty, hfilt]
  simp only [Fin.sum_univ_one, gammaMomentCofactor_fin_one, Matrix.cons_val_zero, Fin.val_zero,
    Nat.cast_one, CharP.cast_eq_zero]
  norm_num [Real.Gamma_one, Real.besselK_neg_left]
  ring

/-- True derivative of `paperMarginalPdf 1 1 1 1` with respect to `φ_0` at `φ_0 = 0` under the
counterexample parameters. -/
theorem hasDerivAt_paperMarginalPdf_phi_counterexample :
    HasDerivAt
      (fun ψ : ℝ ↦
        paperMarginalPdf 1 1 1 1
          (phaseGainProfile ![4] ![1] ![1] ![1] 0 1 0 (Function.update ![0] 0 ψ)) 1)
      (2 * Real.besselK 1 2) 0 := by
  have hd := hasDerivAt_paperMarginalPdf_phi 1 1 1 1 le_rfl ![4] ![1] ![1] ![1] 0 1 0 ![0] 0
    zero_lt_one (by rw [counterexample_gain_zero]; exact zero_lt_one)
    (Function.injective_of_subsingleton _) (Or.inr le_rfl)
  simp only [Matrix.cons_val_zero, repairedPaperMarginalPdfDeriv_counterexample_val] at hd
  exact hd

/-- Counterexample showing that at `(q, M, p, s) = (1, 1, 1, 1)` with `p_0 = 4`,
`λ_{T_1,0} = λ_{R_1,0} = λ_{T_2,0} = 1`, `κ_min = 0`, `ξ = 1`, `ϑ = 0`, `φ_0 = 0`, and `λ = 1`,
`paperMarginalPdfDeriv` evaluates to `4 * Real.besselK 1 2` and differs from the actual derivative
`2 * Real.besselK 1 2` of `paperMarginalPdf` with respect to `φ_0`. -/
theorem paperMarginalPdfDeriv_counterexample :
    paperMarginalPdfDeriv 1 1 1 1 ![4] ![1] ![1] ![1] 0 1 0 ![0] 0 1 ≠
      deriv (fun ψ : ℝ ↦
        paperMarginalPdf 1 1 1 1
          (phaseGainProfile ![4] ![1] ![1] ![1] 0 1 0 (Function.update ![0] 0 ψ)) 1) 0 := by
  rw [paperMarginalPdfDeriv_counterexample_val,
    hasDerivAt_paperMarginalPdf_phi_counterexample.deriv]
  have hpos : 0 < Real.besselK 1 2 := Real.besselK_pos 1 two_pos
  linarith

end MarginalPDFDerivative

end Papers.arxiv_2112_02311

end

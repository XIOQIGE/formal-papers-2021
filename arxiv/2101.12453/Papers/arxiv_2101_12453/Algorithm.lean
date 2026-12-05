module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Wu, Changbo Chen, "A Companion
   Curve Tracing Method for Rank-deficient Polynomial Systems", arXiv:2101.12453v1,
   https://arxiv.org/abs/2101.12453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings
public import Papers.arxiv_2101_12453.TubularProjection

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2101_12453.Emptiness
import Papers.arxiv_2101_12453.ErrorEstimates
import Papers.arxiv_2101_12453.Examples
import Papers.arxiv_2101_12453.TubularTracing

/-!
# Companion Curve Tracing Algorithm and Tracing-Matrix Eigenanalysis (Sections 6.1–6.3)

Formalization of Sections 6.1–6.3 of Wenyuan Wu and Changbo Chen, *"A Companion Curve Tracing
Method for Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`):

- Move-towards-tubular-neighborhood (Algorithm 1, Section 6.1):
  `mtnUpdate`, `mtnIterate`, homotopy invariance (`mtn_homotopy_invariant`), parameter rescaling
  (`mtn_homotopy_step`), convergence into open neighborhoods (`mtn_enters_open_neighborhood`),
  and restoration of tubular regularity (`mtn_restores_tubular_regularity`).
- Symmetric tracing matrix (Section 6.2, Proposition 6.5):
  `fderiv_criticalMap_eq_symmTracingMatrix`, orthonormal eigenbasis
  (`symmTracingMatrix_orthog_eigenbasis`), equivalence between `IsSimpleZero` of `criticalSys`
  and nonvanishing eigenvalues, and quadratic tangent predictor error
  (`criticalMap_tangent_predictor`).
- `CompanionCurveTracing` (Section 6.3): `tangentPredictorPoint`,
  `tangentPredictorTarget`, `companion_emptiness_guard`, `companion_backward_error`,
  `companion_tracing_step_soundness`, and joint non-vacuity check `algorithm_nonvacuity_cubic`
  on `![(X 0 ^ 3 - X 1) ^ 2]` (`β = 10000`).

## Source correspondence

- Algorithm 1 (`MoveTowardsTubularNeighborhood`) and Remark (Section 6.1): `mtnUpdate`,
  `mtnIterate`, `mtn_homotopy_invariant`, `mtn_homotopy_step`, `mtn_enters_open_neighborhood`,
  `mtn_restores_tubular_regularity`.
- Section 6.2, Proposition 6.5:
  `fderiv_criticalMap_eq_symmTracingMatrix`, `symmTracingMatrix_orthog_eigenbasis`,
  `isSimpleZero_criticalSys_iff_symmTracingMatrix`,
  `symmTracingMatrix_det_ne_zero_iff_eigenvalues_ne_zero`, `criticalMap_tangent_predictor`.
- Section 6.3 `CompanionCurveTracing`:
  `tangentPredictorPoint`, `tangentPredictorTarget`, `companion_emptiness_guard`,
  `companion_backward_error`, `companion_tracing_step_soundness`, `algorithm_nonvacuity_cubic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12453

open Filter MvPolynomial Set Topology
open scoped BigOperators ContDiff InnerProductSpace Matrix

section MoveTowardsTubularNeighborhood

variable {n k : ℕ}

/-- Single update `(a₁, β₁) = ((1 - λ) x₀ + λ a₀, λ β₀)` of Algorithm 1
(`MoveTowardsTubularNeighborhood`). -/
def mtnUpdate (x₀ a₀ : EuclideanSpace ℝ (Fin n)) (β₀ lam : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  ((1 - lam) • x₀ + lam • a₀, lam * β₀)

@[simp]
theorem mtnUpdate_fst (x₀ a₀ : EuclideanSpace ℝ (Fin n)) (β₀ lam : ℝ) :
    (mtnUpdate x₀ a₀ β₀ lam).1 = (1 - lam) • x₀ + lam • a₀ := by
  unfold mtnUpdate; rfl

@[simp]
theorem mtnUpdate_snd (x₀ a₀ : EuclideanSpace ℝ (Fin n)) (β₀ lam : ℝ) :
    (mtnUpdate x₀ a₀ β₀ lam).2 = lam * β₀ := by
  unfold mtnUpdate; rfl

/-- Iterated target update `aₘ` after `m` steps of Algorithm 1
(`MoveTowardsTubularNeighborhood`). -/
def mtnIterate (x₀ a₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  Nat.iterate (fun a ↦ (1 - lam) • x₀ + lam • a) m a₀

@[simp]
theorem mtnIterate_zero (x₀ a₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    mtnIterate x₀ a₀ lam 0 = a₀ := by
  unfold mtnIterate; rfl

@[simp]
theorem mtnIterate_succ (x₀ a₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (m : ℕ) :
    mtnIterate x₀ a₀ lam (m + 1) = (1 - lam) • x₀ + lam • mtnIterate x₀ a₀ lam m := by
  unfold mtnIterate
  rw [Function.iterate_succ_apply']

/-- Closed-form expression `(1 - λ^m) x₀ + λ^m a₀` for the `m`-th Algorithm 1 iterate. -/
theorem mtnIterate_eq (x₀ a₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (m : ℕ) :
    mtnIterate x₀ a₀ lam m = (1 - lam ^ m) • x₀ + lam ^ m • a₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mtnIterate_succ, ih, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      ← pow_succ']
    congr 2
    ring

/-- **Homotopy invariance of Algorithm 1 (Section 6.1)**: if `(x₀, a₀)` solves
`criticalMap f β₀ x₀ = a₀`, then `x₀` solves `criticalMap f (λ β₀) x₀ = a₁` where
`a₁ = (1 - λ) x₀ + λ a₀`. -/
theorem mtn_homotopy_invariant (f : Fin k → MvPolynomial (Fin n) ℝ)
    {x₀ a₀ : EuclideanSpace ℝ (Fin n)} {β₀ : ℝ}
    (hcrit : criticalMap f β₀ x₀ = a₀) (lam : ℝ) :
    criticalMap f (mtnUpdate x₀ a₀ β₀ lam).2 x₀ = (mtnUpdate x₀ a₀ β₀ lam).1 := by
  rw [mtnUpdate_snd, mtnUpdate_fst, criticalMap_def, mul_smul]
  rw [criticalMap_def] at hcrit
  have hjac : β₀ • jacTransposeMul f x₀ = a₀ - x₀ := eq_sub_of_add_eq' hcrit
  rw [hjac, smul_sub, sub_smul, one_smul]
  abel

private lemma criticalMap_eq_iff_inv_smul_add (f : Fin k → MvPolynomial (Fin n) ℝ)
    {β : ℝ} (hβ : β ≠ 0) (a x : EuclideanSpace ℝ (Fin n)) :
    criticalMap f β x = a ↔ β⁻¹ • (x - a) + jacTransposeMul f x = 0 := by
  rw [criticalMap_def]
  constructor
  · intro h
    have hjac : β • jacTransposeMul f x = a - x := eq_sub_of_add_eq' h
    have hneg : x - a = -(β • jacTransposeMul f x) := by rw [hjac]; abel
    rw [hneg, smul_neg, smul_smul, inv_mul_cancel₀ hβ, one_smul, neg_add_cancel]
  · intro h
    have hsmul : β • (β⁻¹ • (x - a) + jacTransposeMul f x) = 0 := by rw [h, smul_zero]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hβ, one_smul] at hsmul
    exact eq_of_sub_eq_zero (by simpa [sub_add_eq_add_sub] using hsmul)

/-- **Homotopy step rescaling (Algorithm 1, Section 6.1)**: for `β₀ > 0` and `λ > 0`,
`criticalMap f (λ β₀) x = a₁` and `criticalMap f β₀ x₁ = a₁` are equivalent to the Tikhonov
homotopy equations `t₁ (x - a₁) + Jac_f^T f(x) = 0` and `t₀ (x₁ - a₁) + Jac_f^T f(x₁) = 0`
at `t₁ = (λ β₀)⁻¹` and `t₀ = β₀⁻¹`. -/
theorem mtn_homotopy_step (f : Fin k → MvPolynomial (Fin n) ℝ) {β₀ lam : ℝ}
    (hβ₀ : 0 < β₀) (hlam : 0 < lam) (a₁ x x₁ : EuclideanSpace ℝ (Fin n)) :
    let t₁ : ℝ := (lam * β₀)⁻¹
    let t₀ : ℝ := β₀⁻¹
    (criticalMap f (lam * β₀) x = a₁ ↔ t₁ • (x - a₁) + jacTransposeMul f x = 0) ∧
      (criticalMap f β₀ x₁ = a₁ ↔ t₀ • (x₁ - a₁) + jacTransposeMul f x₁ = 0) :=
  ⟨criticalMap_eq_iff_inv_smul_add f (mul_pos hlam hβ₀).ne' a₁ x,
    criticalMap_eq_iff_inv_smul_add f hβ₀.ne' a₁ x₁⟩

/-- The Algorithm 1 sequence `mtnIterate x₀ a₀ lam m` converges to `x₀` as `m → ∞` whenever
`0 ≤ lam < 1`. -/
theorem tendsto_mtnIterate (x₀ a₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Tendsto (mtnIterate x₀ a₀ lam) atTop (𝓝 x₀) := by
  have hpow : Tendsto (fun m : ℕ ↦ lam ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1
  have h1 : Tendsto (fun m : ℕ ↦ (1 - lam ^ m) • x₀) atTop (𝓝 ((1 - 0 : ℝ) • x₀)) :=
    (tendsto_const_nhds.sub hpow).smul tendsto_const_nhds
  have h2 : Tendsto (fun m : ℕ ↦ lam ^ m • a₀) atTop (𝓝 ((0 : ℝ) • a₀)) :=
    hpow.smul tendsto_const_nhds
  have hsum : Tendsto (fun m : ℕ ↦ (1 - lam ^ m) • x₀ + lam ^ m • a₀) atTop (𝓝 x₀) := by
    simpa [sub_zero, one_smul, zero_smul, add_zero] using h1.add h2
  refine hsum.congr fun m ↦ ?_
  exact (mtnIterate_eq x₀ a₀ lam m).symm

/-- **Finite-step neighborhood entry (Remark in Section 6.1)**: if `U'` is open with `x₀ ∈ U'`
and `0 ≤ lam < 1`, then `mtnIterate x₀ a₀ lam m ∈ U'` for some `m : ℕ`. -/
theorem mtn_enters_open_neighborhood {U' : Set (EuclideanSpace ℝ (Fin n))}
    (hU' : IsOpen U') {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U')
    (a₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ m : ℕ, mtnIterate x₀ a₀ lam m ∈ U' :=
  ((tendsto_mtnIterate x₀ a₀ hlam0 hlam1).eventually (hU'.mem_nhds hx₀)).exists

private lemma mtn_eventually_mem_open {U' : Set (EuclideanSpace ℝ (Fin n))}
    (hU' : IsOpen U') {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U')
    (a₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ M : ℕ, ∀ m ≥ M, mtnIterate x₀ a₀ lam m ∈ U' := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU' x₀ hx₀
  obtain ⟨M, hM⟩ := mtn_enters_open_neighborhood Metric.isOpen_ball (Metric.mem_ball_self hr)
    a₀ hlam0 hlam1
  refine ⟨M, fun m hm ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hM ⊢
  have hdiff : ∀ k : ℕ, mtnIterate x₀ a₀ lam k - x₀ = lam ^ k • (a₀ - x₀) := fun k ↦ by
    rw [mtnIterate_eq, sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff m, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlam0 m)]
  rw [hdiff M, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlam0 M)] at hM
  have hpow_le : lam ^ m ≤ lam ^ M := pow_le_pow_of_le_one hlam0 hlam1.le hm
  exact (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg (a₀ - x₀))).trans_lt hM

/-- **Algorithm 1 restores tubular regularity (Section 6.1)**: combining
`mtn_enters_open_neighborhood` with `main_tubular_tracing`, for any nonempty real variety
`V_ℝ(f)` and `β₀ > 0`, there exist an open tubular neighborhood `U' ⊇ V_ℝ(f)` and smooth
projection `xProj` such that starting from any `x₀ ∈ U'` and `a₀` with `0 ≤ lam < 1`, all
sufficiently large iterates `aₘ := mtnIterate x₀ a₀ lam m` lie in `U'`, satisfy
`criticalMap f β₀ (xProj aₘ) = aₘ`, and make `(xProj aₘ)` an isolated simple zero of
`criticalSys f β₀ aₘ.ofLp`. -/
theorem mtn_restores_tubular_regularity (f : Fin k → MvPolynomial (Fin n) ℝ)
    (hne : (realVariety f).Nonempty) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ (U' : Set (EuclideanSpace ℝ (Fin n)))
      (xProj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsOpen U' ∧ U'.Nonempty ∧ realVariety f ⊆ U' ∧ ContDiffOn ℝ ∞ xProj U' ∧
      (∀ a ∈ realVariety f, xProj a = a) ∧
      (∀ a ∈ U', criticalMap f β₀ (xProj a) = a ∧
        IsSimpleZero (criticalSys f β₀ a.ofLp) (xProj a).ofLp) ∧
      ∀ x₀ ∈ U', ∀ (a₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ},
        0 ≤ lam → lam < 1 →
        ∃ M : ℕ, ∀ m ≥ M,
          let aₘ := mtnIterate x₀ a₀ lam m
          aₘ ∈ U' ∧ criticalMap f β₀ (xProj aₘ) = aₘ ∧
            IsSimpleZero (criticalSys f β₀ aₘ.ofLp) (xProj aₘ).ofLp := by
  obtain ⟨U', xProj, hU'_open, hU'_ne, hsub, hxProj_cd, hfix, hprops, _⟩ :=
    main_tubular_tracing f hne hβ₀
  refine ⟨U', xProj, hU'_open, hU'_ne, hsub, hxProj_cd, hfix,
    fun a ha ↦ ⟨(hprops a ha).2.2.2.1, (hprops a ha).2.2.2.2⟩,
    fun x₀ hx₀ a₀ lam hlam0 hlam1 ↦ ?_⟩
  obtain ⟨M, hM⟩ := mtn_eventually_mem_open hU'_open hx₀ a₀ hlam0 hlam1
  exact ⟨M, fun m hm ↦
    ⟨hM m hm, (hprops _ (hM m hm)).2.2.2.1, (hprops _ (hM m hm)).2.2.2.2⟩⟩

end MoveTowardsTubularNeighborhood

section TracingMatrixAndPredictor

variable {n k : ℕ}

/-- The Fréchet derivative `fderiv ℝ (criticalMap f β) x` as the Euclidean conjugate of
`(symmTracingMatrix f β x).mulVecLin`. -/
theorem fderiv_criticalMap_eq_symmTracingMatrix (f : Fin k → MvPolynomial (Fin n) ℝ)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (criticalMap f β) x =
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        ((symmTracingMatrix f β x).mulVecLin.toContinuousLinearMap.comp
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap) := by
  ext v
  rw [fderiv_criticalMap_apply]
  rfl

/-- **Proposition 6.5 (Symmetric Tracing Matrix)**: `symmTracingMatrix f β x`
admits an orthonormal eigenbasis `b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))`
with real eigenvalues `lam : Fin n → ℝ`. -/
theorem symmTracingMatrix_orthog_eigenbasis (f : Fin k → MvPolynomial (Fin n) ℝ)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
      (∀ i : Fin n, WithLp.toLp 2 ((symmTracingMatrix f β x) *ᵥ (b i).ofLp) = lam i • b i) ∧
      (∀ i : Fin n, ‖b i‖ = 1) ∧
      (∀ i j : Fin n, i ≠ j → ⟪b i, b j⟫_ℝ = 0) := by
  let hM := symmTracingMatrix_isHermitian f β x
  refine ⟨hM.eigenvectorBasis, hM.eigenvalues, fun i ↦ ?_,
    fun i ↦ hM.eigenvectorBasis.orthonormal.1 i,
    fun i j hij ↦ hM.eigenvectorBasis.orthonormal.2 hij⟩
  ext r
  exact congrFun (hM.mulVec_eigenvectorBasis i) r

/-- The Jacobian matrix of `criticalSys f β a.ofLp` at `x.ofLp` equals
`symmTracingMatrix f β x`. -/
theorem jacobiMatrixAt_criticalSys_eq_symmTracingMatrix
    (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ) (a x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.jacobiMatrixAt (criticalSys f β a.ofLp) x.ofLp =
      symmTracingMatrix f β x := by
  ext i j
  rw [TauCeti.jacobiMatrixAt_apply, criticalSys_def, symmTracingMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    TauCeti.jacobiMatrixAt_apply, map_add, map_sub, MvPolynomial.pderiv_X,
    MvPolynomial.pderiv_C, Pi.single_apply, sub_zero]
  by_cases hij : i = j
  · subst hij
    simp [add_comm]
  · simp [hij, add_comm]

/-- A point `x` is a simple zero of `criticalSys f β a.ofLp` iff `criticalMap f β x = a` and
`(symmTracingMatrix f β x).det ≠ 0`. -/
theorem isSimpleZero_criticalSys_iff_symmTracingMatrix
    (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ) (a x : EuclideanSpace ℝ (Fin n)) :
    IsSimpleZero (criticalSys f β a.ofLp) x.ofLp ↔
      criticalMap f β x = a ∧ (symmTracingMatrix f β x).det ≠ 0 := by
  rw [isSimpleZero_iff, criticalMap_eq_iff, jacobiMatrixAt_criticalSys_eq_symmTracingMatrix]

/-- Determinant of `symmTracingMatrix f β x` equals the product of its real eigenvalues. -/
theorem symmTracingMatrix_det_eq_prod_eigenvalues (f : Fin k → MvPolynomial (Fin n) ℝ)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (symmTracingMatrix f β x).det =
      ∏ i : Fin n, (symmTracingMatrix_isHermitian f β x).eigenvalues i := by
  simpa using (symmTracingMatrix_isHermitian f β x).det_eq_prod_eigenvalues

/-- `(symmTracingMatrix f β x).det ≠ 0` iff all eigenvalues of `symmTracingMatrix f β x`
are nonzero. -/
theorem symmTracingMatrix_det_ne_zero_iff_eigenvalues_ne_zero
    (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (symmTracingMatrix f β x).det ≠ 0 ↔
      ∀ i : Fin n, (symmTracingMatrix_isHermitian f β x).eigenvalues i ≠ 0 := by
  rw [symmTracingMatrix_det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff]
  simp

/-- **Quadratic tangent-predictor bound (Section 6.2)**: if `Δx` is a `c`-eigenvector of
`symmTracingMatrix f β x`, then on any bounded step-size range `|h| ≤ R` (`R > 0`),
`criticalMap f β (x + h • Δx)` agrees with `criticalMap f β x + (h * c) • Δx` up to `C * h²`. -/
theorem criticalMap_tangent_predictor (f : Fin k → MvPolynomial (Fin n) ℝ) {β c R : ℝ}
    (hR : 0 < R) {x Δx : EuclideanSpace ℝ (Fin n)}
    (heig : symmTracingMatrix f β x *ᵥ Δx.ofLp = c • Δx.ofLp) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ R →
      ‖criticalMap f β (x + h • Δx) - (criticalMap f β x + (h * c) • Δx)‖ ≤ C * h ^ 2 := by
  have hM_cd : ContDiff ℝ ⊤ (criticalMap f β) := contDiff_criticalMap f β ⊤
  have hM_diff : Differentiable ℝ (criticalMap f β) := hM_cd.differentiable (by simp)
  have hDF_cd : ContDiff ℝ 1 (fderiv ℝ (criticalMap f β)) := hM_cd.fderiv_right le_top
  have hDF_diff : Differentiable ℝ (fderiv ℝ (criticalMap f β)) :=
    hDF_cd.differentiable one_ne_zero
  have hD2F_cont : Continuous (fderiv ℝ (fderiv ℝ (criticalMap f β))) :=
    hDF_cd.continuous_fderiv one_ne_zero
  obtain ⟨B, hB⟩ := (isCompact_closedBall x (R * ‖Δx‖)).exists_bound_of_continuousOn
    hD2F_cont.continuousOn
  let B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  have hB₀ : ∀ y ∈ Metric.closedBall x (R * ‖Δx‖),
      ‖fderiv ℝ (fderiv ℝ (criticalMap f β)) y‖ ≤ B₀ := fun y hy ↦
    (hB y hy).trans (le_max_left B 0)
  refine ⟨B₀ * ‖Δx‖ ^ 2, mul_nonneg hB₀_nn (sq_nonneg _), fun h hh ↦ ?_⟩
  let g : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ criticalMap f β (x + t • Δx) - (criticalMap f β x + (t * c) • Δx)
  let g' : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ fderiv ℝ (criticalMap f β) (x + t • Δx) Δx - c • Δx
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ x + s • Δx) Δx t := by
      simpa using ((hasDerivAt_id t).smul_const Δx).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ criticalMap f β (x + s • Δx))
        (fderiv ℝ (criticalMap f β) (x + t • Δx) Δx) t := by
      simpa only [Function.comp_def] using
        (hM_diff (x + t • Δx)).hasFDerivAt.comp_hasDerivAt t hγ
    have hlin : HasDerivAt (fun s : ℝ ↦ criticalMap f β x + (s * c) • Δx) (c • Δx) t := by
      have hsc : (fun s : ℝ ↦ criticalMap f β x + (s * c) • Δx) =
          fun s : ℝ ↦ criticalMap f β x + s • (c • Δx) := by
        funext s; rw [mul_smul]
      rw [hsc]
      simpa using ((hasDerivAt_id t).smul_const (c • Δx)).const_add (criticalMap f β x)
    exact hcomp.sub hlin
  have hfx : fderiv ℝ (criticalMap f β) x Δx = c • Δx := by
    rw [fderiv_criticalMap_apply, heig]
    ext i
    rfl
  have hbound_t : ∀ t : ℝ, |t| ≤ |h| → ‖g' t‖ ≤ B₀ * ‖Δx‖ ^ 2 * |h| := fun t ht ↦ by
    have hx_mem : x ∈ Metric.closedBall x (R * ‖Δx‖) :=
      Metric.mem_closedBall_self (mul_nonneg hR.le (norm_nonneg Δx))
    have hxt_mem : x + t • Δx ∈ Metric.closedBall x (R * ‖Δx‖) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ht.trans hh) (norm_nonneg Δx)
    have hdiff_le : ‖fderiv ℝ (criticalMap f β) (x + t • Δx) - fderiv ℝ (criticalMap f β) x‖ ≤
        B₀ * ‖(x + t • Δx) - x‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hDF_diff y) hB₀
        (convex_closedBall x (R * ‖Δx‖)) hx_mem hxt_mem
    have hsub_norm : ‖(x + t • Δx) - x‖ = |t| * ‖Δx‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hg'_eq : g' t =
        (fderiv ℝ (criticalMap f β) (x + t • Δx) - fderiv ℝ (criticalMap f β) x) Δx := by
      simp [g', hfx]
    calc ‖g' t‖
        = ‖(fderiv ℝ (criticalMap f β) (x + t • Δx) - fderiv ℝ (criticalMap f β) x) Δx‖ := by
          rw [hg'_eq]
      _ ≤ ‖fderiv ℝ (criticalMap f β) (x + t • Δx) - fderiv ℝ (criticalMap f β) x‖ * ‖Δx‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (B₀ * (|t| * ‖Δx‖)) * ‖Δx‖ :=
          mul_le_mul_of_nonneg_right (hsub_norm ▸ hdiff_le) (norm_nonneg Δx)
      _ ≤ (B₀ * (|h| * ‖Δx‖)) * ‖Δx‖ := by
          gcongr
      _ = B₀ * ‖Δx‖ ^ 2 * |h| := by ring
  let s : Set ℝ := Set.Icc (min 0 h) (max 0 h)
  have hs_abs : ∀ t ∈ s, |t| ≤ |h| := fun t ⟨ht1, ht2⟩ ↦ by
    rw [abs_le]
    constructor
    · have : -|h| ≤ min 0 h := by
        rw [le_min_iff]
        exact ⟨neg_nonpos.mpr (abs_nonneg h), neg_abs_le h⟩
      linarith
    · have : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
      linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) (fun t ht ↦ hbound_t t (hs_abs t ht))
    (convex_Icc (min 0 h) (max 0 h)) ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
  calc ‖g h‖
      ≤ B₀ * ‖Δx‖ ^ 2 * |h| * |h| := hmvt
    _ = B₀ * ‖Δx‖ ^ 2 * (|h| ^ 2) := by ring
    _ = B₀ * ‖Δx‖ ^ 2 * h ^ 2 := by rw [sq_abs]

end TracingMatrixAndPredictor

section CompanionCurveTracing

variable {n k : ℕ}

/-- Tangent predictor point `x' = x + h Δx` in Step 6.3 of `CompanionCurveTracing`. -/
def tangentPredictorPoint (x Δx : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  x + h • Δx

@[simp]
theorem tangentPredictorPoint_apply (x Δx : EuclideanSpace ℝ (Fin n)) (h : ℝ) (j : Fin n) :
    tangentPredictorPoint x Δx h j = x j + h * Δx j := by
  unfold tangentPredictorPoint; rfl

/-- Tangent predictor target `a' = a + h c Δx` in Step 6.3 of `CompanionCurveTracing`. -/
def tangentPredictorTarget (a Δx : EuclideanSpace ℝ (Fin n)) (c h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  a + (h * c) • Δx

@[simp]
theorem tangentPredictorTarget_apply (a Δx : EuclideanSpace ℝ (Fin n)) (c h : ℝ) (j : Fin n) :
    tangentPredictorTarget a Δx c h j = a j + h * c * Δx j := by
  unfold tangentPredictorTarget; rfl

/-- **Step 2 emptiness guard (Section 6.3)**: if `‖a‖ ≤ 1` and `2 < homogenizedMu f a β x`
everywhere, then `V_ℝ(f) = ∅`. -/
theorem companion_emptiness_guard (f : Fin k → MvPolynomial (Fin n) ℝ)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ ≤ 1) {β : ℝ}
    (hgt : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), 2 < homogenizedMu f a β x) :
    realVariety f = ∅ :=
  prop_empty ha hgt

/-- **Step 4 backward-error filter (Section 6.3)**: for `ε ≥ 0`, `‖evalSys f x‖ < ε` iff
`∑ i, evalPoly (f i) x ^ 2 < ε ^ 2`. -/
theorem companion_backward_error (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖evalSys f x‖ < ε ↔ ∑ i : Fin k, evalPoly (f i) x ^ 2 < ε ^ 2 := by
  rw [← norm_sq_evalSys f x]
  constructor
  · intro h
    exact sq_lt_sq' (by linarith [norm_nonneg (evalSys f x)]) h
  · intro h
    nlinarith [norm_nonneg (evalSys f x)]

/-- **Soundness of Steps 6.1–6.5 of `CompanionCurveTracing` (Section 6.3)**:
on the open tubular neighborhood `U' ⊇ V_ℝ(f)` with smooth projection `xProj`:
(a) the tangent predictor `(xPred h, aPred h)` satisfies a quadratic residual bound `O(h²)`;
(b) whenever `aPred h ∈ U'`, `xProj (aPred h)` is the unique distance-minimizing critical
    point on `V_ℝ(embedPolyH f β)` solving `criticalMap f β (xProj (aPred h)) = aPred h`
    with `IsSimpleZero`, nonzero tracing determinant, and all eigenvalues nonzero;
(c) contrapositively, a zero eigenvalue of `symmTracingMatrix f β x'` rules out
    `x' = xProj a'` for any `a' ∈ U'`, and iterating `Algo:MTN` from any `x₀ ∈ U'` with
    `0 ≤ lam < 1` returns to `U'` in finitely many steps, restoring `IsSimpleZero` and
    nonvanishing eigenvalues. -/
theorem companion_tracing_step_soundness (f : Fin k → MvPolynomial (Fin n) ℝ)
    (hne : (realVariety f).Nonempty) {β : ℝ} (hβ : 0 < β) :
    ∃ (U' : Set (EuclideanSpace ℝ (Fin n)))
      (xProj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsOpen U' ∧ U'.Nonempty ∧ realVariety f ⊆ U' ∧ ContDiffOn ℝ ∞ xProj U' ∧
      (∀ a ∈ realVariety f, xProj a = a) ∧
      (∀ (x a : EuclideanSpace ℝ (Fin n)) (i : Fin n) {R : ℝ},
        0 < R → criticalMap f β x = a →
        let hM := symmTracingMatrix_isHermitian f β x
        let Δx := hM.eigenvectorBasis i
        let c := hM.eigenvalues i
        (∃ C ≥ 0, ∀ h : ℝ, |h| ≤ R →
          ‖criticalMap f β (tangentPredictorPoint x Δx h) -
            tangentPredictorTarget a Δx c h‖ ≤ C * h ^ 2) ∧
        (∀ h : ℝ, tangentPredictorTarget a Δx c h ∈ U' →
          let aPred := tangentPredictorTarget a Δx c h
          let wPred := (-Real.sqrt β) • evalSys f (xProj aPred)
          (joinEuclid (xProj aPred) wPred).ofLp ∈
            TauCeti.affineZeroLocus (embedPolyH f β) ∧
          IsMinOn (dist · (joinEuclid aPred 0))
            {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
              p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)}
            (joinEuclid (xProj aPred) wPred) ∧
          (∀ p' : EuclideanSpace ℝ (Fin n ⊕ Fin k),
            p'.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β) →
            IsMinOn (dist · (joinEuclid aPred 0))
              {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
                p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} p' →
            p' = joinEuclid (xProj aPred) wPred) ∧
          criticalMap f β (xProj aPred) = aPred ∧
          IsSimpleZero (criticalSys f β aPred.ofLp) (xProj aPred).ofLp ∧
          (symmTracingMatrix f β (xProj aPred)).det ≠ 0 ∧
          (∀ j : Fin n,
            (symmTracingMatrix_isHermitian f β (xProj aPred)).eigenvalues j ≠ 0))) ∧
      (∀ x' : EuclideanSpace ℝ (Fin n),
        (∃ j : Fin n, (symmTracingMatrix_isHermitian f β x').eigenvalues j = 0) →
        ∀ a' ∈ U', x' ≠ xProj a') ∧
      (∀ x₀ ∈ U', ∀ (a₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ},
        0 ≤ lam → lam < 1 →
        ∃ M : ℕ, ∀ m ≥ M,
          let aₘ := mtnIterate x₀ a₀ lam m
          aₘ ∈ U' ∧ criticalMap f β (xProj aₘ) = aₘ ∧
          IsSimpleZero (criticalSys f β aₘ.ofLp) (xProj aₘ).ofLp ∧
          (symmTracingMatrix f β (xProj aₘ)).det ≠ 0 ∧
          (∀ j : Fin n,
            (symmTracingMatrix_isHermitian f β (xProj aₘ)).eigenvalues j ≠ 0)) := by
  obtain ⟨U', xProj, hU'_open, hU'_ne, hsub, hxProj_cd, hfix, hprops, _⟩ :=
    main_tubular_tracing f hne hβ
  refine ⟨U', xProj, hU'_open, hU'_ne, hsub, hxProj_cd, hfix, ?_, ?_, ?_⟩
  · intro x a i R hR hcrit hM Δx c
    refine ⟨?_, ?_⟩
    · have heig : symmTracingMatrix f β x *ᵥ Δx.ofLp = c • Δx.ofLp :=
        hM.mulVec_eigenvectorBasis i
      obtain ⟨C, hC, hbd⟩ := criticalMap_tangent_predictor f hR heig
      refine ⟨C, hC, fun h hh ↦ ?_⟩
      simpa only [tangentPredictorPoint, tangentPredictorTarget, hcrit] using hbd h hh
    · intro h haPred aPred wPred
      obtain ⟨hm, hmd, hund, hcr, hsimp⟩ := hprops aPred haPred
      have hdet : (symmTracingMatrix f β (xProj aPred)).det ≠ 0 :=
        ((isSimpleZero_criticalSys_iff_symmTracingMatrix f β aPred (xProj aPred)).mp
          hsimp).2
      have heig_ne :
          ∀ j : Fin n, (symmTracingMatrix_isHermitian f β (xProj aPred)).eigenvalues j ≠ 0 :=
        (symmTracingMatrix_det_ne_zero_iff_eigenvalues_ne_zero f β (xProj aPred)).mp hdet
      exact ⟨hm, hmd, hund, hcr, hsimp, hdet, heig_ne⟩
  · rintro x' ⟨j, hj⟩ a' ha' hEq
    have hsimp := (hprops a' ha').2.2.2.2
    have hdet := ((isSimpleZero_criticalSys_iff_symmTracingMatrix f β a' (xProj a')).mp hsimp).2
    have heig := (symmTracingMatrix_det_ne_zero_iff_eigenvalues_ne_zero f β (xProj a')).mp hdet
    rw [← hEq] at heig
    exact heig j hj
  · intro x₀ hx₀ a₀ lam hlam0 hlam1
    obtain ⟨M, hM⟩ := mtn_eventually_mem_open hU'_open hx₀ a₀ hlam0 hlam1
    refine ⟨M, fun m hm ↦ ?_⟩
    dsimp only
    have haₘ : mtnIterate x₀ a₀ lam m ∈ U' := hM m hm
    obtain ⟨_, _, _, hcr, hsimp⟩ := hprops (mtnIterate x₀ a₀ lam m) haₘ
    have hdet : (symmTracingMatrix f β (xProj (mtnIterate x₀ a₀ lam m))).det ≠ 0 :=
      ((isSimpleZero_criticalSys_iff_symmTracingMatrix f β (mtnIterate x₀ a₀ lam m)
        (xProj (mtnIterate x₀ a₀ lam m))).mp hsimp).2
    have heig := (symmTracingMatrix_det_ne_zero_iff_eigenvalues_ne_zero f β
      (xProj (mtnIterate x₀ a₀ lam m))).mp hdet
    exact ⟨haₘ, hcr, hsimp, hdet, heig⟩

/-- Joint non-vacuity check on the rank-deficient cubic curve `![(X 0 ^ 3 - X 1) ^ 2]` with
`β = 10000`: verifies `main_tubular_tracing`, `symmTracingMatrix_orthog_eigenbasis`, and
`mtn_restores_tubular_regularity` jointly on the curve `x₁ = x₀³`, the witness
`(-0.8296, -0.5982)`, and the Algorithm 1 sequence from `(-1, -1) ∈ V_ℝ(f)` and `(0, -1)`. -/
theorem algorithm_nonvacuity_cubic :
    let f : Fin 1 → MvPolynomial (Fin 2) ℝ := ![(MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1) ^ 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
    let a₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let xW : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-8296 / 10000, -5982 / 10000]
    (realVariety f).Nonempty ∧
    (∀ p ∈ realVariety f, ¬ IsFullRowRankAt f p ∧ HasNullityGeTwo f p) ∧
    (∃ (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (lam : Fin 2 → ℝ),
      (∀ i : Fin 2, WithLp.toLp 2 ((symmTracingMatrix f 10000 xW) *ᵥ (b i).ofLp) =
        lam i • b i) ∧
      (∀ i : Fin 2, ‖b i‖ = 1) ∧
      (∀ i j : Fin 2, i ≠ j → ⟪b i, b j⟫_ℝ = 0) ∧
      (symmTracingMatrix f 10000 xW).det ≠ 0) ∧
    (∃ (U' : Set (EuclideanSpace ℝ (Fin 2)))
      (xProj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsOpen U' ∧ realVariety f ⊆ U' ∧ ContDiffOn ℝ ∞ xProj U' ∧
      x₀ ∈ U' ∧ xProj x₀ = x₀ ∧
      (∀ a ∈ U',
        let w_a := (-Real.sqrt 10000) • evalSys f (xProj a)
        (joinEuclid (xProj a) w_a).ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f 10000) ∧
        IsMinOn (dist · (joinEuclid a 0))
          {p : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) |
            p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f 10000)}
          (joinEuclid (xProj a) w_a) ∧
        criticalMap f 10000 (xProj a) = a ∧
        IsSimpleZero (criticalSys f 10000 a.ofLp) (xProj a).ofLp) ∧
      ∃ M : ℕ, ∀ m ≥ M,
        let aₘ := mtnIterate x₀ a₀ (1 / 2) m
        aₘ ∈ U' ∧ criticalMap f 10000 (xProj aₘ) = aₘ ∧
        IsSimpleZero (criticalSys f 10000 aₘ.ofLp) (xProj aₘ).ofLp ∧
        (symmTracingMatrix f 10000 (xProj aₘ)).det ≠ 0) := by
  intro f x₀ a₀ xW
  have hf_eq : f = ![introExPoly] := by
    funext i
    fin_cases i
    exact introExPoly_def.symm
  have hx₀_mem : x₀ ∈ realVariety f := by
    rw [hf_eq, introEx_variety_eq]
    norm_num [x₀]
  have hne : (realVariety f).Nonempty := ⟨x₀, hx₀_mem⟩
  have hrank : ∀ p ∈ realVariety f, ¬ IsFullRowRankAt f p ∧ HasNullityGeTwo f p := by
    rw [hf_eq]
    exact introEx_rankDeficient
  obtain ⟨b, lam, heig_b, hnorm_b, horth_b⟩ := symmTracingMatrix_orthog_eigenbasis f 10000 xW
  have hdet_w : (symmTracingMatrix f 10000 xW).det ≠ 0 := by
    rw [symmTracingMatrix_det_ne_zero_iff_eigenvalues_ne_zero, hf_eq]
    have hspec := introEx_symmTracingMatrix_at_witness
    have h0 : 0 < (symmTracingMatrix_isHermitian ![introExPoly] 10000 xW).eigenvalues 0 := by
      dsimp only [xW]
      rcases hspec.2.2.2.2.2 with ⟨h0a, _⟩ | ⟨_, _, h0a, _⟩ <;> linarith
    have h1 : 0 < (symmTracingMatrix_isHermitian ![introExPoly] 10000 xW).eigenvalues 1 := by
      dsimp only [xW]
      rcases hspec.2.2.2.2.2 with ⟨_, _, h1a, _⟩ | ⟨h1a, _⟩ <;> linarith
    intro i
    fin_cases i
    · exact h0.ne'
    · exact h1.ne'
  obtain ⟨U', xProj, hU'_open, _, hsub, hxProj_cd, hfix, hprops, _⟩ :=
    main_tubular_tracing f hne (by norm_num : (0 : ℝ) < 10000)
  obtain ⟨M, hM⟩ := mtn_eventually_mem_open hU'_open (hsub hx₀_mem) a₀
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨hne, hrank, ⟨b, lam, heig_b, hnorm_b, horth_b, hdet_w⟩,
    ⟨U', xProj, hU'_open, hsub, hxProj_cd, hsub hx₀_mem, hfix x₀ hx₀_mem,
      fun a ha ↦ ?_, M, fun m hm ↦ ?_⟩⟩
  · dsimp only
    obtain ⟨hmem, hmin, _, hcr, hsimp⟩ := hprops a ha
    exact ⟨hmem, hmin, hcr, hsimp⟩
  · dsimp only
    have hm' : mtnIterate x₀ a₀ (1 / 2) m ∈ U' := hM m hm
    obtain ⟨_, _, _, hcr', hsimp'⟩ := hprops _ hm'
    have hdet' : (symmTracingMatrix f 10000 (xProj (mtnIterate x₀ a₀ (1 / 2) m))).det ≠ 0 :=
      ((isSimpleZero_criticalSys_iff_symmTracingMatrix f 10000 (mtnIterate x₀ a₀ (1 / 2) m)
        (xProj (mtnIterate x₀ a₀ (1 / 2) m))).mp hsimp').2
    exact ⟨hm', hcr', hsimp', hdet'⟩

end CompanionCurveTracing

end Papers.arxiv_2101_12453

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudam Surasinghe, Erik M. Bollt,
   "Randomized Projection Learning Method for Dynamic Mode Decomposition", arXiv:2110.01718 (v1),
   https://arxiv.org/abs/2110.01718, DOI: https://doi.org/10.3390/math9212803. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.GaussianOSE
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Papers.arxiv_2110_01718.ExactDMD
public import Papers.arxiv_2110_01718.ProjectedDMD

import Papers.arxiv_2110_01718.RandomProjection
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Randomized DMD Algorithm, Forecasting Error Bounds, and Non-Vacuity Witnesses

This module formalizes the randomized Dynamic Mode Decomposition (rDMD) lifting matrix, the
one-step forecasting operator, deterministic and probabilistic subspace-embedding error bounds,
errata counterexamples, and intended-domain joint non-vacuity witnesses (`arXiv:2110.01718v1`,
Section 3.2) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `rDMDLiftMatrix`, `rDMDForecast`, `rDMDNaiveLift`, `proj_rDMDForecast_eq`,
  `toEuclideanLin_rDMDForecast_eq`, `algorithm1_liftMatrix_eigenpairs`: lifting matrix,
  one-step forecasting operator, naive lift operator, intertwining identities, and matrix eigenpair
  recovery.
- `rDMDForecast_mem_range_Y`, `sub_rDMDForecast_mem_range_sup_span`,
  `finrank_range_sup_span_le`, `rDMDForecast_error_bound_of_isNormSubspaceEmbedding`,
  `rDMDForecast_error_bound_of_isSubspaceEmbedding`: deterministic subspace-embedding bounds for
  one-step rDMD forecasting.
- `rDMDForecast_error_bound_of_isObliviousSubspaceEmbedding`,
  `gaussian_rDMDForecast_error_bound`, `gaussian_rDMDForecast_error_bound_sq`,
  `algorithm1_gaussian_rDMD_guarantee`: oblivious-sketch and Gaussian probability bounds combining
  uniform forecasting error control with bidirectional nonzero eigenpair recovery.
- `erratum_rDMDNaiveLift_bound_fails`, `erratum_jl_pointset_insufficient`: counterexamples showing
  that the naive lifting formula `Y * X.pinv * R.pinv * R *ᵥ z` violates the forecasting bound and
  that finite point-set JL isometry on snapshot columns is insufficient.
- `exists_intended_domain_rDMD_witness`, `exists_gaussian_algorithm1_witness`: joint
  intended-domain witnesses on non-coordinate subspaces and scaled Gaussian matrices in the
  dimension-reduction regime `r = s < L < M < N`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.01718v1`, Section 3.2,
Algorithm 1, and Figure 3):

- Algorithm 1 (`main.tex:326–340`): `rDMDLiftMatrix`, `algorithm1_liftMatrix_eigenpairs`,
  `algorithm1_gaussian_rDMD_guarantee`, `exists_gaussian_algorithm1_witness`.
- Proposition 2 (Eq. (13)) and Figure 3 (`main.tex:344–370`): `rDMDForecast`,
  `proj_rDMDForecast_eq`, `rDMDForecast_error_bound_of_isNormSubspaceEmbedding`,
  `rDMDForecast_error_bound_of_isSubspaceEmbedding`,
  `rDMDForecast_error_bound_of_isObliviousSubspaceEmbedding`, `gaussian_rDMDForecast_error_bound`,
  `gaussian_rDMDForecast_error_bound_sq`.

## Formalization notes

- In Proposition 2 (Eq. (13), `main.tex:344–362`), the printed naive forecast
  `Y * X.pinv * R.pinv * R *ᵥ z` does not satisfy `R *ᵥ ẑ' = projectedDMD R X Y *ᵥ (R *ᵥ z)` and
  violates the forecasting error bound (`erratum_rDMDNaiveLift_bound_fails`), whereas the Figure 3
  forecast `rDMDForecast R X Y z = (Y * (R * X).pinv) *ᵥ (R *ᵥ z)` satisfies both; moreover,
  controlling `‖z' - rDMDForecast R X Y z‖` requires a subspace embedding on
  `range Y ⊔ span {z'}` rather than pairwise JL isometry on the columns of `X` and `Y` alone
  (`erratum_jl_pointset_insufficient`).
-/

public section

namespace Papers.arxiv_2110_01718

open MeasureTheory
open scoped ComplexOrder Matrix

/-! ### 1. Lifting Matrix, Forecasting Operator, and Intertwining -/

section LiftingAndForecasting

variable {𝕜 L N M : Type*} [RCLike 𝕜] [Fintype L] [Fintype N] [Fintype M]

/-- The **randomized DMD lifting matrix** `Y * (R * X).pinv : Matrix N L 𝕜` mapping projected
vectors in `L → 𝕜` back into the ambient observable space `N → 𝕜`. -/
noncomputable def rDMDLiftMatrix (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) : Matrix N L 𝕜 :=
  Y * (R * X).pinv

/-- Definitional formula for `rDMDLiftMatrix`. -/
theorem rDMDLiftMatrix_def (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    rDMDLiftMatrix R X Y = Y * (R * X).pinv := by rfl

/-- Entrywise simplification of `rDMDLiftMatrix`. -/
@[simp, grind =]
theorem rDMDLiftMatrix_apply (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (i : N) (j : L) :
    rDMDLiftMatrix R X Y i j = (Y * (R * X).pinv) i j := by rfl

/-- Applying `rDMDLiftMatrix R X Y` to a vector agrees with `rDMDLift R X Y`. -/
theorem rDMDLiftMatrix_mulVec (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (φL : L → 𝕜) :
    rDMDLiftMatrix R X Y *ᵥ φL = rDMDLift R X Y φL := by
  rw [rDMDLiftMatrix_def, rDMDLift_apply]

/-- Left-multiplying `rDMDLiftMatrix R X Y` by `R` recovers `projectedDMD R X Y`. -/
theorem mul_rDMDLiftMatrix (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    R * rDMDLiftMatrix R X Y = projectedDMD R X Y := by
  rw [rDMDLiftMatrix_def, projectedDMD_def, Matrix.mul_assoc]

/-- The **one-step randomized DMD forecasting operator** `(Y * (R * X).pinv) *ᵥ (R *ᵥ z)`
mapping a current observable `z : N → 𝕜` to its lifted one-step forecast. -/
noncomputable def rDMDForecast (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z : N → 𝕜) : N → 𝕜 :=
  (Y * (R * X).pinv) *ᵥ (R *ᵥ z)

/-- Definitional formula for `rDMDForecast`. -/
theorem rDMDForecast_def (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    rDMDForecast R X Y = fun z ↦ (Y * (R * X).pinv) *ᵥ (R *ᵥ z) := by rfl

/-- Pointwise simplification of `rDMDForecast`. -/
@[simp, grind =]
theorem rDMDForecast_apply (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z : N → 𝕜) :
    rDMDForecast R X Y z = (Y * (R * X).pinv) *ᵥ (R *ᵥ z) := by rfl

/-- Expressing `rDMDForecast` in terms of `rDMDLift`. -/
theorem rDMDForecast_eq_rDMDLift (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z : N → 𝕜) :
    rDMDForecast R X Y z = rDMDLift R X Y (R *ᵥ z) := by
  rw [rDMDForecast_apply, rDMDLift_apply]

/-- Expressing `rDMDForecast` in terms of `rDMDLiftMatrix`. -/
theorem rDMDForecast_eq_rDMDLiftMatrix (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z : N → 𝕜) :
    rDMDForecast R X Y z = rDMDLiftMatrix R X Y *ᵥ (R *ᵥ z) := by
  rw [rDMDForecast_apply, rDMDLiftMatrix_def]

/-- The rDMD forecast of the zero vector is zero. -/
theorem rDMDForecast_zero (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    rDMDForecast R X Y 0 = 0 := by
  rw [rDMDForecast_apply, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Additivity of `rDMDForecast` in the observable vector `z`. -/
theorem rDMDForecast_add (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z₁ z₂ : N → 𝕜) :
    rDMDForecast R X Y (z₁ + z₂) = rDMDForecast R X Y z₁ + rDMDForecast R X Y z₂ := by
  rw [rDMDForecast_apply, rDMDForecast_apply, rDMDForecast_apply, Matrix.mulVec_add,
    Matrix.mulVec_add]

/-- Scalar homogeneity of `rDMDForecast` in the observable vector `z`. -/
theorem rDMDForecast_smul (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (c : 𝕜) (z : N → 𝕜) :
    rDMDForecast R X Y (c • z) = c • rDMDForecast R X Y z := by
  rw [rDMDForecast_apply, rDMDForecast_apply, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- The **naive lifted forecast** `(Y * X.pinv * R.pinv) *ᵥ (R *ᵥ z)` formed by composing the
exact DMD matrix with `R.pinv * R`. -/
noncomputable def rDMDNaiveLift (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z : N → 𝕜) : N → 𝕜 :=
  (Y * X.pinv * R.pinv) *ᵥ (R *ᵥ z)

/-- Definitional formula for `rDMDNaiveLift`. -/
theorem rDMDNaiveLift_def (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    rDMDNaiveLift R X Y = fun z ↦ (Y * X.pinv * R.pinv) *ᵥ (R *ᵥ z) := by rfl

/-- Pointwise simplification of `rDMDNaiveLift`. -/
@[simp, grind =]
theorem rDMDNaiveLift_apply (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z : N → 𝕜) :
    rDMDNaiveLift R X Y z = (Y * X.pinv * R.pinv) *ᵥ (R *ᵥ z) := by rfl

/-- Projecting the rDMD forecast via `R` agrees with applying `projectedDMD R X Y` to `R *ᵥ z`. -/
theorem proj_rDMDForecast_eq (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z : N → 𝕜) :
    R *ᵥ rDMDForecast R X Y z = projectedDMD R X Y *ᵥ (R *ᵥ z) := by
  rw [rDMDForecast_eq_rDMDLift, mulVec_rDMDLift_eq]

/-- Euclidean-space intertwining for `rDMDForecast`:
`R (rDMDForecast R X Y z) = (projectedDMD R X Y) (R z)`. -/
theorem toEuclideanLin_rDMDForecast_eq [DecidableEq L] [DecidableEq N]
    (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z : N → 𝕜) :
    R.toEuclideanLin (WithLp.toLp 2 (rDMDForecast R X Y z)) =
      (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z)) := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, proj_rDMDForecast_eq]

/-- **Matrix eigenpair lifting for randomized DMD**: if `ker (R * X) ≤ ker X` and
`range Y ≤ range X`, then any projected eigenmatrix equation
`projectedDMD R X Y * ΦL = ΦL * diagonal lam` lifts via `rDMDLiftMatrix R X Y * ΦL` to an
eigenmatrix equation for `exactDMD X Y`. -/
theorem algorithm1_liftMatrix_eigenpairs {r : Type*} [Fintype r] [DecidableEq r]
    {R : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    (hker : LinearMap.ker (R * X).mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin)
    {ΦL : Matrix L r 𝕜} {lam : r → 𝕜}
    (heig : projectedDMD R X Y * ΦL = ΦL * Matrix.diagonal lam) :
    exactDMD X Y * (rDMDLiftMatrix R X Y * ΦL) =
      (rDMDLiftMatrix R X Y * ΦL) * Matrix.diagonal lam := by
  calc exactDMD X Y * (rDMDLiftMatrix R X Y * ΦL)
      = (exactDMD X Y * (Y * (R * X).pinv)) * ΦL := by
          rw [rDMDLiftMatrix_def, ← Matrix.mul_assoc]
    _ = ((Y * (R * X).pinv) * projectedDMD R X Y) * ΦL := by
          rw [exactDMD_mul_lift_eq hker hrange]
    _ = rDMDLiftMatrix R X Y * (projectedDMD R X Y * ΦL) := by
          rw [rDMDLiftMatrix_def, Matrix.mul_assoc]
    _ = (rDMDLiftMatrix R X Y * ΦL) * Matrix.diagonal lam := by
          rw [heig, ← Matrix.mul_assoc]

end LiftingAndForecasting

/-! ### 2. Deterministic Subspace-Embedding Error Bounds -/

section DeterministicErrorBound

/-- Every rDMD forecast vector lies in the column space of `Y`. -/
theorem rDMDForecast_mem_range_Y {𝕜 L N M : Type*} [RCLike 𝕜]
    [Fintype L] [Fintype N] [Fintype M] [DecidableEq M]
    (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z : N → 𝕜) :
    WithLp.toLp 2 (rDMDForecast R X Y z) ∈ LinearMap.range Y.toEuclideanLin := by
  refine ⟨WithLp.toLp 2 ((R * X).pinv *ᵥ (R *ᵥ z)), ?_⟩
  apply WithLp.ofLp_injective 2
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    rDMDForecast_apply, Matrix.mulVec_mulVec]

/-- The forecasting residual `z' - rDMDForecast R X Y z` lies in
`range Y ⊔ span {z'}`. -/
theorem sub_rDMDForecast_mem_range_sup_span {𝕜 L N M : Type*} [RCLike 𝕜]
    [Fintype L] [Fintype N] [Fintype M] [DecidableEq M]
    (R : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (z' z : N → 𝕜) :
    WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z) ∈
      LinearMap.range Y.toEuclideanLin ⊔ Submodule.span 𝕜 {WithLp.toLp 2 z'} :=
  Submodule.sub_mem _
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    (Submodule.mem_sup_left (rDMDForecast_mem_range_Y R X Y z))

/-- The dimension of `range Y ⊔ span {z'}` is at most `Y.rank + 1`. -/
theorem finrank_range_sup_span_le {𝕜 N M : Type*} [RCLike 𝕜]
    [Finite N] [Fintype M] [DecidableEq M]
    (Y : Matrix N M 𝕜) (z' : N → 𝕜) :
    Module.finrank 𝕜
        ↥(LinearMap.range Y.toEuclideanLin ⊔ Submodule.span 𝕜 {WithLp.toLp 2 z'}) ≤
      Y.rank + 1 := by
  have := Fintype.ofFinite N
  have hsup := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range Y.toEuclideanLin) (Submodule.span 𝕜 {WithLp.toLp 2 z'})
  have hY : Module.finrank 𝕜 ↥(LinearMap.range Y.toEuclideanLin) = Y.rank :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin Y).symm
  have hz' : Module.finrank 𝕜 ↥(Submodule.span 𝕜 {WithLp.toLp 2 z'}) ≤ 1 := by
    simpa using finrank_span_le_card (R := 𝕜) ({WithLp.toLp 2 z'} : Set (EuclideanSpace 𝕜 N))
  exact hsup.trans (by rw [hY]; exact Nat.add_le_add_left hz' _)

/-- **Deterministic norm-subspace-embedding rDMD forecasting error bound**: if `W` contains both
`range Y.toEuclideanLin` and `z'`, and `R.IsNormSubspaceEmbedding W ε`, then for every `z`,
`‖z' - rDMDForecast R X Y z‖ ≤ ‖R z' - projectedDMD R X Y (R z)‖ / (1 - ε)`. -/
theorem rDMDForecast_error_bound_of_isNormSubspaceEmbedding {𝕜 L N M : Type*} [RCLike 𝕜]
    [Fintype L] [Fintype N] [Fintype M] [DecidableEq L] [DecidableEq N] [DecidableEq M]
    {R : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 N)} {ε : ℝ}
    (hR : R.IsNormSubspaceEmbedding W ε) (hY : LinearMap.range Y.toEuclideanLin ≤ W)
    {z' : N → 𝕜} (hz' : WithLp.toLp 2 z' ∈ W) (z : N → 𝕜) :
    ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
      ‖R.toEuclideanLin (WithLp.toLp 2 z') -
          (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
        (1 - ε) := by
  have hmem : WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z) ∈ W :=
    W.sub_mem hz' (hY (rDMDForecast_mem_range_Y R X Y z))
  have hle := hR.le_norm hmem
  rw [map_sub, toEuclideanLin_rDMDForecast_eq] at hle
  exact (le_div_iff₀' hR.one_sub_pos).mpr hle

/-- **Deterministic subspace-embedding rDMD forecasting error bounds**: under
`R.IsSubspaceEmbedding W ε`, both the sharp `√(1 - ε)` bound and the `(1 - ε)` bound hold for the
one-step forecasting error. -/
theorem rDMDForecast_error_bound_of_isSubspaceEmbedding {𝕜 L N M : Type*} [RCLike 𝕜]
    [Fintype L] [Fintype N] [Fintype M] [DecidableEq L] [DecidableEq N] [DecidableEq M]
    {R : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 N)} {ε : ℝ}
    (hR : R.IsSubspaceEmbedding W ε) (hY : LinearMap.range Y.toEuclideanLin ≤ W)
    {z' : N → 𝕜} (hz' : WithLp.toLp 2 z' ∈ W) (z : N → 𝕜) :
    ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
        ‖R.toEuclideanLin (WithLp.toLp 2 z') -
            (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
          Real.sqrt (1 - ε) ∧
      ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
        ‖R.toEuclideanLin (WithLp.toLp 2 z') -
            (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
          (1 - ε) := by
  have hmem : WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z) ∈ W :=
    W.sub_mem hz' (hY (rDMDForecast_mem_range_Y R X Y z))
  have hsqrt := hR.sqrt_mul_norm_le hmem
  rw [map_sub, toEuclideanLin_rDMDForecast_eq] at hsqrt
  exact ⟨(le_div_iff₀' (Real.sqrt_pos.mpr hR.one_sub_pos)).mpr hsqrt,
    rDMDForecast_error_bound_of_isNormSubspaceEmbedding hR.to_isNormSubspaceEmbedding hY hz' z⟩

end DeterministicErrorBound

/-! ### 3. Probabilistic OSE, Gaussian Error Bounds, and Combined Guarantee -/

section ProbabilisticErrorBound

/-- **Oblivious subspace embedding rDMD forecasting error bound**: for any `(s, ε, δ)`-oblivious
subspace embedding measure `μ` with `finrank (range Y ⊔ span {z'}) ≤ s ≤ N`, the uniform
one-step rDMD forecasting error bound holds with `μ`-probability at least `1 - δ`. -/
theorem rDMDForecast_error_bound_of_isObliviousSubspaceEmbedding {L N M s : ℕ}
    {μ : Measure (Matrix (Fin L) (Fin N) ℝ)} {ε δ : ℝ}
    (hμ : Matrix.IsObliviousSubspaceEmbedding μ s ε δ)
    (X Y : Matrix (Fin N) (Fin M) ℝ) (z' : Fin N → ℝ)
    (hW : Module.finrank ℝ
        ↥(LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'}) ≤
      s)
    (hsN : s ≤ N) :
    1 - δ ≤ μ.real {R : Matrix (Fin L) (Fin N) ℝ |
      ∀ z : Fin N → ℝ,
        ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
          ‖R.toEuclideanLin (WithLp.toLp 2 z') -
              (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
            (1 - ε)} := by
  have := hμ.isProbabilityMeasure
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'}
  have hμW := hμ.mono_rank hW hsN
  have hprob := hμW.prob_subspace_ge (W := W) rfl
  refine hprob.trans (MeasureTheory.measureReal_mono fun R hR z ↦ ?_)
  exact rDMDForecast_error_bound_of_isNormSubspaceEmbedding hR le_sup_left
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) z

/-- **Gaussian rDMD forecasting error bound**: under `Matrix.scaledGaussianMatrixMeasure L N`,
for `1 ≤ s`, `finrank (range Y ⊔ span {z'}) ≤ s ≤ N`, `0 < ε < 1`, `0 < δ < 1 / 10`, and
`96 * ε⁻¹ ^ 2 * s * log (s / δ) ≤ L`, the uniform one-step forecasting error bound holds with
probability at least `1 - δ`. -/
theorem gaussian_rDMDForecast_error_bound {L N M s : ℕ} (hs : 1 ≤ s)
    (X Y : Matrix (Fin N) (Fin M) ℝ) (z' : Fin N → ℝ)
    (hW : Module.finrank ℝ
        ↥(LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'}) ≤
      s)
    (hsN : s ≤ N) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hL : 96 * ε⁻¹ ^ 2 * (s : ℝ) * Real.log ((s : ℝ) / δ) ≤ (L : ℝ)) :
    1 - δ ≤ (Matrix.scaledGaussianMatrixMeasure L N).real {R : Matrix (Fin L) (Fin N) ℝ |
      ∀ z : Fin N → ℝ,
        ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
          ‖R.toEuclideanLin (WithLp.toLp 2 z') -
              (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
            (1 - ε)} :=
  rDMDForecast_error_bound_of_isObliviousSubspaceEmbedding
    (Matrix.isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure hs hε0 hε1 hδ0 hδ1 hL)
    X Y z' hW hsN

/-- **Gaussian rDMD forecasting error bound with inverse-square failure probability**: taking
`δ = 1 / M ^ 2` for `4 ≤ M`, the uniform one-step forecasting error bound holds with probability at
least `1 - 1 / M ^ 2`. -/
theorem gaussian_rDMDForecast_error_bound_sq {L N M s : ℕ} (hs : 1 ≤ s) (hM : 4 ≤ M)
    (X Y : Matrix (Fin N) (Fin M) ℝ) (z' : Fin N → ℝ)
    (hW : Module.finrank ℝ
        ↥(LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'}) ≤
      s)
    (hsN : s ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : 96 * ε⁻¹ ^ 2 * (s : ℝ) * Real.log ((s : ℝ) * (M : ℝ) ^ 2) ≤ (L : ℝ)) :
    1 - 1 / (M : ℝ) ^ 2 ≤
      (Matrix.scaledGaussianMatrixMeasure L N).real {R : Matrix (Fin L) (Fin N) ℝ |
        ∀ z : Fin N → ℝ,
          ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
            ‖R.toEuclideanLin (WithLp.toLp 2 z') -
                (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
              (1 - ε)} := by
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hδ0 : (0 : ℝ) < 1 / (M : ℝ) ^ 2 := by positivity
  have hδ1 : 1 / (M : ℝ) ^ 2 < 1 / 10 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hL' : 96 * ε⁻¹ ^ 2 * (s : ℝ) * Real.log ((s : ℝ) / (1 / (M : ℝ) ^ 2)) ≤ (L : ℝ) := by
    simpa [div_eq_mul_inv] using hL
  exact gaussian_rDMDForecast_error_bound hs X Y z' hW hsN hε0 hε1 hδ0 hδ1 hL'

/-- **Combined Gaussian randomized DMD guarantee**: under `X.rank ≤ L`,
`range Y.mulVecLin ≤ range X.mulVecLin`, `1 ≤ s`, `finrank (range Y ⊔ span {z'}) ≤ s ≤ N`,
`0 < ε < 1`, `0 < δ < 1 / 10`, and `96 * ε⁻¹ ^ 2 * s * log (s / δ) ≤ L`, with
`Matrix.scaledGaussianMatrixMeasure L N`-probability at least `1 - δ`, BOTH bidirectional nonzero
eigenpair correspondence (with `rDMDLiftMatrix` lifting) AND the uniform `rDMDForecast` error bound
hold simultaneously. -/
theorem algorithm1_gaussian_rDMD_guarantee {L N M s : ℕ} (hs : 1 ≤ s)
    (X Y : Matrix (Fin N) (Fin M) ℝ) (hX : X.rank ≤ L)
    (hY : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin)
    (z' : Fin N → ℝ)
    (hW : Module.finrank ℝ
        ↥(LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'}) ≤
      s)
    (hsN : s ≤ N) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hL : 96 * ε⁻¹ ^ 2 * (s : ℝ) * Real.log ((s : ℝ) / δ) ≤ (L : ℝ)) :
    1 - δ ≤ (Matrix.scaledGaussianMatrixMeasure L N).real {R : Matrix (Fin L) (Fin N) ℝ |
      (R * X).pinv * (R * Y) = X.pinv * Y ∧
      (∀ lam : ℝ, lam ≠ 0 →
        ((∃ φL : Fin L → ℝ, φL ≠ 0 ∧ projectedDMD R X Y *ᵥ φL = lam • φL) ↔
          (∃ φ : Fin N → ℝ, φ ≠ 0 ∧ exactDMD X Y *ᵥ φ = lam • φ))) ∧
      (∀ (lam : ℝ) (φL : Fin L → ℝ), lam ≠ 0 → φL ≠ 0 →
        projectedDMD R X Y *ᵥ φL = lam • φL →
        rDMDLiftMatrix R X Y *ᵥ φL ≠ 0 ∧
          exactDMD X Y *ᵥ (rDMDLiftMatrix R X Y *ᵥ φL) = lam • (rDMDLiftMatrix R X Y *ᵥ φL) ∧
          R *ᵥ (rDMDLiftMatrix R X Y *ᵥ φL) = lam • φL) ∧
      (∀ (lam : ℝ) (φ : Fin N → ℝ), lam ≠ 0 → φ ≠ 0 →
        exactDMD X Y *ᵥ φ = lam • φ →
        R *ᵥ φ ≠ 0 ∧
          projectedDMD R X Y *ᵥ (R *ᵥ φ) = lam • (R *ᵥ φ) ∧
          rDMDLiftMatrix R X Y *ᵥ (R *ᵥ φ) = lam • φ) ∧
      (∀ z : Fin N → ℝ,
        ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
          ‖R.toEuclideanLin (WithLp.toLp 2 z') -
              (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
            (1 - ε))} := by
  classical
  let μ := Matrix.scaledGaussianMatrixMeasure L N
  have hE := gaussian_rDMDForecast_error_bound hs X Y z' hW hsN hε0 hε1 hδ0 hδ1 hL
  have hAc := MeasureTheory.ae_iff.mp (ae_rDMD_eigenpair_correspondence X Y hX hY)
  set E := {R : Matrix (Fin L) (Fin N) ℝ |
    ∀ z : Fin N → ℝ,
      ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
        ‖R.toEuclideanLin (WithLp.toLp 2 z') -
            (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
          (1 - ε)}
  set A := {R : Matrix (Fin L) (Fin N) ℝ |
    (R * X).pinv * (R * Y) = X.pinv * Y ∧
    (∀ lam : ℝ, lam ≠ 0 →
      ((∃ φL : Fin L → ℝ, φL ≠ 0 ∧ projectedDMD R X Y *ᵥ φL = lam • φL) ↔
        (∃ φ : Fin N → ℝ, φ ≠ 0 ∧ exactDMD X Y *ᵥ φ = lam • φ))) ∧
    (∀ (lam : ℝ) (φL : Fin L → ℝ), lam ≠ 0 → φL ≠ 0 →
      projectedDMD R X Y *ᵥ φL = lam • φL →
      rDMDLift R X Y φL ≠ 0 ∧
        exactDMD X Y *ᵥ rDMDLift R X Y φL = lam • rDMDLift R X Y φL ∧
        R *ᵥ rDMDLift R X Y φL = lam • φL) ∧
    (∀ (lam : ℝ) (φ : Fin N → ℝ), lam ≠ 0 → φ ≠ 0 →
      exactDMD X Y *ᵥ φ = lam • φ →
      R *ᵥ φ ≠ 0 ∧
        projectedDMD R X Y *ᵥ (R *ᵥ φ) = lam • (R *ᵥ φ) ∧
        rDMDLift R X Y (R *ᵥ φ) = lam • φ)}
  set S := {R : Matrix (Fin L) (Fin N) ℝ |
    (R * X).pinv * (R * Y) = X.pinv * Y ∧
    (∀ lam : ℝ, lam ≠ 0 →
      ((∃ φL : Fin L → ℝ, φL ≠ 0 ∧ projectedDMD R X Y *ᵥ φL = lam • φL) ↔
        (∃ φ : Fin N → ℝ, φ ≠ 0 ∧ exactDMD X Y *ᵥ φ = lam • φ))) ∧
    (∀ (lam : ℝ) (φL : Fin L → ℝ), lam ≠ 0 → φL ≠ 0 →
      projectedDMD R X Y *ᵥ φL = lam • φL →
      rDMDLiftMatrix R X Y *ᵥ φL ≠ 0 ∧
        exactDMD X Y *ᵥ (rDMDLiftMatrix R X Y *ᵥ φL) = lam • (rDMDLiftMatrix R X Y *ᵥ φL) ∧
        R *ᵥ (rDMDLiftMatrix R X Y *ᵥ φL) = lam • φL) ∧
    (∀ (lam : ℝ) (φ : Fin N → ℝ), lam ≠ 0 → φ ≠ 0 →
      exactDMD X Y *ᵥ φ = lam • φ →
      R *ᵥ φ ≠ 0 ∧
        projectedDMD R X Y *ᵥ (R *ᵥ φ) = lam • (R *ᵥ φ) ∧
        rDMDLiftMatrix R X Y *ᵥ (R *ᵥ φ) = lam • φ) ∧
    (∀ z : Fin N → ℝ,
      ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
        ‖R.toEuclideanLin (WithLp.toLp 2 z') -
            (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
          (1 - ε))}
  have hsub : E ∩ A ⊆ S := by
    rintro R ⟨hER, hRpinv, hRiff, hRlift, hRproj⟩
    refine ⟨hRpinv, hRiff, fun lam φL hlam hφL heig ↦ ?_, fun lam φ hlam hφ heig ↦ ?_, hER⟩
    · rw [rDMDLiftMatrix_mulVec]
      exact hRlift lam φL hlam hφL heig
    · rw [rDMDLiftMatrix_mulVec]
      exact hRproj lam φ hlam hφ heig
  have hAc_eq : μ Aᶜ = 0 := by
    simpa [A, Set.compl_def] using hAc
  have hdiff_null : μ (E \ A) = 0 :=
    MeasureTheory.measure_mono_null (fun _ h ↦ h.2) hAc_eq
  have hE_le : μ E ≤ μ (E ∩ A) := by
    calc μ E ≤ μ ((E ∩ A) ∪ (E \ A)) :=
          MeasureTheory.measure_mono (fun R hR ↦ by
            by_cases hRA : R ∈ A
            · exact Or.inl ⟨hR, hRA⟩
            · exact Or.inr ⟨hR, hRA⟩)
      _ ≤ μ (E ∩ A) + μ (E \ A) := MeasureTheory.measure_union_le _ _
      _ = μ (E ∩ A) := by rw [hdiff_null, add_zero]
  have hμ_le : μ E ≤ μ S := hE_le.trans (MeasureTheory.measure_mono hsub)
  refine hE.trans ?_
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ S) hμ_le

end ProbabilisticErrorBound

/-! ### 4. Errata Counterexamples -/

section ErrataCounterexamples

/-- **Counterexample to the naive lifting formula `rDMDNaiveLift` in the forecasting bound**:
for every `L ≥ 1` and every `0 < ε < 1`, there exist `R : Matrix (Fin L) (Fin (L + 1)) ℝ` of full
row rank `L`, rank-1 snapshot matrices `X, Y`, and vectors `z, z'` such that `R` is an
`ε`-norm subspace embedding on `range Y ⊔ span {z'}` and `rDMDForecast R X Y z = z'`, yet
`rDMDNaiveLift R X Y z ≠ z'` and `rDMDNaiveLift` violates the forecasting error bound. -/
theorem erratum_rDMDNaiveLift_bound_fails {L : ℕ} (hL : 1 ≤ L) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let R : Matrix (Fin L) (Fin (L + 1)) ℝ := Matrix.of fun i j ↦
      if (j : ℕ) < L then (if (i : ℕ) = (j : ℕ) then 1 else 0)
      else (if (i : ℕ) = 0 then 1 else 0)
    let X : Matrix (Fin (L + 1)) (Fin 1) ℝ :=
      Matrix.of fun j _ ↦ if (j : ℕ) = 0 then 1 else 0
    let Y : Matrix (Fin (L + 1)) (Fin 1) ℝ := (2 : ℝ) • X
    let z : Fin (L + 1) → ℝ := fun j ↦ if (j : ℕ) = 0 then 1 else 0
    let z' : Fin (L + 1) → ℝ := (2 : ℝ) • z
    R.rank = L ∧
      R.IsNormSubspaceEmbedding
        (LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'}) ε ∧
      rDMDForecast R X Y z = z' ∧
      rDMDNaiveLift R X Y z ≠ z' ∧
      ‖R.toEuclideanLin (WithLp.toLp 2 z') -
          (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
          (1 - ε) <
        ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDNaiveLift R X Y z)‖ := by
  intro R X Y z z'
  let i₀ : Fin L := ⟨0, hL⟩
  have hR_castSucc (i k : Fin L) : R i k.castSucc = if i = k then 1 else 0 := by
    simp [R, k.isLt, Fin.ext_iff]
  have hR_last (i : Fin L) : R i (Fin.last L) = if i = i₀ then 1 else 0 := by
    simp [R, i₀, Fin.ext_iff]
  have hR_vecMul : Function.Injective R.vecMul := by
    intro w₁ w₂ hw; ext i
    have hi : (w₁ ᵥ* R) i.castSucc = (w₂ ᵥ* R) i.castSucc := congrFun hw i.castSucc
    have hsum (w : Fin L → ℝ) : (w ᵥ* R) i.castSucc = w i := by
      simp only [Matrix.vecMul, dotProduct, hR_castSucc]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
    rwa [hsum w₁, hsum w₂] at hi
  have hR_rank : R.rank = L := by
    simpa [Fintype.card_fin] using (Matrix.rank_eq_card_iff_vecMul_injective R).mpr hR_vecMul
  have hRRT : R * Rᵀ = Matrix.diagonal fun i : Fin L ↦ if i = i₀ then (2 : ℝ) else 1 := by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hleft : (∑ j : Fin L, R a j.castSucc * Rᵀ j.castSucc b) =
        if a = b then (1 : ℝ) else 0 := by
      simp only [Matrix.transpose_apply, hR_castSucc]
      rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
      by_cases hab : a = b <;> simp [hab, eq_comm]
    have hright : R a (Fin.last L) * Rᵀ (Fin.last L) b =
        if a = i₀ ∧ b = i₀ then (1 : ℝ) else 0 := by
      simp only [Matrix.transpose_apply, hR_last]
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀ <;> simp [ha, hb]
    rw [hleft, hright, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = i₀ <;> simp [ha]; norm_num
    · simp [hab, show ¬ (a = i₀ ∧ b = i₀) from fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)]
  have hRRT_inv :
      (R * Rᵀ)⁻¹ = Matrix.diagonal fun i : Fin L ↦ if i = i₀ then (2⁻¹ : ℝ) else 1 := by
    refine Matrix.inv_eq_right_inv ?_; rw [hRRT, Matrix.diagonal_mul_diagonal]; ext a b
    by_cases hab : a = b
    · subst hab; by_cases ha : a = i₀ <;> simp [ha]
    · simp [hab]
  have hR_pinv : R.pinv = Rᵀ * (R * Rᵀ)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hR_vecMul
  have hR0 (i : Fin L) : R i 0 = if i = i₀ then 1 else 0 := by
    simpa [i₀] using hR_castSucc i i₀
  have hRz : R *ᵥ z = fun i : Fin L ↦ if i = i₀ then (1 : ℝ) else 0 := by
    ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (L + 1))
      (fun j _ hj ↦ by simp [z, hj]) (by simp), hR0 i]; simp [z]
  have hRpinv_Rz : R.pinv *ᵥ (R *ᵥ z) =
      Rᵀ *ᵥ (fun i : Fin L ↦ if i = i₀ then (2⁻¹ : ℝ) else 0) := by
    rw [hR_pinv, ← Matrix.mulVec_mulVec, hRRT_inv, hRz]
    congr 1; ext i; rw [Matrix.mulVec_diagonal]; by_cases hi : i = i₀ <;> simp [hi]
  have hX_inj : Function.Injective X.mulVec := by
    intro v₁ v₂ hv; ext k; fin_cases k; simpa [X, Matrix.mulVec, dotProduct] using congrFun hv 0
  have hXTX : Xᵀ * X = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b; rw [Matrix.mul_apply, Finset.sum_eq_single
      (0 : Fin (L + 1)) (fun j _ hj ↦ by simp [X, hj]) (by simp)]; simp [X]
  have hX_pinv : X.pinv = Xᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hX_inj, Matrix.conjTranspose_eq_transpose_of_trivial,
      hXTX, inv_one, Matrix.one_mul]
  have hXT_Rpinv_Rz : Xᵀ *ᵥ (R.pinv *ᵥ (R *ᵥ z)) = ![(2⁻¹ : ℝ)] := by
    ext k; fin_cases k; rw [hRpinv_Rz, Matrix.mulVec, dotProduct, Finset.sum_eq_single
      (0 : Fin (L + 1)) (fun j _ hj ↦ by simp [X, hj]) (by simp)]
    have hR00 : (Rᵀ *ᵥ fun i : Fin L ↦ if i = i₀ then (2⁻¹ : ℝ) else 0) 0 = 2⁻¹ := by
      rw [Matrix.mulVec, dotProduct,
        Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]; simp [hR0 i₀]
    simp [X, hR00]
  have hNaive : rDMDNaiveLift R X Y z = z := by
    rw [rDMDNaiveLift_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hX_pinv,
      ← Matrix.mulVec_mulVec, hXT_Rpinv_Rz]
    ext j; simp [Y, X, z, Matrix.mulVec, dotProduct]
  have hNaive_ne : rDMDNaiveLift R X Y z ≠ z' := by
    rw [hNaive]; intro h; have h0 := congrFun h 0; simp [z', z] at h0
  have hRX_eq : R * X = Matrix.of fun i _ ↦ if i = i₀ then (1 : ℝ) else 0 := by
    ext i k; fin_cases k; rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (L + 1))
      (fun j _ hj ↦ by simp [X, hj]) (by simp)]; simp [X, hR0 i]
  have hRX_inj : Function.Injective (R * X).mulVec := by
    intro v₁ v₂ hv; ext k; fin_cases k; simpa [hRX_eq, Matrix.mulVec, dotProduct] using
      congrFun hv i₀
  have hRXTRX : (R * X)ᵀ * (R * X) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b; rw [Matrix.mul_apply, hRX_eq,
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]; simp
  have hRX_pinv : (R * X).pinv = (R * X)ᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hRX_inj, Matrix.conjTranspose_eq_transpose_of_trivial,
      hRXTRX, inv_one, Matrix.one_mul]
  have hRXpinv_Rz : (R * X).pinv *ᵥ (R *ᵥ z) = ![1] := by
    rw [hRX_pinv, hRX_eq, hRz]; ext k; fin_cases k; rw [Matrix.mulVec, dotProduct,
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]; simp
  have hForecast : rDMDForecast R X Y z = z' := by
    rw [rDMDForecast_apply, ← Matrix.mulVec_mulVec, hRXpinv_Rz]
    ext j; simp [Y, X, z', z, Matrix.mulVec, dotProduct]
  have hz_norm : ‖WithLp.toLp 2 z‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow, Finset.sum_eq_single (0 : Fin (L + 1))
      (fun j _ hj ↦ by simp [z, hj]) (by simp)]; simp [z]
  have hRz_norm : ‖R.toEuclideanLin (WithLp.toLp 2 z)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    have hval : (R.toEuclideanLin (WithLp.toLp 2 z)).ofLp = R *ᵥ z := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [hval, hRz, Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]; simp
  have hOSE : R.IsNormSubspaceEmbedding
      (LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'}) ε := by
    have hW_le : LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'} ≤
        Submodule.span ℝ {WithLp.toLp 2 z} := by
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨v, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨2 * v.ofLp 0, ?_⟩
        apply WithLp.ofLp_injective 2; ext j
        simp [Y, X, z, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      · rintro _ rfl; exact Submodule.mem_span_singleton.mpr ⟨2, WithLp.toLp_smul 2 2 z⟩
    refine ⟨hε0.le, hε1, fun y hy ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hW_le hy)
    rw [map_smul, norm_smul, norm_smul, hRz_norm, hz_norm, mul_one]
    exact ⟨by nlinarith [norm_nonneg c], by nlinarith [norm_nonneg c]⟩
  have hdiff0 : R.toEuclideanLin (WithLp.toLp 2 z') -
      (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z)) = 0 := by
    rw [← toEuclideanLin_rDMDForecast_eq, hForecast, sub_self]
  have hNaive_err : ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDNaiveLift R X Y z)‖ = 1 := by
    rw [hNaive, ← WithLp.toLp_sub]
    have hsub : z' - z = z := by ext j; by_cases hj : j = 0 <;> simp [z', z, hj]; norm_num
    rw [hsub, hz_norm]
  refine ⟨hR_rank, hOSE, hForecast, hNaive_ne, ?_⟩
  rw [hdiff0, norm_zero, zero_div, hNaive_err]; exact zero_lt_one

/-- **Counterexample showing finite point-set JL isometry is insufficient for the rDMD
forecasting error bound**: when `R = !![1, 0]` is an exact isometry on the columns of `X` and `Y`
but `z'` has a component in `ker R`, the projected residual vanishes while the ambient forecasting
error equals `1`. -/
theorem erratum_jl_pointset_insufficient :
    let R : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 0]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 2; 0, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 2; 0, 0]
    let z : Fin 2 → ℝ := ![1, 0]
    let z' : Fin 2 → ℝ := ![1, 1]
    (∀ i j : Fin 2,
      ‖WithLp.toLp 2 (R *ᵥ (X.col i - X.col j))‖ = ‖WithLp.toLp 2 (X.col i - X.col j)‖) ∧
    (∀ i j : Fin 2,
      ‖WithLp.toLp 2 (R *ᵥ (Y.col i - Y.col j))‖ = ‖WithLp.toLp 2 (Y.col i - Y.col j)‖) ∧
    R.toEuclideanLin (WithLp.toLp 2 z') -
      (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z)) = 0 ∧
    ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ = 1 := by
  intro R X Y z z'
  have hRX : R * X = !![(1 : ℝ), 2] := by
    ext i j; fin_cases i; fin_cases j <;> simp [R, X, Matrix.mul_apply, Fin.sum_univ_two]
  have hRX_pinv : (R * X).pinv = !![(5⁻¹ : ℝ); 2 * 5⁻¹] := by
    rw [hRX, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have hAG : !![(1 : ℝ), 2] * !![(5⁻¹ : ℝ); 2 * 5⁻¹] = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hGA : !![(5⁻¹ : ℝ); 2 * 5⁻¹] * !![(1 : ℝ), 2] =
        !![(5⁻¹ : ℝ), 2 * 5⁻¹; 2 * 5⁻¹, 4 * 5⁻¹] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
    refine ⟨by rw [hAG, Matrix.one_mul], by rw [Matrix.mul_assoc, hAG, Matrix.mul_one],
      hAG.symm ▸ Matrix.isHermitian_one, ?_⟩
    rw [hGA]
    exact Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hForecast : rDMDForecast R X Y z = ![1, 0] := by
    rw [rDMDForecast_apply, hRX_pinv]
    ext i
    fin_cases i
    · simp [R, Y, z, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [R, Y, z, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  have hcol_iso : ∀ i j : Fin 2,
      ‖WithLp.toLp 2 (R *ᵥ (X.col i - X.col j))‖ = ‖WithLp.toLp 2 (X.col i - X.col j)‖ := by
    intro i j
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;>
      simp [R, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hproj_diff : R.toEuclideanLin (WithLp.toLp 2 z') -
      (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z)) = 0 := by
    rw [← toEuclideanLin_rDMDForecast_eq, hForecast, ← map_sub]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i
    simp [R, z', Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hambient : ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ = 1 := by
    rw [hForecast, ← WithLp.toLp_sub]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simp [z', Fin.sum_univ_two]
  exact ⟨hcol_iso, hcol_iso, hproj_diff, hambient⟩

end ErrataCounterexamples

/-! ### 5. Intended-Domain Joint Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

/-- **Joint intended-domain witness for deterministic rDMD**: constructs an explicit non-coordinate
projection `P : Matrix (Fin 3) (Fin 4) ℝ`, orthonormal non-coordinate modes
`Φ : Matrix (Fin 4) (Fin 2) ℝ`, and Vandermonde snapshots `X = Φ * T`, `Y = Φ * diag ![2, 3] * T`
(`0 < r ≤ L < N` with `r = 2, L = 3, N = 4, M = 2`) jointly realizing rank and kernel
preservation, `(P * X).pinv * (P * Y) = X.pinv * Y`, bidirectional nonzero eigenpair lifting,
subspace embedding with `ε = 1 / 5`, and the uniform forecasting error bound on `range Φ`. -/
theorem exists_intended_domain_rDMD_witness :
    let P : Matrix (Fin 3) (Fin 4) ℝ :=
      !![(3 / 5 : ℝ), 0, 4 / 5, 0; 0, 3 / 5, 0, 4 / 5; 4 / 5, 0, -3 / 5, 1 / 2]
    let Φ : Matrix (Fin 4) (Fin 2) ℝ :=
      !![(3 / 5 : ℝ), 0; 0, 3 / 5; 4 / 5, 0; 0, 4 / 5]
    let T : Matrix (Fin 2) (Fin 2) ℝ := vandermondeRect 2 2 ![(2 : ℝ), 3]
    let X : Matrix (Fin 4) (Fin 2) ℝ := Φ * T
    let Y : Matrix (Fin 4) (Fin 2) ℝ := Φ * Matrix.diagonal ![(2 : ℝ), 3] * T
    P.rank = 3 ∧ X.rank = 2 ∧ (P * X).rank = 2 ∧
      LinearMap.ker (P * X).mulVecLin = LinearMap.ker X.mulVecLin ∧
      LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin ∧
      (P * X).pinv * (P * Y) = X.pinv * Y ∧
      (∀ k : Fin 2,
        (P * Φ).col k ≠ 0 ∧
        projectedDMD P X Y *ᵥ (P * Φ).col k = (![(2 : ℝ), 3] k) • (P * Φ).col k ∧
        rDMDLift P X Y ((P * Φ).col k) ≠ 0 ∧
        exactDMD X Y *ᵥ rDMDLift P X Y ((P * Φ).col k) =
          (![(2 : ℝ), 3] k) • rDMDLift P X Y ((P * Φ).col k) ∧
        rDMDLift P X Y ((P * Φ).col k) = (![(2 : ℝ), 3] k) • Φ.col k) ∧
      P.IsSubspaceEmbedding (LinearMap.range Φ.toEuclideanLin) (1 / 5) ∧
      P.IsNormSubspaceEmbedding (LinearMap.range Φ.toEuclideanLin) (1 / 5) ∧
      (∀ z' : Fin 4 → ℝ, WithLp.toLp 2 z' ∈ LinearMap.range Φ.toEuclideanLin →
        ∀ z : Fin 4 → ℝ,
          ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast P X Y z)‖ ≤
            ‖P.toEuclideanLin (WithLp.toLp 2 z') -
                (projectedDMD P X Y).toEuclideanLin (P.toEuclideanLin (WithLp.toLp 2 z))‖ /
              (1 - 1 / 5)) := by
  intro P Φ T X Y
  have hP_rank : P.rank = 3 := by
    refine le_antisymm (by simpa [Fintype.card_fin] using P.rank_le_card_height) ?_
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Function.Embedding.refl (Fin 3), Fin.castLEEmb (by decide : 3 ≤ 4), ?_⟩
    rw [Matrix.det_fin_three]; simp [P]; norm_num
  have hΦ_ortho : Φᵀ * Φ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hΦ_rank : Φ.rank = 2 := by
    have hunit : IsUnit (Φᴴ * Φ) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hΦ_ortho]; exact isUnit_one
    simpa [Fintype.card_fin] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card Φ).mp hunit
  have hlam_inj : Function.Injective (![(2 : ℝ), 3] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hT_unit : IsUnit T := isUnit_vandermondeRect_of_injective hlam_inj
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  have hT_rank : T.rank = 2 := rank_vandermondeRect_of_injective le_rfl hlam_inj
  have hX_rank : X.rank = 2 := by
    rw [show X = Φ * T from rfl, Matrix.rank_mul_eq_left_of_isUnit_det T Φ hT_det, hΦ_rank]
  have hPΦ_eq : P * Φ = !![(1 : ℝ), 0; 0, 1; 0, 2 / 5] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Φ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hPΦ_gram : (P * Φ)ᵀ * (P * Φ) = Matrix.diagonal ![1, 29 / 25] := by
    rw [hPΦ_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hPΦ_rank : (P * Φ).rank = 2 := by
    have hdet : ((P * Φ)ᴴ * (P * Φ)).det ≠ 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPΦ_gram, Matrix.det_diagonal,
        Fin.prod_univ_two]
      norm_num
    have hunit : IsUnit ((P * Φ)ᴴ * (P * Φ)) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
    simpa [Fintype.card_fin] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (P * Φ)).mp hunit
  have hPX_rank : (P * X).rank = 2 := by
    rw [show P * X = (P * Φ) * T from (Matrix.mul_assoc P Φ T).symm,
      Matrix.rank_mul_eq_left_of_isUnit_det T (P * Φ) hT_det, hPΦ_rank]
  have hX_inj : Function.Injective X.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective X).mp (by simpa [Fintype.card_fin] using hX_rank)
  have hPX_inj : Function.Injective (P * X).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (P * X)).mp
      (by simpa [Fintype.card_fin] using hPX_rank)
  have hker : LinearMap.ker (P * X).mulVecLin = LinearMap.ker X.mulVecLin := by
    rw [LinearMap.ker_eq_bot_of_injective hPX_inj, LinearMap.ker_eq_bot_of_injective hX_inj]
  have hYX_mul : Y = X * (T⁻¹ * Matrix.diagonal ![(2 : ℝ), 3] * T) := by
    calc Y = Φ * Matrix.diagonal ![(2 : ℝ), 3] * T := rfl
      _ = Φ * (T * T⁻¹) * Matrix.diagonal ![(2 : ℝ), 3] * T := by
          rw [Matrix.mul_nonsing_inv T hT_det, Matrix.mul_one]
      _ = (Φ * T) * (T⁻¹ * Matrix.diagonal ![(2 : ℝ), 3] * T) := by
          simp only [Matrix.mul_assoc]
      _ = X * (T⁻¹ * Matrix.diagonal ![(2 : ℝ), 3] * T) := rfl
  have hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rw [hYX_mul, Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  have hpinv : (P * X).pinv * (P * Y) = X.pinv * Y :=
    pinv_mul_left_mul_eq_pinv_mul hker.le hrange
  obtain ⟨_, _, hmodes⟩ :=
    projectedDMD_spectral_factorization (P := P) (X := X) (Y := Y)
      (Φ := Φ) (T := T) (lam := ![(2 : ℝ), 3]) rfl rfl
      (by simpa [Fintype.card_fin] using hPΦ_rank)
      (by simpa [Fintype.card_fin] using hT_rank)
  have hPX_eq : P * X = (P * Φ) * T := (Matrix.mul_assoc P Φ T).symm
  have hPY_eq : P * Y = (P * Φ) * Matrix.diagonal ![(2 : ℝ), 3] * T := by
    dsimp only [Y]; simp only [Matrix.mul_assoc]
  have hP_sub : P.IsSubspaceEmbedding (LinearMap.range Φ.toEuclideanLin) (1 / 5) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hΦx : ‖Φ.toEuclideanLin x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hval : (Φ.toEuclideanLin x).ofLp = Φ *ᵥ x.ofLp := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      rw [hval]
      simp only [Real.norm_eq_abs, sq_abs]
      simp [Φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hPΦx : ‖P.toEuclideanLin (Φ.toEuclideanLin x)‖ ^ 2 =
        x.ofLp 0 ^ 2 + 29 / 25 * x.ofLp 1 ^ 2 := by
      have hcomp : P.toEuclideanLin (Φ.toEuclideanLin x) = (P * Φ).toEuclideanLin x := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [hcomp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hval : ((P * Φ).toEuclideanLin x).ofLp = (P * Φ) *ᵥ x.ofLp := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      rw [hval, hPΦ_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hΦx, hPΦx]
    constructor <;> nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hP_norm : P.IsNormSubspaceEmbedding (LinearMap.range Φ.toEuclideanLin) (1 / 5) :=
    hP_sub.to_isNormSubspaceEmbedding
  have hY_range_Φ : LinearMap.range Y.toEuclideanLin ≤ LinearMap.range Φ.toEuclideanLin := by
    have hY_eq : Y = Φ * (Matrix.diagonal ![(2 : ℝ), 3] * T) := by
      dsimp only [Y]; simp only [Matrix.mul_assoc]
    rw [hY_eq]
    have hcomp : (Φ * (Matrix.diagonal ![(2 : ℝ), 3] * T)).toEuclideanLin =
        Φ.toEuclideanLin ∘ₗ (Matrix.diagonal ![(2 : ℝ), 3] * T).toEuclideanLin := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp]; exact LinearMap.range_comp_le_range _ _
  refine ⟨hP_rank, hX_rank, hPX_rank, hker, hrange, hpinv, fun k ↦ ?_, hP_sub, hP_norm,
    fun z' hz' z ↦ rDMDForecast_error_bound_of_isNormSubspaceEmbedding hP_norm hY_range_Φ hz' z⟩
  have hk_proj := exactDMD_mulVec_col_of_spectral_factorization hPX_eq hPY_eq
    (by simpa [Fintype.card_fin] using hPΦ_rank)
    (by simpa [Fintype.card_fin] using hT_rank) k
  have hlamk : (![(2 : ℝ), 3] : Fin 2 → ℝ) k ≠ 0 := by fin_cases k <;> norm_num
  obtain ⟨hlift_ne, hlift_eig, _⟩ := exactDMD_rDMDLift_eigenpair hker.le hrange hlamk hk_proj.1
    (by simpa [projectedDMD_eq_exactDMD] using hk_proj.2)
  exact ⟨hk_proj.1, by simpa [projectedDMD_eq_exactDMD] using hk_proj.2, hlift_ne, hlift_eig,
    (hmodes k).1⟩

/-- **Concrete Gaussian randomized DMD non-vacuity witness in the dimension-reduction regime
`2 = r = s < L < M < N`**: for ambient dimension `N = 20000`, temporal sample count `M = 6000`,
projected dimension `L = 5000`, mode/subspace dimension `r = s = 2`, distortion `ε = 1 / 2`,
failure tolerance `δ = 1 / 20`, non-coordinate orthonormal modes `Φ : Matrix (Fin 20000) (Fin 2) ℝ`,
and Vandermonde snapshots `X = Φ * T`, `Y = Φ * diag ![1 / 2, 1 / 3] * T`, the scaled Gaussian
matrix measure is an oblivious subspace embedding and guarantees simultaneous eigenpair
correspondence and uniform forecasting error control with probability at least `1 - 1 / 20`. -/
theorem exists_gaussian_algorithm1_witness :
    let Φ : Matrix (Fin 20000) (Fin 2) ℝ := Matrix.of fun i k ↦
      if k = 0 then
        (if (i : ℕ) = 0 then (3 / 5 : ℝ) else if (i : ℕ) = 2 then 4 / 5 else 0)
      else
        (if (i : ℕ) = 1 then (3 / 5 : ℝ) else if (i : ℕ) = 3 then 4 / 5 else 0)
    let lam : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 3]
    let T : Matrix (Fin 2) (Fin 6000) ℝ := vandermondeRect 2 6000 lam
    let X : Matrix (Fin 20000) (Fin 6000) ℝ := Φ * T
    let Y : Matrix (Fin 20000) (Fin 6000) ℝ := Φ * Matrix.diagonal lam * T
    let z' : Fin 20000 → ℝ := Φ *ᵥ ![1, 1]
    X ≠ 0 ∧ Y ≠ 0 ∧ X.rank = 2 ∧ Y.rank = 2 ∧
      LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin ∧
      Matrix.IsObliviousSubspaceEmbedding
        (Matrix.scaledGaussianMatrixMeasure 5000 20000) 2 (1 / 2) (1 / 20) ∧
      1 - (1 / 20 : ℝ) ≤ (Matrix.scaledGaussianMatrixMeasure 5000 20000).real
        {R : Matrix (Fin 5000) (Fin 20000) ℝ |
          (R * X).pinv * (R * Y) = X.pinv * Y ∧
          (∀ μval : ℝ, μval ≠ 0 →
            ((∃ φL : Fin 5000 → ℝ, φL ≠ 0 ∧ projectedDMD R X Y *ᵥ φL = μval • φL) ↔
              (∃ φ : Fin 20000 → ℝ, φ ≠ 0 ∧ exactDMD X Y *ᵥ φ = μval • φ))) ∧
          (∀ (μval : ℝ) (φL : Fin 5000 → ℝ), μval ≠ 0 → φL ≠ 0 →
            projectedDMD R X Y *ᵥ φL = μval • φL →
            rDMDLiftMatrix R X Y *ᵥ φL ≠ 0 ∧
              exactDMD X Y *ᵥ (rDMDLiftMatrix R X Y *ᵥ φL) =
                μval • (rDMDLiftMatrix R X Y *ᵥ φL) ∧
              R *ᵥ (rDMDLiftMatrix R X Y *ᵥ φL) = μval • φL) ∧
          (∀ (μval : ℝ) (φ : Fin 20000 → ℝ), μval ≠ 0 → φ ≠ 0 →
            exactDMD X Y *ᵥ φ = μval • φ →
            R *ᵥ φ ≠ 0 ∧
              projectedDMD R X Y *ᵥ (R *ᵥ φ) = μval • (R *ᵥ φ) ∧
              rDMDLiftMatrix R X Y *ᵥ (R *ᵥ φ) = μval • φ) ∧
          (∀ z : Fin 20000 → ℝ,
            ‖WithLp.toLp 2 z' - WithLp.toLp 2 (rDMDForecast R X Y z)‖ ≤
              ‖R.toEuclideanLin (WithLp.toLp 2 z') -
                  (projectedDMD R X Y).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 z))‖ /
                (1 - 1 / 2))} := by
  intro Φ lam T X Y z'
  let i₀ : Fin 20000 := ⟨0, by omega⟩
  let i₁ : Fin 20000 := ⟨1, by omega⟩
  let i₂ : Fin 20000 := ⟨2, by omega⟩
  let i₃ : Fin 20000 := ⟨3, by omega⟩
  have hΦ0 (j : Fin 20000) :
      Φ j ⟨0, by omega⟩ =
        if (j : ℕ) = 0 then (3 / 5 : ℝ) else if (j : ℕ) = 2 then 4 / 5 else 0 := rfl
  have hΦ1 (j : Fin 20000) :
      Φ j ⟨1, by omega⟩ =
        if (j : ℕ) = 1 then (3 / 5 : ℝ) else if (j : ℕ) = 3 then 4 / 5 else 0 := rfl
  have hΦ_ortho : Φᵀ * Φ = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    fin_cases a <;> fin_cases b
    · rw [Finset.sum_eq_add i₀ i₂ (by decide) (fun j _ hj ↦ ?_) (by simp) (by simp)]
      · dsimp only [Matrix.transpose_apply]; rw [hΦ0, hΦ0]; norm_num [i₀, i₂]
      · have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
        have hj2 : (j : ℕ) ≠ 2 := fun h ↦ hj.2 (Fin.ext h)
        dsimp only [Matrix.transpose_apply]; rw [hΦ0]
        split_ifs <;> first | omega | ring
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [Matrix.transpose_apply]; rw [hΦ0, hΦ1]
      split_ifs <;> first | omega | ring
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [Matrix.transpose_apply]; rw [hΦ0, hΦ1]
      split_ifs <;> first | omega | ring
    · rw [Finset.sum_eq_add i₁ i₃ (by decide) (fun j _ hj ↦ ?_) (by simp) (by simp)]
      · dsimp only [Matrix.transpose_apply]; rw [hΦ1, hΦ1]; norm_num [i₁, i₃]
      · have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj.1 (Fin.ext h)
        have hj3 : (j : ℕ) ≠ 3 := fun h ↦ hj.2 (Fin.ext h)
        dsimp only [Matrix.transpose_apply]; rw [hΦ1]
        split_ifs <;> first | omega | ring
  have hΦ_rank : Φ.rank = 2 := by
    have hunit : IsUnit (Φᴴ * Φ) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hΦ_ortho]; exact isUnit_one
    simpa [Fintype.card_fin] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card Φ).mp hunit
  have hΦ_inj : Function.Injective Φ.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective Φ).mp (by simpa [Fintype.card_fin] using hΦ_rank)
  have hlam_inj : Function.Injective lam := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [lam] at hab ⊢
  have hT_rank : T.rank = 2 := rank_vandermondeRect_of_injective (by omega) hlam_inj
  have hT_surj : LinearMap.range T.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hT_rank
  have hX_rank : X.rank = 2 := by
    change Module.finrank ℝ (LinearMap.range (Φ * T).mulVecLin) = 2
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hT_surj, Submodule.map_top]
    exact hΦ_rank
  have hΦD_inj : Function.Injective (Φ * Matrix.diagonal lam).mulVec := by
    intro u v huv
    have huv' : Φ *ᵥ (Matrix.diagonal lam *ᵥ u) = Φ *ᵥ (Matrix.diagonal lam *ᵥ v) := by
      simpa only [Matrix.mulVec_mulVec] using huv
    have hd := hΦ_inj huv'
    ext k
    fin_cases k
    · have hk := congrFun hd 0
      rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at hk
      have hlam0 : lam 0 = 1 / 2 := rfl
      rw [hlam0] at hk
      exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) hk
    · have hk := congrFun hd 1
      rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at hk
      have hlam1 : lam 1 = 1 / 3 := rfl
      rw [hlam1] at hk
      exact mul_left_cancel₀ (by norm_num : (1 / 3 : ℝ) ≠ 0) hk
  have hΦD_rank : (Φ * Matrix.diagonal lam).rank = 2 := by
    simpa [Fintype.card_fin] using
      (Matrix.rank_eq_card_iff_mulVec_injective (Φ * Matrix.diagonal lam)).mpr hΦD_inj
  have hY_rank : Y.rank = 2 := by
    change Module.finrank ℝ (LinearMap.range ((Φ * Matrix.diagonal lam) * T).mulVecLin) = 2
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hT_surj, Submodule.map_top]
    exact hΦD_rank
  have hX_ne : X ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hX_rank; omega
  have hY_ne : Y ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hY_rank; omega
  have hTTpinv : T * T.pinv = 1 :=
    mul_pinv_self_of_rank_eq_card (by simpa [Fintype.card_fin] using hT_rank)
  have hY_mul_X : Y = X * (T.pinv * Matrix.diagonal lam * T) := by
    calc Y = Φ * Matrix.diagonal lam * T := rfl
      _ = Φ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal lam * T := by rw [Matrix.mul_one]
      _ = Φ * (T * T.pinv) * Matrix.diagonal lam * T := by rw [hTTpinv]
      _ = (Φ * T) * (T.pinv * Matrix.diagonal lam * T) := by simp only [Matrix.mul_assoc]
      _ = X * (T.pinv * Matrix.diagonal lam * T) := rfl
  have hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rw [hY_mul_X, Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  have hW : Module.finrank ℝ
      ↥(LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'}) ≤ 2 := by
    have hle : LinearMap.range Y.toEuclideanLin ⊔ Submodule.span ℝ {WithLp.toLp 2 z'} ≤
        LinearMap.range Φ.toEuclideanLin := by
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · have hY_eq : Y = Φ * (Matrix.diagonal lam * T) := by dsimp [Y]; simp only [Matrix.mul_assoc]
        rw [hY_eq]
        have hcomp : (Φ * (Matrix.diagonal lam * T)).toEuclideanLin =
            Φ.toEuclideanLin ∘ₗ (Matrix.diagonal lam * T).toEuclideanLin := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [hcomp]; exact LinearMap.range_comp_le_range _ _
      · rintro _ rfl
        refine ⟨WithLp.toLp 2 ![1, 1], ?_⟩
        apply WithLp.ofLp_injective 2
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    exact (Submodule.finrank_mono hle).trans
      (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hΦ_rank])
  have hL_bound : 96 * (1 / 2 : ℝ)⁻¹ ^ 2 * ((2 : ℕ) : ℝ) *
      Real.log (((2 : ℕ) : ℝ) / (1 / 20 : ℝ)) ≤ (5000 : ℕ) := by
    have hexp : (40 : ℝ) < Real.exp 6 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ (6 : ℕ) ≤ (Real.exp 1) ^ (6 : ℕ) := by gcongr
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have hlog : Real.log (((2 : ℕ) : ℝ) / (1 / 20 : ℝ)) < 6 := by
      rw [show ((2 : ℕ) : ℝ) / (1 / 20 : ℝ) = 40 by norm_num]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    norm_num at hlog ⊢
    linarith
  have hX_le : X.rank ≤ 5000 := by rw [hX_rank]; omega
  exact ⟨hX_ne, hY_ne, hX_rank, hY_rank, hrange,
    Matrix.isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure
      (s := 5000) (m := 20000) (r := 2) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL_bound,
    algorithm1_gaussian_rDMD_guarantee (s := 2) (by omega) X Y hX_le hrange z' hW (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL_bound⟩

end IntendedDomainWitnesses

end Papers.arxiv_2110_01718

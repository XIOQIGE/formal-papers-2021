module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deyuan Meng, Yuxin Wu, "From Control to
   Mathematics-Part I: Controllability-Based Design for Iterative Methods in Solving Linear
   Equations", arXiv:2101.04345 (v1), https://arxiv.org/abs/2101.04345, DOI:
   https://doi.org/10.1109/TAC.2021.3115455. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04345.Deadbeat

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Problem-Solving of Linear Algebraic Equations via ILC (`arXiv:2101.04345v1`)

This module formalizes Section VII of Deyuan Meng and Yuxin Wu, *"From Control to Mathematics--Part
I: Controllability-Based Design for Iterative Methods in Solving Linear Equations"*
(`arXiv:2101.04345v1`, `tilc_s.tex`), covering reduced-gain design,
solvable and unsolvable LAE synthesis, and iterative stopping algorithms, under standard Lean
axioms. The concrete `5 × 3` rank-`2` benchmark from Section VII is formalized in
`Papers/arxiv_2101_04345/LinearSolverExample.lean`.

## Source correspondence

- `` (lines 911–920):
  `hasSubsystemGainCondition_mul_H₁`, `hasSubsystemDeadbeatCondition_mul_H₁`,
  `exists_hasReducedGainCondition_iff_exists_hasSubsystemGainCondition`,
  `exists_hasReducedDeadbeatCondition_iff_exists_hasSubsystemDeadbeatCondition`.
- `\eqref{e017}` & `\eqref{e018}` (lines 922–933):
  `candidateGain`, `isUnit_F₁_transpose_mul_G_mul_transpose`,
  `one_sub_F₁_transpose_mul_G_mul_candidateGain`, `hasSubsystemGainCondition_candidateGain_iff`,
  `hasSubsystemGainCondition_candidateGain_iff_spectralRadius_lt_one`,
  `hasSubsystemDeadbeatCondition_candidateGain_iff`,
  `hasSubsystemDeadbeatCondition_candidateGain_iff_spectralRadius_eq_zero`.
- `` & Algorithm 1 (lines 936–978):
  `learnedInputLimit_mul_F₁_transpose_eq_untrackableInputLimit`,
  `learnedInputSet_mul_F₁_transpose_eq_untrackableLearnedSet`,
  `solutionSet_nonempty_iff_isTrackable`, `solutionSet_nonempty_iff_H₁_mul_F₁_transpose_mulVec`,
  `solvable_lae_ilc_synthesis`, `solvable_lae_deadbeat_synthesis`,
  `exists_norm_trackingError_lt_of_hasSubsystemGainCondition`, `algo1StopStep`, `algo1Output`,
  `algo1_correctness`, `algo1_deadbeat_bound`, `algo1Output_congr_F₁`.
- `` & Algorithm 2 (lines 981–1109):
  `H₁_transpose_mul_H₂_eq_zero_of_F₁_eq`, `unsolvable_lae_ilc_synthesis`,
  `unsolvable_lae_deadbeat_synthesis`, `projectedTrackingError`,
  `tendsto_projectedTrackingError_zero`,
  `exists_norm_projectedTrackingError_lt_of_hasSubsystemGainCondition`, `algo2StopStep`,
  `algo2Output`, `algo2_correctness`, `algo2_deadbeat_bound`.

## Formalization Notes

None in Section VII (see `Papers/arxiv_2101_04345/Deadbeat.lean` and
`Papers/arxiv_2101_04345/Errata.lean` for the trajectory vs. nilpotency-index boundary note on
``).
-/

public section

namespace Papers.arxiv_2101_04345

open Filter Matrix
open scoped Topology

/-! ### Gain-design equivalence and explicit candidate gain formula -/

section GainDesign

variable {p q m : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}

/-- Right-multiplying a full gain `K` by `d.H₁` preserves the reduced closed-loop matrix, so
`HasSubsystemGainCondition d (K * d.H₁)` is equivalent to `HasReducedGainCondition d K`. -/
theorem hasSubsystemGainCondition_mul_H₁ (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) :
    HasSubsystemGainCondition d (K * d.H₁) ↔ HasReducedGainCondition d K := by
  rw [hasSubsystemGainCondition_iff, hasReducedGainCondition_iff, ← Matrix.mul_assoc]

/-- Right-multiplying a full gain `K` by `d.H₁` preserves the reduced closed-loop matrix, so
`HasSubsystemDeadbeatCondition d (K * d.H₁)` is equivalent to `HasReducedDeadbeatCondition d K`. -/
theorem hasSubsystemDeadbeatCondition_mul_H₁ (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) :
    HasSubsystemDeadbeatCondition d (K * d.H₁) ↔ HasReducedDeadbeatCondition d K := by
  rw [hasSubsystemDeadbeatCondition_iff, hasReducedDeadbeatCondition_iff, ← Matrix.mul_assoc]

/-- Constructive equivalence between existence of a full stabilizing gain `K` and existence of a
subsystem stabilizing gain `Khat`. -/
theorem exists_hasReducedGainCondition_iff_exists_hasSubsystemGainCondition
    (d : ColumnSpaceDecomp G m) :
    (∃ K : Matrix (Fin q) (Fin p) ℝ, HasReducedGainCondition d K) ↔
      (∃ Khat : Matrix (Fin q) (Fin m) ℝ, HasSubsystemGainCondition d Khat) :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨K * d.H₁, (hasSubsystemGainCondition_mul_H₁ d K).mpr hK⟩,
    fun ⟨Khat, hKhat⟩ ↦ ⟨Khat * d.F₁ᵀ, (hasReducedGainCondition_mul_F₁_transpose d Khat).mpr hKhat⟩⟩

/-- Constructive equivalence between existence of a full deadbeat gain `K` and existence of a
subsystem deadbeat gain `Khat`. -/
theorem exists_hasReducedDeadbeatCondition_iff_exists_hasSubsystemDeadbeatCondition
    (d : ColumnSpaceDecomp G m) :
    (∃ K : Matrix (Fin q) (Fin p) ℝ, HasReducedDeadbeatCondition d K) ↔
      (∃ Khat : Matrix (Fin q) (Fin m) ℝ, HasSubsystemDeadbeatCondition d Khat) :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨K * d.H₁, (hasSubsystemDeadbeatCondition_mul_H₁ d K).mpr hK⟩,
    fun ⟨Khat, hKhat⟩ ↦
      ⟨Khat * d.F₁ᵀ, (hasReducedDeadbeatCondition_mul_F₁_transpose d Khat).mpr hKhat⟩⟩

/-- Explicit candidate subsystem gain `Gᵀ * d.F₁ * (d.F₁ᵀ * G * Gᵀ * d.F₁)⁻¹ * (1 - M)` assigning
the target `m × m` closed-loop transition matrix `M`. -/
noncomputable def candidateGain (d : ColumnSpaceDecomp G m) (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin q) (Fin m) ℝ :=
  Gᵀ * d.F₁ * (d.F₁ᵀ * G * Gᵀ * d.F₁)⁻¹ * (1 - M)

/-- Unapplied definitional unfolding of `candidateGain`. -/
theorem candidateGain_def (d : ColumnSpaceDecomp G m) :
    candidateGain d = fun M ↦ Gᵀ * d.F₁ * (d.F₁ᵀ * G * Gᵀ * d.F₁)⁻¹ * (1 - M) := by
  rfl

/-- Evaluation formula for `candidateGain`. -/
@[simp, grind =]
theorem candidateGain_apply (d : ColumnSpaceDecomp G m) (M : Matrix (Fin m) (Fin m) ℝ) :
    candidateGain d M = Gᵀ * d.F₁ * (d.F₁ᵀ * G * Gᵀ * d.F₁)⁻¹ * (1 - M) := by
  rfl

/-- Because `d.F₁ᵀ * G` has full row rank `m`, the Gram matrix `d.F₁ᵀ * G * Gᵀ * d.F₁` is a unit. -/
theorem isUnit_F₁_transpose_mul_G_mul_transpose (d : ColumnSpaceDecomp G m) :
    IsUnit (d.F₁ᵀ * G * Gᵀ * d.F₁) := by
  let A : Matrix (Fin q) (Fin m) ℝ := Gᵀ * d.F₁
  have hAT : Aᵀ = d.F₁ᵀ * G := by simp [A, Matrix.transpose_mul]
  have hrank : A.rank = Fintype.card (Fin m) := by
    rw [← Matrix.rank_transpose, hAT, d.rank_F₁_transpose_mul_G, Fintype.card_fin]
  have hunit : IsUnit (Aᴴ * A) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hrank
  rw [conjTranspose_eq_transpose_of_trivial, hAT] at hunit
  simpa only [A, Matrix.mul_assoc] using hunit

/-- Exact closed-loop placement identity `1 - d.F₁ᵀ * G * candidateGain d M = M`. -/
theorem one_sub_F₁_transpose_mul_G_mul_candidateGain (d : ColumnSpaceDecomp G m)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    1 - d.F₁ᵀ * G * candidateGain d M = M := by
  set W := d.F₁ᵀ * G * Gᵀ * d.F₁
  have hdet : IsUnit W.det :=
    (Matrix.isUnit_iff_isUnit_det W).mp (isUnit_F₁_transpose_mul_G_mul_transpose d)
  have hmul : d.F₁ᵀ * G * candidateGain d M = 1 - M := by
    rw [candidateGain_apply]
    calc d.F₁ᵀ * G * (Gᵀ * d.F₁ * W⁻¹ * (1 - M))
        = (W * W⁻¹) * (1 - M) := by simp only [W, Matrix.mul_assoc]
      _ = 1 - M := by rw [Matrix.mul_nonsing_inv W hdet, Matrix.one_mul]
  rw [hmul, sub_sub_cancel]

/-- Spectral-radius stability characterization for `candidateGain d Kbar`. -/
theorem hasSubsystemGainCondition_candidateGain_iff_spectralRadius_lt_one
    (d : ColumnSpaceDecomp G m) (Kbar : Matrix (Fin m) (Fin m) ℝ) :
    HasSubsystemGainCondition d (candidateGain d Kbar) ↔
      spectralRadius ℂ (Kbar.map Complex.ofRealHom) < 1 := by
  rw [hasSubsystemGainCondition_iff, one_sub_F₁_transpose_mul_G_mul_candidateGain]

/-- `candidateGain d Kbar` satisfies `HasSubsystemGainCondition` iff `Kbar` is Schur stable. -/
theorem hasSubsystemGainCondition_candidateGain_iff (d : ColumnSpaceDecomp G m)
    (Kbar : Matrix (Fin m) (Fin m) ℝ) :
    HasSubsystemGainCondition d (candidateGain d Kbar) ↔ Kbar.IsSchurStable := by
  rw [hasSubsystemGainCondition_candidateGain_iff_spectralRadius_lt_one]
  have hK : IsKStable (1 : Matrix (Fin m) (Fin m) ℝ) (1 - Kbar) ↔ Kbar.IsSchurStable := by
    rw [isKStable_iff, Matrix.one_mul, sub_sub_cancel]
  rw [← hK, isKStable_iff_spectralRadius_lt_one, Matrix.one_mul, sub_sub_cancel]

/-- `candidateGain d Ktilde` satisfies `HasSubsystemDeadbeatCondition` iff `Ktilde` is nilpotent. -/
theorem hasSubsystemDeadbeatCondition_candidateGain_iff (d : ColumnSpaceDecomp G m)
    (Ktilde : Matrix (Fin m) (Fin m) ℝ) :
    HasSubsystemDeadbeatCondition d (candidateGain d Ktilde) ↔ IsNilpotent Ktilde := by
  rw [hasSubsystemDeadbeatCondition_iff_isNilpotent, one_sub_F₁_transpose_mul_G_mul_candidateGain]

/-- Spectral-radius zero characterization for `candidateGain d Ktilde`. -/
theorem hasSubsystemDeadbeatCondition_candidateGain_iff_spectralRadius_eq_zero
    (d : ColumnSpaceDecomp G m) (Ktilde : Matrix (Fin m) (Fin m) ℝ) :
    HasSubsystemDeadbeatCondition d (candidateGain d Ktilde) ↔
      spectralRadius ℂ (Ktilde.map Complex.ofRealHom) = 0 := by
  rw [hasSubsystemDeadbeatCondition_iff, one_sub_F₁_transpose_mul_G_mul_candidateGain]

end GainDesign

/-! ### Solvable LAE synthesis and Algorithm 1 -/

section SolvableLAESynthesis

variable {p q m : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}

/-- Under `K = Khat * d.F₁ᵀ`, `learnedInputLimit` coincides identically with
`untrackableInputLimit`. -/
theorem learnedInputLimit_mul_F₁_transpose_eq_untrackableInputLimit
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    learnedInputLimit d (Khat * d.F₁ᵀ) Y_d U₀ = untrackableInputLimit d Khat Y_d U₀ := by
  have hKH : (Khat * d.F₁ᵀ) * d.H₁ = Khat := by
    rw [Matrix.mul_assoc, d.F₁_transpose_mul_H₁, Matrix.mul_one]
  have hM : d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat := by
    calc d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat * (d.F₁ᵀ * d.H₁) := by
          simp only [Matrix.mul_assoc]
      _ = d.F₁ᵀ * G * Khat := by rw [d.F₁_transpose_mul_H₁, Matrix.mul_one]
  rw [learnedInputLimit_apply, untrackableInputLimit_apply, hKH, hM]

/-- Under `K = Khat * d.F₁ᵀ`, `learnedInputSet` coincides with `untrackableLearnedSet`. -/
theorem learnedInputSet_mul_F₁_transpose_eq_untrackableLearnedSet
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ) (Y_d : Fin p → ℝ) :
    learnedInputSet d (Khat * d.F₁ᵀ) Y_d = untrackableLearnedSet d Khat Y_d := by
  ext U
  simp_rw [mem_learnedInputSet_iff, mem_untrackableLearnedSet_iff,
    learnedInputLimit_mul_F₁_transpose_eq_untrackableInputLimit]

/-- Solvability of `G *ᵥ U_d = Y_d` is equivalent to trackability `IsTrackable G Y_d`. -/
theorem solutionSet_nonempty_iff_isTrackable (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) :
    (solutionSet G Y_d).Nonempty ↔ IsTrackable G Y_d := by
  simp_rw [Set.Nonempty, mem_solutionSet_iff, isTrackable_iff]

/-- Projection solvability test: `solutionSet G Y_d` is nonempty iff
`(d.H₁ * d.F₁ᵀ) *ᵥ Y_d = Y_d`. -/
theorem solutionSet_nonempty_iff_H₁_mul_F₁_transpose_mulVec (d : ColumnSpaceDecomp G m)
    (Y_d : Fin p → ℝ) :
    (solutionSet G Y_d).Nonempty ↔ (d.H₁ * d.F₁ᵀ) *ᵥ Y_d = Y_d := by
  rw [solutionSet_nonempty_iff_isTrackable, isTrackable_iff_H₁_mul_F₁_transpose_mulVec d,
    mulVec_mulVec]

/-- Solvable LAE iterative synthesis under `K = Khat * d.F₁ᵀ` and
`HasSubsystemGainCondition d Khat`: asymptotic convergence to `learnedInputLimit`, solution
membership, convexity, and complete recovery of `solutionSet G Y_d`. -/
theorem solvable_lae_ilc_synthesis {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d) (hK : HasSubsystemGainCondition d Khat) :
    (∀ U₀ : Fin q → ℝ,
      Tendsto (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀) atTop
        (𝓝 (learnedInputLimit d (Khat * d.F₁ᵀ) Y_d U₀)) ∧
        learnedInputLimit d (Khat * d.F₁ᵀ) Y_d U₀ ∈ solutionSet G Y_d) ∧
      Convex ℝ (learnedInputSet d (Khat * d.F₁ᵀ) Y_d) ∧
      learnedInputSet d (Khat * d.F₁ᵀ) Y_d = solutionSet G Y_d := by
  have hKfull : HasReducedGainCondition d (Khat * d.F₁ᵀ) :=
    (hasReducedGainCondition_mul_F₁_transpose d Khat).mpr hK
  have hset := learnedInputSet_eq_solutionSet hY hKfull
  refine ⟨fun U₀ ↦ ⟨tendsto_ilcInput_learnedInputLimit hY hKfull U₀, ?_⟩,
    convex_learnedInputSet d (Khat * d.F₁ᵀ) Y_d, hset⟩
  rw [← hset]
  exact mem_learnedInputSet_iff.mpr ⟨U₀, rfl⟩

/-- Finite-iteration solvable LAE synthesis under `K = Khat * d.F₁ᵀ` and
`HasSubsystemDeadbeatCondition d Khat`. -/
theorem solvable_lae_deadbeat_synthesis {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hK0 : HasSubsystemDeadbeatCondition d Khat) :
    nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ≤ m ∧
      ∀ U₀ : Fin q → ℝ, ∀ k ≥ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat),
        ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k = learnedInputLimit d (Khat * d.F₁ᵀ) Y_d U₀ ∧
          ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k ∈ solutionSet G Y_d := by
  have hNil := hasSubsystemDeadbeatCondition_iff_isNilpotent.mp hK0
  have hKfull : HasReducedDeadbeatCondition d (Khat * d.F₁ᵀ) :=
    (hasReducedDeadbeatCondition_mul_F₁_transpose d Khat).mpr hK0
  have hmul : d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat := by
    calc d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat * (d.F₁ᵀ * d.H₁) := by
          simp only [Matrix.mul_assoc]
      _ = d.F₁ᵀ * G * Khat := by rw [d.F₁_transpose_mul_H₁, Matrix.mul_one]
  refine ⟨nilpotencyIndex_le_dim hNil, fun U₀ k hk ↦ ?_⟩
  have hk' : nilpotencyIndex (1 - d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁) ≤ k := by rwa [hmul]
  exact ⟨(ilcInput_and_output_eq_of_nilpotencyIndex_le hY hKfull U₀ hk').1,
    mem_solutionSet_ilcInput_of_hasReducedDeadbeatCondition hY hKfull U₀ hk'⟩

private lemma continuous_euclideanNorm {n : ℕ} : Continuous (euclideanNorm (n := n)) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ ‖WithLp.toLp 2 x‖) :=
    continuous_norm.comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional
  rwa [show (euclideanNorm (n := n)) = fun x ↦ ‖WithLp.toLp 2 x‖ from funext euclideanNorm_def]

/-- Existence of an iteration `k` with `euclideanNorm (trackingError ...) < ε` for any positive
tolerance `ε > 0` when `Y_d` is trackable and `HasSubsystemGainCondition d Khat` holds. -/
theorem exists_norm_trackingError_lt_of_hasSubsystemGainCondition {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hK : HasSubsystemGainCondition d Khat) (U₀ : Fin q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, euclideanNorm (trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε := by
  have hKfull : HasReducedGainCondition d (Khat * d.F₁ᵀ) :=
    (hasReducedGainCondition_mul_F₁_transpose d Khat).mpr hK
  have herr := tendsto_trackingError_of_hasReducedGainCondition hY hKfull U₀
  have hnorm : Tendsto
      (fun k ↦ euclideanNorm (trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, euclideanNorm_zero] using
      (continuous_euclideanNorm.tendsto 0).comp herr
  exact (hnorm.eventually (Iio_mem_nhds hε)).exists

/-- Minimal stopping iteration `k` at which the Euclidean tracking-error norm drops strictly below
tolerance `ε` under `K = Khat * d.F₁ᵀ` (and `0` if no such `k` exists). -/
noncomputable def algo1StopStep (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (ε : ℝ) : ℕ :=
  sInf { k : ℕ | euclideanNorm (trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε }

/-- Definitional unfolding of `algo1StopStep`. -/
theorem algo1StopStep_def (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (ε : ℝ) :
    algo1StopStep d Khat Y_d U₀ ε =
      sInf { k : ℕ |
        euclideanNorm (trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε } := by
  rfl

/-- Approximate LAE solution returned at stopping iteration `algo1StopStep`. -/
noncomputable def algo1Output (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (ε : ℝ) : Fin q → ℝ :=
  ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (algo1StopStep d Khat Y_d U₀ ε)

/-- Definitional unfolding of `algo1Output`. -/
theorem algo1Output_def (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    algo1Output d Khat Y_d U₀ =
      fun ε ↦ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (algo1StopStep d Khat Y_d U₀ ε) := by
  rfl

/-- Evaluation formula for `algo1Output`. -/
@[simp, grind =]
theorem algo1Output_apply (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (ε : ℝ) :
    algo1Output d Khat Y_d U₀ ε =
      ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (algo1StopStep d Khat Y_d U₀ ε) := by
  rfl

/-- Termination, residual accuracy, and stopping-step minimality for `algo1Output` and
`algo1StopStep` on trackable references. -/
theorem algo1_correctness {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d) (hK : HasSubsystemGainCondition d Khat)
    (U₀ : Fin q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    euclideanNorm (Y_d - G *ᵥ algo1Output d Khat Y_d U₀ ε) < ε ∧
      ∀ j < algo1StopStep d Khat Y_d U₀ ε,
        ε ≤ euclideanNorm (trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ j)) := by
  let S : Set ℕ :=
    { k : ℕ | euclideanNorm (trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε }
  have hne : S.Nonempty := exists_norm_trackingError_lt_of_hasSubsystemGainCondition hY hK U₀ hε
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [algo1Output_apply, ← trackingError_apply]
    exact hmem
  · by_contra hlt
    push Not at hlt
    exact hj.not_ge (Nat.sInf_le (s := S) hlt)

/-- Under deadbeat gain `HasSubsystemDeadbeatCondition d Khat`, `algo1StopStep` is bounded by
`nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ≤ m` for every tolerance `ε > 0`. -/
theorem algo1_deadbeat_bound {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d) (hK0 : HasSubsystemDeadbeatCondition d Khat)
    (U₀ : Fin q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    algo1StopStep d Khat Y_d U₀ ε ≤ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ∧
      algo1StopStep d Khat Y_d U₀ ε ≤ m := by
  let ν := nilpotencyIndex (1 - d.F₁ᵀ * G * Khat)
  have hsol := (solvable_lae_deadbeat_synthesis hY hK0).2 U₀ ν le_rfl
  have herr0 : trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ ν) = 0 :=
    trackingError_eq_zero_iff.mpr (mem_solutionSet_iff.mp hsol.2)
  have hle : algo1StopStep d Khat Y_d U₀ ε ≤ ν := by
    refine Nat.sInf_le (s := { k : ℕ |
      euclideanNorm (trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε }) ?_
    change euclideanNorm (trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ ν)) < ε
    rw [herr0, euclideanNorm_zero]
    exact hε
  exact ⟨hle, hle.trans (solvable_lae_deadbeat_synthesis hY hK0).1⟩

/-- Independence of `algo1Output` from the complementary blocks `(H₂, F₂)` whenever two
decompositions share the same `F₁`. -/
theorem algo1Output_congr_F₁ {d₁ d₂ : ColumnSpaceDecomp G m} (hF₁ : d₁.F₁ = d₂.F₁)
    (Khat : Matrix (Fin q) (Fin m) ℝ) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (ε : ℝ) :
    algo1Output d₁ Khat Y_d U₀ ε = algo1Output d₂ Khat Y_d U₀ ε := by
  simp only [algo1Output_apply, algo1StopStep_def, hF₁]

end SolvableLAESynthesis

/-! ### Unsolvable LAE least-squares synthesis and projected stopping rule -/

section UnsolvableLAESynthesis

variable {p q m : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}

/-- Choosing `d.F₁ = d.H₁ * (d.H₁ᵀ * d.H₁)⁻¹` in any `ColumnSpaceDecomp G m` automatically
enforces orthogonality `d.H₁ᵀ * d.H₂ = 0`. -/
theorem H₁_transpose_mul_H₂_eq_zero_of_F₁_eq (d : ColumnSpaceDecomp G m)
    (hF₁ : d.F₁ = d.H₁ * (d.H₁ᵀ * d.H₁)⁻¹) : d.H₁ᵀ * d.H₂ = 0 := by
  set W := d.H₁ᵀ * d.H₁
  have hunit : IsUnit W := by
    simpa [W] using (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective d.H₁).mpr
      d.H₁_mulVec_injective
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hunit
  have hsymm : Wᵀ = W := by simp [W, Matrix.transpose_mul]
  have hinv_symm : (W⁻¹)ᵀ = W⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsymm]
  have hF₁T : d.F₁ᵀ = W⁻¹ * d.H₁ᵀ := by
    rw [hF₁, Matrix.transpose_mul, hinv_symm]
  have hzero : W⁻¹ * (d.H₁ᵀ * d.H₂) = 0 := by
    rw [← Matrix.mul_assoc, ← hF₁T, d.F₁_transpose_mul_H₂]
  calc d.H₁ᵀ * d.H₂ = (W * W⁻¹) * (d.H₁ᵀ * d.H₂) := by
        rw [Matrix.mul_nonsing_inv W hdet, Matrix.one_mul]
    _ = W * (W⁻¹ * (d.H₁ᵀ * d.H₂)) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.mul_zero]

/-- Unsolvable LAE least-squares synthesis under `HasSubsystemGainCondition d Khat`: asymptotic
convergence to `untrackableInputLimit`, convexity of `untrackableLearnedSet`, and equivalence
between exact least-squares recovery for all untrackable `Y_d` and `d.H₁ᵀ * d.H₂ = 0`. -/
theorem unsolvable_lae_ilc_synthesis {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} (hK : HasSubsystemGainCondition d Khat) :
    (∀ (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ),
      Tendsto (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀) atTop
        (𝓝 (untrackableInputLimit d Khat Y_d U₀))) ∧
      (∀ Y_d : Fin p → ℝ, Convex ℝ (untrackableLearnedSet d Khat Y_d)) ∧
      ((∀ Y_d : Fin p → ℝ, ¬ IsTrackable G Y_d →
        untrackableLearnedSet d Khat Y_d = leastSquaresSet G Y_d) ↔ d.H₁ᵀ * d.H₂ = 0) :=
  ⟨tendsto_ilcInput_untrackableInputLimit hK, convex_untrackableLearnedSet d Khat,
    forall_not_isTrackable_untrackableLearnedSet_eq_leastSquaresSet_iff hK⟩

/-- Finite-iteration least-squares LAE synthesis under `HasSubsystemDeadbeatCondition d Khat` and
`d.H₁ᵀ * d.H₂ = 0`, valid for every `Y_d` (in particular for all `¬ IsTrackable G Y_d`). -/
theorem unsolvable_lae_deadbeat_synthesis {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} (hK0 : HasSubsystemDeadbeatCondition d Khat)
    (horth : d.H₁ᵀ * d.H₂ = 0) (Y_d : Fin p → ℝ) :
    nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ≤ m ∧
      ∀ U₀ : Fin q → ℝ, ∀ k ≥ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat),
        ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k = untrackableInputLimit d Khat Y_d U₀ ∧
          ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k ∈ leastSquaresSet G Y_d := by
  have hNil := hasSubsystemDeadbeatCondition_iff_isNilpotent.mp hK0
  refine ⟨nilpotencyIndex_le_dim hNil, fun U₀ k hk ↦ ?_⟩
  exact ⟨(ilcInput_mul_F₁_transpose_and_output_eq_of_nilpotencyIndex_le hK0 Y_d U₀ hk).1,
    mem_leastSquaresSet_iff.mpr
      (isLeastSquaresSolution_ilcInput_of_hasSubsystemDeadbeatCondition hK0 horth Y_d U₀ hk)⟩

/-- Projected tracking error `(d.H₁ * d.F₁ᵀ) *ᵥ Y_d - ilcOutput G U` relative to the column-space
projection `(d.H₁ * d.F₁ᵀ) *ᵥ Y_d`. -/
def projectedTrackingError (d : ColumnSpaceDecomp G m) (Y_d : Fin p → ℝ) (U : Fin q → ℝ) :
    Fin p → ℝ :=
  (d.H₁ * d.F₁ᵀ) *ᵥ Y_d - ilcOutput G U

/-- Definitional unfolding of `projectedTrackingError`. -/
theorem projectedTrackingError_def (d : ColumnSpaceDecomp G m) (Y_d : Fin p → ℝ) :
    projectedTrackingError d Y_d = fun U ↦ (d.H₁ * d.F₁ᵀ) *ᵥ Y_d - ilcOutput G U := by
  rfl

/-- Evaluation formula for `projectedTrackingError`. -/
@[simp, grind =]
theorem projectedTrackingError_apply (d : ColumnSpaceDecomp G m) (Y_d : Fin p → ℝ)
    (U : Fin q → ℝ) :
    projectedTrackingError d Y_d U = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d - G *ᵥ U := by
  change (d.H₁ * d.F₁ᵀ) *ᵥ Y_d - ilcOutput G U = _
  rw [ilcOutput_apply]

/-- Under `HasSubsystemGainCondition d Khat`, `projectedTrackingError` along `ilcInput` converges
to `0` for any `Y_d` and `U₀`. -/
theorem tendsto_projectedTrackingError_zero {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} (hK : HasSubsystemGainCondition d Khat)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    Tendsto (fun k ↦ projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k))
      atTop (𝓝 0) := by
  have hout := tendsto_ilcOutput_mul_F₁_transpose hK Y_d U₀
  have hlim := (tendsto_const_nhds (x := (d.H₁ * d.F₁ᵀ) *ᵥ Y_d)).sub hout
  rw [sub_self] at hlim
  exact hlim

/-- Existence of an iteration `k` with `euclideanNorm (projectedTrackingError ...) < ε` for any
tolerance `ε > 0` under `HasSubsystemGainCondition d Khat`. -/
theorem exists_norm_projectedTrackingError_lt_of_hasSubsystemGainCondition
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      euclideanNorm (projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε := by
  have herr := tendsto_projectedTrackingError_zero hK Y_d U₀
  have hnorm : Tendsto
      (fun k ↦ euclideanNorm (projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, euclideanNorm_zero] using
      (continuous_euclideanNorm.tendsto 0).comp herr
  exact (hnorm.eventually (Iio_mem_nhds hε)).exists

/-- Minimal stopping iteration `k` at which `euclideanNorm (projectedTrackingError ...) < ε`
(and `0` if no such `k` exists). -/
noncomputable def algo2StopStep (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (ε : ℝ) : ℕ :=
  sInf { k : ℕ |
    euclideanNorm (projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε }

/-- Definitional unfolding of `algo2StopStep`. -/
theorem algo2StopStep_def (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (ε : ℝ) :
    algo2StopStep d Khat Y_d U₀ ε =
      sInf { k : ℕ |
        euclideanNorm
          (projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε } := by
  rfl

/-- Approximate least-squares solution returned at stopping iteration `algo2StopStep`. -/
noncomputable def algo2Output (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (ε : ℝ) : Fin q → ℝ :=
  ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (algo2StopStep d Khat Y_d U₀ ε)

/-- Definitional unfolding of `algo2Output`. -/
theorem algo2Output_def (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    algo2Output d Khat Y_d U₀ =
      fun ε ↦ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (algo2StopStep d Khat Y_d U₀ ε) := by
  rfl

/-- Evaluation formula for `algo2Output`. -/
@[simp, grind =]
theorem algo2Output_apply (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (ε : ℝ) :
    algo2Output d Khat Y_d U₀ ε =
      ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (algo2StopStep d Khat Y_d U₀ ε) := by
  rfl

/-- Termination, projected-residual bound, stopping-step minimality, and Pythagorean least-squares
suboptimality bound (`< ε ^ 2` excess squared residual when `d.F₁ = d.H₁ * (d.H₁ᵀ * d.H₁)⁻¹`)
for `algo2Output` and `algo2StopStep`. -/
theorem algo2_correctness {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) (hF₁ : d.F₁ = d.H₁ * (d.H₁ᵀ * d.H₁)⁻¹)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    euclideanNorm (projectedTrackingError d Y_d (algo2Output d Khat Y_d U₀ ε)) < ε ∧
      (∀ j < algo2StopStep d Khat Y_d U₀ ε,
        ε ≤ euclideanNorm (projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ j))) ∧
      euclideanNorm (Y_d - G *ᵥ algo2Output d Khat Y_d U₀ ε) ^ 2 <
        euclideanNorm (Y_d - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d) ^ 2 + ε ^ 2 := by
  let S : Set ℕ :=
    { k : ℕ |
      euclideanNorm (projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε }
  have hne : S.Nonempty :=
    exists_norm_projectedTrackingError_lt_of_hasSubsystemGainCondition hK Y_d U₀ hε
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hlt_proj :
      euclideanNorm (projectedTrackingError d Y_d (algo2Output d Khat Y_d U₀ ε)) < ε := hmem
  refine ⟨hlt_proj, fun j hj ↦ ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hj.not_ge (Nat.sInf_le (s := S) hlt)
  · have horth := H₁_transpose_mul_H₂_eq_zero_of_F₁_eq d hF₁
    set Uhat := algo2Output d Khat Y_d U₀ ε
    have hsplit : Y_d - G *ᵥ Uhat =
        (Y_d - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d) + projectedTrackingError d Y_d Uhat := by
      rw [projectedTrackingError_apply]; abel
    have hperp1 : Y_d - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d = d.H₂ *ᵥ (d.F₂ᵀ *ᵥ Y_d) := by
      have h1 : (d.H₁ * d.F₁ᵀ + d.H₂ * d.F₂ᵀ) *ᵥ Y_d = Y_d := by
        rw [d.H₁_F₁_add_H₂_F₂, one_mulVec]
      rw [add_mulVec, ← mulVec_mulVec Y_d d.H₂ d.F₂ᵀ] at h1
      exact sub_eq_of_eq_add' h1.symm
    have hperp2 : projectedTrackingError d Y_d Uhat =
        d.H₁ *ᵥ (d.F₁ᵀ *ᵥ Y_d - d.F₁ᵀ *ᵥ (G *ᵥ Uhat)) := by
      have hG : G *ᵥ Uhat = d.H₁ *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ Uhat)) := by
        rw [mulVec_mulVec, mulVec_mulVec, d.H₁_mul_F₁_transpose_mul_G]
      conv_lhs =>
        rw [projectedTrackingError_apply, ← mulVec_mulVec Y_d d.H₁ d.F₁ᵀ, hG, ← mulVec_sub]
    have hdot : (Y_d - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d) ⬝ᵥ projectedTrackingError d Y_d Uhat = 0 := by
      rw [hperp1, hperp2, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, horth, zero_mulVec,
        zero_dotProduct]
    rw [hsplit, sq_euclideanNorm_add_of_dotProduct_eq_zero hdot]
    have hsq_lt : euclideanNorm (projectedTrackingError d Y_d Uhat) ^ 2 < ε ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (euclideanNorm_nonneg _), abs_of_pos hε])
    linarith

/-- Under `HasSubsystemDeadbeatCondition d Khat` and `d.F₁ = d.H₁ * (d.H₁ᵀ * d.H₁)⁻¹`,
`algo2StopStep` is bounded by `nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ≤ m`, and every iterate
`k ≥ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat)` lies in `leastSquaresSet G Y_d`. -/
theorem algo2_deadbeat_bound {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK0 : HasSubsystemDeadbeatCondition d Khat) (hF₁ : d.F₁ = d.H₁ * (d.H₁ᵀ * d.H₁)⁻¹)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    algo2StopStep d Khat Y_d U₀ ε ≤ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ∧
      algo2StopStep d Khat Y_d U₀ ε ≤ m ∧
      ∀ k ≥ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat),
        ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k ∈ leastSquaresSet G Y_d := by
  have horth := H₁_transpose_mul_H₂_eq_zero_of_F₁_eq d hF₁
  have hNil := hasSubsystemDeadbeatCondition_iff_isNilpotent.mp hK0
  let ν := nilpotencyIndex (1 - d.F₁ᵀ * G * Khat)
  have hout := (ilcInput_mul_F₁_transpose_and_output_eq_of_nilpotencyIndex_le hK0 Y_d U₀
    (le_rfl : ν ≤ ν)).2
  have hproj0 : projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ ν) = 0 := by
    rw [projectedTrackingError_apply, ← ilcOutput_apply G, hout, sub_self]
  have hle : algo2StopStep d Khat Y_d U₀ ε ≤ ν := by
    refine Nat.sInf_le (s := { k : ℕ |
      euclideanNorm (projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) < ε }) ?_
    change euclideanNorm (projectedTrackingError d Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ ν)) < ε
    rw [hproj0, euclideanNorm_zero]
    exact hε
  exact ⟨hle, hle.trans (nilpotencyIndex_le_dim hNil), fun k hk ↦
    (unsolvable_lae_deadbeat_synthesis hK0 horth Y_d).2 U₀ k hk |>.2⟩

end UnsolvableLAESynthesis

end Papers.arxiv_2101_04345

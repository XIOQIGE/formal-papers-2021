module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Trakhinin, "On weak stability of shock
   waves in 2D compressible elastodynamics", arXiv:2102.08916v1,
   https://arxiv.org/abs/2102.08916v1.
   Original paper copyright (c) 2021 Yuri Trakhinin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HyperbolicDispersion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2102_08916.Defs
public import Papers.arxiv_2102_08916.LinearizedSystem
public import Papers.arxiv_2102_08916.LopatinskiDeterminant
public import Papers.arxiv_2102_08916.StabilityAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2102_08916.ConstraintPreservation
import Papers.arxiv_2102_08916.LinearizationBridge

/-!
# Main Stability Theorem, Spectral Definitions, Corollaries, and Witnesses

Boundary limit `λ⁺(0, ξ, ω) = lim_{η → 0⁺} λ⁺(η, ξ, ω)`, Lopatinski and uniform Lopatinski
conditions, shock stability classifications, the spectral and physical formulations of the main
stability characterization, §2 corollaries, the second transition `K ≥ K₃ + K₂` with a
counterexample to the printed threshold `K = K₃ + K₁`, and joint non-vacuity witnesses for smooth
constraint preservation, uniform stability, and weak stability, all verified under standard Lean
axioms.

## Main declarations

* `lamPlusBoundary`, `tendsto_lamPlus_nhdsWithin_zero`, `limUnder_lamPlus_eq`,
  `SatisfiesLopatinskiCondition`, `satisfiesLopatinskiCondition_iff_noBoundedMode`,
  `SatisfiesUniformLopatinskiCondition`, `satisfiesUniformLopatinskiCondition_iff_lamPlusBoundary`,
  `satisfiesUniformLopatinskiCondition_iff_eq86Poly`, `IsUniformlyStableShock`,
  `IsWeaklyStableShock`, `IsViolentlyUnstableShock`.
* `theorem_2_1_spectral`, `theorem_2_1_of_lax_conditions`,
  `theorem_2_1_rectilinear_shock_stability`.
* `dDiscrim_pos_of_admissible`, `uniformStabilityCondition_zero_fcal`,
  `isUniformlyStableShock_of_compressive_bound`, `isUniformlyStableShock_of_rarefaction`,
  `isUniformlyStableShock_iff_of_ell0_eq_zero`.
* `deltaMinus_root_exists_of_ge_k3_add_k2`, `k3k1SampleShockParams`,
  `isAdmissibleRectilinearShock_k3k1Sample`, `printed_k3_add_k1_erratum_witness`,
  `shearSampleShockParams`, `isAdmissibleRectilinearShock_shearSample`,
  `uTilde0Printed_erratum_witness`, `a1UTilde0Printed_erratum_witness`.
* `proposition_1_1_sample_nonvacuous`, `uniformlyStable_sample_nonvacuous`,
  `weakSampleShockParams`, `isAdmissibleRectilinearShock_weakSample`,
  `weaklyStable_sample_nonvacuous`.

## Formalization Notes

- In `main.tex` (`arXiv:2102.08916v1`, §3, lines 565 and 569), the second transition threshold
  and emergence condition print `K = K_3 + K_1` and `K \ge K_3 + K_1` instead of `K = K_3 + K_2`
  and `K \ge K_3 + K_2`; `deltaMinus_root_exists_of_ge_k3_add_k2` establishes the sharp threshold
  `K ≥ K₃ + K₂` and `printed_k3_add_k1_erratum_witness` witnesses that `K ≥ K₃ + K₁` is
  insufficient on the admissible shock `k3k1SampleShockParams`.
- For the local formula discrepancies in `main.tex` (`arXiv:2102.08916v1`, §3, lines 432–434 for
  `Ũ₀` and line 438 for `𝒜₁ Ũ₀`), `uTilde0Printed_erratum_witness` and
  `a1UTilde0Printed_erratum_witness` verify failures of the verbatim formulas on the admissible
  shock backgrounds `shearSampleShockParams` and `sampleShockParams`. See
  `README.md#formalization-notes`.

## References

- Yuri Trakhinin, *On weak stability of shock waves in 2D compressible elastodynamics*,
  `arXiv:2102.08916v1` (2021-02-17, §§1–3: Theorem 2.1, Definitions 3.1–3.2).
-/

public section

namespace Papers.arxiv_2102_08916

open Filter Matrix Set
open scoped Topology

/-! ### 1. Boundary Limit `λ⁺(0, ξ, ω)` and Lopatinski Definitions -/

/-- Boundary dispersion branch `λ⁺(0, ξ, ω)` obtained as the `η → 0⁺` limit of `λ⁺(η + iξ, ω)`
with signed shear coupling `ℓ₀`. -/
noncomputable def lamPlusBoundary (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ ω : ℝ) : ℂ :=
  lamPlusZero M ℱ ξ (if 0 ≤ ell0 ℱ then ω else -ω)

/-- Definitional equality for `lamPlusBoundary`. -/
theorem lamPlusBoundary_def : lamPlusBoundary = fun (M : ℝ) ℱ (ξ ω : ℝ) ↦
    lamPlusZero M ℱ ξ (if 0 ≤ ell0 ℱ then ω else -ω) := by rfl

/-- Evaluation formula for `lamPlusBoundary`. -/
@[simp] theorem lamPlusBoundary_apply (M ℱ ξ ω) :
    lamPlusBoundary M ℱ ξ ω = lamPlusZero M ℱ ξ (if 0 ≤ ell0 ℱ then ω else -ω) := by rfl

/-- Boundary convergence `λ⁺(η + iξ, ω) → lamPlusBoundary M ℱ ξ ω` as `η → 0⁺` under the
subsonic-supersonic bounds `M₁ < M < M_*`. -/
theorem tendsto_lamPlus_nhdsWithin_zero {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (ξ ω : ℝ) :
    Filter.Tendsto (fun η : ℝ ↦ lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) ω)
      (𝓝[>] 0) (𝓝 (lamPlusBoundary M ℱ ξ ω)) := by
  simpa only [lamPlus_apply, lamPlusBoundary_apply] using
    tendsto_lamPlusAbs_nhdsWithin_zero hMach ξ (if 0 ≤ ell0 ℱ then ω else -ω)

/-- Identification of the `η → 0⁺` filter limit `Filter.limUnder` of `λ⁺(η + iξ, ω)` with
`lamPlusBoundary M ℱ ξ ω` under `M₁ < M < M_*`. -/
theorem limUnder_lamPlus_eq {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (ξ ω : ℝ) :
    Filter.limUnder (𝓝[>] (0 : ℝ))
        (fun η : ℝ ↦ lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) ω) =
      lamPlusBoundary M ℱ ξ ω :=
  (tendsto_lamPlus_nhdsWithin_zero hMach ξ ω).limUnder_eq

/-- Lopatinski condition for the 1-shock linearized problem: the Lopatinski determinant does not
vanish for any `η > 0` and `(ξ, ω) ∈ ℝ²`. -/
noncomputable def SatisfiesLopatinskiCondition (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ξ ω : ℝ,
    (lopatinskiMat M R ℱ ((η : ℂ) + Complex.I * (ξ : ℂ))
      (lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) ω) ω).det ≠ 0

/-- Expansion of `SatisfiesLopatinskiCondition`. -/
@[simp] theorem satisfiesLopatinskiCondition_iff (M R ℱ) :
    SatisfiesLopatinskiCondition M R ℱ ↔
      ∀ η : ℝ, 0 < η → ∀ ξ ω : ℝ,
        (lopatinskiMat M R ℱ ((η : ℂ) + Complex.I * (ξ : ℂ))
          (lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) ω) ω).det ≠ 0 := by rfl

/-- Under `M₁ < M < M_*` and `0 < R`, the Lopatinski condition holds if and only if no nonzero
bounded half-space mode lies in `ker (s 𝔅₀ + i ω 𝔅₂ + 𝔅₃)` for any `η > 0` and `(ξ, ω) ∈ ℝ²`. -/
theorem satisfiesLopatinskiCondition_iff_noBoundedMode {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hR : 0 < R) :
    SatisfiesLopatinskiCondition M R ℱ ↔
      ∀ η : ℝ, 0 < η → ∀ ξ ω : ℝ,
        let s := (η : ℂ) + Complex.I * (ξ : ℂ)
        ∀ v : Fin 7 → ℂ, linBMat M R ℱ s ω *ᵥ v = 0 →
          SymmetricHyperbolic.IsBoundedHalfSpaceMode
            (SymmetricHyperbolic.halfSpaceSystemMatrix
              (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ ω) η) v →
          v = 0 := by
  rw [satisfiesLopatinskiCondition_iff]
  exact forall₂_congr fun η hη ↦ forall₂_congr fun ξ ω ↦
    lopatinskiMat_det_ne_zero_iff_noBoundedMode hMach hR hη ξ ω

/-- Uniform Lopatinski condition for the 1-shock linearized problem: the Lopatinski determinant
does not vanish for any `η ≥ 0` and `(ξ, ω) ∈ ℝ²` with `η² + ξ² + ω² ≠ 0`, using the boundary
limit `lim_{t → 0⁺} λ⁺(t + iξ, ω)` at `η = 0`. -/
noncomputable def SatisfiesUniformLopatinskiCondition (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    Prop :=
  ∀ η : ℝ, 0 ≤ η → ∀ ξ ω : ℝ, η ^ 2 + ξ ^ 2 + ω ^ 2 ≠ 0 →
    let s := (η : ℂ) + Complex.I * (ξ : ℂ)
    let lam := if η = 0
      then Filter.limUnder (𝓝[>] (0 : ℝ))
        (fun t : ℝ ↦ lamPlus M ℱ ((t : ℂ) + Complex.I * (ξ : ℂ)) ω)
      else lamPlus M ℱ s ω
    (lopatinskiMat M R ℱ s lam ω).det ≠ 0

/-- Expansion of `SatisfiesUniformLopatinskiCondition`. -/
@[simp] theorem satisfiesUniformLopatinskiCondition_iff (M R ℱ) :
    SatisfiesUniformLopatinskiCondition M R ℱ ↔
      ∀ η : ℝ, 0 ≤ η → ∀ ξ ω : ℝ, η ^ 2 + ξ ^ 2 + ω ^ 2 ≠ 0 →
        let s := (η : ℂ) + Complex.I * (ξ : ℂ)
        let lam := if η = 0
          then Filter.limUnder (𝓝[>] (0 : ℝ))
            (fun t : ℝ ↦ lamPlus M ℱ ((t : ℂ) + Complex.I * (ξ : ℂ)) ω)
          else lamPlus M ℱ s ω
        (lopatinskiMat M R ℱ s lam ω).det ≠ 0 := by rfl

/-- Equivalent formulation of `SatisfiesUniformLopatinskiCondition` replacing `Filter.limUnder` at
`η = 0` by `lamPlusBoundary M ℱ ξ ω`. -/
theorem satisfiesUniformLopatinskiCondition_iff_lamPlusBoundary {M R : ℝ}
    {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    SatisfiesUniformLopatinskiCondition M R ℱ ↔
      ∀ η : ℝ, 0 ≤ η → ∀ ξ ω : ℝ, η ^ 2 + ξ ^ 2 + ω ^ 2 ≠ 0 →
        let s := (η : ℂ) + Complex.I * (ξ : ℂ)
        let lam := if η = 0 then lamPlusBoundary M ℱ ξ ω else lamPlus M ℱ s ω
        (lopatinskiMat M R ℱ s lam ω).det ≠ 0 := by
  rw [satisfiesUniformLopatinskiCondition_iff]
  simp_rw [limUnder_lamPlus_eq hMach]

/-- Equivalence between the uniform Lopatinski condition and nonvanishing of the reduced boundary
polynomial `eq86Poly` on `{(η, ξ, ω) | η ≥ 0, η² + ξ² + ω² ≠ 0}`. -/
theorem satisfiesUniformLopatinskiCondition_iff_eq86Poly {M R : ℝ}
    {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hR : 0 < R) :
    SatisfiesUniformLopatinskiCondition M R ℱ ↔
      ∀ η : ℝ, 0 ≤ η → ∀ ξ ω : ℝ, η ^ 2 + ξ ^ 2 + ω ^ 2 ≠ 0 →
        let s := (η : ℂ) + Complex.I * (ξ : ℂ)
        let lam := if η = 0 then lamPlusBoundary M ℱ ξ ω else lamPlus M ℱ s ω
        eq86Poly M R ℱ s lam ω ≠ 0 := by
  rw [satisfiesUniformLopatinskiCondition_iff_lamPlusBoundary hMach]
  exact forall₂_congr fun η hη ↦ forall₃_congr fun ξ ω hnz ↦ by
    simpa only [lamPlusBoundary_apply] using
      lopatinskiMat_det_ne_zero_iff_eq86Poly hMach hR hη hnz

/-- A rectilinear shock background is uniformly stable if its dimensionless linearized problem
satisfies the uniform Lopatinski condition. -/
noncomputable def IsUniformlyStableShock (P : RectilinearShockParams) : Prop :=
  SatisfiesUniformLopatinskiCondition (machPlus P) (densityRatio P) (fcalMat P)

/-- Expansion of `IsUniformlyStableShock`. -/
@[simp] theorem isUniformlyStableShock_iff (P) :
    IsUniformlyStableShock P ↔
      SatisfiesUniformLopatinskiCondition (machPlus P) (densityRatio P) (fcalMat P) := by rfl

/-- A rectilinear shock background is weakly stable if its linearized problem satisfies the
Lopatinski condition but violates the uniform Lopatinski condition. -/
noncomputable def IsWeaklyStableShock (P : RectilinearShockParams) : Prop :=
  SatisfiesLopatinskiCondition (machPlus P) (densityRatio P) (fcalMat P) ∧
    ¬ SatisfiesUniformLopatinskiCondition (machPlus P) (densityRatio P) (fcalMat P)

/-- Expansion of `IsWeaklyStableShock`. -/
@[simp] theorem isWeaklyStableShock_iff (P) :
    IsWeaklyStableShock P ↔
      SatisfiesLopatinskiCondition (machPlus P) (densityRatio P) (fcalMat P) ∧
        ¬ SatisfiesUniformLopatinskiCondition (machPlus P) (densityRatio P) (fcalMat P) := by rfl

/-- A rectilinear shock background is violently unstable if its linearized problem violates the
Lopatinski condition. -/
noncomputable def IsViolentlyUnstableShock (P : RectilinearShockParams) : Prop :=
  ¬ SatisfiesLopatinskiCondition (machPlus P) (densityRatio P) (fcalMat P)

/-- Expansion of `IsViolentlyUnstableShock`. -/
@[simp] theorem isViolentlyUnstableShock_iff (P) :
    IsViolentlyUnstableShock P ↔
      ¬ SatisfiesLopatinskiCondition (machPlus P) (densityRatio P) (fcalMat P) := by rfl

/-! ### 2. Main Spectral Stability Characterization and Corollaries -/

/-- Spectral characterization of shock stability: under `M₁ < M < M_*` and `0 < R`, the
Lopatinski condition always holds, the uniform Lopatinski condition holds if and only if
`UniformStabilityCondition M R ℱ` holds, and failure of `UniformStabilityCondition` yields weak
stability. -/
theorem theorem_2_1_spectral {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < R)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    SatisfiesLopatinskiCondition M R ℱ ∧
    (SatisfiesUniformLopatinskiCondition M R ℱ ↔ UniformStabilityCondition M R ℱ) ∧
    (¬ UniformStabilityCondition M R ℱ →
      SatisfiesLopatinskiCondition M R ℱ ∧
        ¬ SatisfiesUniformLopatinskiCondition M R ℱ) := by
  have hLop : SatisfiesLopatinskiCondition M R ℱ :=
    (satisfiesLopatinskiCondition_iff M R ℱ).mpr fun η hη ξ ω ↦
      lopatinskiMat_det_ne_zero_of_eta_pos hMach hR hη ξ ω
  have hUnif : SatisfiesUniformLopatinskiCondition M R ℱ ↔ UniformStabilityCondition M R ℱ := by
    rw [satisfiesUniformLopatinskiCondition_iff_eq86Poly hMach hR,
      ← eq86Poly_lamPlusZero_ne_zero_iff hR hMach]
    constructor
    · intro h ξ ω hnz
      have hnz0 : (0 : ℝ) ^ 2 + ξ ^ 2 + ω ^ 2 ≠ 0 := by
        intro h0
        have hξ0 : ξ = 0 := by nlinarith [sq_nonneg ξ, sq_nonneg ω]
        have hω0 : ω = 0 := by nlinarith [sq_nonneg ξ, sq_nonneg ω]
        exact hnz (Prod.ext hξ0 hω0)
      simpa [lamPlusBoundary_apply] using h 0 le_rfl ξ ω hnz0
    · intro h η hη ξ ω hnz
      by_cases hη0 : η = 0
      · subst hη0
        have hxw : (ξ, ω) ≠ (0, 0) := fun hp ↦ by
          obtain ⟨rfl, rfl⟩ := hp
          exact hnz (by norm_num)
        simpa [lamPlusBoundary_apply] using h ξ ω hxw
      · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
        simpa [hη0] using no_violent_instability hR hMach (by simp [hη_pos]) ω
  exact ⟨hLop, hUnif, fun hnot ↦ ⟨hLop, fun hu ↦ hnot (hUnif.mp hu)⟩⟩

/-- Physical formulation of the stability characterization from hyperbolicity, positive normal
velocities, steady Rankine-Hugoniot relations, and Lax 1-shock inequalities. -/
theorem theorem_2_1_of_lax_conditions {P : RectilinearShockParams}
    (hHypP : IsHyperbolicState P.ρ P.statePlus)
    (hHypM : IsHyperbolicState P.ρ P.stateMinus)
    (hvP : 0 < P.v1Plus) (hvM : 0 < P.v1Minus) (hRH : SatisfiesSteadyRH P)
    (hLax : SatisfiesLaxOneShock P.ρ 0 0 P.statePlus P.stateMinus) :
    (SatisfiesDimensionlessLax (machPlus P) (machMinus P) (fcalMat P) ∧
      ¬ IsViolentlyUnstableShock P) ∧
    (IsUniformlyStableShock P ↔
      UniformStabilityCondition (machPlus P) (densityRatio P) (fcalMat P)) ∧
    (¬ UniformStabilityCondition (machPlus P) (densityRatio P) (fcalMat P) →
      IsWeaklyStableShock P) := by
  have hDimLax := satisfiesDimensionlessLax_of_rectilinearShock hHypP hHypM hvP hvM hRH hLax
  have hMach : Real.sqrt (m1Sq (fcalMat P)) < machPlus P ∧
      machPlus P < Real.sqrt (mStarSq (fcalMat P)) := by
    rcases (satisfiesDimensionlessLax_iff _ _ _).mp hDimLax with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  have hR : 0 < densityRatio P := by
    rw [densityRatio_apply]
    exact div_pos
      (by simpa only [RectilinearShockParams.statePlus_p] using
        ((isHyperbolicState_iff _ _).mp hHypP).1)
      (by simpa only [RectilinearShockParams.stateMinus_p] using
        ((isHyperbolicState_iff _ _).mp hHypM).1)
  obtain ⟨hLop, hUnif, hWeak⟩ := theorem_2_1_spectral hR hMach
  refine ⟨⟨hDimLax, ?_⟩, ?_, ?_⟩
  · rw [isViolentlyUnstableShock_iff, not_not]; exact hLop
  · rw [isUniformlyStableShock_iff]; exact hUnif
  · intro hnot; rw [isWeaklyStableShock_iff]; exact hWeak hnot

/-- Full stability characterization for any admissible rectilinear shock background, including the
equivalent stability criteria in elastic Mach and threshold forms. -/
theorem theorem_2_1_rectilinear_shock_stability (P : RectilinearShockParams)
    (hAdm : IsAdmissibleRectilinearShock P) :
    (SatisfiesDimensionlessLax (machPlus P) (machMinus P) (fcalMat P) ∧
      ¬ IsViolentlyUnstableShock P) ∧
    (IsUniformlyStableShock P ↔
      UniformStabilityCondition (machPlus P) (densityRatio P) (fcalMat P)) ∧
    (IsUniformlyStableShock P ↔
      UniformStabilityCondition1 (machPlus P) (densityRatio P) (fcalMat P)) ∧
    (IsUniformlyStableShock P ↔
      UniformStabilityConditionK (machPlus P) (densityRatio P) (fcalMat P)) ∧
    (¬ UniformStabilityCondition (machPlus P) (densityRatio P) (fcalMat P) →
      IsWeaklyStableShock P) := by
  rcases (isAdmissibleRectilinearShock_iff P).mp hAdm with
    ⟨_, hHypP, hHypM, hvP, hvM, _, _, _, hRH, hLax⟩
  obtain ⟨h1, hU, hW⟩ := theorem_2_1_of_lax_conditions hHypP hHypM hvP hvM hRH hLax
  rcases (satisfiesDimensionlessLax_iff _ _ _).mp h1.1 with ⟨hm1, hmStar, _⟩
  have hMach : Real.sqrt (m1Sq (fcalMat P)) < machPlus P ∧
      machPlus P < Real.sqrt (mStarSq (fcalMat P)) := ⟨hm1, hmStar⟩
  have hUK := uniformStabilityCondition_iff_k (R := densityRatio P) hMach
  have hU1K := uniformStabilityCondition1_iff_k (R := densityRatio P) hMach
  exact ⟨h1, hU, hU.trans (hUK.trans hU1K.symm), hU.trans hUK, hW⟩

/-- Strict positivity of the stabilizing elastic discriminant `dDiscrim` for every admissible
rectilinear shock background. -/
theorem dDiscrim_pos_of_admissible (P : RectilinearShockParams)
    (hAdm : IsAdmissibleRectilinearShock P) :
    0 < dDiscrim (machPlus P) (fcalMat P) := by
  have hDim := (theorem_2_1_rectilinear_shock_stability P hAdm).1.1
  rcases (satisfiesDimensionlessLax_iff _ _ _).mp hDim with ⟨h1, h2, _⟩
  exact dDiscrim_pos_of_det_ne_zero ⟨h1, h2⟩ (det_fcalMat_ne_zero_of_admissible hAdm)

/-- Specialization of the uniform stability criterion at zero deformation gradient (`ℱ = 0`),
recovering the classical Majda gas-dynamics condition `M² (R - 1) < 1`. -/
theorem uniformStabilityCondition_zero_fcal {M R : ℝ} (hM0 : 0 < M) (hM1 : M < 1) :
    UniformStabilityCondition M R 0 ↔ M ^ 2 * (R - 1) < 1 := by
  have hMach : Real.sqrt (m1Sq 0) < M ∧ M < Real.sqrt (mStarSq 0) := by
    simpa [m1Sq_apply, mStarSq_apply] using ⟨hM0, hM1⟩
  have hell : ell0 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by simp [ell0_apply]
  rw [uniformStabilityCondition_of_ell0_eq_zero hMach hell]
  simp only [kParam_apply, m1Sq_apply, m2Sq_apply, k2Param_apply, mStarSq_apply,
    Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sub_zero, div_one]
  constructor <;> intro h <;> linarith

/-- Any admissible rectilinear shock satisfying the compressive elastic Mach bound
`M̃² (R - 1) < 1` is uniformly stable. -/
theorem isUniformlyStableShock_of_compressive_bound (P : RectilinearShockParams)
    (hAdm : IsAdmissibleRectilinearShock P)
    (hbd : tildeMSq (machPlus P) (fcalMat P) * (densityRatio P - 1) < 1) :
    IsUniformlyStableShock P := by
  have hStab := theorem_2_1_rectilinear_shock_stability P hAdm
  rcases (satisfiesDimensionlessLax_iff _ _ _).mp hStab.1.1 with ⟨h1, h2, _⟩
  exact hStab.2.1.mpr (uniformStabilityCondition_of_compressive_bound ⟨h1, h2⟩ hbd)

/-- Any admissible rarefaction shock (`R ≤ 1`) is uniformly stable. -/
theorem isUniformlyStableShock_of_rarefaction (P : RectilinearShockParams)
    (hAdm : IsAdmissibleRectilinearShock P) (hR : densityRatio P ≤ 1) :
    IsUniformlyStableShock P := by
  have hStab := theorem_2_1_rectilinear_shock_stability P hAdm
  rcases (satisfiesDimensionlessLax_iff _ _ _).mp hStab.1.1 with ⟨h1, h2, _⟩
  exact hStab.2.1.mpr (uniformStabilityCondition_of_rarefaction ⟨h1, h2⟩ hR)

/-- Simplification of the uniform stability equivalence for admissible rectilinear shocks with
diagonal Cauchy-Green shear coupling (`ℓ₀ = 0`). -/
theorem isUniformlyStableShock_iff_of_ell0_eq_zero (P : RectilinearShockParams)
    (hAdm : IsAdmissibleRectilinearShock P) (hell : ell0 (fcalMat P) = 0) :
    IsUniformlyStableShock P ↔
      kParam (machPlus P) (densityRatio P) (fcalMat P) <
        machPlus P ^ 2 * k2Param (fcalMat P) / mStarSq (fcalMat P) + k2Param (fcalMat P) := by
  have hStab := theorem_2_1_rectilinear_shock_stability P hAdm
  rcases (satisfiesDimensionlessLax_iff _ _ _).mp hStab.1.1 with ⟨h1, h2, _⟩
  exact hStab.2.1.trans (uniformStabilityCondition_of_ell0_eq_zero ⟨h1, h2⟩ hell)

/-! ### 3. Second Transition `K ≥ K₃ + K₂` and Discrepancy Witnesses -/

private theorem lower_branch_Sstar (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    let ts := Real.sqrt (k3Param M ℱ) / betaParam M ℱ
    mStarSq ℱ * ts - |ell0 ℱ| = M * sigmaParam ℱ / betaParam M ℱ ∧
      M * (ts - xiStarMinus M ℱ) = sigmaParam ℱ / betaParam M ℱ ∧
      mStarSq ℱ * ts ^ 2 - 2 * |ell0 ℱ| * ts + k2Param ℱ = (sigmaParam ℱ / betaParam M ℱ) ^ 2 ∧
      mStarSq ℱ * betaSq M ℱ * ts ^ 2 - 2 * betaSq M ℱ * |ell0 ℱ| * ts +
        ell0 ℱ ^ 2 - M ^ 2 * k2Param ℱ = 0 := by
  have hm := m_pos hMach.1
  have hβsq := betaSq_pos hm.le hMach.2
  have hβ := betaParam_pos hm.le hMach.2
  have hms := mStarSq_pos ℱ
  have hm0 := hm.ne'
  have hms0 := hms.ne'
  have hβ0 := hβ.ne'
  have hts : Real.sqrt (k3Param M ℱ) / betaParam M ℱ =
      (M * sigmaParam ℱ + |ell0 ℱ| * betaParam M ℱ) / (betaParam M ℱ * mStarSq ℱ) := by
    rw [k3Param_apply, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by have := (sigmaParam_pos ℱ).le; positivity),
      Real.sqrt_sq hms.le, div_div, mul_comm (mStarSq ℱ)]
  have h1 := betaParam_sq hβsq.le
  have h3 := sigmaParam_sq ℱ
  have h4 := sq_abs (ell0 ℱ)
  have h2 : mStarSq ℱ = M ^ 2 + betaSq M ℱ := by rw [betaSq_apply]; ring
  have h5 : mStarSq ℱ * k2Param ℱ = sigmaParam ℱ ^ 2 + |ell0 ℱ| ^ 2 := by linarith
  have h6 : mStarSq ℱ = M ^ 2 + betaParam M ℱ ^ 2 := by linarith
  have hS : mStarSq ℱ * (Real.sqrt (k3Param M ℱ) / betaParam M ℱ) ^ 2 -
      2 * |ell0 ℱ| * (Real.sqrt (k3Param M ℱ) / betaParam M ℱ) + k2Param ℱ =
      (sigmaParam ℱ / betaParam M ℱ) ^ 2 := by
    rw [hts]; field_simp; linear_combination betaParam M ℱ ^ 2 * h5 - sigmaParam ℱ ^ 2 * h6
  refine ⟨by rw [hts]; field_simp; ring,
    by rw [xiStarMinus_apply, hts]; field_simp; rw [h6]; ring, hS, ?_⟩
  have hS' : betaSq M ℱ * (mStarSq ℱ * (Real.sqrt (k3Param M ℱ) / betaParam M ℱ) ^ 2 -
      2 * |ell0 ℱ| * (Real.sqrt (k3Param M ℱ) / betaParam M ℱ) + k2Param ℱ) =
      sigmaParam ℱ ^ 2 := by
    rw [hS, div_pow, ← h1, mul_div_cancel₀ _ (pow_ne_zero 2 hβ0)]
  linear_combination hS' + h3 + k2Param ℱ * h2

/-- Emergence of the lower hyperbolic boundary root `(iξ₁, iδ₁)` with `ξ₁ ≤ ξ_*⁻` and
`δ⁻(ξ₁) = δ₁` on the second transition threshold `K ≥ K₃ + K₂`. -/
theorem deltaMinus_root_exists_of_ge_k3_add_k2 {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    (hk : k3Param M ℱ + k2Param ℱ ≤ kParam M R ℱ) :
    let t₀ := Real.sqrt ((kParam M R ℱ - k2Param ℱ) / betaSq M ℱ)
    let δ₁ := -t₀
    let ξ₁ := t₀ - Real.sqrt (t₀ ^ 2 + (kParam M R ℱ - 2 * |ell0 ℱ| * t₀) / M ^ 2)
    ξ₁ ≤ xiStarMinus M ℱ ∧
    lamPlusZero M ℱ ξ₁ 1 = Complex.I * δ₁ ∧
    deltaMinus M ℱ ξ₁ = δ₁ ∧
    eq83Abs M ℱ (Complex.I * ξ₁) (Complex.I * δ₁) 1 = 0 ∧
    eq86Abs M R ℱ (Complex.I * ξ₁) (Complex.I * δ₁) 1 = 0 := by
  intro t₀ δ₁ ξ₁
  have hm := m_pos hMach.1
  have hβsq := betaSq_pos hm.le hMach.2
  have hβ := betaParam_pos hm.le hMach.2
  have hms := mStarSq_pos ℱ
  have hσ := sigmaParam_pos ℱ
  have hk3 : 0 < k3Param M ℱ := by rw [k3Param_apply]; positivity
  have hK_eq : kParam M R ℱ = k2Param ℱ + betaSq M ℱ * t₀ ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) hβsq.le), mul_div_cancel₀ _ hβsq.ne']; ring
  let ts := Real.sqrt (k3Param M ℱ) / betaParam M ℱ
  have hts_ge : ts ≤ t₀ := by
    dsimp [ts, t₀]
    rw [betaParam_apply, ← Real.sqrt_div hk3.le]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hβsq.le)
  have hβeq : betaSq M ℱ = mStarSq ℱ - M ^ 2 := betaSq_apply M ℱ
  have hnum_pos : 0 < mStarSq ℱ * t₀ ^ 2 - 2 * |ell0 ℱ| * t₀ + k2Param ℱ := by
    have hmul : mStarSq ℱ * (mStarSq ℱ * t₀ ^ 2 - 2 * |ell0 ℱ| * t₀ + k2Param ℱ) =
        (mStarSq ℱ * t₀ - |ell0 ℱ|) ^ 2 + sigmaParam ℱ ^ 2 := by
      have h1 := sigmaParam_sq ℱ
      have h2 := sq_abs (ell0 ℱ)
      linear_combination -h1 - h2
    have hpos : 0 < mStarSq ℱ * (mStarSq ℱ * t₀ ^ 2 - 2 * |ell0 ℱ| * t₀ + k2Param ℱ) := by
      rw [hmul]; positivity
    exact (mul_pos_iff_of_pos_left hms).mp hpos
  have hrad_pos : 0 < t₀ ^ 2 + (kParam M R ℱ - 2 * |ell0 ℱ| * t₀) / M ^ 2 := by
    have hid : M ^ 2 * (t₀ ^ 2 + (kParam M R ℱ - 2 * |ell0 ℱ| * t₀) / M ^ 2) =
        mStarSq ℱ * t₀ ^ 2 - 2 * |ell0 ℱ| * t₀ + k2Param ℱ := by
      rw [show M ^ 2 * (t₀ ^ 2 + (kParam M R ℱ - 2 * |ell0 ℱ| * t₀) / M ^ 2) =
        M ^ 2 * t₀ ^ 2 + kParam M R ℱ - 2 * |ell0 ℱ| * t₀ by
        field_simp [hm.ne']; ring, hK_eq, hβeq]
      ring
    nlinarith [sq_pos_of_pos hm]
  have hξ_sq : (t₀ - ξ₁) ^ 2 = t₀ ^ 2 + (kParam M R ℱ - 2 * |ell0 ℱ| * t₀) / M ^ 2 := by
    rw [show t₀ - ξ₁ = Real.sqrt (t₀ ^ 2 + (kParam M R ℱ - 2 * |ell0 ℱ| * t₀) / M ^ 2) by
      dsimp [ξ₁]; ring, Real.sq_sqrt hrad_pos.le]
  have hMξ_sq : M ^ 2 * (t₀ - ξ₁) ^ 2 = mStarSq ℱ * t₀ ^ 2 - 2 * |ell0 ℱ| * t₀ + k2Param ℱ := by
    rw [show M ^ 2 * (t₀ - ξ₁) ^ 2 = M ^ 2 * t₀ ^ 2 + kParam M R ℱ - 2 * |ell0 ℱ| * t₀ by
      rw [hξ_sq]; field_simp [hm.ne']; ring, hK_eq, hβeq]
    ring
  have hξ_lt : 0 < t₀ - ξ₁ := by
    dsimp [ξ₁]; linarith [Real.sqrt_pos.mpr hrad_pos]
  obtain ⟨hlin, hsum, hSs2, hquad0⟩ := lower_branch_Sstar M ℱ hMach
  have hξ_le : ξ₁ ≤ xiStarMinus M ℱ := by
    let S₀ := M * (t₀ - ξ₁)
    let Ss := M * (ts - xiStarMinus M ℱ)
    have hS0 : S₀ ^ 2 = mStarSq ℱ * t₀ ^ 2 - 2 * |ell0 ℱ| * t₀ + k2Param ℱ := by
      dsimp [S₀]; rw [mul_pow, hMξ_sq]
    have hSs : Ss ^ 2 = mStarSq ℱ * ts ^ 2 - 2 * |ell0 ℱ| * ts + k2Param ℱ := by
      dsimp [Ss]; rw [hsum, hSs2]
    have hMS : M * Ss = mStarSq ℱ * ts - |ell0 ℱ| := by dsimp [Ss]; rw [hsum, hlin]; ring
    have hdiff : S₀ ^ 2 - (Ss + M * (t₀ - ts)) ^ 2 = betaSq M ℱ * (t₀ - ts) ^ 2 := by
      linear_combination hS0 - hSs - 2 * (t₀ - ts) * hMS - (t₀ - ts) ^ 2 * hβeq
    have hle_sq : (Ss + M * (t₀ - ts)) ^ 2 ≤ S₀ ^ 2 := by
      linarith [mul_nonneg hβsq.le (sq_nonneg (t₀ - ts))]
    have hS0_nn : 0 ≤ S₀ := mul_nonneg hm.le hξ_lt.le
    exact le_of_mul_le_mul_left (by
      have : Ss + M * (t₀ - ts) ≤ S₀ := by nlinarith
      dsimp [Ss, S₀] at this
      linarith : M * ξ₁ ≤ M * xiStarMinus M ℱ) hm
  have h83 : eq83Abs M ℱ (Complex.I * ξ₁) (Complex.I * δ₁) 1 = 0 := by
    refine Complex.ext ?_ ?_
    · simp only [eq83Abs_apply, sq, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re]
      dsimp [δ₁]
      linear_combination -hMξ_sq
    · simp only [eq83Abs_apply, sq, Complex.add_re, Complex.add_im, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im]
      ring
  have h86 : eq86Abs M R ℱ (Complex.I * ξ₁) (Complex.I * δ₁) 1 = 0 := by
    refine Complex.ext ?_ ?_
    · simp only [eq86Abs_apply, sq, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re]
      dsimp [δ₁]
      linear_combination -hMξ_sq + hK_eq + t₀ ^ 2 * hβeq
    · simp only [eq86Abs_apply, sq, Complex.add_re, Complex.add_im, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im]
      ring
  have h4 := sq_abs (ell0 ℱ)
  have hq_sq : quadD M ℱ ξ₁ = (M ^ 2 * ξ₁ - |ell0 ℱ| + betaSq M ℱ * t₀) ^ 2 := by
    rw [quadD_apply]
    linear_combination betaSq M ℱ * hMξ_sq -
      (M ^ 2 * ξ₁ ^ 2 + betaSq M ℱ * t₀ ^ 2) * hβeq - h4
  have hsign : 0 ≤ M ^ 2 * ξ₁ - |ell0 ℱ| + betaSq M ℱ * t₀ := by
    have hlin_ts : 0 < mStarSq ℱ * ts - |ell0 ℱ| := by rw [hlin]; positivity
    have hlin_t0 : 0 < mStarSq ℱ * t₀ - |ell0 ℱ| := by nlinarith [hms, hts_ge]
    have hdiff : (mStarSq ℱ * t₀ - |ell0 ℱ|) ^ 2 - (M ^ 2 * (t₀ - ξ₁)) ^ 2 =
        mStarSq ℱ * betaSq M ℱ * t₀ ^ 2 - 2 * betaSq M ℱ * |ell0 ℱ| * t₀ +
          ell0 ℱ ^ 2 - M ^ 2 * k2Param ℱ := by
      rw [mul_pow, show (M ^ 2) ^ 2 * (t₀ - ξ₁) ^ 2 = M ^ 2 * (M ^ 2 * (t₀ - ξ₁) ^ 2) by ring,
        hMξ_sq, hβeq, ← h4]
      ring
    have hge : 0 ≤ (mStarSq ℱ * t₀ - |ell0 ℱ|) ^ 2 - (M ^ 2 * (t₀ - ξ₁)) ^ 2 := by
      rw [hdiff]
      have hfac : mStarSq ℱ * betaSq M ℱ * t₀ ^ 2 - 2 * betaSq M ℱ * |ell0 ℱ| * t₀ +
            ell0 ℱ ^ 2 - M ^ 2 * k2Param ℱ =
          betaSq M ℱ * (t₀ - ts) * ((mStarSq ℱ * t₀ - |ell0 ℱ|) + (mStarSq ℱ * ts - |ell0 ℱ|)) +
            (mStarSq ℱ * betaSq M ℱ * ts ^ 2 - 2 * betaSq M ℱ * |ell0 ℱ| * ts +
              ell0 ℱ ^ 2 - M ^ 2 * k2Param ℱ) := by ring
      rw [hfac, hquad0, add_zero]
      exact mul_nonneg (mul_nonneg hβsq.le (sub_nonneg.mpr hts_ge)) (by linarith)
    have hnn : 0 ≤ mStarSq ℱ * t₀ - |ell0 ℱ| - M ^ 2 * (t₀ - ξ₁) := by
      have hM_nn : 0 ≤ M ^ 2 * (t₀ - ξ₁) := mul_nonneg (sq_nonneg M) hξ_lt.le
      nlinarith only [hge, hlin_t0, hM_nn]
    rw [hβeq]; linarith
  have hdelta : deltaMinus M ℱ ξ₁ = δ₁ := by
    have hnum : M ^ 2 * ξ₁ - |ell0 ℱ| - (M ^ 2 * ξ₁ - |ell0 ℱ| + betaSq M ℱ * t₀) =
        -(betaSq M ℱ * t₀) := by ring
    rw [deltaMinus_apply, hq_sq, Real.sqrt_sq hsign, hnum, neg_div,
      mul_div_cancel_left₀ _ hβsq.ne']
  have hlam : lamPlusZero M ℱ ξ₁ 1 = Complex.I * δ₁ := by
    rw [lamPlusZero_one_eq_deltaMinus hMach hξ_le, hdelta]
  exact ⟨hξ_le, hlam, hdelta, h83, h86⟩

/-- Explicit admissible rectilinear shock background (`ρ(p) = 1 + 25/24 p`, `p⁺ = 1`, `p⁻ = 0`,
`R = 49/24`, `M = 5/7`, `ℱ = diag(1/7, 25/7)`) satisfying `K = K₃ + K₁ < K₃ + K₂`. -/
noncomputable def k3k1SampleShockParams : RectilinearShockParams where
  ρ p := 1 + 25 / 24 * p
  pPlus := 1
  pMinus := 0
  v1Plus := 5 / 7 * Real.sqrt (24 / 25)
  v1Minus := 35 / 24 * Real.sqrt (24 / 25)
  FPlus := diagonal ![1 / 7 * Real.sqrt (24 / 25), 25 / 7 * Real.sqrt (24 / 25)]
  FMinus := diagonal ![7 / 24 * Real.sqrt (24 / 25), 25 / 7 * Real.sqrt (24 / 25)]

/-- Definitional equality for `k3k1SampleShockParams`. -/
theorem k3k1SampleShockParams_def : k3k1SampleShockParams =
    ⟨fun p ↦ 1 + 25 / 24 * p, 1, 0, 5 / 7 * Real.sqrt (24 / 25), 35 / 24 * Real.sqrt (24 / 25),
      diagonal ![1 / 7 * Real.sqrt (24 / 25), 25 / 7 * Real.sqrt (24 / 25)],
      diagonal ![7 / 24 * Real.sqrt (24 / 25), 25 / 7 * Real.sqrt (24 / 25)]⟩ := by rfl

/-- Equation-of-state projection for `k3k1SampleShockParams`. -/
@[simp] theorem k3k1SampleShockParams_rho :
    k3k1SampleShockParams.ρ = fun p ↦ 1 + 25 / 24 * p := by rfl

/-- Downstream pressure projection for `k3k1SampleShockParams`. -/
@[simp] theorem k3k1SampleShockParams_pPlus : k3k1SampleShockParams.pPlus = 1 := by rfl

/-- Upstream pressure projection for `k3k1SampleShockParams`. -/
@[simp] theorem k3k1SampleShockParams_pMinus : k3k1SampleShockParams.pMinus = 0 := by rfl

/-- Downstream normal velocity projection for `k3k1SampleShockParams`. -/
@[simp] theorem k3k1SampleShockParams_v1Plus :
    k3k1SampleShockParams.v1Plus = 5 / 7 * Real.sqrt (24 / 25) := by rfl

/-- Upstream normal velocity projection for `k3k1SampleShockParams`. -/
@[simp] theorem k3k1SampleShockParams_v1Minus :
    k3k1SampleShockParams.v1Minus = 35 / 24 * Real.sqrt (24 / 25) := by rfl

/-- Downstream deformation gradient projection for `k3k1SampleShockParams`. -/
@[simp] theorem k3k1SampleShockParams_FPlus :
    k3k1SampleShockParams.FPlus =
      diagonal ![1 / 7 * Real.sqrt (24 / 25), 25 / 7 * Real.sqrt (24 / 25)] := by rfl

/-- Upstream deformation gradient projection for `k3k1SampleShockParams`. -/
@[simp] theorem k3k1SampleShockParams_FMinus :
    k3k1SampleShockParams.FMinus =
      diagonal ![7 / 24 * Real.sqrt (24 / 25), 25 / 7 * Real.sqrt (24 / 25)] := by rfl

private theorem k3k1SampleShockParams_deriv (x : ℝ) :
    deriv (fun p : ℝ ↦ 1 + 25 / 24 * p) x = 25 / 24 := by
  have hd : HasDerivAt (fun p : ℝ ↦ 1 + 25 / 24 * p) (0 + 25 / 24 * 1) x :=
    (hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul (25 / 24))
  rw [hd.deriv]; ring

/-- Non-vacuity check: `k3k1SampleShockParams` is an admissible rectilinear 1-shock. -/
theorem isAdmissibleRectilinearShock_k3k1Sample :
    IsAdmissibleRectilinearShock k3k1SampleShockParams := by
  have hderiv := k3k1SampleShockParams_deriv
  have hsq24 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hsq25 : Real.sqrt 25 ^ 2 = 25 := Real.sq_sqrt (by norm_num)
  have h24 : Real.sqrt 24 ≠ 0 := by positivity
  have h25 : Real.sqrt 25 ≠ 0 := by positivity
  have hcd : ContDiff ℝ 2 (fun p : ℝ ↦ 1 + 25 / 24 * p) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  rw [isAdmissibleRectilinearShock_iff]
  refine ⟨hcd, by simp [hderiv]; norm_num, by simp [hderiv],
    by rw [k3k1SampleShockParams_v1Plus]; positivity,
    by rw [k3k1SampleShockParams_v1Minus]; positivity,
    by simp, ?_, ?_, (satisfiesSteadyRH_iff _).mpr ⟨?_, ?_,
      fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp; ring⟩,
    (satisfiesLaxOneShock_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · suffices (1 + 25 / 24 : ℝ) * (7⁻¹ * (Real.sqrt 24 / Real.sqrt 25) *
        (25 / 7 * (Real.sqrt 24 / Real.sqrt 25))) = 1 by
      simpa [rhoDetF_apply, det_diagonal]
    field_simp; nlinarith [hsq24, hsq25]
  · suffices (7 / 24 : ℝ) * (Real.sqrt 24 / Real.sqrt 25) *
        (25 / 7 * (Real.sqrt 24 / Real.sqrt 25)) = 1 by
      simpa [rhoDetF_apply, det_diagonal]
    field_simp; nlinarith [hsq24, hsq25]
  · suffices (1 + 25 / 24 : ℝ) =
        35 / 24 * (Real.sqrt 24 / Real.sqrt 25) / (5 / 7 * (Real.sqrt 24 / Real.sqrt 25)) by
      simpa
    field_simp; norm_num
  · suffices (1 + 25 / 24 : ℝ) * ((5 / 7 * (Real.sqrt 24 / Real.sqrt 25)) ^ 2 -
        (7⁻¹ * (Real.sqrt 24 / Real.sqrt 25)) ^ 2) * (25 / 24) = 1 by
      simpa
    field_simp; nlinarith [hsq24, hsq25]
  · suffices Real.sqrt ((25 / 24 : ℝ)⁻¹ + (7 / 24 * (Real.sqrt 24 / Real.sqrt 25)) ^ 2) <
        35 / 24 * (Real.sqrt 24 / Real.sqrt 25) by
      simpa [hderiv] using this
    exact (Real.sqrt_lt' (by positivity)).mpr (by field_simp; nlinarith [hsq24, hsq25])
  · suffices Real.sqrt ((7⁻¹ * (Real.sqrt 24 / Real.sqrt 25)) ^ 2) <
        5 / 7 * (Real.sqrt 24 / Real.sqrt 25) by
      simpa using this
    exact (Real.sqrt_lt' (by positivity)).mpr (by field_simp; nlinarith [hsq24, hsq25])
  · suffices 5 / 7 * (Real.sqrt 24 / Real.sqrt 25) <
        Real.sqrt ((25 / 24 : ℝ)⁻¹ + (7⁻¹ * (Real.sqrt 24 / Real.sqrt 25)) ^ 2) by
      simpa [hderiv] using this
    exact Real.lt_sqrt_of_sq_lt (by field_simp; nlinarith [hsq24, hsq25])

/-- Counterexample refuting the printed second-transition formula `K ≥ K₃ + K₁` on the
admissible rectilinear shock `k3k1SampleShockParams`: we have `K = K₃ + K₁ < K₃ + K₂`, yet
`eq86Poly` has no root along the lower hyperbolic branch `ξ ≤ ξ_*⁻`. -/
theorem printed_k3_add_k1_erratum_witness :
    let P := k3k1SampleShockParams
    let M := machPlus P
    let R := densityRatio P
    let ℱ := fcalMat P
    IsAdmissibleRectilinearShock P ∧
    kParam M R ℱ = k3Param M ℱ + k1Param M ℱ ∧
    kParam M R ℱ < k3Param M ℱ + k2Param ℱ ∧
    ∀ ξ : ℝ, ξ ≤ xiStarMinus M ℱ →
      eq86Poly M R ℱ (Complex.I * ξ) (Complex.I * deltaMinus M ℱ ξ) 1 ≠ 0 := by
  dsimp only
  have hAdm := isAdmissibleRectilinearShock_k3k1Sample
  have hderiv := k3k1SampleShockParams_deriv
  have h24 : Real.sqrt 24 ≠ 0 := by positivity
  have h25 : Real.sqrt 25 ≠ 0 := by positivity
  have hM : machPlus k3k1SampleShockParams = 5 / 7 := by
    simp [machPlus_apply, hderiv]
  have hR : densityRatio k3k1SampleShockParams = 49 / 24 := by
    simp [densityRatio_apply]; norm_num
  have hF : fcalMat k3k1SampleShockParams = diagonal ![1 / 7, 25 / 7] := by
    ext i j
    fin_cases i <;> fin_cases j
    · suffices Real.sqrt 25 / Real.sqrt 24 * (7⁻¹ * (Real.sqrt 24 / Real.sqrt 25)) = 7⁻¹ by
        simpa [fcalMat_apply, hderiv]
      field_simp
    · simp [fcalMat_apply]
    · simp [fcalMat_apply]
    · suffices Real.sqrt 25 / Real.sqrt 24 * (25 / 7 * (Real.sqrt 24 / Real.sqrt 25)) = 25 / 7 by
        simpa [fcalMat_apply, hderiv]
      field_simp
  set M : ℝ := 5 / 7
  set R : ℝ := 49 / 24
  set ℱ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 7, 25 / 7]
  rw [hM, hR, hF]
  have hm1 : m1Sq ℱ = 1 / 49 := by simp [ℱ, m1Sq_apply]; norm_num
  have hm2 : m2Sq ℱ = 625 / 49 := by simp [ℱ, m2Sq_apply]; norm_num
  have hms : mStarSq ℱ = 50 / 49 := by simp [ℱ, mStarSq_apply, m1Sq_apply]; norm_num
  have hell : ell0 ℱ = 0 := by simp [ℱ, ell0_apply]
  have hk2 : k2Param ℱ = 674 / 49 := by rw [k2Param_apply, hm2]; norm_num
  have hσ2 : sigmaParam ℱ ^ 2 = 33700 / 2401 := by
    rw [sigmaParam_sq, hms, hk2, hell]; norm_num
  have hk : kParam M R ℱ = 674 / 49 := by rw [kParam_apply, hm1, hm2]; norm_num [M, R]
  have hk1 : k1Param M ℱ = 337 / 49 := by
    rw [k1Param_apply, hell, abs_zero, zero_mul, sub_zero, mul_pow, hσ2, hms]; norm_num [M]
  have hk3 : k3Param M ℱ = 337 / 49 := by
    rw [k3Param_apply, hell, abs_zero, zero_mul, add_zero, mul_pow, hσ2, hms]; norm_num [M]
  have hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ) := by
    rw [hm1, hms]
    exact ⟨(Real.sqrt_lt' (by norm_num)).mpr (by norm_num [M]),
      Real.lt_sqrt_of_sq_lt (by norm_num [M])⟩
  refine ⟨hAdm, by linarith, by linarith, fun ξ hξ h86 ↦ ?_⟩
  set δ := deltaMinus M ℱ ξ
  have hlam : lamPlusZero M ℱ ξ 1 = Complex.I * δ :=
    lamPlusZero_one_eq_deltaMinus hMach hξ
  have h83 : eq83Poly M ℱ (Complex.I * ξ) (Complex.I * δ) 1 = 0 := by
    rw [eq83Poly_eq_eq83Abs, show (if 0 ≤ ell0 ℱ then (1 : ℝ) else -1) = 1 by
      rw [hell]; simp, ← hlam]
    exact eq83Abs_lamPlusZero hMach ξ 1
  have hre83 : -(M ^ 2 * (ξ + δ) ^ 2) + mStarSq ℱ * δ ^ 2 + k2Param ℱ = 0 := by
    have h := congrArg Complex.re h83
    simp only [eq83Poly_apply, hell, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, sq,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h
    linarith
  have hre86 : -(M ^ 2 * (ξ + δ) ^ 2) + M ^ 2 * δ ^ 2 + kParam M R ℱ = 0 := by
    have h := congrArg Complex.re h86
    simp only [eq86Poly_apply, hell, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, sq,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h
    linarith
  have hδ0 : δ = 0 := by
    have hsq0 : 25 / 49 * δ ^ 2 = 0 := by rw [hms, hk2] at hre83; rw [hk] at hre86; linarith
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsq0).resolve_left (by norm_num))
  have hδ_le := deltaMinus_le_neg_sqrt_k3_div_beta hMach hξ
  have hk3_pos : 0 < k3Param M ℱ := by linarith
  have hβ_pos : 0 < betaParam M ℱ := betaParam_pos (m_pos hMach.1).le hMach.2
  have hneg : -(Real.sqrt (k3Param M ℱ) / betaParam M ℱ) < 0 :=
    neg_lt_zero.mpr (div_pos (Real.sqrt_pos.mpr hk3_pos) hβ_pos)
  change δ ≤ -(Real.sqrt (k3Param M ℱ) / betaParam M ℱ) at hδ_le
  linarith

/-- Explicit rational admissible non-diagonal rectilinear shock background (`ρ(p) = 1 + p`,
`p⁺ = 1`, `p⁻ = 0`, `R = 2`, `M = 1`, `ℱ = !![1/2, 1/2; 0, 1]`, `ℓ₀ = 1/2 ≠ 0`). -/
noncomputable def shearSampleShockParams : RectilinearShockParams where
  ρ p := 1 + p
  pPlus := 1
  pMinus := 0
  v1Plus := 1
  v1Minus := 2
  FPlus := !![1 / 2, 1 / 2; 0, 1]
  FMinus := !![1, 1; 0, 1]

/-- Definitional equality for `shearSampleShockParams`. -/
theorem shearSampleShockParams_def : shearSampleShockParams =
    ⟨fun p ↦ 1 + p, 1, 0, 1, 2, !![1 / 2, 1 / 2; 0, 1], !![1, 1; 0, 1]⟩ := by rfl

/-- Equation-of-state projection for `shearSampleShockParams`. -/
@[simp] theorem shearSampleShockParams_rho :
    shearSampleShockParams.ρ = fun p ↦ 1 + p := by rfl

/-- Downstream pressure projection for `shearSampleShockParams`. -/
@[simp] theorem shearSampleShockParams_pPlus : shearSampleShockParams.pPlus = 1 := by rfl

/-- Upstream pressure projection for `shearSampleShockParams`. -/
@[simp] theorem shearSampleShockParams_pMinus : shearSampleShockParams.pMinus = 0 := by rfl

/-- Downstream normal velocity projection for `shearSampleShockParams`. -/
@[simp] theorem shearSampleShockParams_v1Plus : shearSampleShockParams.v1Plus = 1 := by rfl

/-- Upstream normal velocity projection for `shearSampleShockParams`. -/
@[simp] theorem shearSampleShockParams_v1Minus : shearSampleShockParams.v1Minus = 2 := by rfl

/-- Downstream deformation gradient projection for `shearSampleShockParams`. -/
@[simp] theorem shearSampleShockParams_FPlus :
    shearSampleShockParams.FPlus = !![1 / 2, 1 / 2; 0, 1] := by rfl

/-- Upstream deformation gradient projection for `shearSampleShockParams`. -/
@[simp] theorem shearSampleShockParams_FMinus :
    shearSampleShockParams.FMinus = !![1, 1; 0, 1] := by rfl

/-- Non-vacuity check: `shearSampleShockParams` is an admissible non-diagonal rectilinear
1-shock with `ℓ₀ ≠ 0`. -/
theorem isAdmissibleRectilinearShock_shearSample :
    IsAdmissibleRectilinearShock shearSampleShockParams := by
  have hderiv : ∀ x : ℝ, deriv (fun p : ℝ ↦ 1 + p) x = 1 := fun _ ↦ deriv_const_add_id 1
  rw [isAdmissibleRectilinearShock_iff]
  refine ⟨contDiff_const.add contDiff_id, by simp [hderiv], by simp [hderiv], by norm_num,
    by norm_num, by simp, by simp [rhoDetF_apply, det_fin_two]; norm_num,
    by simp [rhoDetF_apply, det_fin_two], (satisfiesSteadyRH_iff _).mpr ⟨by simp; norm_num,
      by simp; norm_num, fun j ↦ by fin_cases j <;> simp,
      fun j ↦ by fin_cases j <;> simp <;> norm_num⟩,
    (satisfiesLaxOneShock_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · suffices Real.sqrt (1 + 1 ^ 2 + 1 ^ 2) < (2 : ℝ) by simpa [hderiv] using this
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  · suffices Real.sqrt ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) < 1 by simpa using this
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  · suffices (1 : ℝ) < Real.sqrt (1 + (1 / 2) ^ 2 + (1 / 2) ^ 2) by simpa [hderiv] using this
    exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Admissible-shock discrepancy witness for `main.tex` (`arXiv:2102.08916v1`, §3, lines 432–434):
on `shearSampleShockParams` (which satisfies `IsAdmissibleRectilinearShock` and has `ℓ₀ ≠ 0`),
`uTilde0Printed` fails `(34)`. -/
theorem uTilde0Printed_erratum_witness :
    let P := shearSampleShockParams
    IsAdmissibleRectilinearShock P ∧ ell0 (fcalMat P) ≠ 0 ∧
      linBMat (machPlus P) (densityRatio P) (fcalMat P) 1 0 *ᵥ
        uTilde0Printed (machPlus P) (densityRatio P) (fcalMat P) 1 0 ≠ 0 := by
  have hderiv : deriv (fun p : ℝ ↦ 1 + p) 1 = 1 := deriv_const_add_id 1
  have hM : machPlus shearSampleShockParams = 1 := by simp [machPlus_apply, hderiv]
  have hR : densityRatio shearSampleShockParams = 2 := by simp [densityRatio_apply]; norm_num
  have hF : fcalMat shearSampleShockParams = !![1 / 2, 1 / 2; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fcalMat_apply, hderiv]
  refine ⟨isAdmissibleRectilinearShock_shearSample, ?_, ?_⟩
  · rw [hF]; simp [ell0_apply]
  · rw [hM, hR, hF]; exact uTilde0Printed_mulVec_ne_zero.2.2.2

/-- Admissible-shock discrepancy witness for `main.tex` (`arXiv:2102.08916v1`, §3, line 438):
on `sampleShockParams` (which satisfies `IsAdmissibleRectilinearShock`), `a1UTilde0Printed`
disagrees with `𝒜₁ Ũ₀`. -/
theorem a1UTilde0Printed_erratum_witness :
    let P := sampleShockParams
    IsAdmissibleRectilinearShock P ∧
      a1UTilde0Printed (machPlus P) (densityRatio P) (fcalMat P) 0 1 ≠
        linA₁C (machPlus P) (fcalMat P) *ᵥ
          uTilde0 (machPlus P) (densityRatio P) (fcalMat P) 0 1 := by
  have hderiv : deriv (fun p : ℝ ↦ 1 + p) 1 = 1 := deriv_const_add_id 1
  have hM : machPlus sampleShockParams = Real.sqrt 3 / 2 := by simp [machPlus_apply, hderiv]
  have hR : densityRatio sampleShockParams = 2 := by simp [densityRatio_apply]; norm_num
  have hF : fcalMat sampleShockParams = diagonal ![1 / 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fcalMat_apply, hderiv]
  refine ⟨isAdmissibleRectilinearShock_sample, ?_⟩
  rw [hM, hR, hF]
  exact a1UTilde0Printed_ne.2.2.2

/-! ### 4. Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for smooth constraint preservation: the constant piecewise shock
determined by `sampleShockParams` on `[0, 1]` satisfies every hypothesis and conclusion of
constraint preservation. -/
theorem proposition_1_1_sample_nonvacuous :
    let ρ := sampleShockParams.ρ
    let UPlus : ℝ → (Fin 2 → ℝ) → ElastodynamicsState :=
      fun _ _ ↦ sampleShockParams.statePlus
    let UMinus : ℝ → (Fin 2 → ℝ) → ElastodynamicsState :=
      fun _ _ ↦ sampleShockParams.stateMinus
    let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
    IsSmoothShockSolution ρ 1 UPlus UMinus φ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂,
      massFlux ρ (phiDt φ t x₂) (phiDx₂ φ t x₂) (UPlus t ![φ (t, x₂), x₂]) ≠ 0) ∧
    (∀ x ∈ omegaPlus φ 0, divRhoF1 ρ (UPlus 0) x = 0) ∧
    (∀ x ∈ omegaPlus φ 0, divRhoF2 ρ (UPlus 0) x = 0) ∧
    (∀ x ∈ omegaMinus φ 0, divRhoF1 ρ (UMinus 0) x = 0) ∧
    (∀ x ∈ omegaMinus φ 0, divRhoF2 ρ (UMinus 0) x = 0) ∧
    (∀ x ∈ omegaPlus φ 0, rhoDetF ρ (UPlus 0 x) = 1) ∧
    (∀ x ∈ omegaMinus φ 0, rhoDetF ρ (UMinus 0 x) = 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ omegaPlus φ t, divRhoF1 ρ (UPlus t) x = 0 ∧ divRhoF2 ρ (UPlus t) x = 0) ∧
      (∀ x ∈ omegaMinus φ t, divRhoF1 ρ (UMinus t) x = 0 ∧ divRhoF2 ρ (UMinus t) x = 0) ∧
      (∀ x ∈ omegaPlus φ t, rhoDetF ρ (UPlus t x) = 1) ∧
      (∀ x ∈ omegaMinus φ t, rhoDetF ρ (UMinus t x) = 1)) := by
  dsimp only
  have hSol := isSmoothShockSolution_sample
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂,
      massFlux sampleShockParams.ρ (phiDt (fun _ ↦ (0 : ℝ)) t x₂)
        (phiDx₂ (fun _ ↦ (0 : ℝ)) t x₂) sampleShockParams.statePlus ≠ 0 := by
    intro t _ x₂
    simp [massFlux_apply, vNormal_apply, phiDt_apply, phiDx₂_apply, deriv_const]
  have hDiv1P : ∀ x ∈ omegaPlus (fun _ ↦ (0 : ℝ)) 0,
      divRhoF1 sampleShockParams.ρ (fun _ ↦ sampleShockParams.statePlus) x = 0 := by
    intro x _; simp [divRhoF1_apply, planarDiv_apply, deriv_const]
  have hDiv2P : ∀ x ∈ omegaPlus (fun _ ↦ (0 : ℝ)) 0,
      divRhoF2 sampleShockParams.ρ (fun _ ↦ sampleShockParams.statePlus) x = 0 := by
    intro x _; simp [divRhoF2_apply, planarDiv_apply, deriv_const]
  have hDiv1M : ∀ x ∈ omegaMinus (fun _ ↦ (0 : ℝ)) 0,
      divRhoF1 sampleShockParams.ρ (fun _ ↦ sampleShockParams.stateMinus) x = 0 := by
    intro x _; simp [divRhoF1_apply, planarDiv_apply, deriv_const]
  have hDiv2M : ∀ x ∈ omegaMinus (fun _ ↦ (0 : ℝ)) 0,
      divRhoF2 sampleShockParams.ρ (fun _ ↦ sampleShockParams.stateMinus) x = 0 := by
    intro x _; simp [divRhoF2_apply, planarDiv_apply, deriv_const]
  have hDetP : ∀ x ∈ omegaPlus (fun _ ↦ (0 : ℝ)) 0,
      rhoDetF sampleShockParams.ρ sampleShockParams.statePlus = 1 := by
    intro x _; simp [rhoDetF_apply, det_diagonal]; norm_num
  have hDetM : ∀ x ∈ omegaMinus (fun _ ↦ (0 : ℝ)) 0,
      rhoDetF sampleShockParams.ρ sampleShockParams.stateMinus = 1 := by
    intro x _; simp [rhoDetF_apply, det_one]
  exact ⟨hSol, hm, hDiv1P, hDiv2P, hDiv1M, hDiv2M, hDetP, hDetM,
    proposition_1_1_constraint_preservation hSol hm hDiv1P hDiv2P hDiv1M hDiv2M hDetP hDetM⟩

/-- Joint non-vacuity witness for uniform stability: `sampleShockParams` is admissible and
uniformly stable both spectrally and algebraically. -/
theorem uniformlyStable_sample_nonvacuous :
    IsAdmissibleRectilinearShock sampleShockParams ∧
    IsUniformlyStableShock sampleShockParams ∧
    UniformStabilityCondition (machPlus sampleShockParams) (densityRatio sampleShockParams)
      (fcalMat sampleShockParams) := by
  have hAdm := isAdmissibleRectilinearShock_sample
  have hUsc := uniformStabilityCondition_sample
  exact ⟨hAdm, (theorem_2_1_rectilinear_shock_stability sampleShockParams hAdm).2.1.mpr hUsc, hUsc⟩

/-- Explicit rational admissible weakly stable rectilinear shock background with equation of
state `ρ(p) = 1 + p + 5 p³`, `p⁺ = 1`, `p⁻ = 0`, `R = 7`, `v₁⁺ = 169 / 168`, `v₁⁻ = 169 / 24`,
`F⁺ = diag(167 / 168, 24 / 167)`, and `F⁻ = diag(167 / 24, 24 / 167)`. -/
noncomputable def weakSampleShockParams : RectilinearShockParams where
  ρ p := 1 + p + 5 * p ^ 3
  pPlus := 1
  pMinus := 0
  v1Plus := 169 / 168
  v1Minus := 169 / 24
  FPlus := diagonal ![167 / 168, 24 / 167]
  FMinus := diagonal ![167 / 24, 24 / 167]

/-- Definitional equality for `weakSampleShockParams`. -/
theorem weakSampleShockParams_def : weakSampleShockParams =
    ⟨fun p ↦ 1 + p + 5 * p ^ 3, 1, 0, 169 / 168, 169 / 24,
      diagonal ![167 / 168, 24 / 167], diagonal ![167 / 24, 24 / 167]⟩ := by rfl

/-- Equation-of-state projection for `weakSampleShockParams`. -/
@[simp] theorem weakSampleShockParams_rho :
    weakSampleShockParams.ρ = fun p ↦ 1 + p + 5 * p ^ 3 := by rfl

/-- Downstream pressure projection for `weakSampleShockParams`. -/
@[simp] theorem weakSampleShockParams_pPlus : weakSampleShockParams.pPlus = 1 := by rfl

/-- Upstream pressure projection for `weakSampleShockParams`. -/
@[simp] theorem weakSampleShockParams_pMinus : weakSampleShockParams.pMinus = 0 := by rfl

/-- Downstream normal velocity projection for `weakSampleShockParams`. -/
@[simp] theorem weakSampleShockParams_v1Plus : weakSampleShockParams.v1Plus = 169 / 168 := by rfl

/-- Upstream normal velocity projection for `weakSampleShockParams`. -/
@[simp] theorem weakSampleShockParams_v1Minus : weakSampleShockParams.v1Minus = 169 / 24 := by rfl

/-- Downstream deformation gradient projection for `weakSampleShockParams`. -/
@[simp] theorem weakSampleShockParams_FPlus :
    weakSampleShockParams.FPlus = diagonal ![167 / 168, 24 / 167] := by rfl

/-- Upstream deformation gradient projection for `weakSampleShockParams`. -/
@[simp] theorem weakSampleShockParams_FMinus :
    weakSampleShockParams.FMinus = diagonal ![167 / 24, 24 / 167] := by rfl

private theorem weakSampleShockParams_deriv (x : ℝ) :
    deriv (fun p : ℝ ↦ 1 + p + 5 * p ^ 3) x = 1 + 15 * x ^ 2 := by
  have hd : HasDerivAt (fun p : ℝ ↦ 1 + p + 5 * p ^ 3) (0 + 1 + 5 * (3 * x ^ 2)) x :=
    ((hasDerivAt_const x 1).add (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).const_mul 5)
  rw [hd.deriv]; ring

/-- Non-vacuity check: `weakSampleShockParams` is an admissible rectilinear 1-shock. -/
theorem isAdmissibleRectilinearShock_weakSample :
    IsAdmissibleRectilinearShock weakSampleShockParams := by
  have hderiv := weakSampleShockParams_deriv
  have hcd : ContDiff ℝ 2 (fun p : ℝ ↦ 1 + p + 5 * p ^ 3) :=
    (contDiff_const.add contDiff_id).add (contDiff_const.mul (contDiff_id.pow 3))
  rw [isAdmissibleRectilinearShock_iff]
  refine ⟨hcd, by simp [hderiv]; norm_num, by simp [hderiv],
    by rw [weakSampleShockParams_v1Plus]; positivity,
    by rw [weakSampleShockParams_v1Minus]; positivity,
    by simp; norm_num,
    by simp [rhoDetF_apply, det_diagonal]; norm_num,
    by simp [rhoDetF_apply, det_diagonal],
    (satisfiesSteadyRH_iff _).mpr ⟨by simp; norm_num, by simp; norm_num,
      fun j ↦ by fin_cases j <;> simp,
      fun j ↦ by fin_cases j <;> simp; norm_num⟩,
    (satisfiesLaxOneShock_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · suffices Real.sqrt (1 / (1 + 15 * (0 : ℝ) ^ 2) * (1 + 0 ^ 2) + (167 / 24) ^ 2 + 0 ^ 2) <
        169 / 24 by
      simpa [hderiv] using this
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  · suffices Real.sqrt ((167 / 168 : ℝ) ^ 2 + 0 ^ 2) < 169 / 168 by simpa using this
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  · suffices (169 / 168 : ℝ) <
        Real.sqrt (1 / (1 + 15 * (1 : ℝ) ^ 2) * (1 + 0 ^ 2) + (167 / 168) ^ 2 + 0 ^ 2) by
      simpa [hderiv] using this
    exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Joint non-vacuity witness for weak stability: `weakSampleShockParams` is an admissible
rectilinear shock satisfying the Lopatinski condition while violating the uniform Lopatinski
condition and `UniformStabilityCondition`. -/
theorem weaklyStable_sample_nonvacuous :
    IsAdmissibleRectilinearShock weakSampleShockParams ∧
    IsWeaklyStableShock weakSampleShockParams ∧
    ¬ UniformStabilityCondition (machPlus weakSampleShockParams)
      (densityRatio weakSampleShockParams) (fcalMat weakSampleShockParams) := by
  have hAdm := isAdmissibleRectilinearShock_weakSample
  have hThm := theorem_2_1_rectilinear_shock_stability weakSampleShockParams hAdm
  rcases (satisfiesDimensionlessLax_iff _ _ _).mp hThm.1.1 with ⟨hm1, hmStar, _⟩
  have hderiv := weakSampleShockParams_deriv
  have hsqrt16 : Real.sqrt (1 + 15 : ℝ) = 4 := by
    rw [show (1 + 15 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hell : ell0 (fcalMat weakSampleShockParams) = 0 := by
    simp [ell0_apply, fcalMat_apply]
  have hk2 : k2Param (fcalMat weakSampleShockParams) = 1 + (96 / 167 : ℝ) ^ 2 := by
    suffices (4 * (24 / 167 : ℝ)) ^ 2 = (96 / 167 : ℝ) ^ 2 by
      simpa [k2Param_apply, m2Sq_apply, fcalMat_apply, hderiv, hsqrt16] using this
    norm_num
  have hk : kParam (machPlus weakSampleShockParams) (densityRatio weakSampleShockParams)
      (fcalMat weakSampleShockParams) = 8 / 3 + (96 / 167 : ℝ) ^ 2 := by
    suffices (1 + 1 + 5 : ℝ) * ((169 / 168 * 4) ^ 2 - (4 * (167 / 168)) ^ 2) +
        (4 * (24 / 167)) ^ 2 = 8 / 3 + (96 / 167) ^ 2 by
      simpa [kParam_apply, machPlus_apply, densityRatio_apply, m1Sq_apply, m2Sq_apply,
        fcalMat_apply, hderiv, hsqrt16] using this
    norm_num
  have hM2_lt : machPlus weakSampleShockParams ^ 2 < mStarSq (fcalMat weakSampleShockParams) :=
    mSq_lt_mStarSq (m_pos hm1).le hmStar
  have hnot_usc : ¬ UniformStabilityCondition (machPlus weakSampleShockParams)
      (densityRatio weakSampleShockParams) (fcalMat weakSampleShockParams) := by
    rw [uniformStabilityCondition_of_ell0_eq_zero ⟨hm1, hmStar⟩ hell]
    have hfrac : machPlus weakSampleShockParams ^ 2 * k2Param (fcalMat weakSampleShockParams) /
        mStarSq (fcalMat weakSampleShockParams) < k2Param (fcalMat weakSampleShockParams) := by
      rw [div_lt_iff₀ (mStarSq_pos _), mul_comm (k2Param _)]
      exact mul_lt_mul_of_pos_right hM2_lt (k2Param_pos _)
    rw [hk2] at hfrac
    rw [hk, hk2]
    linarith
  exact ⟨hAdm, hThm.2.2.2.2 hnot_usc, hnot_usc⟩

end Papers.arxiv_2102_08916

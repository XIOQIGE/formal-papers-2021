module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal, Xianbing Cao, Nandadulal
Bairagi, "Study of a Discretized Fractional-order eco-epidemiological model with prey infection",
Fractional Differential Calculus (2020), arXiv:2104.06610v1, https://arxiv.org/abs/2104.06610v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2104_06610.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral Classification, Jury Criteria, and Nonlinear Sink/Source Bridges

This module formalizes the spectral definitions, quadratic and cubic Jury criteria, nonlinear
linearization bridges, and fractional step-size thresholds from Subsection 2.1 and Subsection 2.2
of Mondal, Cao, and Bairagi (`arXiv:2104.06610v1`):

1. **Spectral classification of fixed points**: `Papers.arxiv_2104_06610.IsEcoSink`,
   `Papers.arxiv_2104_06610.IsEcoSource`, `Papers.arxiv_2104_06610.IsEcoSaddle`, and
   `Papers.arxiv_2104_06610.IsEcoNonHyperbolic`, their exhaustive partition of fixed points
   (`Papers.arxiv_2104_06610.isFixedPt_spectral_classification`), and equivalences with
   `Matrix.IsSchurStable` and `Polynomial.HasRootsInUnitDisk`.
2. **Nonlinear local asymptotic stability of sinks and Lyapunov instability of sources**:
   every sink with $a + u_1 \neq 0$ is discrete-time locally asymptotically stable
   (`IsEcoSink.isDiscreteLocallyAsymptoticallyStable`), and every source with
   $a + u_1 \neq 0$ is discrete-time Lyapunov unstable
   (`Papers.arxiv_2104_06610.IsEcoSource.not_isDiscreteLyapunovStable`), proved via a general
   Stein-series quadratic expansion lemma
   (`Papers.arxiv_2104_06610.not_isDiscreteLyapunovStableIn_of_inv_isSchurStable`,
   `Papers.arxiv_2104_06610.not_isDiscreteLyapunovStable_of_inv_isSchurStable`).
3. **Quadratic and cubic Jury criteria**: exact bidirectional unit-disk root characterizations for
   $F(\xi) = \xi^2 - a_1 \xi + a_2$ (`Papers.arxiv_2104_06610.quadratic_jury_criterion_iff`) and
   $p(\xi) = \xi^3 + a_1 \xi^2 + a_2 \xi + a_3$
   (`Papers.arxiv_2104_06610.cubic_jury_criterion_iff`).
4. **Critical step-size thresholds $s_2, \dots, s_8$**: definitions and fractional-power comparison
   equivalence (`Papers.arxiv_2104_06610.fractionalStepWeight_mul_lt_iff`).

## Main declarations

- `Papers.arxiv_2104_06610.IsEcoSink`, `Papers.arxiv_2104_06610.IsEcoSource`,
  `Papers.arxiv_2104_06610.IsEcoSaddle`, `Papers.arxiv_2104_06610.IsEcoNonHyperbolic`,
  `Papers.arxiv_2104_06610.isFixedPt_spectral_classification`.
- `Papers.arxiv_2104_06610.IsEcoSink.isDiscreteLocallyAsymptoticallyStable`,
  `Papers.arxiv_2104_06610.not_isDiscreteLyapunovStableIn_of_inv_isSchurStable`,
  `Papers.arxiv_2104_06610.not_isDiscreteLyapunovStable_of_inv_isSchurStable`,
  `Papers.arxiv_2104_06610.IsEcoSource.not_isDiscreteLyapunovStable`.
- `Papers.arxiv_2104_06610.quadratic_jury_criterion_iff`,
  `Papers.arxiv_2104_06610.norm_lt_one_of_quadratic_jury`,
  `Papers.arxiv_2104_06610.cubic_jury_criterion_iff`,
  `Papers.arxiv_2104_06610.norm_lt_one_of_cubic_jury`.
- `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.stepBoundS2`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.stepBoundS3`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.stepBoundS4`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.stepBoundS5`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.stepBoundS6`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.stepBoundS7`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.stepBoundS8`,
  `Papers.arxiv_2104_06610.lt_rpow_one_div_iff`,
  `Papers.arxiv_2104_06610.fractionalStepWeight_mul_lt_iff`.

## Source correspondence

Corresponds to `Paper_5_Arxiv_21.tex` (`arXiv:2104.06610v1`):
- `\label{subsec:2.1}`:
  - Definition 1 (line 184): `Papers.arxiv_2104_06610.IsEcoSink`,
    `Papers.arxiv_2104_06610.IsEcoSource`, `Papers.arxiv_2104_06610.IsEcoSaddle`,
    `Papers.arxiv_2104_06610.IsEcoNonHyperbolic`,
    `Papers.arxiv_2104_06610.isFixedPt_spectral_classification`,
    `Papers.arxiv_2104_06610.IsEcoSink.isDiscreteLocallyAsymptoticallyStable`,
    `Papers.arxiv_2104_06610.IsEcoSource.not_isDiscreteLyapunovStable`.
  - Lemma 1 (line 187): `Papers.arxiv_2104_06610.quadratic_jury_criterion_iff`,
    `Papers.arxiv_2104_06610.norm_lt_one_of_quadratic_jury`.
  - Lemma 2 (line 190): `Papers.arxiv_2104_06610.cubic_jury_criterion_iff`,
    `Papers.arxiv_2104_06610.norm_lt_one_of_cubic_jury`.
- Subsection 2.2 step-size definitions (lines 198–203):
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.stepBoundS2` through
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.stepBoundS8`.

## Formalization Notes

None in this module (see `Papers/arxiv_2104_06610/Stability.lean` and
`README.md#formalization-notes`).
-/

@[expose] public section

open Dynamics Filter Matrix Polynomial Set
open scoped Topology Matrix

namespace Papers.arxiv_2104_06610

/-! ### 1. Spectral classification of fixed points -/

/-- A fixed point $u$ of `ecoDiscreteMap p α s` is a **sink** if every complex eigenvalue $\xi$ of
its Jacobian `ecoJacobian p α s u` satisfies $\|\xi\| < 1$. -/
def IsEcoSink (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) : Prop :=
  Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
    ∀ ξ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), ‖ξ‖ < 1

/-- Definitional equality for `Papers.arxiv_2104_06610.IsEcoSink`. -/
theorem isEcoSink_def (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    IsEcoSink p α s u =
      (Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
        ∀ ξ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), ‖ξ‖ < 1) := rfl

@[simp, grind =]
theorem isEcoSink_iff {p : EcoEpidemiologicalParams} {α s : ℝ} {u : Fin 3 → ℝ} :
    IsEcoSink p α s u ↔
      Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
        ∀ ξ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), ‖ξ‖ < 1 := Iff.rfl

/-- A fixed point $u$ of `ecoDiscreteMap p α s` is a **source** if every complex eigenvalue $\xi$
of `ecoJacobian p α s u` satisfies $1 < \|\xi\|$. -/
def IsEcoSource (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) : Prop :=
  Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
    ∀ ξ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), 1 < ‖ξ‖

/-- Definitional equality for `Papers.arxiv_2104_06610.IsEcoSource`. -/
theorem isEcoSource_def (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    IsEcoSource p α s u =
      (Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
        ∀ ξ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), 1 < ‖ξ‖) := rfl

@[simp, grind =]
theorem isEcoSource_iff {p : EcoEpidemiologicalParams} {α s : ℝ} {u : Fin 3 → ℝ} :
    IsEcoSource p α s u ↔
      Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
        ∀ ξ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), 1 < ‖ξ‖ := Iff.rfl

/-- A fixed point $u$ of `ecoDiscreteMap p α s` is a **saddle** if `ecoJacobian p α s u` admits at
least one complex eigenvalue inside the open unit disk ($\|\xi_1\| < 1$) and at least one complex
eigenvalue outside the closed unit disk ($1 < \|\xi_2\|$). -/
def IsEcoSaddle (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) : Prop :=
  Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
    (∃ ξ₁ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), ‖ξ₁‖ < 1) ∧
    (∃ ξ₂ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), 1 < ‖ξ₂‖)

/-- Definitional equality for `Papers.arxiv_2104_06610.IsEcoSaddle`. -/
theorem isEcoSaddle_def (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    IsEcoSaddle p α s u =
      (Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
        (∃ ξ₁ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), ‖ξ₁‖ < 1) ∧
        (∃ ξ₂ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), 1 < ‖ξ₂‖)) := rfl

@[simp, grind =]
theorem isEcoSaddle_iff {p : EcoEpidemiologicalParams} {α s : ℝ} {u : Fin 3 → ℝ} :
    IsEcoSaddle p α s u ↔
      Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
        (∃ ξ₁ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), ‖ξ₁‖ < 1) ∧
        (∃ ξ₂ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), 1 < ‖ξ₂‖) := Iff.rfl

/-- A fixed point $u$ of `ecoDiscreteMap p α s` is **non-hyperbolic** if `ecoJacobian p α s u`
admits at least one complex eigenvalue on the unit circle ($\|\xi\| = 1$). -/
def IsEcoNonHyperbolic (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) : Prop :=
  Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
    ∃ ξ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), ‖ξ‖ = 1

/-- Definitional equality for `Papers.arxiv_2104_06610.IsEcoNonHyperbolic`. -/
theorem isEcoNonHyperbolic_def (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    IsEcoNonHyperbolic p α s u =
      (Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
        ∃ ξ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), ‖ξ‖ = 1) := rfl

@[simp, grind =]
theorem isEcoNonHyperbolic_iff {p : EcoEpidemiologicalParams} {α s : ℝ} {u : Fin 3 → ℝ} :
    IsEcoNonHyperbolic p α s u ↔
      Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
        ∃ ξ ∈ spectrum ℂ ((ecoJacobian p α s u).map Complex.ofRealHom), ‖ξ‖ = 1 := Iff.rfl

private lemma mem_spectrum_map_ofRealHom_iff_aeval_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (ξ : ℂ) :
    ξ ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔ Polynomial.aeval ξ M.charpoly = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map]
  change (M.charpoly.map (algebraMap ℝ ℂ)).eval ξ = 0 ↔ _
  rw [Polynomial.eval_map_algebraMap]

/-- `IsEcoSink p α s u` holds if and only if $u$ is a fixed point of `ecoDiscreteMap p α s` and
`ecoJacobian p α s u` is Schur stable. -/
theorem isEcoSink_iff_isSchurStable {p : EcoEpidemiologicalParams} {α s : ℝ} {u : Fin 3 → ℝ} :
    IsEcoSink p α s u ↔
      Function.IsFixedPt (ecoDiscreteMap p α s) u ∧ (ecoJacobian p α s u).IsSchurStable := by
  rw [isEcoSink_iff, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]

/-- `IsEcoSink p α s u` holds if and only if $u$ is a fixed point and `ecoJacobian p α s u` has
all characteristic roots strictly inside the open unit disk. -/
theorem isEcoSink_iff_charpoly_hasRootsInUnitDisk {p : EcoEpidemiologicalParams} {α s : ℝ}
    {u : Fin 3 → ℝ} :
    IsEcoSink p α s u ↔
      Function.IsFixedPt (ecoDiscreteMap p α s) u ∧
        (ecoJacobian p α s u).charpoly.HasRootsInUnitDisk := by
  rw [isEcoSink_iff_isSchurStable, Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk]

/-- **Exhaustive spectral classification of fixed points**: every fixed point $u$ of
`ecoDiscreteMap p α s` is non-hyperbolic, a sink, a source, or a saddle, with sinks, sources, and
saddles mutually exclusive. -/
theorem isFixedPt_spectral_classification {p : EcoEpidemiologicalParams} {α s : ℝ} {u : Fin 3 → ℝ}
    (hfix : Function.IsFixedPt (ecoDiscreteMap p α s) u) :
    (IsEcoNonHyperbolic p α s u ∨ IsEcoSink p α s u ∨
        IsEcoSource p α s u ∨ IsEcoSaddle p α s u) ∧
      ¬ (IsEcoSink p α s u ∧ IsEcoSource p α s u) ∧
      ¬ (IsEcoSink p α s u ∧ IsEcoSaddle p α s u) ∧
      ¬ (IsEcoSource p α s u ∧ IsEcoSaddle p α s u) := by
  set J := ecoJacobian p α s u
  have hdeg : (J.charpoly.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      J.charpoly.degree_eq_natDegree J.charpoly_monic.ne_zero, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    decide
  obtain ⟨ξ₀, hξ₀_root⟩ := IsAlgClosed.exists_root _ hdeg
  have hξ₀_mem : ξ₀ ∈ spectrum ℂ (J.map Complex.ofRealHom) := by
    rw [mem_spectrum_map_ofRealHom_iff_aeval_charpoly, ← Polynomial.eval_map_algebraMap]
    exact Polynomial.IsRoot.def.mp hξ₀_root
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hnh : ∃ ξ ∈ spectrum ℂ (J.map Complex.ofRealHom), ‖ξ‖ = 1
    · exact Or.inl ⟨hfix, hnh⟩
    · push Not at hnh
      by_cases hsink : ∀ ξ ∈ spectrum ℂ (J.map Complex.ofRealHom), ‖ξ‖ < 1
      · exact Or.inr (Or.inl ⟨hfix, hsink⟩)
      · push Not at hsink
        obtain ⟨ξ₂, hξ₂_mem, hξ₂_ge⟩ := hsink
        have hξ₂_gt : 1 < ‖ξ₂‖ := lt_of_le_of_ne hξ₂_ge (Ne.symm (hnh ξ₂ hξ₂_mem))
        by_cases hsrc : ∀ ξ ∈ spectrum ℂ (J.map Complex.ofRealHom), 1 < ‖ξ‖
        · exact Or.inr (Or.inr (Or.inl ⟨hfix, hsrc⟩))
        · push Not at hsrc
          obtain ⟨ξ₁, hξ₁_mem, hξ₁_le⟩ := hsrc
          have hξ₁_lt : ‖ξ₁‖ < 1 := lt_of_le_of_ne hξ₁_le (hnh ξ₁ hξ₁_mem)
          exact Or.inr (Or.inr (Or.inr ⟨hfix, ⟨ξ₁, hξ₁_mem, hξ₁_lt⟩, ⟨ξ₂, hξ₂_mem, hξ₂_gt⟩⟩))
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    linarith [h1 ξ₀ hξ₀_mem, h2 ξ₀ hξ₀_mem]
  · rintro ⟨⟨_, h1⟩, ⟨_, _, ⟨ξ₂, hξ₂, hgt⟩⟩⟩
    linarith [h1 ξ₂ hξ₂]
  · rintro ⟨⟨_, h1⟩, ⟨_, ⟨ξ₁, hξ₁, hlt⟩, _⟩⟩
    linarith [h1 ξ₁ hξ₁]

/-! ### 2. Nonlinear local asymptotic stability of sinks and Lyapunov instability of sources -/

/-- **Nonlinear local asymptotic stability of every sink**: if $u$ is a sink of `ecoDiscreteMap`
with $a + u_1 \neq 0$, then $u$ is discrete-time locally asymptotically stable under
`ecoDiscreteMap p α s`. -/
theorem IsEcoSink.isDiscreteLocallyAsymptoticallyStable {p : EcoEpidemiologicalParams} {α s : ℝ}
    {u : Fin 3 → ℝ} (h : IsEcoSink p α s u) (hu : p.a + u 1 ≠ 0) :
    IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) u :=
  isDiscreteLocallyAsymptoticallyStable_of_isSchurStable h.1
    (hasFDerivAt_ecoDiscreteMap p α s hu) (isEcoSink_iff_isSchurStable.mp h).2

section SteinInverseHelpers

variable {ι : Type*} [Fintype ι]

private lemma pi_norm_sq_le_dot (z : ι → ℝ) :
    ‖z‖ ^ 2 ≤ z ⬝ᵥ z := by
  have hnn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (z j)
  have hle : ‖z‖ ≤ √(z ⬝ᵥ z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ i)
  calc ‖z‖ ^ 2 ≤ (√(z ⬝ᵥ z)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hle
    _ = z ⬝ᵥ z := Real.sq_sqrt hnn

private lemma dot_mulVec_le_sum_abs (P : Matrix ι ι ℝ) (z : ι → ℝ) :
    z ⬝ᵥ (P *ᵥ z) ≤ (1 + ∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ ^ 2 := by
  have hsum : z ⬝ᵥ (P *ᵥ z) ≤ ∑ i : ι, ∑ j : ι, |P i j| * ‖z‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hzi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
    have hzj : |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
    calc z i * (P i j * z j)
        ≤ |z i * (P i j * z j)| := le_abs_self _
      _ = |P i j| * (|z i| * |z j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |P i j| * (‖z‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hzi hzj (abs_nonneg _) (norm_nonneg z)) (abs_nonneg _)
      _ = |P i j| * ‖z‖ ^ 2 := by ring
  calc z ⬝ᵥ (P *ᵥ z)
      ≤ ∑ i : ι, ∑ j : ι, |P i j| * ‖z‖ ^ 2 := hsum
    _ = (∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ ^ 2 := by simp_rw [← Finset.sum_mul]
    _ ≤ (1 + ∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]

private lemma norm_mulVec_le_sum_abs (A : Matrix ι ι ℝ) (w : ι → ℝ) :
    ‖A *ᵥ w‖ ≤ (1 + ∑ i : ι, ∑ j : ι, |A i j|) * ‖w‖ := by
  have hpos : 0 ≤ (1 + ∑ i : ι, ∑ j : ι, |A i j|) * ‖w‖ :=
    mul_nonneg (by positivity) (norm_nonneg w)
  refine (pi_norm_le_iff_of_nonneg hpos).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hrow : |∑ j : ι, A i j * w j| ≤ (∑ j : ι, |A i j|) * ‖w‖ := by
    calc |∑ j : ι, A i j * w j|
        ≤ ∑ j : ι, |A i j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |A i j| * |w j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : ι, |A i j| * ‖w‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j) (abs_nonneg _)
      _ = (∑ j : ι, |A i j|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
  have hle_all : ∑ j : ι, |A i j| ≤ 1 + ∑ k : ι, ∑ j : ι, |A k j| := by
    have hsingle : ∑ j : ι, |A i j| ≤ ∑ k : ι, ∑ j : ι, |A k j| :=
      Finset.single_le_sum (f := fun k : ι ↦ ∑ j : ι, |A k j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  exact hrow.trans (mul_le_mul_of_nonneg_right hle_all (norm_nonneg w))

private lemma quad_sub_le_of_posSemidef {P : Matrix ι ι ℝ} (hPs : P.IsSymm) (hP : P.PosSemidef)
    {η : ℝ} (hη : 0 < η) (w r : ι → ℝ) :
    (w - r) ⬝ᵥ (P *ᵥ (w - r)) ≤
      (1 + η) * (w ⬝ᵥ (P *ᵥ w)) + (1 + η⁻¹) * (r ⬝ᵥ (P *ᵥ r)) := by
  have hsymm : r ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs.eq, dotProduct_comm]
  have hexp : (w - r) ⬝ᵥ (P *ᵥ (w - r)) =
      w ⬝ᵥ (P *ᵥ w) - 2 * (w ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm]
    ring
  have hsum_nn : 0 ≤ (η • w + r) ⬝ᵥ (P *ᵥ (η • w + r)) := by
    simpa using hP.dotProduct_mulVec_nonneg (η • w + r)
  have hsum_exp : (η • w + r) ⬝ᵥ (P *ᵥ (η • w + r)) =
      η ^ 2 * (w ⬝ᵥ (P *ᵥ w)) + 2 * η * (w ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, hsymm]
    ring
  rw [hsum_exp] at hsum_nn
  have hmul : 0 ≤ η⁻¹ * (η ^ 2 * (w ⬝ᵥ (P *ᵥ w)) + 2 * η * (w ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) :=
    mul_nonneg (inv_nonneg.mpr hη.le) hsum_nn
  have hsimp : η⁻¹ * (η ^ 2 * (w ⬝ᵥ (P *ᵥ w)) + 2 * η * (w ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) =
      η * (w ⬝ᵥ (P *ᵥ w)) + 2 * (w ⬝ᵥ (P *ᵥ r)) + η⁻¹ * (r ⬝ᵥ (P *ᵥ r)) := by
    field_simp [hη.ne']
  rw [hsimp] at hmul
  linarith

end SteinInverseHelpers

section SteinInverseInstability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Nonlinear source Lyapunov instability via Stein's inverse series**: if `wstar` is a fixed
point of `g : (ι → ℝ) → (ι → ℝ)` on a finite index type `ι`, `HasFDerivAt g M wstar` with
`IsUnit M.det` and `(M⁻¹).IsSchurStable`, and `S` contains arbitrarily small nonzero perturbations
around `wstar`, then `wstar` is not discrete-time Lyapunov stable relative to `S`. -/
theorem not_isDiscreteLyapunovStableIn_of_inv_isSchurStable
    {g : (ι → ℝ) → (ι → ℝ)} {S : Set (ι → ℝ)} {wstar : ι → ℝ} {M : Matrix ι ι ℝ}
    (hfix : g wstar = wstar)
    (hg : HasFDerivAt g (Matrix.mulVecLin M).toContinuousLinearMap wstar)
    (hM_unit : IsUnit M.det) (hMinv : (M⁻¹).IsSchurStable)
    (hS : ∀ δ > 0, ∃ w ∈ S, w ≠ wstar ∧ ‖w - wstar‖ < δ) :
    ¬ IsDiscreteLyapunovStableIn g S wstar := by
  let A : Matrix ι ι ℝ := M⁻¹
  let P : Matrix ι ι ℝ := Matrix.steinSeries A 1
  have hP_posDef : P.PosDef := hMinv.posDef_steinSeries Matrix.PosDef.one
  have hP_symm : P.IsSymm := hMinv.isSymm_steinSeries Matrix.isSymm_one
  have hP_stein : Matrix.steinLinearMap A P = 1 := hMinv.steinLinearMap_steinSeries 1
  have hP_sub : (P - 1).PosSemidef :=
    hMinv.posSemidef_steinSeries_sub_self Matrix.PosDef.one.posSemidef
  let V : (ι → ℝ) → ℝ := fun z ↦ z ⬝ᵥ (P *ᵥ z)
  let cP : ℝ := 1 + ∑ i : ι, ∑ j : ι, |P i j|
  let cA : ℝ := 1 + ∑ i : ι, ∑ j : ι, |A i j|
  have hcP_pos : 0 < cP := by positivity
  have hcA_pos : 0 < cA := by positivity
  have hV_lo : ∀ z : ι → ℝ, ‖z‖ ^ 2 ≤ V z := fun z ↦ by
    have hsub_nn : 0 ≤ z ⬝ᵥ ((P - 1) *ᵥ z) := by simpa using hP_sub.dotProduct_mulVec_nonneg z
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hsub_nn
    exact (pi_norm_sq_le_dot z).trans (sub_nonneg.mp hsub_nn)
  have hV_hi : ∀ z : ι → ℝ, V z ≤ cP * ‖z‖ ^ 2 := dot_mulVec_le_sum_abs P
  have hAM : ∀ z : ι → ℝ, A *ᵥ (M *ᵥ z) = z := fun z ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
  have hV_expand : ∀ z : ι → ℝ, V z + cA⁻¹ ^ 2 * ‖z‖ ^ 2 ≤ V (M *ᵥ z) := fun z ↦ by
    have hst := Matrix.dotProduct_steinLinearMap_mulVec A P (M *ᵥ z)
    rw [hP_stein, Matrix.one_mulVec, hAM z] at hst
    have hnorm_z : ‖z‖ ≤ cA * ‖M *ᵥ z‖ := by
      simpa only [hAM z] using norm_mulVec_le_sum_abs A (M *ᵥ z)
    have hdiv_le : cA⁻¹ * ‖z‖ ≤ ‖M *ᵥ z‖ := by
      have hm := mul_le_mul_of_nonneg_left hnorm_z (inv_nonneg.mpr hcA_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hcA_pos.ne', one_mul] at hm
    have hsq : cA⁻¹ ^ 2 * ‖z‖ ^ 2 ≤ ‖M *ᵥ z‖ ^ 2 := by
      have hm := mul_le_mul hdiv_le hdiv_le (by positivity) (norm_nonneg _)
      simpa only [sq, mul_mul_mul_comm] using hm
    have hdot_mz : ‖M *ᵥ z‖ ^ 2 ≤ (M *ᵥ z) ⬝ᵥ (M *ᵥ z) := pi_norm_sq_le_dot (M *ᵥ z)
    dsimp only [V]
    linarith
  let μ : ℝ := cA⁻¹ ^ 2
  have hμ_pos : 0 < μ := by positivity
  let η : ℝ := μ / (4 * cP)
  have hη_pos : 0 < η := by positivity
  let K : ℝ := (1 + η⁻¹) * cP
  have hK_pos : 0 < K := by positivity
  let ε_r : ℝ := min 1 (μ / (2 * K))
  have hε_r_pos : 0 < ε_r := lt_min zero_lt_one (by positivity)
  have hK_ε_sq : K * ε_r ^ 2 ≤ μ / 2 := by
    have hle1 : ε_r ≤ 1 := min_le_left _ _
    have hle2 : ε_r ≤ μ / (2 * K) := min_le_right _ _
    have hsq : ε_r ^ 2 ≤ ε_r := by nlinarith
    calc K * ε_r ^ 2 ≤ K * (μ / (2 * K)) :=
          mul_le_mul_of_nonneg_left (hsq.trans hle2) hK_pos.le
      _ = μ / 2 := by field_simp [hK_pos.ne']
  obtain ⟨ε₀, hε₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound hε_r_pos)
  let q : ℝ := (1 + 2 * η) / (1 + η)
  have hq_gt_one : 1 < q := by
    dsimp only [q]
    rw [one_lt_div (by positivity)]
    linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt_one
  have hstep : ∀ w : ι → ℝ, ‖w - wstar‖ < ε₀ → q * V (w - wstar) ≤ V (g w - wstar) := by
    intro w hw
    let z : ι → ℝ := w - wstar
    let w' : ι → ℝ := g w - wstar
    let r : ι → ℝ := g w - g wstar - (Matrix.mulVecLin M).toContinuousLinearMap z
    have hmz : M *ᵥ z = w' - r := by
      dsimp only [w', r, z]
      rw [hfix]
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
      abel
    have hr_norm : ‖r‖ ≤ ε_r * ‖z‖ := hrem (by rwa [dist_eq_norm])
    have hquad := quad_sub_le_of_posSemidef hP_symm hP_posDef.posSemidef hη_pos w' r
    rw [← hmz] at hquad
    have hr_bound : (1 + η⁻¹) * V r ≤ (μ / 2) * ‖z‖ ^ 2 := by
      have hr_sq : ‖r‖ ^ 2 ≤ ε_r ^ 2 * ‖z‖ ^ 2 := by
        have hm := mul_le_mul hr_norm hr_norm (norm_nonneg r) (by positivity)
        simpa only [sq, mul_mul_mul_comm] using hm
      calc (1 + η⁻¹) * V r
          ≤ (1 + η⁻¹) * (cP * ‖r‖ ^ 2) := mul_le_mul_of_nonneg_left (hV_hi r) (by positivity)
        _ = K * ‖r‖ ^ 2 := by dsimp only [K]; ring
        _ ≤ K * (ε_r ^ 2 * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hr_sq hK_pos.le
        _ = (K * ε_r ^ 2) * ‖z‖ ^ 2 := by ring
        _ ≤ (μ / 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hK_ε_sq (sq_nonneg ‖z‖)
    have h2ηVz : 2 * η * V z ≤ (μ / 2) * ‖z‖ ^ 2 := by
      calc 2 * η * V z
          ≤ 2 * (μ / (4 * cP)) * (cP * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hV_hi z) (by positivity)
        _ = (μ / 2) * ‖z‖ ^ 2 := by field_simp [hcP_pos.ne']; ring
    have hexp := hV_expand z
    have hineq : (1 + 2 * η) * V z ≤ (1 + η) * V w' := by
      dsimp only [V, μ] at hexp hquad hr_bound h2ηVz ⊢
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [isDiscreteLyapunovStableIn_iff_norm]
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε₀ hε₀_pos
  obtain ⟨w₀, hw₀_S, hw₀_ne, hw₀_lt⟩ := hS (min δ ε₀) (lt_min hδ_pos hε₀_pos)
  have hw₀_δ : ‖w₀ - wstar‖ < δ := hw₀_lt.trans_le (min_le_left _ _)
  have horbit_lt : ∀ n : ℕ, ‖g^[n] w₀ - wstar‖ < ε₀ := hδ w₀ hw₀_S hw₀_δ
  have horbit_ge : ∀ n : ℕ, q ^ n * V (w₀ - wstar) ≤ V (g^[n] w₀ - wstar) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc q * q ^ n * V (w₀ - wstar)
          = q * (q ^ n * V (w₀ - wstar)) := by ring
        _ ≤ q * V (g^[n] w₀ - wstar) := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ ≤ V (g (g^[n] w₀) - wstar) := hstep (g^[n] w₀) (horbit_lt n)
  have hVw₀_pos : 0 < V (w₀ - wstar) := by
    have hn_pos : 0 < ‖w₀ - wstar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₀_ne)
    exact (sq_pos_of_pos hn_pos).trans_le (hV_lo (w₀ - wstar))
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop
      (cP * ε₀ ^ 2 / V (w₀ - wstar))).exists
  have hgt : cP * ε₀ ^ 2 < V (g^[N] w₀ - wstar) :=
    ((div_lt_iff₀ hVw₀_pos).mp hN).trans_le (horbit_ge N)
  have hle : V (g^[N] w₀ - wstar) ≤ cP * ε₀ ^ 2 := by
    have hlt_N := horbit_lt N
    have hsq_N : ‖g^[N] w₀ - wstar‖ ^ 2 ≤ ε₀ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (g^[N] w₀ - wstar)]) hlt_N.le
    exact (hV_hi _).trans (mul_le_mul_of_nonneg_left hsq_N hcP_pos.le)
  linarith

/-- Unconditional nonlinear Lyapunov instability when `(M⁻¹).IsSchurStable`. -/
theorem not_isDiscreteLyapunovStable_of_inv_isSchurStable [Nonempty ι]
    {g : (ι → ℝ) → (ι → ℝ)} {wstar : ι → ℝ} {M : Matrix ι ι ℝ}
    (hfix : g wstar = wstar)
    (hg : HasFDerivAt g (Matrix.mulVecLin M).toContinuousLinearMap wstar)
    (hM_unit : IsUnit M.det) (hMinv : (M⁻¹).IsSchurStable) :
    ¬ IsDiscreteLyapunovStable g wstar := by
  rw [isDiscreteLyapunovStable_iff_in_univ]
  refine not_isDiscreteLyapunovStableIn_of_inv_isSchurStable hfix hg hM_unit hMinv fun δ hδ ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : ι → ℝ := Pi.single i₀ (1 : ℝ)
  let w : ι → ℝ := wstar + (δ / 2) • e
  have hw_ne : w ≠ wstar := by
    intro heq
    have h0 := congr_fun heq i₀
    simp only [w, e, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_eq_left] at h0
    linarith
  have hw_norm : ‖w - wstar‖ < δ := by
    have hsub : w - wstar = (δ / 2) • e := add_sub_cancel_left _ _
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have he_norm : ‖e‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        by_cases hji : j = i₀
        · simp [e, hji]
        · simp [e, Pi.single_eq_of_ne hji]
    nlinarith
  exact ⟨w, Set.mem_univ w, hw_ne, hw_norm⟩

end SteinInverseInstability

/-- **Nonlinear Lyapunov instability of every source**: if $u$ is a source of `ecoDiscreteMap`
with $a + u_1 \neq 0$, then $u$ is not discrete-time Lyapunov stable under `ecoDiscreteMap p α s`.
-/
theorem IsEcoSource.not_isDiscreteLyapunovStable {p : EcoEpidemiologicalParams} {α s : ℝ}
    {u : Fin 3 → ℝ} (h : IsEcoSource p α s u) (hu : p.a + u 1 ≠ 0) :
    ¬ IsDiscreteLyapunovStable (ecoDiscreteMap p α s) u := by
  set J := ecoJacobian p α s u
  have hJ_unit : IsUnit J.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    have h0_mem : (0 : ℂ) ∈ spectrum ℂ (J.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      have hdetC : (J.map Complex.ofRealHom).det = 0 := by
        have hm := RingHom.map_det Complex.ofRealHom J
        rw [hdet0, map_zero] at hm
        exact hm.symm
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC
      exact ⟨v, hv_ne, by simp [hv0]⟩
    have hgt := h.2 0 h0_mem
    rw [norm_zero] at hgt
    linarith
  have hJinv_schur : (J⁻¹).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
    intro z v hv hmul
    have hJ_mul_inv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_unit
    have hmap_mul :
        (J.map (algebraMap ℝ ℂ)) * ((J⁻¹).map (algebraMap ℝ ℂ)) = 1 := by
      have hm := (RingHom.mapMatrix (algebraMap ℝ ℂ)).map_mul J J⁻¹
      rw [hJ_mul_inv, map_one] at hm
      exact hm.symm
    have hv_eq : v = z • (J.map (algebraMap ℝ ℂ) *ᵥ v) := by
      calc v = (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = ((J.map (algebraMap ℝ ℂ)) * ((J⁻¹).map (algebraMap ℝ ℂ))) *ᵥ v := by rw [hmap_mul]
        _ = J.map (algebraMap ℝ ℂ) *ᵥ ((J⁻¹).map (algebraMap ℝ ℂ) *ᵥ v) :=
            (Matrix.mulVec_mulVec v _ _).symm
        _ = J.map (algebraMap ℝ ℂ) *ᵥ (z • v) := by rw [hmul]
        _ = z • (J.map (algebraMap ℝ ℂ) *ᵥ v) := Matrix.mulVec_smul _ z v
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, zero_smul] at hv_eq
      exact hv hv_eq
    have heig : J.map Complex.ofRealHom *ᵥ v = z⁻¹ • v := by
      change J.map (algebraMap ℝ ℂ) *ᵥ v = z⁻¹ • v
      have hsmul := congrArg (z⁻¹ • ·) hv_eq
      rwa [smul_smul, inv_mul_cancel₀ hz_ne, one_smul, eq_comm] at hsmul
    have hmem : z⁻¹ ∈ spectrum ℂ (J.map Complex.ofRealHom) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩
    have hgt : 1 < ‖z⁻¹‖ := h.2 z⁻¹ hmem
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hz_ne)] at hgt
    exact hgt
  exact not_isDiscreteLyapunovStable_of_inv_isSchurStable h.1
    (hasFDerivAt_ecoDiscreteMap p α s hu) hJ_unit hJinv_schur

/-! ### 3. Quadratic and cubic Jury criteria (Lemmas 1 and 2) -/

/-- **Quadratic Jury criterion**: every complex root $\xi$ of
$F(\xi) = \xi^2 - a_1 \xi + a_2 = 0$ satisfies $\|\xi\| < 1$ if and only if $a_2 < 1$ and
$|a_1| < 1 + a_2$. -/
theorem quadratic_jury_criterion_iff (a₁ a₂ : ℝ) :
    (∀ ξ : ℂ, ξ ^ 2 - (a₁ : ℂ) * ξ + (a₂ : ℂ) = 0 → ‖ξ‖ < 1) ↔
      a₂ < 1 ∧ |a₁| < 1 + a₂ := by
  have heq : ∀ ξ : ℂ,
      ξ ^ 2 - (a₁ : ℂ) * ξ + (a₂ : ℂ) = ξ ^ 2 + ((-a₁ : ℝ) : ℂ) * ξ + (a₂ : ℂ) := fun ξ ↦ by
    push_cast; ring
  simp_rw [heq]
  rw [Polynomial.forall_norm_lt_one_of_quadratic_iff (-a₁) a₂]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(abs_lt.mp h3).2, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨ha₂, habs⟩
    obtain ⟨hl, hu⟩ := abs_lt.mp habs
    exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, ha₂⟩⟩

/-- Forward implication of `Papers.arxiv_2104_06610.quadratic_jury_criterion_iff`. -/
theorem norm_lt_one_of_quadratic_jury {a₁ a₂ : ℝ} (h₁ : a₂ < 1) (h₂ : |a₁| < 1 + a₂) {ξ : ℂ}
    (hξ : ξ ^ 2 - (a₁ : ℂ) * ξ + (a₂ : ℂ) = 0) :
    ‖ξ‖ < 1 :=
  (quadratic_jury_criterion_iff a₁ a₂).mpr ⟨h₁, h₂⟩ ξ hξ

/-- **Cubic Jury criterion**: every complex root $\xi$ of
$p(\xi) = \xi^3 + a_1 \xi^2 + a_2 \xi + a_3 = 0$ satisfies $\|\xi\| < 1$ if and only if
$0 < 1 + a_1 + a_2 + a_3$, $0 < 1 - a_1 + a_2 - a_3$, and $|a_2 - a_3 a_1| < 1 - a_3^2$. -/
theorem cubic_jury_criterion_iff (a₁ a₂ a₃ : ℝ) :
    (∀ ξ : ℂ, ξ ^ 3 + (a₁ : ℂ) * ξ ^ 2 + (a₂ : ℂ) * ξ + (a₃ : ℂ) = 0 → ‖ξ‖ < 1) ↔
      0 < 1 + a₁ + a₂ + a₃ ∧ 0 < 1 - a₁ + a₂ - a₃ ∧ |a₂ - a₃ * a₁| < 1 - a₃ ^ 2 := by
  have heq :
      (∀ ξ : ℂ, ξ ^ 3 + (a₁ : ℂ) * ξ ^ 2 + (a₂ : ℂ) * ξ + (a₃ : ℂ) = 0 → ‖ξ‖ < 1) ↔
        (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃).HasRootsInUnitDisk := by
    rw [Polynomial.hasRootsInUnitDisk_iff]
    refine forall_congr' fun ξ ↦ ?_
    have haeval : aeval ξ (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) =
        ξ ^ 3 + (a₁ : ℂ) * ξ ^ 2 + (a₂ : ℂ) * ξ + (a₃ : ℂ) := by
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
    rw [haeval]
  rw [heq, Polynomial.hasRootsInUnitDisk_cubic_iff_minimal a₁ a₂ a₃,
    show |a₃ * a₁ - a₂| = |a₂ - a₃ * a₁| from abs_sub_comm _ _]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, h3⟩⟩

/-- Forward implication of `Papers.arxiv_2104_06610.cubic_jury_criterion_iff`. -/
theorem norm_lt_one_of_cubic_jury {a₁ a₂ a₃ : ℝ} (h₁ : 0 < 1 + a₁ + a₂ + a₃)
    (h₂ : 0 < 1 - a₁ + a₂ - a₃) (h₃ : |a₂ - a₃ * a₁| < 1 - a₃ ^ 2) {ξ : ℂ}
    (hξ : ξ ^ 3 + (a₁ : ℂ) * ξ ^ 2 + (a₂ : ℂ) * ξ + (a₃ : ℂ) = 0) :
    ‖ξ‖ < 1 :=
  (cubic_jury_criterion_iff a₁ a₂ a₃).mpr ⟨h₁, h₂, h₃⟩ ξ hξ

/-! ### 4. Critical step-size thresholds $s_2, \dots, s_8$ -/

/-- Step-size bound $s_2 = \left(\frac{2\alpha\Gamma(\alpha)}{d}\right)^{1/\alpha}$. -/
noncomputable def EcoEpidemiologicalParams.stepBoundS2 (p : EcoEpidemiologicalParams)
    (α : ℝ) : ℝ :=
  (2 * α * Real.Gamma α / p.d) ^ (1 / α)

/-- Definitional equality for `EcoEpidemiologicalParams.stepBoundS2`. -/
theorem EcoEpidemiologicalParams.stepBoundS2_def (p : EcoEpidemiologicalParams) (α : ℝ) :
    p.stepBoundS2 α = (2 * α * Real.Gamma α / p.d) ^ (1 / α) := rfl

/-- Step-size bound $s_3 = \left(\frac{2\alpha\Gamma(\alpha)}{r}\right)^{1/\alpha}$. -/
noncomputable def EcoEpidemiologicalParams.stepBoundS3 (p : EcoEpidemiologicalParams)
    (α : ℝ) : ℝ :=
  (2 * α * Real.Gamma α / p.r) ^ (1 / α)

/-- Definitional equality for `EcoEpidemiologicalParams.stepBoundS3`. -/
theorem EcoEpidemiologicalParams.stepBoundS3_def (p : EcoEpidemiologicalParams) (α : ℝ) :
    p.stepBoundS3 α = (2 * α * Real.Gamma α / p.r) ^ (1 / α) := rfl

/-- Step-size bound
$s_4 = \left(\frac{2\alpha\Gamma(\alpha)}{\mu - \lambda K}\right)^{1/\alpha}$. -/
noncomputable def EcoEpidemiologicalParams.stepBoundS4 (p : EcoEpidemiologicalParams)
    (α : ℝ) : ℝ :=
  (2 * α * Real.Gamma α / (p.mu - p.lam * p.K)) ^ (1 / α)

/-- Definitional equality for `EcoEpidemiologicalParams.stepBoundS4`. -/
theorem EcoEpidemiologicalParams.stepBoundS4_def (p : EcoEpidemiologicalParams) (α : ℝ) :
    p.stepBoundS4 α = (2 * α * Real.Gamma α / (p.mu - p.lam * p.K)) ^ (1 / α) := rfl

/-- Step-size bound $s_5 = \left(\frac{\alpha\Gamma(\alpha)}{\lambda K - \mu}\right)^{1/\alpha}$. -/
noncomputable def EcoEpidemiologicalParams.stepBoundS5 (p : EcoEpidemiologicalParams)
    (α : ℝ) : ℝ :=
  (α * Real.Gamma α / (p.lam * p.K - p.mu)) ^ (1 / α)

/-- Definitional equality for `EcoEpidemiologicalParams.stepBoundS5`. -/
theorem EcoEpidemiologicalParams.stepBoundS5_def (p : EcoEpidemiologicalParams) (α : ℝ) :
    p.stepBoundS5 α = (α * Real.Gamma α / (p.lam * p.K - p.mu)) ^ (1 / α) := rfl

/-- Step-size bound $s_6 = \left(\frac{2\alpha\Gamma(\alpha)}{d - d_1}\right)^{1/\alpha}$. -/
noncomputable def EcoEpidemiologicalParams.stepBoundS6 (p : EcoEpidemiologicalParams)
    (α : ℝ) : ℝ :=
  (2 * α * Real.Gamma α / (p.d - p.dThreshold)) ^ (1 / α)

/-- Definitional equality for `EcoEpidemiologicalParams.stepBoundS6`. -/
theorem EcoEpidemiologicalParams.stepBoundS6_def (p : EcoEpidemiologicalParams) (α : ℝ) :
    p.stepBoundS6 α = (2 * α * Real.Gamma α / (p.d - p.dThreshold)) ^ (1 / α) := rfl

/-- Printed step-size quantity
$s_7 = \left(\frac{\lambda K (\alpha\Gamma(\alpha))^2}{\mu r
(\lambda K - \mu)}\right)^{1/(2\alpha)}$. -/
noncomputable def EcoEpidemiologicalParams.stepBoundS7 (p : EcoEpidemiologicalParams)
    (α : ℝ) : ℝ :=
  (p.lam * p.K * (α * Real.Gamma α) ^ 2 / (p.mu * p.r * (p.lam * p.K - p.mu))) ^ (1 / (2 * α))

/-- Definitional equality for `EcoEpidemiologicalParams.stepBoundS7`. -/
theorem EcoEpidemiologicalParams.stepBoundS7_def (p : EcoEpidemiologicalParams) (α : ℝ) :
    p.stepBoundS7 α =
      (p.lam * p.K * (α * Real.Gamma α) ^ 2 / (p.mu * p.r * (p.lam * p.K - p.mu))) ^
        (1 / (2 * α)) := rfl

/-- Step-size bound $s_8 = \left(\frac{2 K \alpha\Gamma(\alpha)}{r X^*}\right)^{1/\alpha}$. -/
noncomputable def EcoEpidemiologicalParams.stepBoundS8 (p : EcoEpidemiologicalParams)
    (α : ℝ) : ℝ :=
  (2 * p.K * α * Real.Gamma α / (p.r * p.interiorEquilibrium 0)) ^ (1 / α)

/-- Definitional equality for `EcoEpidemiologicalParams.stepBoundS8`. -/
theorem EcoEpidemiologicalParams.stepBoundS8_def (p : EcoEpidemiologicalParams) (α : ℝ) :
    p.stepBoundS8 α = (2 * p.K * α * Real.Gamma α / (p.r * p.interiorEquilibrium 0)) ^ (1 / α) :=
  rfl

/-- Equivalence $s < B^{1/\alpha} \iff s^\alpha < B$ for $s, B, \alpha > 0$. -/
theorem lt_rpow_one_div_iff {s B α : ℝ} (hs : 0 < s) (hB : 0 < B) (hα : 0 < α) :
    s < B ^ (1 / α) ↔ s ^ α < B := by
  constructor
  · intro hlt
    calc s ^ α < (B ^ (1 / α)) ^ α := Real.rpow_lt_rpow hs.le hlt hα
      _ = B ^ ((1 / α) * α) := (Real.rpow_mul hB.le _ _).symm
      _ = B := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
  · intro hlt
    calc s = (s ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul hs.le, mul_one_div_cancel hα.ne', Real.rpow_one]
      _ < B ^ (1 / α) := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hs α).le hlt (one_div_pos.mpr hα)

/-- Equivalence $\frac{s^\alpha}{\alpha\Gamma(\alpha)} c < C \iff
s < \left(\frac{C \alpha\Gamma(\alpha)}{c}\right)^{1/\alpha}$ for $\alpha, s, c, C > 0$. -/
theorem fractionalStepWeight_mul_lt_iff {α s c C : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hc : 0 < c) (hC : 0 < C) :
    fractionalStepWeight α s * c < C ↔ s < (C * (α * Real.Gamma α) / c) ^ (1 / α) := by
  have hag : 0 < α * Real.Gamma α := mul_pos hα (Real.Gamma_pos_of_pos hα)
  have hB : 0 < C * (α * Real.Gamma α) / c := div_pos (mul_pos hC hag) hc
  rw [lt_rpow_one_div_iff hs hB hα, fractionalStepWeight_def, div_mul_eq_mul_div,
    div_lt_iff₀ hag, lt_div_iff₀ hc]

end Papers.arxiv_2104_06610

end

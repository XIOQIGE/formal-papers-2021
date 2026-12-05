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

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Problem Formulation, Trackability, and Realizability in ILC (`arXiv:2101.04345v1`)

This module formalizes Sections II and III of Deyuan Meng and Yuxin Wu, *"From Control to
Mathematics--Part I: Controllability-Based Design for Iterative Methods in Solving Linear
Equations"* (`arXiv:2101.04345v1`, `tilc_s.tex`), covering:

1. **Linear algebraic equations, iterative processes, and error dynamics**: `laeSolves`,
   `solutionSet`, `ilcOutput`, `trackingError`, `errorState`, `trackingError_succ_eq_errorState`,
   and $k$-stability `IsKStable`.
2. **Trackability, realizability, and subspaces**: `IsTrackable`, `IsRealizable`,
   `HasTrackabilityProperty`, `HasRealizabilityProperty`, `trackabilitySubspace`, and
   `realizabilitySubspace`.
3. **Column-space basis decompositions and criteria**: `ColumnSpaceDecomp` with universal
   existence (`exists_columnSpaceDecomp`, `exists_orthogonal_columnSpaceDecomp`), orthogonal
   complement and idempotent decomposition, four-way trackability equivalences, full-column-rank
   realizability criterion, and trackability/realizability subspace dichotomy.

## Main declarations

- `laeSolves`, `solutionSet`, `ilcOutput`, `trackingError`, `errorState`,
  `trackingError_succ_eq_errorState`, `IsKStable`, `isKStable_iff_spectralRadius_lt_one`,
  `isKStable_iff_tendsto_errorState`.
- `IsTrackable`, `IsRealizable`, `HasTrackabilityProperty`, `HasRealizabilityProperty`,
  `trackabilitySubspace`, `realizabilitySubspace`.
- `ColumnSpaceDecomp`, `exists_columnSpaceDecomp`, `exists_orthogonal_columnSpaceDecomp`,
  `exists_columnSpaceDecomp_with_H₁`.
- `orthogonal_range_mulVecLin`, `isCompl_range_G_range_F₂`, `isIdempotentElem_H₁_mul_F₁_transpose`,
  `isIdempotentElem_H₂_mul_F₂_transpose`, `H₁_mul_F₁_transpose_add_H₂_mul_F₂_transpose`
  (``).
- `isTrackable_tfae`, `isTrackable_iff_F₂_transpose_mulVec`,
  `isTrackable_iff_H₁_mul_F₁_transpose_mulVec` (``).
- `isRealizable_iff_rank_eq_of_isTrackable`, `isRealizable_iff_isTrackable_and_rank_eq`
  (``).
- `trackabilitySubspace_eq_range`, `trackabilitySubspace_eq_top_iff`,
  `realizabilitySubspace_eq_trackabilitySubspace_or_bot`,
  `realizabilitySubspace_eq_trackabilitySubspace_iff`,
  `realizabilitySubspace_eq_trackabilitySubspace_iff_of_ne_zero`,
  `hasTrackabilityProperty_iff_rank_eq`,
  `hasRealizabilityProperty_iff_square_full_rank` (``).

## Source correspondence

- `tilc_s.tex` (`arXiv:2101.04345v1`):
  - Section II (``, lines 101–151, `\eqref{eq1}`–`\eqref{eq5}`, ``):
    `laeSolves`, `ilcOutput`, `trackingError`, `errorState`, `trackingError_succ_eq_errorState`,
    `IsKStable`.
  - Section III-A (``, lines 159–183, ``, ``):
    `IsTrackable`, `IsRealizable`, `HasTrackabilityProperty`, `HasRealizabilityProperty`,
    `trackabilitySubspace`, `realizabilitySubspace`.
  - Section III-B (``, lines 185–322, ``, ``, ``,
    ``): `ColumnSpaceDecomp` and the decomposition, trackability, and realizability
    theorems.

## Formalization Notes

In `tilc_s.tex` (`arXiv:2101.04345v1`), `` (item 2, line 289) states
`realizabilitySubspace G = trackabilitySubspace G ↔ G.rank = q` without excluding `G = 0`. When
`G = 0` and `q ≥ 1`, `trackabilitySubspace 0 = ⊥` and `0` is not realizable, so
`realizabilitySubspace 0 = ⊥ = trackabilitySubspace 0` even though `G.rank = 0 ≠ q`. Both the
unconditional equivalence `realizabilitySubspace_eq_trackabilitySubspace_iff` (`G.rank = q ∨ G = 0`)
and the nondegenerate equivalence `realizabilitySubspace_eq_trackabilitySubspace_iff_of_ne_zero` are
proved here; see `Papers/arxiv_2101_04345/Errata.lean` for the compiling counterexample.
-/

public section

namespace Papers.arxiv_2101_04345

open Filter Matrix
open scoped Topology InnerProductSpace

/-! ### Section II: Linear algebraic equations, ILC process, and error dynamics -/

section ProblemFormulation

variable {p q : ℕ}

/-- Linear algebraic equation `Y_d = G *ᵥ U_d` for unknown `U_d : Fin q → ℝ`, transfer matrix
`G : Matrix (Fin p) (Fin q) ℝ`, and desired reference `Y_d : Fin p → ℝ`. -/
def laeSolves (G : Matrix (Fin p) (Fin q) ℝ) (U_d : Fin q → ℝ) (Y_d : Fin p → ℝ) : Prop :=
  G *ᵥ U_d = Y_d

theorem laeSolves_def (G : Matrix (Fin p) (Fin q) ℝ) (U_d : Fin q → ℝ) (Y_d : Fin p → ℝ) :
    laeSolves G U_d Y_d = (G *ᵥ U_d = Y_d) := by rfl

@[simp, grind =]
theorem laeSolves_iff {G : Matrix (Fin p) (Fin q) ℝ} {U_d : Fin q → ℝ} {Y_d : Fin p → ℝ} :
    laeSolves G U_d Y_d ↔ G *ᵥ U_d = Y_d := by rfl

/-- Set of all solutions `U_d : Fin q → ℝ` to the linear algebraic equation `G *ᵥ U_d = Y_d`. -/
def solutionSet (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) : Set (Fin q → ℝ) :=
  { U_d | laeSolves G U_d Y_d }

theorem solutionSet_def (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) :
    solutionSet G Y_d = { U_d | laeSolves G U_d Y_d } := by rfl

@[simp, grind =]
theorem mem_solutionSet_iff {G : Matrix (Fin p) (Fin q) ℝ} {Y_d : Fin p → ℝ} {U_d : Fin q → ℝ} :
    U_d ∈ solutionSet G Y_d ↔ G *ᵥ U_d = Y_d := by rfl

/-- Iterative learning control static input-output relation `Y = G *ᵥ U`. -/
def ilcOutput (G : Matrix (Fin p) (Fin q) ℝ) (U : Fin q → ℝ) : Fin p → ℝ := G *ᵥ U

theorem ilcOutput_def (G : Matrix (Fin p) (Fin q) ℝ) (U : Fin q → ℝ) :
    ilcOutput G U = G *ᵥ U := by rfl

@[simp, grind =]
theorem ilcOutput_apply (G : Matrix (Fin p) (Fin q) ℝ) (U : Fin q → ℝ) :
    ilcOutput G U = G *ᵥ U := by rfl

/-- Output tracking error `E = Y_d - G *ᵥ U` for reference `Y_d` and input `U`. -/
def trackingError (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) (U : Fin q → ℝ) : Fin p → ℝ :=
  Y_d - ilcOutput G U

theorem trackingError_def (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) (U : Fin q → ℝ) :
    trackingError G Y_d U = Y_d - ilcOutput G U := by rfl

@[simp, grind =]
theorem trackingError_apply (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) (U : Fin q → ℝ) :
    trackingError G Y_d U = Y_d - G *ᵥ U := by rfl

/-- Zero tracking error characterizes solutions of `G *ᵥ U = Y_d`. -/
theorem trackingError_eq_zero_iff {G : Matrix (Fin p) (Fin q) ℝ} {Y_d : Fin p → ℝ} {U : Fin q → ℝ} :
    trackingError G Y_d U = 0 ↔ G *ᵥ U = Y_d := by rw [trackingError_apply, sub_eq_zero, eq_comm]

/-- Discrete-time iteration-axis error state system `E_{k+1} = E_k + G *ᵥ Ψ_k` starting from `E₀`,
implemented via `Matrix.controlTrajectory 1 G E₀ Ψ`. -/
def errorState (G : Matrix (Fin p) (Fin q) ℝ) (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ) (k : ℕ) :
    Fin p → ℝ :=
  Matrix.controlTrajectory 1 G E₀ Ψ k

theorem errorState_def (G : Matrix (Fin p) (Fin q) ℝ) (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ)
    (k : ℕ) :
    errorState G E₀ Ψ k = Matrix.controlTrajectory 1 G E₀ Ψ k := by rfl

/-- Initial state of `errorState`. -/
@[simp, grind =]
theorem errorState_zero (G : Matrix (Fin p) (Fin q) ℝ) (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ) :
    errorState G E₀ Ψ 0 = E₀ := by rfl

/-- One-step transition of `errorState`: `E_{k+1} = E_k + G *ᵥ Ψ_k`. -/
@[simp, grind =]
theorem errorState_succ (G : Matrix (Fin p) (Fin q) ℝ) (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ)
    (k : ℕ) :
    errorState G E₀ Ψ (k + 1) = errorState G E₀ Ψ k + G *ᵥ Ψ k := by simp [errorState]

/-- Closed-form sum `errorState G E₀ Ψ k = E₀ + ∑ j ∈ Finset.range k, G *ᵥ Ψ j`. -/
theorem errorState_eq_add_sum (G : Matrix (Fin p) (Fin q) ℝ) (E₀ : Fin p → ℝ) (Ψ : ℕ → Fin q → ℝ)
    (k : ℕ) :
    errorState G E₀ Ψ k = E₀ + ∑ j ∈ Finset.range k, G *ᵥ Ψ j := by
  rw [errorState, Matrix.controlTrajectory_eq_pow_add_sum]
  simp

/-- One-step tracking error transition `E_{k+1} = E_k + G *ᵥ Ψ_k` with `Ψ_k = -(U_{k+1} - U_k)`. -/
theorem trackingError_succ_eq_errorState (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ)
    (U : ℕ → Fin q → ℝ) (k : ℕ) :
    trackingError G Y_d (U k) =
      errorState G (trackingError G Y_d (U 0)) (fun j ↦ -(U (j + 1) - U j)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [errorState_succ, ← ih, trackingError_apply, trackingError_apply, mulVec_neg, mulVec_sub]
    abel

/-- A feedback gain `K : Matrix (Fin q) (Fin p) ℝ` renders the iteration-axis error dynamics
`k`-stable if the closed-loop transition matrix `1 - G * K` is Schur stable. -/
def IsKStable (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ) : Prop :=
  (1 - G * K).IsSchurStable

theorem isKStable_def (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ) :
    IsKStable G K = (1 - G * K).IsSchurStable := by rfl

@[simp, grind =]
theorem isKStable_iff {G : Matrix (Fin p) (Fin q) ℝ} {K : Matrix (Fin q) (Fin p) ℝ} :
    IsKStable G K ↔ (1 - G * K).IsSchurStable := by rfl

/-- Spectral radius characterization `spectralRadius ℂ ((1 - G * K).map Complex.ofRealHom) < 1`
for `IsKStable G K` (valid for all `p : ℕ`, including `p = 0`). -/
theorem isKStable_iff_spectralRadius_lt_one {G : Matrix (Fin p) (Fin q) ℝ}
    {K : Matrix (Fin q) (Fin p) ℝ} :
    IsKStable G K ↔ spectralRadius ℂ ((1 - G * K).map Complex.ofRealHom) < 1 := by
  rw [isKStable_iff]
  by_cases hp : Nonempty (Fin p)
  · exact Matrix.isSchurStable_iff_spectralRadius_lt_one
  · have hemp : IsEmpty (Fin p) := not_nonempty_iff.mp hp
    have hss : (1 - G * K).IsSchurStable := Matrix.isSchurStable_of_isEmpty (1 - G * K)
    have hzero : (1 - G * K).map Complex.ofRealHom = 0 := Subsingleton.elim _ _
    have hsr : spectralRadius ℂ ((1 - G * K).map Complex.ofRealHom) < 1 := by
      rw [hzero, spectrum.spectralRadius_zero]
      exact zero_lt_one
    exact ⟨fun _ ↦ hsr, fun _ ↦ hss⟩

/-- Closed-loop trajectory characterization of `IsKStable G K`: for every initial error `E₀`, the
closed-loop error state under `Ψ_k = -K *ᵥ E_k` converges to `0`. -/
theorem isKStable_iff_tendsto_errorState {G : Matrix (Fin p) (Fin q) ℝ}
    {K : Matrix (Fin q) (Fin p) ℝ} :
    IsKStable G K ↔
      ∀ E₀ : Fin p → ℝ,
        Tendsto (fun k : ℕ ↦ errorState G E₀ (fun j ↦ -(K *ᵥ ((1 - G * K) ^ j *ᵥ E₀))) k)
          atTop (𝓝 0) := by
  have htraj : ∀ (E₀ : Fin p → ℝ) (k : ℕ),
      errorState G E₀ (fun j ↦ -(K *ᵥ ((1 - G * K) ^ j *ᵥ E₀))) k =
        (1 - G * K) ^ k *ᵥ E₀ := by
    intro E₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrhs : ((1 - G * K) * (1 - G * K) ^ k) *ᵥ E₀ =
          (1 - G * K) ^ k *ᵥ E₀ - G *ᵥ (K *ᵥ ((1 - G * K) ^ k *ᵥ E₀)) := by
        rw [sub_mul, one_mul, sub_mulVec, Matrix.mul_assoc]
        simp only [mulVec_mulVec]
      rw [errorState_succ, ih, pow_succ', hrhs, mulVec_neg]
      abel
  simp_rw [htraj, isKStable_iff, Matrix.isSchurStable_iff]
  refine ⟨fun h E₀ ↦ ?_, fun h ↦ ?_⟩
  · have hcont : Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M *ᵥ E₀) := by fun_prop
    have hlim : Tendsto (fun k : ℕ ↦ (1 - G * K) ^ k *ᵥ E₀) atTop
        (𝓝 ((0 : Matrix (Fin p) (Fin p) ℝ) *ᵥ E₀)) :=
      (hcont.tendsto 0).comp h
    simpa only [zero_mulVec] using hlim
  · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hj := tendsto_pi_nhds.mp (h (Pi.single j 1)) i
    simpa [Matrix.col_apply] using hj

end ProblemFormulation

/-! ### Section III-A: Trackability, realizability, and subspaces -/

section TrackabilityRealizability

variable {p q : ℕ}

/-- A desired reference `Y_d : Fin p → ℝ` is *trackable* for `G` if there exists at least one
input `U_d : Fin q → ℝ` satisfying `G *ᵥ U_d = Y_d`. -/
def IsTrackable (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) : Prop :=
  ∃ U_d : Fin q → ℝ, G *ᵥ U_d = Y_d

theorem isTrackable_def (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) :
    IsTrackable G Y_d = ∃ U_d : Fin q → ℝ, G *ᵥ U_d = Y_d := by rfl

@[simp, grind =]
theorem isTrackable_iff {G : Matrix (Fin p) (Fin q) ℝ} {Y_d : Fin p → ℝ} :
    IsTrackable G Y_d ↔ ∃ U_d : Fin q → ℝ, G *ᵥ U_d = Y_d := by rfl

/-- A desired reference `Y_d : Fin p → ℝ` is *realizable* for `G` if there exists a unique input
`U_d : Fin q → ℝ` satisfying `G *ᵥ U_d = Y_d`. -/
def IsRealizable (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) : Prop :=
  ∃! U_d : Fin q → ℝ, G *ᵥ U_d = Y_d

theorem isRealizable_def (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) :
    IsRealizable G Y_d = ∃! U_d : Fin q → ℝ, G *ᵥ U_d = Y_d := by rfl

@[simp, grind =]
theorem isRealizable_iff {G : Matrix (Fin p) (Fin q) ℝ} {Y_d : Fin p → ℝ} :
    IsRealizable G Y_d ↔ ∃! U_d : Fin q → ℝ, G *ᵥ U_d = Y_d := by rfl

/-- Every realizable reference is trackable. -/
theorem IsRealizable.isTrackable {G : Matrix (Fin p) (Fin q) ℝ} {Y_d : Fin p → ℝ}
    (h : IsRealizable G Y_d) : IsTrackable G Y_d :=
  h.exists

/-- System `G` has the *trackability property* if every `Y_d : Fin p → ℝ` is trackable. -/
def HasTrackabilityProperty (G : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ Y_d : Fin p → ℝ, IsTrackable G Y_d

theorem hasTrackabilityProperty_def (G : Matrix (Fin p) (Fin q) ℝ) :
    HasTrackabilityProperty G = ∀ Y_d : Fin p → ℝ, IsTrackable G Y_d := by rfl

@[simp, grind =]
theorem hasTrackabilityProperty_iff {G : Matrix (Fin p) (Fin q) ℝ} :
    HasTrackabilityProperty G ↔ ∀ Y_d : Fin p → ℝ, IsTrackable G Y_d := by rfl

/-- System `G` has the *realizability property* if every `Y_d : Fin p → ℝ` is realizable. -/
def HasRealizabilityProperty (G : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ Y_d : Fin p → ℝ, IsRealizable G Y_d

theorem hasRealizabilityProperty_def (G : Matrix (Fin p) (Fin q) ℝ) :
    HasRealizabilityProperty G = ∀ Y_d : Fin p → ℝ, IsRealizable G Y_d := by rfl

@[simp, grind =]
theorem hasRealizabilityProperty_iff {G : Matrix (Fin p) (Fin q) ℝ} :
    HasRealizabilityProperty G ↔ ∀ Y_d : Fin p → ℝ, IsRealizable G Y_d := by rfl

/-- The *trackability subspace* $\mathcal{Y}_T \subseteq \mathbb{R}^p$, spanned by all trackable
references for `G`. -/
def trackabilitySubspace (G : Matrix (Fin p) (Fin q) ℝ) : Submodule ℝ (Fin p → ℝ) :=
  Submodule.span ℝ { Y_d | IsTrackable G Y_d }

theorem trackabilitySubspace_def (G : Matrix (Fin p) (Fin q) ℝ) :
    trackabilitySubspace G = Submodule.span ℝ { Y_d | IsTrackable G Y_d } := by rfl

/-- A vector belongs to `trackabilitySubspace G` if and only if it is trackable for `G`. -/
@[simp, grind =]
theorem mem_trackabilitySubspace_iff {G : Matrix (Fin p) (Fin q) ℝ} {Y_d : Fin p → ℝ} :
    Y_d ∈ trackabilitySubspace G ↔ IsTrackable G Y_d := by
  have hset : ({ Y | IsTrackable G Y } : Set (Fin p → ℝ)) = LinearMap.range G.mulVecLin := by
    ext Y
    rfl
  rw [trackabilitySubspace_def, hset, Submodule.span_eq]
  rfl

/-- The *realizability subspace* $\mathcal{Y}_R \subseteq \mathbb{R}^p$, spanned by all realizable
references for `G`. -/
def realizabilitySubspace (G : Matrix (Fin p) (Fin q) ℝ) : Submodule ℝ (Fin p → ℝ) :=
  Submodule.span ℝ { Y_d | IsRealizable G Y_d }

theorem realizabilitySubspace_def (G : Matrix (Fin p) (Fin q) ℝ) :
    realizabilitySubspace G = Submodule.span ℝ { Y_d | IsRealizable G Y_d } := by rfl

/-- The realizability subspace is always contained in the trackability subspace. -/
theorem realizabilitySubspace_le_trackabilitySubspace (G : Matrix (Fin p) (Fin q) ℝ) :
    realizabilitySubspace G ≤ trackabilitySubspace G :=
  Submodule.span_mono fun _ h ↦ h.isTrackable

end TrackabilityRealizability

/-! ### Section III-B: Column-space basis decompositions and criteria -/

section ColumnSpaceDecomp

/-- Column-space basis and invertible complement decomposition for `G : Matrix (Fin p) (Fin q) ℝ`
of rank `m`:
- `H₁ : Matrix (Fin p) (Fin m) ℝ` has columns spanning `range G.mulVecLin`,
- `H₂ : Matrix (Fin p) (Fin (p - m)) ℝ` completes `[H₁ H₂]` to an invertible `p × p` matrix with
  inverse `[F₁ᵀ; F₂ᵀ]` (`F₁ : Matrix (Fin p) (Fin m) ℝ`, `F₂ : Matrix (Fin p) (Fin (p - m)) ℝ`),
  encoded via the exact biorthogonality and completeness relations `F₁ᵀ * H₁ = 1`, `F₁ᵀ * H₂ = 0`,
  `F₂ᵀ * H₁ = 0`, `F₂ᵀ * H₂ = 1`, and `H₁ * F₁ᵀ + H₂ * F₂ᵀ = 1`. -/
@[ext]
structure ColumnSpaceDecomp {p q : ℕ} (G : Matrix (Fin p) (Fin q) ℝ) (m : ℕ) where
  /-- Rank of `G` equals `m`. -/
  rank_eq : G.rank = m
  /-- Full-column-rank basis matrix `H₁` for the column space of `G`. -/
  H₁ : Matrix (Fin p) (Fin m) ℝ
  /-- Complementary full-column-rank matrix `H₂` such that `[H₁ H₂]` is invertible. -/
  H₂ : Matrix (Fin p) (Fin (p - m)) ℝ
  /-- Left-inverse upper block transpose `F₁` (`F₁ᵀ * H₁ = 1`, `F₁ᵀ * H₂ = 0`). -/
  F₁ : Matrix (Fin p) (Fin m) ℝ
  /-- Left-inverse lower block transpose `F₂` (`F₂ᵀ * H₁ = 0`, `F₂ᵀ * H₂ = 1`). -/
  F₂ : Matrix (Fin p) (Fin (p - m)) ℝ
  /-- Column space of `H₁` coincides with the column space of `G`. -/
  range_H₁ : LinearMap.range H₁.mulVecLin = LinearMap.range G.mulVecLin
  /-- Biorthogonality relation `F₁ᵀ * H₁ = 1`. -/
  F₁_transpose_mul_H₁ : F₁ᵀ * H₁ = 1
  /-- Biorthogonality relation `F₁ᵀ * H₂ = 0`. -/
  F₁_transpose_mul_H₂ : F₁ᵀ * H₂ = 0
  /-- Biorthogonality relation `F₂ᵀ * H₁ = 0`. -/
  F₂_transpose_mul_H₁ : F₂ᵀ * H₁ = 0
  /-- Biorthogonality relation `F₂ᵀ * H₂ = 1`. -/
  F₂_transpose_mul_H₂ : F₂ᵀ * H₂ = 1
  /-- Completeness identity `H₁ * F₁ᵀ + H₂ * F₂ᵀ = 1`. -/
  H₁_F₁_add_H₂_F₂ : H₁ * F₁ᵀ + H₂ * F₂ᵀ = 1

namespace ColumnSpaceDecomp

variable {p q m : ℕ} {G : Matrix (Fin p) (Fin q) ℝ} (d : ColumnSpaceDecomp G m)

include d in
/-- The rank `m` of `G` satisfies `m ≤ p`. -/
theorem rank_le : m ≤ p := by
  have hle : G.rank ≤ Fintype.card (Fin p) := rank_le_card_height G
  simpa [d.rank_eq] using hle

/-- Matrix-vector multiplication by `d.H₁` is injective. -/
theorem H₁_mulVec_injective : Function.Injective d.H₁.mulVec := by
  intro x y hxy
  have h1 : (d.F₁ᵀ * d.H₁) *ᵥ x = (d.F₁ᵀ * d.H₁) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa [d.F₁_transpose_mul_H₁] using h1

/-- Matrix-vector multiplication by `d.H₂` is injective. -/
theorem H₂_mulVec_injective : Function.Injective d.H₂.mulVec := by
  intro x y hxy
  have h1 : (d.F₂ᵀ * d.H₂) *ᵥ x = (d.F₂ᵀ * d.H₂) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa [d.F₂_transpose_mul_H₂] using h1

/-- Matrix-vector multiplication by `d.F₁` is injective. -/
theorem F₁_mulVec_injective : Function.Injective d.F₁.mulVec := by
  intro x y hxy
  have htr : d.H₁ᵀ * d.F₁ = 1 := by
    simpa [transpose_mul] using congrArg transpose d.F₁_transpose_mul_H₁
  have h1 : (d.H₁ᵀ * d.F₁) *ᵥ x = (d.H₁ᵀ * d.F₁) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa [htr] using h1

/-- Matrix-vector multiplication by `d.F₂` is injective. -/
theorem F₂_mulVec_injective : Function.Injective d.F₂.mulVec := by
  intro x y hxy
  have htr : d.H₂ᵀ * d.F₂ = 1 := by
    simpa [transpose_mul] using congrArg transpose d.F₂_transpose_mul_H₂
  have h1 : (d.H₂ᵀ * d.F₂) *ᵥ x = (d.H₂ᵀ * d.F₂) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa [htr] using h1

/-- `d.H₁` has full column rank `m`. -/
theorem rank_H₁ : d.H₁.rank = m := by
  simpa using (rank_eq_card_iff_mulVec_injective d.H₁).2 d.H₁_mulVec_injective

/-- `d.H₂` has full column rank `p - m`. -/
theorem rank_H₂ : d.H₂.rank = p - m := by
  simpa using (rank_eq_card_iff_mulVec_injective d.H₂).2 d.H₂_mulVec_injective

/-- `d.F₁` has full column rank `m`. -/
theorem rank_F₁ : d.F₁.rank = m := by
  simpa using (rank_eq_card_iff_mulVec_injective d.F₁).2 d.F₁_mulVec_injective

/-- `d.F₂` has full column rank `p - m`. -/
theorem rank_F₂ : d.F₂.rank = p - m := by
  simpa using (rank_eq_card_iff_mulVec_injective d.F₂).2 d.F₂_mulVec_injective

/-- Every vector in `LinearMap.range G.mulVecLin` is annihilated by `d.F₂ᵀ`. -/
theorem F₂_transpose_mulVec_of_mem_range {y : Fin p → ℝ} (hy : y ∈ LinearMap.range G.mulVecLin) :
    d.F₂ᵀ *ᵥ y = 0 := by
  rw [← d.range_H₁] at hy
  obtain ⟨c, rfl⟩ := hy
  rw [mulVecLin_apply, mulVec_mulVec, d.F₂_transpose_mul_H₁, zero_mulVec]

/-- Fundamental annihilation identity `d.F₂ᵀ * G = 0`. -/
@[simp]
theorem F₂_transpose_mul_G : d.F₂ᵀ * G = 0 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun u ↦ ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec, zero_mulVec]
  exact d.F₂_transpose_mulVec_of_mem_range ⟨u, rfl⟩

/-- Reconstruction identity `d.H₁ * d.F₁ᵀ * G = G`. -/
@[simp]
theorem H₁_mul_F₁_transpose_mul_G : d.H₁ * d.F₁ᵀ * G = G := by
  have h1 : (d.H₁ * d.F₁ᵀ + d.H₂ * d.F₂ᵀ) * G = G := by
    rw [d.H₁_F₁_add_H₂_F₂, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.mul_assoc d.H₂ d.F₂ᵀ G, d.F₂_transpose_mul_G, Matrix.mul_zero,
    add_zero] at h1
  exact h1

/-- `d.F₁ᵀ * G` has full row rank `m`. -/
theorem rank_F₁_transpose_mul_G : (d.F₁ᵀ * G).rank = m := by
  refine le_antisymm (by simpa using rank_le_card_height (d.F₁ᵀ * G)) ?_
  calc m = G.rank := d.rank_eq.symm
    _ = (d.H₁ * (d.F₁ᵀ * G)).rank := by rw [← Matrix.mul_assoc, d.H₁_mul_F₁_transpose_mul_G]
    _ ≤ (d.F₁ᵀ * G).rank := rank_mul_le_right d.H₁ (d.F₁ᵀ * G)

/-- Matrix-vector multiplication by `d.F₁ᵀ * G` is surjective onto `Fin m → ℝ`. -/
theorem F₁_transpose_mul_G_mulVec_surjective : Function.Surjective (d.F₁ᵀ * G).mulVec :=
  mulVec_surjective_iff_rank_eq_card.2 (by simpa using d.rank_F₁_transpose_mul_G)

end ColumnSpaceDecomp

/-- Given any full-column-rank matrix `H₁ : Matrix (Fin p) (Fin m) ℝ` whose column space equals
`LinearMap.range G.mulVecLin`, there exists an orthogonal-complement `ColumnSpaceDecomp G m`
extending `H₁` with `d.H₁ᵀ * d.H₂ = 0`, `d.F₁ = H₁ * (H₁ᵀ * H₁)⁻¹`, and `d.F₂ = d.H₂`. -/
theorem exists_columnSpaceDecomp_with_H₁ {p q m : ℕ} (G : Matrix (Fin p) (Fin q) ℝ)
    (hm : G.rank = m) (H₁ : Matrix (Fin p) (Fin m) ℝ) (hH₁_inj : Function.Injective H₁.mulVec)
    (hH₁_range : LinearMap.range H₁.mulVecLin = LinearMap.range G.mulVecLin) :
    ∃ d : ColumnSpaceDecomp G m,
      d.H₁ = H₁ ∧ d.H₁ᵀ * d.H₂ = 0 ∧ d.F₁ = H₁ * (H₁ᵀ * H₁)⁻¹ ∧ d.F₂ = d.H₂ := by
  classical
  let E := EuclideanSpace ℝ (Fin p)
  let toE : (Fin p → ℝ) ≃ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm
  let U : Submodule ℝ E := Submodule.map toE.toLinearMap (LinearMap.range H₁.mulVecLin)
  have hH₁_rank : H₁.rank = m := by simpa using (rank_eq_card_iff_mulVec_injective H₁).2 hH₁_inj
  have hU_dim : Module.finrank ℝ U = m := by
    rw [LinearEquiv.finrank_map_eq, ← Matrix.rank, hH₁_rank]
  have hU_ortho : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = p := by
    have h := U.finrank_add_finrank_orthogonal; rwa [finrank_euclideanSpace_fin] at h
  have hmp : m ≤ p := by simpa [hm] using rank_le_card_height G
  have hUperp_dim : Module.finrank ℝ Uᗮ = p - m := by omega
  let b₂ : OrthonormalBasis (Fin (p - m)) ℝ Uᗮ :=
    (stdOrthonormalBasis ℝ Uᗮ).reindex (finCongr hUperp_dim)
  let H₂ : Matrix (Fin p) (Fin (p - m)) ℝ := Matrix.of fun i j ↦ (b₂ j : E) i
  let F₁ : Matrix (Fin p) (Fin m) ℝ := H₁ * (H₁ᵀ * H₁)⁻¹
  have hGram_unit : IsUnit (H₁ᵀ * H₁) := by
    simpa using (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective H₁).2 hH₁_inj
  have hGram_det : IsUnit (H₁ᵀ * H₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hGram_unit
  have hGram_symm : (H₁ᵀ * H₁)ᵀ = H₁ᵀ * H₁ := by simp [Matrix.transpose_mul]
  have hF₁_H₁ : F₁ᵀ * H₁ = 1 := by
    have hinv_symm : ((H₁ᵀ * H₁)⁻¹)ᵀ = (H₁ᵀ * H₁)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hGram_symm]
    calc F₁ᵀ * H₁ = ((H₁ᵀ * H₁)⁻¹)ᵀ * H₁ᵀ * H₁ := by
          simp only [F₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (H₁ᵀ * H₁)⁻¹ * (H₁ᵀ * H₁) := by rw [hinv_symm, Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ hGram_det
  have hH₁_H₂ : H₁ᵀ * H₂ = 0 := by
    ext k j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hkU : toE (H₁ *ᵥ Pi.single k 1) ∈ U := ⟨H₁ *ᵥ Pi.single k 1, ⟨Pi.single k 1, rfl⟩, rfl⟩
    have hinner : ⟪toE (H₁ *ᵥ Pi.single k 1), (b₂ j : E)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal U (b₂ j : E)).mp (b₂ j).2 _ hkU
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    change (fun i ↦ (b₂ j : E) i) ⬝ᵥ (H₁ *ᵥ Pi.single k 1) = 0 at hinner
    simpa [Matrix.mul_apply, H₂, dotProduct, mulVec, Pi.single_apply, mul_comm] using hinner
  have hF₁_H₂ : F₁ᵀ * H₂ = 0 := by
    calc F₁ᵀ * H₂ = ((H₁ᵀ * H₁)⁻¹)ᵀ * (H₁ᵀ * H₂) := by
          simp only [F₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hH₁_H₂, Matrix.mul_zero]
  have hH₂_H₁ : H₂ᵀ * H₁ = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hH₁_H₂
  have hH₂_H₂ : H₂ᵀ * H₂ = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth : ⟪(b₂ j₂ : E), (b₂ j₁ : E)⟫_ℝ = if j₂ = j₁ then 1 else 0 :=
      orthonormal_iff_ite.mp b₂.orthonormal j₂ j₁
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [dotProduct, H₂, eq_comm] using horth
  have hcomp : H₁ * F₁ᵀ + H₂ * H₂ᵀ = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    simp only [Matrix.toLin'_apply, Matrix.one_mulVec, Matrix.add_mulVec, ← mulVec_mulVec]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.exists_add_mem_mem_orthogonal (K := U) (toE x)
    obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hu
    have hv_sum : v = ∑ j : Fin (p - m), (⟪(b₂ j : E), v⟫_ℝ) • (b₂ j : E) := by
      simpa using congrArg Subtype.val (b₂.sum_repr' ⟨v, hv⟩).symm
    have huv' : toE x = toE (H₁ *ᵥ c) + v := by simpa [mulVecLin_apply] using huv
    have hv_eq : v = toE (H₂ *ᵥ (fun j : Fin (p - m) ↦ ⟪(b₂ j : E), v⟫_ℝ)) := by
      conv_lhs => rw [hv_sum]
      apply toE.symm.injective; rw [toE.symm_apply_apply]; ext i
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        H₂, mulVec, dotProduct, of_apply, mul_comm, toE]; rfl
    have hx_eq : x = H₁ *ᵥ c + H₂ *ᵥ (fun j : Fin (p - m) ↦ ⟪(b₂ j : E), v⟫_ℝ) := by
      apply toE.injective
      rw [map_add, huv']
      exact congrArg (toE (H₁ *ᵥ c) + ·) hv_eq
    have hc1 : F₁ᵀ *ᵥ (H₁ *ᵥ c) = c := by rw [mulVec_mulVec, hF₁_H₁, Matrix.one_mulVec]
    have hd1 : F₁ᵀ *ᵥ (H₂ *ᵥ (fun j : Fin (p - m) ↦ ⟪(b₂ j : E), v⟫_ℝ)) = 0 := by
      rw [mulVec_mulVec, hF₁_H₂, Matrix.zero_mulVec]
    have hc2 : H₂ᵀ *ᵥ (H₁ *ᵥ c) = 0 := by rw [mulVec_mulVec, hH₂_H₁, Matrix.zero_mulVec]
    have hd2 : H₂ᵀ *ᵥ (H₂ *ᵥ (fun j : Fin (p - m) ↦ ⟪(b₂ j : E), v⟫_ℝ)) =
        fun j : Fin (p - m) ↦ ⟪(b₂ j : E), v⟫_ℝ := by
      rw [mulVec_mulVec, hH₂_H₂, Matrix.one_mulVec]
    have hx1 : H₁ *ᵥ (F₁ᵀ *ᵥ x) = H₁ *ᵥ c := by rw [hx_eq, mulVec_add, hc1, hd1, add_zero]
    have hx2 : H₂ *ᵥ (H₂ᵀ *ᵥ x) = H₂ *ᵥ (fun j : Fin (p - m) ↦ ⟪(b₂ j : E), v⟫_ℝ) := by
      rw [hx_eq, mulVec_add, hc2, hd2, zero_add]
    rw [hx1, hx2, ← hx_eq]
  exact ⟨⟨hm, H₁, H₂, F₁, H₂, hH₁_range, hF₁_H₁, hF₁_H₂, hH₂_H₁, hH₂_H₂, hcomp⟩,
    rfl, hH₁_H₂, rfl, rfl⟩

/-- Every matrix `G : Matrix (Fin p) (Fin q) ℝ` admits an orthogonal-complement
`ColumnSpaceDecomp G G.rank` with `d.H₁ᵀ * d.H₂ = 0`. -/
theorem exists_orthogonal_columnSpaceDecomp {p q : ℕ} (G : Matrix (Fin p) (Fin q) ℝ) :
    ∃ d : ColumnSpaceDecomp G G.rank,
      d.H₁ᵀ * d.H₂ = 0 ∧ d.F₁ = d.H₁ * (d.H₁ᵀ * d.H₁)⁻¹ ∧ d.F₂ = d.H₂ := by
  obtain ⟨V, W, hVW, _, _, hVinj, hWsurj, _⟩ := G.exists_full_rank_factorization
  have hrange : LinearMap.range V.mulVecLin = LinearMap.range G.mulVecLin := by
    conv_rhs => rw [hVW]
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp,
      LinearMap.range_eq_top.2 (fun y ↦ hWsurj y), Submodule.map_top]
  obtain ⟨d, hH1, h12, hF1, hF2⟩ := exists_columnSpaceDecomp_with_H₁ G rfl V hVinj hrange
  rw [← hH1] at hF1
  exact ⟨d, h12, hF1, hF2⟩

/-- Every matrix `G : Matrix (Fin p) (Fin q) ℝ` admits a `ColumnSpaceDecomp G G.rank`. -/
theorem exists_columnSpaceDecomp {p q : ℕ} (G : Matrix (Fin p) (Fin q) ℝ) :
    Nonempty (ColumnSpaceDecomp G G.rank) :=
  let ⟨d, _⟩ := exists_orthogonal_columnSpaceDecomp G
  ⟨d⟩

end ColumnSpaceDecomp

/-! ### Orthogonal complement, trackability, and realizability criteria -/

section MainTrackabilityTheorems

variable {p q m : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}

/-- For any `d : ColumnSpaceDecomp G m`, the orthogonal complement of `LinearMap.range G.mulVecLin`
with respect to the Euclidean dot product coincides with `LinearMap.range d.F₂.mulVecLin`. -/
theorem orthogonal_range_mulVecLin (d : ColumnSpaceDecomp G m) (θ : Fin p → ℝ) :
    (∀ y ∈ LinearMap.range G.mulVecLin, θ ⬝ᵥ y = 0) ↔ θ ∈ LinearMap.range d.F₂.mulVecLin := by
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · have htr : d.F₁ * d.H₁ᵀ + d.F₂ * d.H₂ᵀ = 1 := by
      simpa [Matrix.transpose_add, Matrix.transpose_mul] using
        congrArg Matrix.transpose d.H₁_F₁_add_H₂_F₂
    have hθ_eq : θ = d.F₁ *ᵥ (d.H₁ᵀ *ᵥ θ) + d.F₂ *ᵥ (d.H₂ᵀ *ᵥ θ) := by
      have h1 : (d.F₁ * d.H₁ᵀ + d.F₂ * d.H₂ᵀ) *ᵥ θ = θ := by rw [htr, Matrix.one_mulVec]
      simpa [Matrix.add_mulVec, ← mulVec_mulVec] using h1.symm
    have hH₁θ : d.H₁ᵀ *ᵥ θ = 0 := by
      ext j
      have hj_mem : d.H₁ *ᵥ Pi.single j 1 ∈ LinearMap.range G.mulVecLin := by
        rw [← d.range_H₁]; exact ⟨Pi.single j 1, rfl⟩
      have hj_dot := hθ _ hj_mem
      rw [dotProduct_comm] at hj_dot
      simpa [mulVec, dotProduct, Pi.single_apply, mul_comm] using hj_dot
    rw [hH₁θ, mulVec_zero, zero_add] at hθ_eq
    exact ⟨d.H₂ᵀ *ᵥ θ, hθ_eq.symm⟩
  · rintro ⟨v, rfl⟩ y hy
    have hyF₂ := d.F₂_transpose_mulVec_of_mem_range hy
    rw [mulVecLin_apply, dotProduct_comm (d.F₂ *ᵥ v) y, dotProduct_mulVec, ← mulVec_transpose,
      hyF₂, zero_dotProduct]

/-- Direct-sum decomposition
`LinearMap.range G.mulVecLin ⊕ LinearMap.range d.F₂.mulVecLin = ℝ^p`. -/
theorem isCompl_range_G_range_F₂ (d : ColumnSpaceDecomp G m) :
    IsCompl (LinearMap.range G.mulVecLin) (LinearMap.range d.F₂.mulVecLin) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxG hxF₂
    exact dotProduct_self_eq_zero.mp ((orthogonal_range_mulVecLin d x).2 hxF₂ x hxG)
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    let E := EuclideanSpace ℝ (Fin p)
    let toE : (Fin p → ℝ) ≃ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm
    let U : Submodule ℝ E := Submodule.map toE.toLinearMap (LinearMap.range G.mulVecLin)
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.exists_add_mem_mem_orthogonal (K := U) (toE x)
    obtain ⟨y, hy, rfl⟩ := hu
    have hvF₂ : toE.symm v ∈ LinearMap.range d.F₂.mulVecLin := by
      rw [← orthogonal_range_mulVecLin d]
      intro z hz
      have hinner : ⟪toE z, v⟫_ℝ = 0 := (Submodule.mem_orthogonal U v).mp hv _ ⟨z, hz, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      exact hinner
    have hx : x = y + toE.symm v := toE.injective (by simpa using huv)
    rw [hx]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hy) (Submodule.mem_sup_right hvF₂)

/-- `d.H₁ * d.F₁ᵀ` is idempotent. -/
theorem isIdempotentElem_H₁_mul_F₁_transpose (d : ColumnSpaceDecomp G m) :
    IsIdempotentElem (d.H₁ * d.F₁ᵀ) := by
  rw [IsIdempotentElem]
  calc (d.H₁ * d.F₁ᵀ) * (d.H₁ * d.F₁ᵀ)
      = d.H₁ * (d.F₁ᵀ * d.H₁) * d.F₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = d.H₁ * d.F₁ᵀ := by rw [d.F₁_transpose_mul_H₁, Matrix.mul_one]

/-- `d.H₂ * d.F₂ᵀ` is idempotent. -/
theorem isIdempotentElem_H₂_mul_F₂_transpose (d : ColumnSpaceDecomp G m) :
    IsIdempotentElem (d.H₂ * d.F₂ᵀ) := by
  rw [IsIdempotentElem]
  calc (d.H₂ * d.F₂ᵀ) * (d.H₂ * d.F₂ᵀ)
      = d.H₂ * (d.F₂ᵀ * d.H₂) * d.F₂ᵀ := by simp only [Matrix.mul_assoc]
    _ = d.H₂ * d.F₂ᵀ := by rw [d.F₂_transpose_mul_H₂, Matrix.mul_one]

/-- Completeness sum `d.H₁ * d.F₁ᵀ + d.H₂ * d.F₂ᵀ = 1` of the complementary projectors. -/
theorem H₁_mul_F₁_transpose_add_H₂_mul_F₂_transpose (d : ColumnSpaceDecomp G m) :
    d.H₁ * d.F₁ᵀ + d.H₂ * d.F₂ᵀ = 1 :=
  d.H₁_F₁_add_H₂_F₂

/-- Four-way equivalence characterizing trackable references `Y_d : Fin p → ℝ` for `G` with respect
to any `d : ColumnSpaceDecomp G m`:
1. `IsTrackable G Y_d`
2. `Y_d ∈ LinearMap.range G.mulVecLin`
3. `d.F₂ᵀ *ᵥ Y_d = 0`
4. `d.H₁ *ᵥ (d.F₁ᵀ *ᵥ Y_d) = Y_d`. -/
theorem isTrackable_tfae (d : ColumnSpaceDecomp G m) (Y_d : Fin p → ℝ) :
    List.TFAE [IsTrackable G Y_d, Y_d ∈ LinearMap.range G.mulVecLin, d.F₂ᵀ *ᵥ Y_d = 0,
      d.H₁ *ᵥ (d.F₁ᵀ *ᵥ Y_d) = Y_d] := by
  tfae_have 1 → 2 := fun ⟨U_d, hU⟩ ↦ ⟨U_d, hU⟩
  tfae_have 2 → 3 := d.F₂_transpose_mulVec_of_mem_range
  tfae_have 3 → 4 := fun hF₂ ↦ by
    have h1 : (d.H₁ * d.F₁ᵀ + d.H₂ * d.F₂ᵀ) *ᵥ Y_d = Y_d := by
      rw [d.H₁_F₁_add_H₂_F₂, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hF₂, mulVec_zero, add_zero] at h1
    exact h1
  tfae_have 4 → 1 := fun hproj ↦ by
    have hmem : d.H₁ *ᵥ (d.F₁ᵀ *ᵥ Y_d) ∈ LinearMap.range G.mulVecLin := by
      rw [← d.range_H₁]; exact ⟨d.F₁ᵀ *ᵥ Y_d, rfl⟩
    obtain ⟨U_d, hU⟩ := hmem
    exact ⟨U_d, hU.trans hproj⟩
  tfae_finish

/-- Characterization `IsTrackable G Y_d ↔ d.F₂ᵀ *ᵥ Y_d = 0`. -/
theorem isTrackable_iff_F₂_transpose_mulVec (d : ColumnSpaceDecomp G m) {Y_d : Fin p → ℝ} :
    IsTrackable G Y_d ↔ d.F₂ᵀ *ᵥ Y_d = 0 :=
  (isTrackable_tfae d Y_d).out 1 3

/-- Characterization `IsTrackable G Y_d ↔ d.H₁ *ᵥ (d.F₁ᵀ *ᵥ Y_d) = Y_d`. -/
theorem isTrackable_iff_H₁_mul_F₁_transpose_mulVec (d : ColumnSpaceDecomp G m) {Y_d : Fin p → ℝ} :
    IsTrackable G Y_d ↔ d.H₁ *ᵥ (d.F₁ᵀ *ᵥ Y_d) = Y_d :=
  (isTrackable_tfae d Y_d).out 1 4

/-- For any trackable desired reference `Y_d`, `Y_d` is realizable if and only if `G` has full
column rank `G.rank = q`. -/
theorem isRealizable_iff_rank_eq_of_isTrackable {G : Matrix (Fin p) (Fin q) ℝ} {Y_d : Fin p → ℝ}
    (hY : IsTrackable G Y_d) :
    IsRealizable G Y_d ↔ G.rank = q := by
  obtain ⟨U_d, rfl⟩ := hY
  rw [isRealizable_iff]
  have hinj_iff : Function.Injective G.mulVec ↔ G.rank = q := by
    simpa using (rank_eq_card_iff_mulVec_injective G).symm
  rw [← hinj_iff]
  refine ⟨fun huniq U₁ U₂ h12 ↦ ?_, fun hinj ↦ ⟨U_d, rfl, fun U hU ↦ hinj hU⟩⟩
  have h1 : G *ᵥ (U_d + (U₁ - U₂)) = G *ᵥ U_d := by
    rw [mulVec_add, mulVec_sub, h12, sub_self, add_zero]
  have heq : U_d + (U₁ - U₂) = U_d := huniq.unique h1 rfl
  exact sub_eq_zero.mp (by simpa using heq)

/-- Combined characterization: `IsRealizable G Y_d ↔ IsTrackable G Y_d ∧ G.rank = q`. -/
theorem isRealizable_iff_isTrackable_and_rank_eq {G : Matrix (Fin p) (Fin q) ℝ} {Y_d : Fin p → ℝ} :
    IsRealizable G Y_d ↔ IsTrackable G Y_d ∧ G.rank = q :=
  ⟨fun h ↦ ⟨h.isTrackable, (isRealizable_iff_rank_eq_of_isTrackable h.isTrackable).1 h⟩,
   fun ⟨hT, hr⟩ ↦ (isRealizable_iff_rank_eq_of_isTrackable hT).2 hr⟩

/-- The trackability subspace coincides with the column space `LinearMap.range G.mulVecLin`. -/
theorem trackabilitySubspace_eq_range (G : Matrix (Fin p) (Fin q) ℝ) :
    trackabilitySubspace G = LinearMap.range G.mulVecLin := by
  ext Y; rw [mem_trackabilitySubspace_iff]; rfl

/-- `trackabilitySubspace G = ⊤` if and only if `G.rank = p`. -/
theorem trackabilitySubspace_eq_top_iff (G : Matrix (Fin p) (Fin q) ℝ) :
    trackabilitySubspace G = ⊤ ↔ G.rank = p := by
  rw [trackabilitySubspace_eq_range, LinearMap.range_eq_top]
  have hsurj : Function.Surjective G.mulVec ↔ G.rank = p := by
    simpa using mulVec_surjective_iff_rank_eq_card (M := G)
  exact hsurj

/-- Characterization of `HasTrackabilityProperty G` as full row rank `G.rank = p`. -/
theorem hasTrackabilityProperty_iff_rank_eq (G : Matrix (Fin p) (Fin q) ℝ) :
    HasTrackabilityProperty G ↔ G.rank = p := by
  rw [← trackabilitySubspace_eq_top_iff, Submodule.eq_top_iff']
  simp_rw [mem_trackabilitySubspace_iff, hasTrackabilityProperty_iff]

private lemma realizabilitySubspace_eq_of_rank_eq {G : Matrix (Fin p) (Fin q) ℝ}
    (hr : G.rank = q) : realizabilitySubspace G = trackabilitySubspace G := by
  have hset : ({ Y | IsRealizable G Y } : Set (Fin p → ℝ)) = { Y | IsTrackable G Y } := by
    ext Y; simp only [Set.mem_ofPred_eq, isRealizable_iff_isTrackable_and_rank_eq, hr, and_true]
  rw [realizabilitySubspace_def, trackabilitySubspace_def, hset]

private lemma realizabilitySubspace_eq_bot_of_rank_ne {G : Matrix (Fin p) (Fin q) ℝ}
    (hr : G.rank ≠ q) : realizabilitySubspace G = ⊥ := by
  have hset : ({ Y | IsRealizable G Y } : Set (Fin p → ℝ)) = ∅ := by
    ext Y; simp only [Set.mem_ofPred_eq, isRealizable_iff_isTrackable_and_rank_eq, hr, and_false,
      Set.mem_empty_iff_false]
  rw [realizabilitySubspace_def, hset, Submodule.span_empty]

/-- Either `realizabilitySubspace G = trackabilitySubspace G` or `realizabilitySubspace G = ⊥`. -/
theorem realizabilitySubspace_eq_trackabilitySubspace_or_bot (G : Matrix (Fin p) (Fin q) ℝ) :
    realizabilitySubspace G = trackabilitySubspace G ∨ realizabilitySubspace G = ⊥ := by
  by_cases hr : G.rank = q
  · exact Or.inl (realizabilitySubspace_eq_of_rank_eq hr)
  · exact Or.inr (realizabilitySubspace_eq_bot_of_rank_ne hr)

/-- Unconditional characterization of `realizabilitySubspace G = trackabilitySubspace G`:
`realizabilitySubspace G = trackabilitySubspace G ↔ G.rank = q ∨ G = 0`. -/
theorem realizabilitySubspace_eq_trackabilitySubspace_iff (G : Matrix (Fin p) (Fin q) ℝ) :
    realizabilitySubspace G = trackabilitySubspace G ↔ G.rank = q ∨ G = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hG : G = 0
    · exact Or.inr hG
    · refine Or.inl (by_contra fun hr ↦ ?_)
      have hbot : LinearMap.range G.mulVecLin = ⊥ := by
        rw [← trackabilitySubspace_eq_range, ← h, realizabilitySubspace_eq_bot_of_rank_ne hr]
      exact hG <| Matrix.ext fun i j ↦ by
        have hj : G *ᵥ Pi.single j 1 ∈ LinearMap.range G.mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hj
        simpa [mulVec, dotProduct, Pi.single_apply] using congr_fun hj i
  · rcases h with hr | rfl
    · exact realizabilitySubspace_eq_of_rank_eq hr
    · have hT : trackabilitySubspace (0 : Matrix (Fin p) (Fin q) ℝ) = ⊥ := by
        rw [trackabilitySubspace_eq_range, Submodule.eq_bot_iff]
        rintro _ ⟨u, rfl⟩; simp
      rw [hT, eq_bot_iff, ← hT]
      exact realizabilitySubspace_le_trackabilitySubspace 0

/-- When `G ≠ 0`, `realizabilitySubspace G = trackabilitySubspace G` if and only if
`G.rank = q`. -/
theorem realizabilitySubspace_eq_trackabilitySubspace_iff_of_ne_zero
    {G : Matrix (Fin p) (Fin q) ℝ} (hG : G ≠ 0) :
    realizabilitySubspace G = trackabilitySubspace G ↔ G.rank = q := by
  rw [realizabilitySubspace_eq_trackabilitySubspace_iff, or_iff_left hG]

/-- System `G` has the realizability property if and only if `G` is square (`p = q`) and invertible
(`G.rank = p`). -/
theorem hasRealizabilityProperty_iff_square_full_rank (G : Matrix (Fin p) (Fin q) ℝ) :
    HasRealizabilityProperty G ↔ p = q ∧ G.rank = p := by
  rw [hasRealizabilityProperty_iff]
  simp_rw [isRealizable_iff_isTrackable_and_rank_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hpq, hr⟩ Y ↦ ?_⟩
  · have hrp : G.rank = p := (hasTrackabilityProperty_iff_rank_eq G).1 fun Y ↦ (h Y).1
    exact ⟨hrp.symm.trans (h 0).2, hrp⟩
  · subst hpq
    exact ⟨(hasTrackabilityProperty_iff_rank_eq G).2 hr Y, hr⟩

end MainTrackabilityTheorems

end Papers.arxiv_2101_04345

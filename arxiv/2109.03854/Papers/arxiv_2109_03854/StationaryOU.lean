module

/- Source paper attribution (adapted work):
   Adapted from Choon-Lin Ho (https://arxiv.org/abs/2109.03854); copyright (c) 2021 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Papers.arxiv_2109_03854.GeneralizedOU
public import Papers.arxiv_2109_03854.ShapeInvariance

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Stationary Ornstein–Uhlenbeck Process and Supersymmetric Hierarchy

Formalization of Section V.C of Choon-Lin Ho, *Time-dependent Darboux transformation and
supersymmetric hierarchy of Fokker-Planck equations* (`arXiv:2109.03854v2`,
`main.tex`): constant-parameter shape invariance, unified
forward (`+k`) and backward (`-k`) SUSY hierarchies, the standard OU fundamental solution `P₀`
(normalization, FPE solution, and Dirac-delta `t → 0+` limits), explicit members `P_{±1}`, `P_2`,
`P_{-2}`, and the Hermite/Mehler eigen-expansion proof of `P₁ = P_{-1}`.

## Main declarations

* `Papers.arxiv_2109_03854.stationaryOUOmega`, `Papers.arxiv_2109_03854.stationaryOUW`,
  `Papers.arxiv_2109_03854.isShapeInvariant_stationaryOU`,
  `Papers.arxiv_2109_03854.isShapeInvariantChain_stationaryOU`,
  `Papers.arxiv_2109_03854.stationaryOUW_shapeInvariant`: domain `{p | 0 < p.2}`, prepotential
  `γ x^2 / 4`, drift `-γ x`, and shape invariance (`\label{SI-osc}` at constant `γ`).
* `Papers.arxiv_2109_03854.stationaryOUForwardStep`,
  `Papers.arxiv_2109_03854.stationaryOUBackwardStep`,
  `Papers.arxiv_2109_03854.stationaryOUHierarchy`,
  `Papers.arxiv_2109_03854.contDiffOn_stationaryOUHierarchy`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_stationaryOUHierarchy`: unified `ℤ`-indexed
  hierarchy.
* `Papers.arxiv_2109_03854.stationaryOUP0`,
  `Papers.arxiv_2109_03854.stationaryOUP0_eq_gaussianPDFReal`,
  `Papers.arxiv_2109_03854.integral_stationaryOUP0`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_stationaryOUP0`,
  `Papers.arxiv_2109_03854.tendsto_stationaryOUP0_nhdsGT_zero_of_ne`,
  `Papers.arxiv_2109_03854.tendsto_integral_stationaryOUP0_mul_nhdsGT_zero`: fundamental solution
  (`\label{ou1}`), Gaussian normalization, FPE proof, and Dirac-delta `t → 0+` limits.
* `Papers.arxiv_2109_03854.stationaryOUP1Paper`, `Papers.arxiv_2109_03854.stationaryOUP2Paper`,
  `Papers.arxiv_2109_03854.stationaryOUM2Paper`,
  `Papers.arxiv_2109_03854.stationaryOUHierarchy_one_eq_neg_paper`,
  `Papers.arxiv_2109_03854.stationaryOUHierarchy_neg_one_eq_one`,
  `Papers.arxiv_2109_03854.stationaryOUHierarchy_two_eq_paper`,
  `Papers.arxiv_2109_03854.stationaryOUHierarchy_neg_two_eq_paper`: closed forms and FPE proofs.
* `Papers.arxiv_2109_03854.stationaryOUHermiteCoeff`,
  `Papers.arxiv_2109_03854.stationaryOUEigenfn`,
  `Papers.arxiv_2109_03854.hasSum_stationaryOUP0_hermite`,
  `Papers.arxiv_2109_03854.stationaryOUHermiteCoeff_succ_mul_sqrt`,
  `Papers.arxiv_2109_03854.stationaryOUHierarchy_one_eq_hermite_tsum`,
  `Papers.arxiv_2109_03854.stationaryOUHierarchy_neg_one_eq_hermite_tsum`,
  `Papers.arxiv_2109_03854.stationaryOU_one_witness`: Mehler/Hermite proof and `γ = 1` witness.

## Source correspondence

* `main.tex` (Section V.C, lines 387–419):
  line 389 (`stationaryOUW`), lines 391–396 (`stationaryOUHierarchy`), lines 398–404
  (`\label{ou1}`, `stationaryOUP0`, `t → 0+`), lines 405–416 (`P_{±1}`, `P_2`, `P_{-2}`),
  and line 418 (Hermite/Mehler proof of `P₁ = P_{-1}`).
* Sign conventions for Eq. (37): the source writes `\propto` for `P_{±1}`, `P_2`, `P_{-2}`;
  under Eq. (35), `P_1 = P_{-1} = -stationaryOUP1Paper`, while `P_2 = stationaryOUP2Paper` and
  `P_{-2} = stationaryOUM2Paper` with proportionality constant `+1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2109_03854

/-! ### 1. Stationary OU Prepotential and Shape Invariance (line 389) -/

section StationaryOUPrepotential

/-- Positive-time domain `{p : ℝ × ℝ | 0 < p.2}` for the stationary OU hierarchy. -/
def stationaryOUOmega : Set (ℝ × ℝ) := {p | 0 < p.2}

/-- Definitional unfolding of `stationaryOUOmega`. -/
theorem stationaryOUOmega_def : stationaryOUOmega = {p : ℝ × ℝ | 0 < p.2} := by rfl

/-- Membership characterization for `stationaryOUOmega`. -/
@[simp, grind =]
theorem mem_stationaryOUOmega_iff (p : ℝ × ℝ) : p ∈ stationaryOUOmega ↔ 0 < p.2 := by rfl

/-- `stationaryOUOmega` is open in `ℝ × ℝ`. -/
theorem isOpen_stationaryOUOmega : IsOpen stationaryOUOmega :=
  isOpen_lt continuous_const continuous_snd

/-- Stationary Ornstein–Uhlenbeck prepotential `W(x; γ) = γ x^2 / 4` (line 389). -/
noncomputable def stationaryOUW (γ x : ℝ) : ℝ := γ * x ^ 2 / 4

/-- Definitional unfolding of `stationaryOUW`. -/
theorem stationaryOUW_def (γ x : ℝ) : stationaryOUW γ x = γ * x ^ 2 / 4 := by rfl

/-- Pointwise evaluation formula for `stationaryOUW`. -/
@[simp, grind =]
theorem stationaryOUW_apply (γ x : ℝ) : stationaryOUW γ x = γ * x ^ 2 / 4 := by rfl

/-- Identification of `(x, t) ↦ stationaryOUW γ x` with `genOUPrepotential (fun _ ↦ γ)`. -/
theorem stationaryOUW_eq_genOUPrepotential (γ : ℝ) (q : ℝ × ℝ) :
    stationaryOUW γ q.1 = genOUPrepotential (fun _ ↦ γ) q := by
  rw [stationaryOUW_def, genOUPrepotential_def]

/-- Smoothness of `stationaryOUW γ` on any set `U`. -/
theorem contDiffOn_stationaryOUW {m : WithTop ℕ∞} (γ : ℝ) (U : Set ℝ) :
    ContDiffOn ℝ m (stationaryOUW γ) U :=
  (((contDiffOn_const (c := γ)).mul (contDiffOn_id.pow 2)).div_const 4).congr fun _ _ ↦ by
    rw [stationaryOUW_def, id_eq]

/-- First derivative of `stationaryOUW γ`. -/
theorem hasDerivAt_stationaryOUW (γ x : ℝ) : HasDerivAt (stationaryOUW γ) (γ * x / 2) x :=
  (by convert (((hasDerivAt_pow 2 x).const_mul γ).div_const 4) using 1; ring :
    HasDerivAt (fun y : ℝ ↦ γ * y ^ 2 / 4) (γ * x / 2) x).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ stationaryOUW_def γ y)

/-- Pointwise derivative `deriv (stationaryOUW γ) x = γ * x / 2`. -/
theorem deriv_stationaryOUW (γ x : ℝ) : deriv (stationaryOUW γ) x = γ * x / 2 :=
  (hasDerivAt_stationaryOUW γ x).deriv

/-- Second derivative `deriv (deriv (stationaryOUW γ)) x = γ / 2`. -/
theorem deriv_deriv_stationaryOUW (γ x : ℝ) : deriv (deriv (stationaryOUW γ)) x = γ / 2 := by
  rw [show deriv (stationaryOUW γ) = fun y ↦ γ * y / 2 from funext (deriv_stationaryOUW γ)]
  exact (by convert (((hasDerivAt_id' x).const_mul γ).div_const 2) using 1; ring :
    HasDerivAt (fun y : ℝ ↦ γ * y / 2) (γ / 2) x).deriv

/-- Stationary Ornstein–Uhlenbeck drift `prepotentialDrift` equals `-γ * x` (line 389). -/
theorem prepotentialDrift_stationaryOUW (γ : ℝ) (q : ℝ × ℝ) :
    prepotentialDrift (fun p ↦ stationaryOUW γ p.1) q = -γ * q.1 := by
  rw [show (fun p : ℝ × ℝ ↦ stationaryOUW γ p.1) = genOUPrepotential (fun _ ↦ γ) from
    funext (stationaryOUW_eq_genOUPrepotential γ)]
  exact prepotentialDrift_genOUPrepotential (fun _ ↦ γ) q

/-- Constant-parameter shape invariance (`a_n = γ`, `R(a_n) = γ`) of `stationaryOUW` (line 389).
-/
theorem isShapeInvariant_stationaryOU : IsShapeInvariant Set.univ stationaryOUW id id := by
  rw [isShapeInvariant_iff]; intro γ x _; simp only [id_eq]
  rw [deriv_stationaryOUW, deriv_deriv_stationaryOUW]; ring

/-- `ℤ`-indexed shape-invariant parameter chain for `stationaryOUW` at constant `γ`. -/
theorem isShapeInvariantChain_stationaryOU (γ : ℝ) :
    IsShapeInvariantChain Set.univ stationaryOUW (fun _ ↦ γ) id :=
  isShapeInvariant_stationaryOU.toChain fun _ ↦ rfl

/-- Planar shape-invariance identity (`\label{SI-osc}` specialized to constant `γ`). -/
theorem stationaryOUW_shapeInvariant (γ : ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ stationaryOUW γ q.1) p ^ 2 +
        partialFst (partialFst (fun q ↦ stationaryOUW γ q.1)) p =
      partialFst (fun q ↦ stationaryOUW γ q.1) p ^ 2 -
        partialFst (partialFst (fun q ↦ stationaryOUW γ q.1)) p + γ := by
  rw [show (fun q : ℝ × ℝ ↦ stationaryOUW γ q.1) = genOUPrepotential (fun _ ↦ γ) from
    funext (stationaryOUW_eq_genOUPrepotential γ)]
  exact genOUPrepotential_shapeInvariant (fun _ ↦ γ) p

end StationaryOUPrepotential

/-! ### 2. Unified Forward (`+k`) and Backward (`-k`) SUSY Hierarchy (lines 391–396) -/

section UnifiedHierarchy

/-- Single forward SUSY step `P_{k+1}` for the stationary OU process (lines 393–394, `+` sign).
-/
noncomputable def stationaryOUForwardStep (γ : ℝ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(γ * p.1 ^ 2 / 4 - γ * p.2)) *
    (partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * P_prev q) p +
      (γ * p.1 / 2) * (Real.exp (γ * p.1 ^ 2 / 4) * P_prev p))

/-- Definitional unfolding of `stationaryOUForwardStep`. -/
theorem stationaryOUForwardStep_def (γ : ℝ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryOUForwardStep γ P_prev p =
      Real.exp (-(γ * p.1 ^ 2 / 4 - γ * p.2)) *
        (partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * P_prev q) p +
          (γ * p.1 / 2) * (Real.exp (γ * p.1 ^ 2 / 4) * P_prev p)) := by rfl

/-- Pointwise evaluation formula for `stationaryOUForwardStep`. -/
@[simp, grind =]
theorem stationaryOUForwardStep_apply (γ : ℝ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryOUForwardStep γ P_prev p =
      Real.exp (-(γ * p.1 ^ 2 / 4 - γ * p.2)) *
        (partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * P_prev q) p +
          (γ * p.1 / 2) * (Real.exp (γ * p.1 ^ 2 / 4) * P_prev p)) := by rfl

/-- Identification of `stationaryOUForwardStep` with `stationaryForwardStep`. -/
theorem stationaryOUForwardStep_eq_stationaryForwardStep (γ : ℝ) (m : ℤ)
    (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryOUForwardStep γ P_prev p =
      stationaryForwardStep stationaryOUW (fun _ ↦ γ) id m P_prev p := by
  rw [stationaryOUForwardStep_def, stationaryForwardStep_def, deriv_stationaryOUW]
  simp only [stationaryOUW_apply, id_eq]

/-- Single backward SUSY step `P_{-(k+1)}` for the stationary OU process (lines 393–394, `-` sign).
-/
noncomputable def stationaryOUBackwardStep (γ : ℝ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(γ * p.1 ^ 2 / 4 + γ * p.2)) *
    (partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * P_prev q) p -
      (γ * p.1 / 2) * (Real.exp (γ * p.1 ^ 2 / 4) * P_prev p))

/-- Definitional unfolding of `stationaryOUBackwardStep`. -/
theorem stationaryOUBackwardStep_def (γ : ℝ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryOUBackwardStep γ P_prev p =
      Real.exp (-(γ * p.1 ^ 2 / 4 + γ * p.2)) *
        (partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * P_prev q) p -
          (γ * p.1 / 2) * (Real.exp (γ * p.1 ^ 2 / 4) * P_prev p)) := by rfl

/-- Pointwise evaluation formula for `stationaryOUBackwardStep`. -/
@[simp, grind =]
theorem stationaryOUBackwardStep_apply (γ : ℝ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryOUBackwardStep γ P_prev p =
      Real.exp (-(γ * p.1 ^ 2 / 4 + γ * p.2)) *
        (partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * P_prev q) p -
          (γ * p.1 / 2) * (Real.exp (γ * p.1 ^ 2 / 4) * P_prev p)) := by rfl

/-- Identification of `stationaryOUBackwardStep` with `stationaryBackwardStep`. -/
theorem stationaryOUBackwardStep_eq_stationaryBackwardStep (γ : ℝ) (m : ℤ)
    (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryOUBackwardStep γ P_prev p =
      stationaryBackwardStep stationaryOUW (fun _ ↦ γ) id m P_prev p := by
  rw [stationaryOUBackwardStep_def, stationaryBackwardStep_def, deriv_stationaryOUW]
  simp only [stationaryOUW_apply, id_eq]

/-- Unified signed SUSY hierarchy `P_k` (`k : ℤ`) for the stationary Ornstein–Uhlenbeck process
(lines 391–396). -/
noncomputable def stationaryOUHierarchy (γ : ℝ) (P₀ : ℝ × ℝ → ℝ) : ℤ → ℝ × ℝ → ℝ
  | Int.ofNat n => stationaryForwardHierarchySol stationaryOUW (fun _ ↦ γ) id 0 P₀ n
  | Int.negSucc n => stationaryBackwardHierarchySol stationaryOUW (fun _ ↦ γ) id 0 P₀ (n + 1)

/-- Base case `k = 0` of `stationaryOUHierarchy`. -/
@[simp, grind =]
theorem stationaryOUHierarchy_zero (γ : ℝ) (P₀ : ℝ × ℝ → ℝ) :
    stationaryOUHierarchy γ P₀ 0 = P₀ := by rfl

/-- Nonnegative indices `n : ℕ` match `stationaryForwardHierarchySol`. -/
theorem stationaryOUHierarchy_eq_forward (γ : ℝ) (P₀ : ℝ × ℝ → ℝ) (n : ℕ) :
    stationaryOUHierarchy γ P₀ (n : ℤ) =
      stationaryForwardHierarchySol stationaryOUW (fun _ ↦ γ) id 0 P₀ n := by rfl

/-- Nonpositive indices `-(n : ℤ)` (`n : ℕ`) match `stationaryBackwardHierarchySol`. -/
theorem stationaryOUHierarchy_eq_backward (γ : ℝ) (P₀ : ℝ × ℝ → ℝ) (n : ℕ) :
    stationaryOUHierarchy γ P₀ (-(n : ℤ)) =
      stationaryBackwardHierarchySol stationaryOUW (fun _ ↦ γ) id 0 P₀ n := by
  cases n <;> rfl

/-- Forward recurrence step `(n : ℤ) + 1` for `stationaryOUHierarchy`. -/
@[simp, grind =]
theorem stationaryOUHierarchy_ofNat_succ (γ : ℝ) (P₀ : ℝ × ℝ → ℝ) (n : ℕ) :
    stationaryOUHierarchy γ P₀ ((n : ℤ) + 1) =
      stationaryOUForwardStep γ (stationaryOUHierarchy γ P₀ (n : ℤ)) := by
  rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
    stationaryOUHierarchy_eq_forward, stationaryOUHierarchy_eq_forward,
    stationaryForwardHierarchySol_succ]
  ext p; exact (stationaryOUForwardStep_eq_stationaryForwardStep γ (0 + (n : ℤ)) _ p).symm

/-- Backward recurrence step `-(n + 1 : ℤ)` for `stationaryOUHierarchy`. -/
@[simp, grind =]
theorem stationaryOUHierarchy_negSucc (γ : ℝ) (P₀ : ℝ × ℝ → ℝ) (n : ℕ) :
    stationaryOUHierarchy γ P₀ (Int.negSucc n) =
      stationaryOUBackwardStep γ (stationaryOUHierarchy γ P₀ (-(n : ℤ))) := by
  have h1 : stationaryOUHierarchy γ P₀ (Int.negSucc n) =
      stationaryBackwardHierarchySol stationaryOUW (fun _ ↦ γ) id 0 P₀ (n + 1) := by rfl
  rw [h1, stationaryBackwardHierarchySol_succ, stationaryOUHierarchy_eq_backward]
  ext p; exact (stationaryOUBackwardStep_eq_stationaryBackwardStep γ (0 - (n + 1 : ℤ)) _ p).symm

private lemma contDiffOn_stationaryOUStep {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {γ c s : ℝ} {P_prev : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ ⊤ P_prev Ω) :
    ContDiffOn ℝ ⊤ (fun p ↦ Real.exp (-(γ * p.1 ^ 2 / 4 + c * (γ * p.2))) *
      (partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * P_prev q) p +
        s * ((γ * p.1 / 2) * (Real.exp (γ * p.1 ^ 2 / 4) * P_prev p)))) Ω := by
  have htop : (⊤ : WithTop ℕ∞) + 1 = ⊤ := rfl
  have hexp : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.exp (γ * q.1 ^ 2 / 4)) Ω :=
    (((contDiffOn_const (c := γ)).mul (contDiffOn_fst.pow 2)).div_const 4).exp
  have hmul : ContDiffOn ℝ (⊤ + 1) (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * P_prev q) Ω := by
    rw [htop]; exact hexp.mul hP
  have hdrift : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ γ * q.1 / 2) Ω :=
    ((contDiffOn_const (c := γ)).mul contDiffOn_fst).div_const 2
  have hinner := (hmul.partialFst hΩ).add ((contDiffOn_const (c := s)).mul
    (hdrift.mul (by rwa [htop] at hmul)))
  have hpre : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp (-(γ * p.1 ^ 2 / 4 + c * (γ * p.2)))) Ω :=
    ((((contDiffOn_const (c := γ)).mul (contDiffOn_fst.pow 2)).div_const 4).add
      ((contDiffOn_const (c := c)).mul ((contDiffOn_const (c := γ)).mul contDiffOn_snd))).neg.exp
  exact hpre.mul hinner

/-- Smoothness preservation for `stationaryOUHierarchy` on any open set `Ω`. -/
theorem contDiffOn_stationaryOUHierarchy {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {γ : ℝ}
    {P₀ : ℝ × ℝ → ℝ} (hP₀ : ContDiffOn ℝ ⊤ P₀ Ω) (k : ℤ) :
    ContDiffOn ℝ ⊤ (stationaryOUHierarchy γ P₀ k) Ω := by
  cases k with
  | ofNat n =>
    induction n with
    | zero => exact hP₀
    | succ n ih =>
      have ih' : ContDiffOn ℝ ⊤ (stationaryOUHierarchy γ P₀ (n : ℤ)) Ω := ih
      change ContDiffOn ℝ ⊤ (stationaryOUHierarchy γ P₀ ((n : ℤ) + 1)) Ω
      rw [stationaryOUHierarchy_ofNat_succ]
      exact (contDiffOn_stationaryOUStep hΩ (c := -1) (s := 1) ih').congr fun p _ ↦ by
        rw [stationaryOUForwardStep_def]; ring_nf
  | negSucc n =>
    induction n with
    | zero =>
      rw [stationaryOUHierarchy_negSucc, Nat.cast_zero, neg_zero, stationaryOUHierarchy_zero]
      exact (contDiffOn_stationaryOUStep hΩ (c := 1) (s := -1) hP₀).congr fun p _ ↦ by
        rw [stationaryOUBackwardStep_def]; ring_nf
    | succ n ih =>
      have ih' : ContDiffOn ℝ ⊤ (stationaryOUHierarchy γ P₀ (-((n + 1 : ℕ) : ℤ))) Ω := ih
      rw [stationaryOUHierarchy_negSucc]
      exact (contDiffOn_stationaryOUStep hΩ (c := 1) (s := -1) ih').congr fun p _ ↦ by
        rw [stationaryOUBackwardStep_def]; ring_nf

/-- **Unified stationary OU SUSY hierarchy theorem** (lines 389–396): every `P_k` (`k : ℤ`)
solves the same stationary OU Fokker–Planck equation with drift `-γ x` and diffusion `1` on `Ω`.
-/
theorem isFokkerPlanckSolOn_stationaryOUHierarchy {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {γ : ℝ}
    {P₀ : ℝ × ℝ → ℝ} (hP₀ : ContDiffOn ℝ ⊤ P₀ Ω)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (fun q ↦ -γ * q.1) 1 P₀) (k : ℤ) :
    IsFokkerPlanckSolOn Ω (fun q ↦ -γ * q.1) 1 (stationaryOUHierarchy γ P₀ k) := by
  have hdrift : EqOn (fun q : ℝ × ℝ ↦ -2 * deriv (stationaryOUW γ) q.1) (fun q ↦ -γ * q.1) Ω :=
    fun q _ ↦ by dsimp only; rw [deriv_stationaryOUW]; ring
  have hP₀_sol' := hP₀_sol.congrOn hΩ hdrift.symm fun _ _ ↦ rfl
  have hW_cd : ∀ _ : ℤ, ContDiffOn ℝ ⊤ (stationaryOUW γ) Set.univ := fun _ ↦
    contDiffOn_stationaryOUW γ Set.univ
  cases k with
  | ofNat n =>
    exact (isFokkerPlanckSolOn_stationaryForwardHierarchySol_top hΩ (fun _ _ ↦ Set.mem_univ _)
      hP₀ hW_cd (isShapeInvariantChain_stationaryOU γ) hP₀_sol' n).congrOn hΩ hdrift
      fun _ _ ↦ rfl
  | negSucc n =>
    exact (isFokkerPlanckSolOn_stationaryBackwardHierarchySol_top hΩ (fun _ _ ↦ Set.mem_univ _)
      hP₀ hW_cd (isShapeInvariantChain_stationaryOU γ) hP₀_sol' (n + 1)).congrOn hΩ hdrift
      fun _ _ ↦ rfl

end UnifiedHierarchy

/-! ### 3. Standard OU Fundamental Solution `P₀(x, t)` (`\label{ou1}`, lines 398–404) -/

section FundamentalSolution

/-- Standard Ornstein–Uhlenbeck fundamental solution (`\label{ou1}`, line 400). -/
noncomputable def stationaryOUP0 (γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (γ / (2 * Real.pi * (1 - Real.exp (-2 * γ * p.2)))) *
    Real.exp (-(γ * p.1 ^ 2 / (2 * (1 - Real.exp (-2 * γ * p.2)))))

/-- Definitional unfolding of `stationaryOUP0`. -/
theorem stationaryOUP0_def (γ : ℝ) (p : ℝ × ℝ) :
    stationaryOUP0 γ p =
      Real.sqrt (γ / (2 * Real.pi * (1 - Real.exp (-2 * γ * p.2)))) *
        Real.exp (-(γ * p.1 ^ 2 / (2 * (1 - Real.exp (-2 * γ * p.2))))) := by rfl

/-- Pointwise evaluation formula for `stationaryOUP0`. -/
@[simp, grind =]
theorem stationaryOUP0_apply (γ : ℝ) (p : ℝ × ℝ) :
    stationaryOUP0 γ p =
      Real.sqrt (γ / (2 * Real.pi * (1 - Real.exp (-2 * γ * p.2)))) *
        Real.exp (-(γ * p.1 ^ 2 / (2 * (1 - Real.exp (-2 * γ * p.2))))) := by rfl

private lemma one_sub_exp_neg_two_mul_pos {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    0 < 1 - Real.exp (-2 * γ * t) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

/-- `stationaryOUP0 γ` is strictly positive on `stationaryOUOmega` when `0 < γ`. -/
theorem stationaryOUP0_pos {γ : ℝ} (hγ : 0 < γ) {p : ℝ × ℝ} (hp : p ∈ stationaryOUOmega) :
    0 < stationaryOUP0 γ p := by
  have ha := one_sub_exp_neg_two_mul_pos hγ ((mem_stationaryOUOmega_iff p).mp hp)
  rw [stationaryOUP0_def]; positivity

/-- Identification of `stationaryOUP0 γ (x, t)` with `gaussianPDFReal 0 ((1 - exp (-2 γ t)) / γ) x`.
-/
theorem stationaryOUP0_eq_gaussianPDFReal {γ : ℝ} (hγ : 0 < γ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    stationaryOUP0 γ (x, t) =
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((1 - Real.exp (-2 * γ * t)) / γ)) x := by
  have ha := one_sub_exp_neg_two_mul_pos hγ ht
  have hvcoe : (Real.toNNReal ((1 - Real.exp (-2 * γ * t)) / γ) : ℝ) =
      (1 - Real.exp (-2 * γ * t)) / γ := Real.coe_toNNReal _ (div_pos ha hγ).le
  rw [stationaryOUP0_def, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [hvcoe, sub_zero,
    show Real.sqrt (γ / (2 * Real.pi * (1 - Real.exp (-2 * γ * t)))) =
      (Real.sqrt (2 * Real.pi * ((1 - Real.exp (-2 * γ * t)) / γ)))⁻¹ by
      rw [← Real.sqrt_inv]; congr 1; field_simp,
    show -(γ * x ^ 2 / (2 * (1 - Real.exp (-2 * γ * t)))) =
      -x ^ 2 / (2 * ((1 - Real.exp (-2 * γ * t)) / γ)) by field_simp]

/-- Spatial normalization of `stationaryOUP0`: `∫ x, stationaryOUP0 γ (x, t) = 1`. -/
theorem integral_stationaryOUP0 {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    ∫ x : ℝ, stationaryOUP0 γ (x, t) = 1 := by
  have ha := one_sub_exp_neg_two_mul_pos hγ ht
  have hv_ne : Real.toNNReal ((1 - Real.exp (-2 * γ * t)) / γ) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; linarith [div_pos ha hγ]
  rw [show (fun x : ℝ ↦ stationaryOUP0 γ (x, t)) =
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((1 - Real.exp (-2 * γ * t)) / γ)) from
      funext fun x ↦ stationaryOUP0_eq_gaussianPDFReal hγ x ht]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv_ne

/-- Smoothness of `stationaryOUP0 γ` on `stationaryOUOmega` for `0 < γ`. -/
theorem contDiffOn_stationaryOUP0 {γ : ℝ} (hγ : 0 < γ) :
    ContDiffOn ℝ ⊤ (stationaryOUP0 γ) stationaryOUOmega := by
  have ha_ne : ∀ p ∈ stationaryOUOmega, 1 - Real.exp (-2 * γ * p.2) ≠ 0 := fun p hp ↦
    (one_sub_exp_neg_two_mul_pos hγ ((mem_stationaryOUOmega_iff p).mp hp)).ne'
  have ha_cd : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ 1 - Real.exp (-2 * γ * p.2)) stationaryOUOmega :=
    contDiffOn_const.sub (((contDiffOn_const (c := -2 * γ)).mul contDiffOn_snd).exp)
  have hrad := ((contDiffOn_const (c := γ)).div
    ((contDiffOn_const (c := 2 * Real.pi)).mul ha_cd) fun p hp ↦
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ha_ne p hp)).sqrt fun p hp ↦
      div_ne_zero hγ.ne' (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ha_ne p hp))
  have hexp := (((contDiffOn_const (c := γ)).mul (contDiffOn_fst.pow 2)).div
    ((contDiffOn_const (c := (2 : ℝ))).mul ha_cd) fun p hp ↦
      mul_ne_zero two_ne_zero (ha_ne p hp)).neg.exp
  exact (hrad.mul hexp).congr fun _ _ ↦ by
    dsimp only [Pi.div_apply]; rw [stationaryOUP0_def]

private lemma hasDerivAt_stationaryOUP0_fst {γ : ℝ} (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ stationaryOUP0 γ (y, t))
      (-(γ * x / (1 - Real.exp (-2 * γ * t))) * stationaryOUP0 γ (x, t)) x := by
  let a : ℝ := 1 - Real.exp (-2 * γ * t)
  have harg : HasDerivAt (fun y : ℝ ↦ -(γ * y ^ 2 / (2 * a))) (-(γ * x / a)) x := by
    convert (((hasDerivAt_pow 2 x).const_mul γ).div_const (2 * a)).neg using 1
    by_cases ha : a = 0
    · simp [ha]
    · field_simp; ring
  refine ((harg.exp).const_mul (Real.sqrt (γ / (2 * Real.pi * a)))).congr_deriv ?_
  dsimp only [a]; rw [stationaryOUP0_def]; ring

private lemma partialFst_stationaryOUP0 (γ : ℝ) (p : ℝ × ℝ) :
    partialFst (stationaryOUP0 γ) p =
      -(γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ p :=
  (hasDerivAt_stationaryOUP0_fst p.1 p.2).deriv

private lemma partialFst_partialFst_stationaryOUP0 (γ : ℝ) (p : ℝ × ℝ) :
    partialFst (partialFst (stationaryOUP0 γ)) p =
      (-(γ / (1 - Real.exp (-2 * γ * p.2))) +
        (γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) ^ 2) * stationaryOUP0 γ p := by
  let a : ℝ := 1 - Real.exp (-2 * γ * p.2)
  have hlin : HasDerivAt (fun x : ℝ ↦ -(γ * x / a)) (-(γ / a)) p.1 := by
    convert (((hasDerivAt_id' p.1).const_mul γ).div_const a).neg using 1; ring
  have hd : deriv (fun x ↦ -(γ * x / a) * stationaryOUP0 γ (x, p.2)) p.1 =
      -(γ / a) * stationaryOUP0 γ (p.1, p.2) + -(γ * p.1 / a) *
        (-(γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ (p.1, p.2)) :=
    (hlin.mul (hasDerivAt_stationaryOUP0_fst (γ := γ) p.1 p.2)).deriv
  rw [partialFst_def, show (fun x : ℝ ↦ partialFst (stationaryOUP0 γ) (x, p.2)) =
    fun x : ℝ ↦ -(γ * x / a) * stationaryOUP0 γ (x, p.2) from
    funext fun x ↦ partialFst_stationaryOUP0 γ (x, p.2), hd]
  dsimp only [a]; ring

private lemma partialSnd_stationaryOUP0 {γ : ℝ} (hγ : 0 < γ) {p : ℝ × ℝ}
    (hp : p ∈ stationaryOUOmega) :
    partialSnd (stationaryOUP0 γ) p =
      (γ * Real.exp (-2 * γ * p.2) / (1 - Real.exp (-2 * γ * p.2))) *
        (γ * p.1 ^ 2 / (1 - Real.exp (-2 * γ * p.2)) - 1) * stationaryOUP0 γ p := by
  have ht : 0 < p.2 := (mem_stationaryOUOmega_iff p).mp hp
  let a : ℝ → ℝ := fun s ↦ 1 - Real.exp (-2 * γ * s)
  have ha_pos : 0 < a p.2 := one_sub_exp_neg_two_mul_pos hγ ht
  let a' : ℝ := 2 * γ * Real.exp (-2 * γ * p.2)
  have ha_d : HasDerivAt a a' p.2 := by
    convert (hasDerivAt_const p.2 1).sub (((hasDerivAt_id' p.2).const_mul (-2 * γ)).exp) using 1
    ring
  let u : ℝ → ℝ := fun s ↦ γ / (2 * Real.pi * a s)
  have hu_pos : 0 < u p.2 := div_pos hγ (mul_pos (by positivity) ha_pos)
  have hu_d : HasDerivAt u (-u p.2 * a' / a p.2) p.2 := by
    refine ((hasDerivAt_const p.2 γ).div (ha_d.const_mul (2 * Real.pi))
      (mul_ne_zero (by positivity) ha_pos.ne')).congr_deriv ?_
    dsimp only [u]; field_simp [ha_pos.ne']; ring
  have hsqrt_d : HasDerivAt (fun s ↦ Real.sqrt (u s))
      (-(a' / (2 * a p.2)) * Real.sqrt (u p.2)) p.2 := by
    refine (hu_d.sqrt hu_pos.ne').congr_deriv ?_
    have hsq : Real.sqrt (u p.2) * Real.sqrt (u p.2) = u p.2 := Real.mul_self_sqrt hu_pos.le
    have hsnz : Real.sqrt (u p.2) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    field_simp [ha_pos.ne', hsnz]
    rw [show Real.sqrt (u p.2) ^ 2 = Real.sqrt (u p.2) * Real.sqrt (u p.2) from sq _, hsq]; ring
  have harg_d : HasDerivAt (fun s ↦ -(γ * p.1 ^ 2 / (2 * a s)))
      (γ * p.1 ^ 2 * a' / (2 * a p.2 ^ 2)) p.2 := by
    refine (((hasDerivAt_const p.2 (γ * p.1 ^ 2)).div (ha_d.const_mul 2)
      (mul_ne_zero two_ne_zero ha_pos.ne')).neg).congr_deriv ?_
    field_simp [ha_pos.ne']; ring
  have htot : deriv (fun s ↦ Real.sqrt (u s) * Real.exp (-(γ * p.1 ^ 2 / (2 * a s)))) p.2 =
      (-(a' / (2 * a p.2)) * Real.sqrt (u p.2)) * Real.exp (-(γ * p.1 ^ 2 / (2 * a p.2))) +
        Real.sqrt (u p.2) * (Real.exp (-(γ * p.1 ^ 2 / (2 * a p.2))) *
          (γ * p.1 ^ 2 * a' / (2 * a p.2 ^ 2))) := (hsqrt_d.mul harg_d.exp).deriv
  rw [partialSnd_def, show (fun t ↦ stationaryOUP0 γ (p.1, t)) =
    fun s ↦ Real.sqrt (u s) * Real.exp (-(γ * p.1 ^ 2 / (2 * a s))) from funext fun _ ↦ by
      rw [stationaryOUP0_def], htot,
    show stationaryOUP0 γ p = Real.sqrt (u p.2) * Real.exp (-(γ * p.1 ^ 2 / (2 * a p.2))) by
      rw [stationaryOUP0_def]]
  have ha_ne : 1 - Real.exp (-2 * γ * p.2) ≠ 0 := ha_pos.ne'
  dsimp only [a, a']
  generalize Real.exp (-2 * γ * p.2) = e at ha_ne ⊢
  field_simp [ha_ne]; ring

/-- `stationaryOUP0 γ` solves the stationary OU Fokker–Planck equation on `stationaryOUOmega`
for `0 < γ` (`\label{ou1}`, lines 398–404). -/
theorem isFokkerPlanckSolOn_stationaryOUP0 {γ : ℝ} (hγ : 0 < γ) :
    IsFokkerPlanckSolOn stationaryOUOmega (fun q ↦ -γ * q.1) 1 (stationaryOUP0 γ) := by
  have hΩ := isOpen_stationaryOUOmega
  have hcd := contDiffOn_stationaryOUP0 hγ
  have hcd_x : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ -γ * q.1 * stationaryOUP0 γ q) stationaryOUOmega :=
    ((contDiffOn_const (c := -γ)).mul contDiffOn_fst).mul hcd
  rw [isFokkerPlanckSolOn_iff]
  refine ⟨fun p hp ↦ hcd.differentiableAt_snd hΩ le_top hp,
    fun p hp ↦ hcd_x.differentiableAt_fst hΩ le_top hp,
    fun p hp ↦ hcd.differentiableAt_fst hΩ le_top hp,
    fun p hp ↦ (hcd.partialFst hΩ).differentiableAt_fst hΩ le_top hp, fun p hp ↦ ?_⟩
  have ha := one_sub_exp_neg_two_mul_pos hγ ((mem_stationaryOUOmega_iff p).mp hp)
  have hdrift_fst : partialFst (fun q ↦ -γ * q.1 * stationaryOUP0 γ q) p =
      (-γ + γ ^ 2 * p.1 ^ 2 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ p := by
    have hd : deriv (fun x ↦ (-γ * x) * stationaryOUP0 γ (x, p.2)) p.1 =
        (-γ * 1) * stationaryOUP0 γ (p.1, p.2) + (-γ * p.1) *
          (-(γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ (p.1, p.2)) :=
      (((hasDerivAt_id' p.1).const_mul (-γ)).mul
        (hasDerivAt_stationaryOUP0_fst (γ := γ) p.1 p.2)).deriv
    rw [partialFst_def, show (fun x : ℝ ↦ -γ * (x, p.2).1 * stationaryOUP0 γ (x, p.2)) =
      fun x : ℝ ↦ (-γ * x) * stationaryOUP0 γ (x, p.2) from rfl, hd]
    field_simp [ha.ne']
  rw [partialSnd_stationaryOUP0 hγ hp, fokkerPlanckOp_def, hdrift_fst,
    partialFst_partialFst_stationaryOUP0]
  generalize Real.exp (-2 * γ * p.2) = e at ha ⊢
  field_simp [ha.ne']; ring

/-- Pointwise Dirac-delta decay `P₀(x, t) → 0` as `t → 0+` for `x ≠ 0` (`0 < γ`, line 403). -/
theorem tendsto_stationaryOUP0_nhdsGT_zero_of_ne {γ x : ℝ} (hγ : 0 < γ) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ ↦ stationaryOUP0 γ (x, t)) (𝓝[>] 0) (𝓝 0) := by
  let v : ℝ → ℝ := fun t ↦ (1 - Real.exp (-2 * γ * t)) / γ
  have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous v :=
      (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const γ
    have h0 : v 0 = 0 := by simp [v]
    simpa [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hv_gt : Tendsto v (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_lim
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
        div_pos (one_sub_exp_neg_two_mul_pos hγ ht) hγ)
  have hu : Tendsto (fun t ↦ (v t)⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp hv_gt
  let a : ℝ := x ^ 2 / 2
  have ha : 0 < a := div_pos (sq_pos_of_ne_zero hx) two_pos
  have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-a * y)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
    rw [mul_zero] at h
    refine h.congr fun y ↦ ?_
    dsimp only [Function.comp_def, id_eq]; rw [pow_one, mul_comm (-a) y]; field_simp [ha.ne']
  have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-a * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have hsqrt_exp : Tendsto (fun y : ℝ ↦ Real.sqrt y * Real.exp (-a * y)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa [add_mul, one_mul, add_zero] using h1.add h2)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have hsq : Real.sqrt y ≤ y + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    calc Real.sqrt y * Real.exp (-a * y) ≤ (y + 1) * Real.exp (-a * y) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = y * Real.exp (-(a * y)) + Real.exp (-(a * y)) := by
          rw [neg_mul, add_mul, one_mul]
  have hscaled := (hsqrt_exp.comp hu).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at hscaled
  refine hscaled.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  have hv_pos : 0 < v t := div_pos (one_sub_exp_neg_two_mul_pos hγ ht) hγ
  dsimp only [Function.comp_def]; rw [stationaryOUP0_def]; dsimp only [a]
  rw [← mul_assoc, show (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (v t)⁻¹ =
      Real.sqrt (γ / (2 * Real.pi * (1 - Real.exp (-2 * γ * t)))) by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; congr 1; dsimp only [v]; field_simp,
    show -(x ^ 2 / 2) * (v t)⁻¹ = -(γ * x ^ 2 / (2 * (1 - Real.exp (-2 * γ * t)))) by
      dsimp only [v]; field_simp]

/-- Dirac-delta distributional pairing as `t → 0+` (`\label{ou1}`, line 403): for every bounded
continuous test function `φ : ℝ → ℝ`, `∫ x, φ x * P₀(x, t) → φ 0` as `t → 0+`. -/
theorem tendsto_integral_stationaryOUP0_mul_nhdsGT_zero {γ : ℝ} (hγ : 0 < γ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x : ℝ, ‖φ x‖ ≤ C) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, φ x * stationaryOUP0 γ (x, t)) (𝓝[>] 0) (𝓝 (φ 0)) := by
  let Φ : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC
  let v : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal ((1 - Real.exp (-2 * γ * t)) / γ)
  have hv_cont : Continuous v := Continuous.subtype_mk
    (((continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).div_const γ).max continuous_const) _
  have hv0 : v 0 = 0 := by simp [v]
  have hlaw : Tendsto (fun t : ℝ ↦ (gaussianReal 0 (v t)).toProbabilityMeasure) (𝓝[>] 0)
      (𝓝 ((gaussianReal 0 0).toProbabilityMeasure)) := by
    have hcont : Continuous (fun t : ℝ ↦ (gaussianReal 0 (v t)).toProbabilityMeasure) :=
      Continuous.gaussianReal continuous_const hv_cont
    simpa [hv0] using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlaw) Φ
  have hdirac : ∫ x : ℝ, Φ x ∂((gaussianReal 0 0).toProbabilityMeasure : Measure ℝ) = φ 0 := by
    rw [Measure.coe_toProbabilityMeasure, gaussianReal_zero_var, integral_dirac]; rfl
  rw [hdirac] at hint
  refine hint.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  have hv_pos : 0 < (1 - Real.exp (-2 * γ * t)) / γ :=
    div_pos (one_sub_exp_neg_two_mul_pos hγ ht) hγ
  have hv_ne : v t ≠ 0 := by dsimp only [v]; rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  rw [Measure.coe_toProbabilityMeasure, integral_gaussianReal_eq_integral_smul hv_ne]
  congr 1; ext x
  rw [smul_eq_mul, ← stationaryOUP0_eq_gaussianPDFReal hγ x ht, mul_comm]; rfl

end FundamentalSolution

/-! ### 4. Explicit First Two Forward and Backward Members (lines 405–416) -/

section ExplicitMembers

/-- First paper member `P₁(x, t)` in line 409. -/
noncomputable def stationaryOUP1Paper (γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  γ * p.1 / (Real.exp (2 * γ * p.2) - 1) * Real.exp (γ * p.2) * stationaryOUP0 γ p

/-- Definitional unfolding of `stationaryOUP1Paper`. -/
theorem stationaryOUP1Paper_def (γ : ℝ) (p : ℝ × ℝ) :
    stationaryOUP1Paper γ p =
      γ * p.1 / (Real.exp (2 * γ * p.2) - 1) * Real.exp (γ * p.2) * stationaryOUP0 γ p := by rfl

/-- Pointwise evaluation formula for `stationaryOUP1Paper`. -/
@[simp, grind =]
theorem stationaryOUP1Paper_apply (γ : ℝ) (p : ℝ × ℝ) :
    stationaryOUP1Paper γ p =
      γ * p.1 / (Real.exp (2 * γ * p.2) - 1) * Real.exp (γ * p.2) * stationaryOUP0 γ p := by rfl

/-- Second forward paper member `P₂(x, t)` in line 411. -/
noncomputable def stationaryOUP2Paper (γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  γ * (1 + γ * p.1 ^ 2 - Real.exp (2 * γ * p.2)) / (Real.exp (2 * γ * p.2) - 1) ^ 2 *
    Real.exp (2 * γ * p.2) * stationaryOUP0 γ p

/-- Definitional unfolding of `stationaryOUP2Paper`. -/
theorem stationaryOUP2Paper_def (γ : ℝ) (p : ℝ × ℝ) :
    stationaryOUP2Paper γ p =
      γ * (1 + γ * p.1 ^ 2 - Real.exp (2 * γ * p.2)) / (Real.exp (2 * γ * p.2) - 1) ^ 2 *
        Real.exp (2 * γ * p.2) * stationaryOUP0 γ p := by rfl

/-- Pointwise evaluation formula for `stationaryOUP2Paper`. -/
@[simp, grind =]
theorem stationaryOUP2Paper_apply (γ : ℝ) (p : ℝ × ℝ) :
    stationaryOUP2Paper γ p =
      γ * (1 + γ * p.1 ^ 2 - Real.exp (2 * γ * p.2)) / (Real.exp (2 * γ * p.2) - 1) ^ 2 *
        Real.exp (2 * γ * p.2) * stationaryOUP0 γ p := by rfl

/-- Second backward paper member `P_{-2}(x, t)` in line 414. -/
noncomputable def stationaryOUM2Paper (γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  γ * (1 + (γ * p.1 ^ 2 - 1) * Real.exp (2 * γ * p.2)) / (Real.exp (2 * γ * p.2) - 1) ^ 2 *
    stationaryOUP0 γ p

/-- Definitional unfolding of `stationaryOUM2Paper`. -/
theorem stationaryOUM2Paper_def (γ : ℝ) (p : ℝ × ℝ) :
    stationaryOUM2Paper γ p =
      γ * (1 + (γ * p.1 ^ 2 - 1) * Real.exp (2 * γ * p.2)) / (Real.exp (2 * γ * p.2) - 1) ^ 2 *
        stationaryOUP0 γ p := by rfl

/-- Pointwise evaluation formula for `stationaryOUM2Paper`. -/
@[simp, grind =]
theorem stationaryOUM2Paper_apply (γ : ℝ) (p : ℝ × ℝ) :
    stationaryOUM2Paper γ p =
      γ * (1 + (γ * p.1 ^ 2 - 1) * Real.exp (2 * γ * p.2)) / (Real.exp (2 * γ * p.2) - 1) ^ 2 *
        stationaryOUP0 γ p := by rfl

private lemma exp_two_mul_sub_one_pos {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    0 < Real.exp (2 * γ * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))

private lemma hasDerivAt_exp_quarter (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (γ * y ^ 2 / 4))
      (Real.exp (γ * x ^ 2 / 4) * (γ * x / 2)) x :=
  (by convert (((hasDerivAt_pow 2 x).const_mul γ).div_const 4) using 1; ring :
    HasDerivAt (fun y : ℝ ↦ γ * y ^ 2 / 4) (γ * x / 2) x).exp

private lemma partialFst_exp_stationaryOUP0 (γ : ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * stationaryOUP0 γ q) p =
      Real.exp (γ * p.1 ^ 2 / 4) *
        (γ * p.1 / 2 - γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ p := by
  have hd : deriv (fun x : ℝ ↦ Real.exp (γ * x ^ 2 / 4) * stationaryOUP0 γ (x, p.2)) p.1 =
      (Real.exp (γ * p.1 ^ 2 / 4) * (γ * p.1 / 2)) * stationaryOUP0 γ (p.1, p.2) +
        Real.exp (γ * p.1 ^ 2 / 4) *
          (-(γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ (p.1, p.2)) :=
    ((hasDerivAt_exp_quarter γ p.1).mul (hasDerivAt_stationaryOUP0_fst (γ := γ) p.1 p.2)).deriv
  rw [partialFst_def, show (fun x : ℝ ↦ Real.exp (γ * (x, p.2).1 ^ 2 / 4) *
    stationaryOUP0 γ (x, p.2)) = fun x : ℝ ↦ Real.exp (γ * x ^ 2 / 4) * stationaryOUP0 γ (x, p.2)
    from rfl, hd]; ring

private lemma exp_neg_two_mul_eq_inv (γ t : ℝ) :
    Real.exp (-2 * γ * t) = (Real.exp (2 * γ * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf

private lemma exp_cancel_pm (γ x t : ℝ) :
    Real.exp (-(γ * x ^ 2 / 4 - γ * t)) * Real.exp (γ * x ^ 2 / 4) = Real.exp (γ * t) ∧
    Real.exp (-(γ * x ^ 2 / 4 + γ * t)) * Real.exp (γ * x ^ 2 / 4) = Real.exp (-γ * t) :=
  ⟨by rw [← Real.exp_add]; ring_nf, by rw [← Real.exp_add]; ring_nf⟩

/-- Exact match at `k = 1`: `P₁ = -stationaryOUP1Paper` on `stationaryOUOmega` for `0 < γ`. -/
theorem stationaryOUHierarchy_one_eq_neg_paper {γ : ℝ} (hγ : 0 < γ) {p : ℝ × ℝ}
    (hp : p ∈ stationaryOUOmega) :
    stationaryOUHierarchy γ (stationaryOUP0 γ) 1 p = -stationaryOUP1Paper γ p := by
  have ht : 0 < p.2 := (mem_stationaryOUOmega_iff p).mp hp
  have h0_1 : (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 := by ring
  rw [h0_1, stationaryOUHierarchy_ofNat_succ, Nat.cast_zero, stationaryOUHierarchy_zero,
    stationaryOUForwardStep_def, partialFst_exp_stationaryOUP0, stationaryOUP1Paper_def]
  have hE1 : Real.exp (2 * γ * p.2) - 1 ≠ 0 := (exp_two_mul_sub_one_pos hγ ht).ne'
  have hE0 : Real.exp (2 * γ * p.2) ≠ 0 := Real.exp_ne_zero _
  rw [show Real.exp (-(γ * p.1 ^ 2 / 4 - γ * p.2)) *
      (Real.exp (γ * p.1 ^ 2 / 4) *
          (γ * p.1 / 2 - γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ p +
        γ * p.1 / 2 * (Real.exp (γ * p.1 ^ 2 / 4) * stationaryOUP0 γ p)) =
      (Real.exp (-(γ * p.1 ^ 2 / 4 - γ * p.2)) * Real.exp (γ * p.1 ^ 2 / 4)) *
        (γ * p.1 - γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ p by ring,
    (exp_cancel_pm γ p.1 p.2).1, exp_neg_two_mul_eq_inv]
  generalize Real.exp (2 * γ * p.2) = E at hE1 hE0 ⊢
  field_simp [hE1, hE0]; ring

/-- Exact identity `P_{-1} = P_1` on `stationaryOUOmega` for `0 < γ` (line 407). -/
theorem stationaryOUHierarchy_neg_one_eq_one {γ : ℝ} (hγ : 0 < γ) {p : ℝ × ℝ}
    (hp : p ∈ stationaryOUOmega) :
    stationaryOUHierarchy γ (stationaryOUP0 γ) (-1) p =
      stationaryOUHierarchy γ (stationaryOUP0 γ) 1 p := by
  have ht : 0 < p.2 := (mem_stationaryOUOmega_iff p).mp hp
  have hm1 : (-1 : ℤ) = Int.negSucc 0 := rfl
  rw [hm1, stationaryOUHierarchy_negSucc, Nat.cast_zero, neg_zero, stationaryOUHierarchy_zero,
    stationaryOUBackwardStep_def, partialFst_exp_stationaryOUP0,
    stationaryOUHierarchy_one_eq_neg_paper hγ hp, stationaryOUP1Paper_def]
  have hE1 : Real.exp (2 * γ * p.2) - 1 ≠ 0 := (exp_two_mul_sub_one_pos hγ ht).ne'
  have hE0 : Real.exp (2 * γ * p.2) ≠ 0 := Real.exp_ne_zero _
  have hE_rel : Real.exp (-γ * p.2) * Real.exp (2 * γ * p.2) = Real.exp (γ * p.2) := by
    rw [← Real.exp_add]; ring_nf
  rw [show Real.exp (-(γ * p.1 ^ 2 / 4 + γ * p.2)) *
      (Real.exp (γ * p.1 ^ 2 / 4) *
          (γ * p.1 / 2 - γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ p -
        γ * p.1 / 2 * (Real.exp (γ * p.1 ^ 2 / 4) * stationaryOUP0 γ p)) =
      (Real.exp (-(γ * p.1 ^ 2 / 4 + γ * p.2)) * Real.exp (γ * p.1 ^ 2 / 4)) *
        (-(γ * p.1 / (1 - Real.exp (-2 * γ * p.2)))) * stationaryOUP0 γ p by ring,
    (exp_cancel_pm γ p.1 p.2).2, exp_neg_two_mul_eq_inv, ← hE_rel]
  generalize Real.exp (2 * γ * p.2) = E at hE1 hE0 ⊢
  field_simp [hE1, hE0]

private lemma partialFst_exp_mul_paper1 (γ : ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * (-stationaryOUP1Paper γ q)) p =
      -(γ * Real.exp (γ * p.2) / (Real.exp (2 * γ * p.2) - 1)) *
        Real.exp (γ * p.1 ^ 2 / 4) *
        (1 + p.1 * (γ * p.1 / 2 - γ * p.1 / (1 - Real.exp (-2 * γ * p.2)))) *
        stationaryOUP0 γ p := by
  let c₀ : ℝ := -(γ * Real.exp (γ * p.2) / (Real.exp (2 * γ * p.2) - 1))
  have hd : deriv (fun x : ℝ ↦ c₀ * (x * (Real.exp (γ * x ^ 2 / 4) *
      stationaryOUP0 γ (x, p.2)))) p.1 = c₀ * (1 * (Real.exp (γ * p.1 ^ 2 / 4) *
        stationaryOUP0 γ (p.1, p.2)) + p.1 * ((Real.exp (γ * p.1 ^ 2 / 4) * (γ * p.1 / 2)) *
          stationaryOUP0 γ (p.1, p.2) + Real.exp (γ * p.1 ^ 2 / 4) *
          (-(γ * p.1 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ (p.1, p.2)))) :=
    (((hasDerivAt_id' p.1).mul ((hasDerivAt_exp_quarter γ p.1).mul
      (hasDerivAt_stationaryOUP0_fst (γ := γ) p.1 p.2))).const_mul c₀).deriv
  rw [partialFst_def, show (fun x : ℝ ↦ Real.exp (γ * x ^ 2 / 4) *
      (-stationaryOUP1Paper γ (x, p.2))) =
    fun x : ℝ ↦ c₀ * (x * (Real.exp (γ * x ^ 2 / 4) * stationaryOUP0 γ (x, p.2))) from
    funext fun x ↦ by rw [stationaryOUP1Paper_def]; dsimp only [c₀]; ring, hd]
  dsimp only [c₀]; ring

/-- Exact match at `k = 2`: `P₂ = stationaryOUP2Paper` on `stationaryOUOmega` for `0 < γ`. -/
theorem stationaryOUHierarchy_two_eq_paper {γ : ℝ} (hγ : 0 < γ) {p : ℝ × ℝ}
    (hp : p ∈ stationaryOUOmega) :
    stationaryOUHierarchy γ (stationaryOUP0 γ) 2 p = stationaryOUP2Paper γ p := by
  have ht : 0 < p.2 := (mem_stationaryOUOmega_iff p).mp hp
  have h2 : (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 := by ring
  rw [h2, stationaryOUHierarchy_ofNat_succ, stationaryOUForwardStep_def]
  have heq : EqOn (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) *
      stationaryOUHierarchy γ (stationaryOUP0 γ) ((1 : ℕ) : ℤ) q)
      (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * (-stationaryOUP1Paper γ q)) stationaryOUOmega :=
    fun q hq ↦ by dsimp only; rw [Nat.cast_one, stationaryOUHierarchy_one_eq_neg_paper hγ hq]
  rw [partialFst_congrOn isOpen_stationaryOUOmega hp heq, partialFst_exp_mul_paper1,
    Nat.cast_one, stationaryOUHierarchy_one_eq_neg_paper hγ hp,
    stationaryOUP1Paper_def, stationaryOUP2Paper_def]
  have hE1 : Real.exp (2 * γ * p.2) - 1 ≠ 0 := (exp_two_mul_sub_one_pos hγ ht).ne'
  have hE0 : Real.exp (2 * γ * p.2) ≠ 0 := Real.exp_ne_zero _
  have hexp2 : Real.exp (γ * p.2) * Real.exp (γ * p.2) = Real.exp (2 * γ * p.2) := by
    rw [← Real.exp_add]; ring_nf
  rw [show Real.exp (-(γ * p.1 ^ 2 / 4 - γ * p.2)) *
      (-(γ * Real.exp (γ * p.2) / (Real.exp (2 * γ * p.2) - 1)) * Real.exp (γ * p.1 ^ 2 / 4) *
          (1 + p.1 * (γ * p.1 / 2 - γ * p.1 / (1 - Real.exp (-2 * γ * p.2)))) *
          stationaryOUP0 γ p +
        γ * p.1 / 2 * (Real.exp (γ * p.1 ^ 2 / 4) *
          -(γ * p.1 / (Real.exp (2 * γ * p.2) - 1) * Real.exp (γ * p.2) *
            stationaryOUP0 γ p))) =
      -((Real.exp (-(γ * p.1 ^ 2 / 4 - γ * p.2)) * Real.exp (γ * p.1 ^ 2 / 4)) *
          Real.exp (γ * p.2)) * (γ / (Real.exp (2 * γ * p.2) - 1)) *
        (1 + γ * p.1 ^ 2 - γ * p.1 ^ 2 / (1 - Real.exp (-2 * γ * p.2))) *
        stationaryOUP0 γ p by ring,
    (exp_cancel_pm γ p.1 p.2).1, hexp2, exp_neg_two_mul_eq_inv]
  generalize Real.exp (2 * γ * p.2) = E at hE1 hE0 ⊢
  field_simp [hE1, hE0]; ring

/-- Exact match at `k = -2`: `P_{-2} = stationaryOUM2Paper` on `stationaryOUOmega` for `0 < γ`. -/
theorem stationaryOUHierarchy_neg_two_eq_paper {γ : ℝ} (hγ : 0 < γ) {p : ℝ × ℝ}
    (hp : p ∈ stationaryOUOmega) :
    stationaryOUHierarchy γ (stationaryOUP0 γ) (-2) p = stationaryOUM2Paper γ p := by
  have ht : 0 < p.2 := (mem_stationaryOUOmega_iff p).mp hp
  have hm2 : (-2 : ℤ) = Int.negSucc 1 := rfl
  rw [hm2, stationaryOUHierarchy_negSucc, Nat.cast_one, stationaryOUBackwardStep_def]
  have heq : EqOn (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) *
      stationaryOUHierarchy γ (stationaryOUP0 γ) (-1) q)
      (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * (-stationaryOUP1Paper γ q)) stationaryOUOmega :=
    fun q hq ↦ by
      dsimp only
      rw [stationaryOUHierarchy_neg_one_eq_one hγ hq, stationaryOUHierarchy_one_eq_neg_paper hγ hq]
  rw [partialFst_congrOn isOpen_stationaryOUOmega hp heq, partialFst_exp_mul_paper1,
    stationaryOUHierarchy_neg_one_eq_one hγ hp, stationaryOUHierarchy_one_eq_neg_paper hγ hp,
    stationaryOUP1Paper_def, stationaryOUM2Paper_def]
  have hE1 : Real.exp (2 * γ * p.2) - 1 ≠ 0 := (exp_two_mul_sub_one_pos hγ ht).ne'
  have hE0 : Real.exp (2 * γ * p.2) ≠ 0 := Real.exp_ne_zero _
  have hexp_cancel : Real.exp (-γ * p.2) * Real.exp (γ * p.2) = 1 := by
    rw [← Real.exp_add, show -γ * p.2 + γ * p.2 = 0 by ring, Real.exp_zero]
  rw [show Real.exp (-(γ * p.1 ^ 2 / 4 + γ * p.2)) *
      (-(γ * Real.exp (γ * p.2) / (Real.exp (2 * γ * p.2) - 1)) * Real.exp (γ * p.1 ^ 2 / 4) *
          (1 + p.1 * (γ * p.1 / 2 - γ * p.1 / (1 - Real.exp (-2 * γ * p.2)))) *
          stationaryOUP0 γ p -
        γ * p.1 / 2 * (Real.exp (γ * p.1 ^ 2 / 4) *
          -(γ * p.1 / (Real.exp (2 * γ * p.2) - 1) * Real.exp (γ * p.2) *
            stationaryOUP0 γ p))) =
      -((Real.exp (-(γ * p.1 ^ 2 / 4 + γ * p.2)) * Real.exp (γ * p.1 ^ 2 / 4)) *
          Real.exp (γ * p.2)) * (γ / (Real.exp (2 * γ * p.2) - 1)) *
        (1 - γ * p.1 ^ 2 / (1 - Real.exp (-2 * γ * p.2))) * stationaryOUP0 γ p by ring,
    (exp_cancel_pm γ p.1 p.2).2, hexp_cancel, exp_neg_two_mul_eq_inv]
  generalize Real.exp (2 * γ * p.2) = E at hE1 hE0 ⊢
  field_simp [hE1, hE0]; ring

/-- `stationaryOUP1Paper γ` solves the stationary OU Fokker–Planck equation on `stationaryOUOmega`.
-/
theorem isFokkerPlanckSolOn_stationaryOUP1Paper {γ : ℝ} (hγ : 0 < γ) :
    IsFokkerPlanckSolOn stationaryOUOmega (fun q ↦ -γ * q.1) 1 (stationaryOUP1Paper γ) :=
  ((isFokkerPlanckSolOn_stationaryOUHierarchy isOpen_stationaryOUOmega
    (contDiffOn_stationaryOUP0 hγ) (isFokkerPlanckSolOn_stationaryOUP0 hγ) 1).smul (-1)).congrOn
    isOpen_stationaryOUOmega (fun _ _ ↦ rfl) fun q hq ↦ by
      dsimp only; rw [stationaryOUHierarchy_one_eq_neg_paper hγ hq]; ring

/-- `stationaryOUP2Paper γ` solves the stationary OU Fokker–Planck equation on `stationaryOUOmega`.
-/
theorem isFokkerPlanckSolOn_stationaryOUP2Paper {γ : ℝ} (hγ : 0 < γ) :
    IsFokkerPlanckSolOn stationaryOUOmega (fun q ↦ -γ * q.1) 1 (stationaryOUP2Paper γ) :=
  (isFokkerPlanckSolOn_stationaryOUHierarchy isOpen_stationaryOUOmega
    (contDiffOn_stationaryOUP0 hγ) (isFokkerPlanckSolOn_stationaryOUP0 hγ) 2).congrOn
    isOpen_stationaryOUOmega (fun _ _ ↦ rfl) fun _ hq ↦ stationaryOUHierarchy_two_eq_paper hγ hq

/-- `stationaryOUM2Paper γ` solves the stationary OU Fokker–Planck equation on `stationaryOUOmega`.
-/
theorem isFokkerPlanckSolOn_stationaryOUM2Paper {γ : ℝ} (hγ : 0 < γ) :
    IsFokkerPlanckSolOn stationaryOUOmega (fun q ↦ -γ * q.1) 1 (stationaryOUM2Paper γ) :=
  (isFokkerPlanckSolOn_stationaryOUHierarchy isOpen_stationaryOUOmega
    (contDiffOn_stationaryOUP0 hγ) (isFokkerPlanckSolOn_stationaryOUP0 hγ) (-2)).congrOn
    isOpen_stationaryOUOmega (fun _ _ ↦ rfl) fun _ hq ↦
      stationaryOUHierarchy_neg_two_eq_paper hγ hq

end ExplicitMembers

/-! ### 5. Hermite / Mehler Eigen-Expansion Proof of `P₀` and `P₁ = P_{-1}` (line 418) -/

section HermiteExpansion

/-- Hermite expansion coefficient `c_n = ψ_n(0) / ψ_0(0)` (line 418). -/
noncomputable def stationaryOUHermiteCoeff (n : ℕ) : ℝ :=
  TauCeti.hermiteFunction n 0 / TauCeti.hermiteFunction 0 0

/-- Definitional unfolding of `stationaryOUHermiteCoeff`. -/
theorem stationaryOUHermiteCoeff_def (n : ℕ) :
    stationaryOUHermiteCoeff n =
      TauCeti.hermiteFunction n 0 / TauCeti.hermiteFunction 0 0 := by rfl

/-- Pointwise evaluation formula for `stationaryOUHermiteCoeff`. -/
@[simp, grind =]
theorem stationaryOUHermiteCoeff_apply (n : ℕ) :
    stationaryOUHermiteCoeff n =
      TauCeti.hermiteFunction n 0 / TauCeti.hermiteFunction 0 0 := by rfl

/-- Vanishing of the `n = 1` Hermite coefficient `c₁ = 0`. -/
theorem stationaryOUHermiteCoeff_one : stationaryOUHermiteCoeff 1 = 0 := by
  rw [stationaryOUHermiteCoeff_def, TauCeti.hermiteFunction_one]; simp

/-- Rescaled orthonormal Hermite eigenfunction `φ_n(x) = √c · ψ_n(c x)` with `c = √(γ / 2)`. -/
noncomputable def stationaryOUEigenfn (γ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * x)

/-- Definitional unfolding of `stationaryOUEigenfn`. -/
theorem stationaryOUEigenfn_def (γ : ℝ) (n : ℕ) (x : ℝ) :
    stationaryOUEigenfn γ n x =
      Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * x) := by rfl

/-- Pointwise evaluation formula for `stationaryOUEigenfn`. -/
@[simp, grind =]
theorem stationaryOUEigenfn_apply (γ : ℝ) (n : ℕ) (x : ℝ) :
    stationaryOUEigenfn γ n x =
      Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * x) := by rfl

private lemma hermiteFunction_zero_at_zero_pos : 0 < TauCeti.hermiteFunction 0 0 := by
  rw [TauCeti.hermiteFunction_zero]; positivity

private lemma exp_half_mul_stationaryOUEigenfn_zero {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    Real.exp (γ * x ^ 2 / 4) * stationaryOUEigenfn γ 0 x =
      Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0 := by
  have hc2 : Real.sqrt (γ / 2) ^ 2 = γ / 2 := Real.sq_sqrt (by positivity)
  rw [stationaryOUEigenfn_def, TauCeti.hermiteFunction_zero, TauCeti.hermiteFunction_zero]
  simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero]
  rw [show -((Real.sqrt (γ / 2) * x) ^ 2 / 2) = -(γ * x ^ 2 / 4) by rw [mul_pow, hc2]; ring]
  have hcancel : Real.exp (γ * x ^ 2 / 4) * Real.exp (-(γ * x ^ 2 / 4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show Real.exp (γ * x ^ 2 / 4) * (Real.sqrt (Real.sqrt (γ / 2)) *
        (Real.exp (-(γ * x ^ 2 / 4)) / Real.sqrt (Real.sqrt Real.pi))) =
      Real.sqrt (Real.sqrt (γ / 2)) *
        ((Real.exp (γ * x ^ 2 / 4) * Real.exp (-(γ * x ^ 2 / 4))) /
          Real.sqrt (Real.sqrt Real.pi)) by ring, hcancel, one_div]

/-- **Mehler eigen-expansion of `stationaryOUP0`** (line 418). -/
theorem hasSum_stationaryOUP0_hermite {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ stationaryOUHermiteCoeff n *
        (stationaryOUEigenfn γ 0 x * stationaryOUEigenfn γ n x) *
        Real.exp (-(n : ℝ) * γ * t))
      (stationaryOUP0 γ (x, t)) := by
  let c : ℝ := Real.sqrt (γ / 2)
  let w : ℝ := Real.exp (-γ * t)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = γ / 2 := Real.sq_sqrt (by positivity)
  have hw_abs : |w| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hw2 : w ^ 2 = Real.exp (-2 * γ * t) := by
    dsimp only [w]; rw [sq, ← Real.exp_add]; congr 1; ring
  have ha := one_sub_exp_neg_two_mul_pos hγ ht
  have hmeh := (Real.hasSum_hermiteFunction_bilinear hw_abs (c * x) 0).mul_left
    (c * Real.exp (-((c * x) ^ 2 / 2)))
  have htarget : c * Real.exp (-((c * x) ^ 2 / 2)) * Real.mehlerKernel w (c * x) 0 =
      stationaryOUP0 γ (x, t) := by
    rw [Real.mehlerKernel_def, hw2, stationaryOUP0_def, mul_mul_mul_comm]
    rw [show c * (1 / Real.sqrt (Real.pi * (1 - Real.exp (-2 * γ * t)))) =
        Real.sqrt (γ / (2 * Real.pi * (1 - Real.exp (-2 * γ * t)))) by
        rw [show c = Real.sqrt (γ / 2) from rfl, mul_one_div, ← Real.sqrt_div (by positivity)]
        congr 1; field_simp, ← Real.exp_add]
    congr 2
    set e : ℝ := Real.exp (-2 * γ * t)
    have he : 1 - e ≠ 0 := ha.ne'
    rw [mul_pow, hc2]; field_simp [he]; ring
  rw [htarget] at hmeh
  refine hmeh.congr_fun fun n ↦ ?_
  have hwn : w ^ n = Real.exp (-(n : ℝ) * γ * t) := by
    dsimp only [w]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hpsi0_eq : Real.exp (-((c * x) ^ 2 / 2)) =
      TauCeti.hermiteFunction 0 (c * x) / TauCeti.hermiteFunction 0 0 := by
    rw [TauCeti.hermiteFunction_zero, TauCeti.hermiteFunction_zero]
    simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero]
    have hne : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
    field_simp [hne]
  have hsqrt_c : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
  rw [stationaryOUHermiteCoeff_def, stationaryOUEigenfn_def, stationaryOUEigenfn_def, hwn,
    hpsi0_eq]
  have hpsi0_ne : TauCeti.hermiteFunction 0 0 ≠ 0 := hermiteFunction_zero_at_zero_pos.ne'
  rw [show (TauCeti.hermiteFunction n 0 / TauCeti.hermiteFunction 0 0) *
      ((Real.sqrt c * TauCeti.hermiteFunction 0 (c * x)) *
        (Real.sqrt c * TauCeti.hermiteFunction n (c * x))) * Real.exp (-(n : ℝ) * γ * t) =
      (Real.sqrt c * Real.sqrt c) * (TauCeti.hermiteFunction 0 (c * x) /
        TauCeti.hermiteFunction 0 0) * (Real.exp (-(n : ℝ) * γ * t) *
        TauCeti.hermiteFunction n (c * x) * TauCeti.hermiteFunction n 0) by ring, hsqrt_c]

/-- Exact ladder recurrence for the Hermite expansion coefficients (line 418):
`c_{n+1} * √((n + 1) * γ) = -(c_{n-1} * √(n * γ))`. -/
theorem stationaryOUHermiteCoeff_succ_mul_sqrt (γ : ℝ) (n : ℕ) :
    stationaryOUHermiteCoeff (n + 1) * Real.sqrt (((n : ℝ) + 1) * γ) =
      -(stationaryOUHermiteCoeff (n - 1) * Real.sqrt ((n : ℝ) * γ)) := by
  have hrec := TauCeti.mul_hermiteFunction n 0
  rw [zero_mul] at hrec
  have hmul := congrArg (· * (Real.sqrt (2 * γ) / TauCeti.hermiteFunction 0 0)) hrec.symm
  rw [add_mul] at hmul
  have h1 : Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt (2 * γ) =
      Real.sqrt (((n : ℝ) + 1) * γ) := by rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have h2 : Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 * γ) = Real.sqrt ((n : ℝ) * γ) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [stationaryOUHermiteCoeff_def, stationaryOUHermiteCoeff_def, ← h1, ← h2]
  have heq : TauCeti.hermiteFunction (n + 1) 0 / TauCeti.hermiteFunction 0 0 *
      (Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt (2 * γ)) =
      (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) 0) *
        (Real.sqrt (2 * γ) / TauCeti.hermiteFunction 0 0) := by ring
  have heq2 : -(TauCeti.hermiteFunction (n - 1) 0 / TauCeti.hermiteFunction 0 0 *
      (Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 * γ))) =
      -((Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) 0) *
        (Real.sqrt (2 * γ) / TauCeti.hermiteFunction 0 0)) := by ring
  linarith [hmul, heq, heq2]

/-- Derivative of the rescaled eigenfunction `stationaryOUEigenfn γ n`. -/
theorem hasDerivAt_stationaryOUEigenfn (γ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (stationaryOUEigenfn γ n)
      (Real.sqrt (Real.sqrt (γ / 2)) * Real.sqrt (γ / 2) *
        deriv (TauCeti.hermiteFunction n) (Real.sqrt (γ / 2) * x)) x := by
  let c : ℝ := Real.sqrt (γ / 2)
  have hc : HasDerivAt (fun y : ℝ ↦ c * y) c x := by simpa using (hasDerivAt_id' x).const_mul c
  have hcomp := ((TauCeti.hasDerivAt_hermiteFunction n (c * x)).comp x hc).const_mul (Real.sqrt c)
  rw [← (TauCeti.hasDerivAt_hermiteFunction n (c * x)).deriv] at hcomp
  exact hcomp.congr_deriv (by ring)

/-- Annihilation ladder identity `(γ * x / 2) * φ_n(x) + φ_n'(x) = √(n * γ) * φ_{n-1}(x)`. -/
theorem stationaryOUEigenfn_add_deriv {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (x : ℝ) :
    (γ * x / 2) * stationaryOUEigenfn γ n x + deriv (stationaryOUEigenfn γ n) x =
      Real.sqrt ((n : ℝ) * γ) * stationaryOUEigenfn γ (n - 1) x := by
  let c : ℝ := Real.sqrt (γ / 2)
  have hc2 : c * c = γ / 2 := Real.mul_self_sqrt (by positivity)
  have hcoeff : c * Real.sqrt (2 * (n : ℝ)) = Real.sqrt ((n : ℝ) * γ) := by
    rw [show c = Real.sqrt (γ / 2) from rfl, ← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [(hasDerivAt_stationaryOUEigenfn γ n x).deriv, stationaryOUEigenfn_def,
    stationaryOUEigenfn_def]
  rw [show γ * x / 2 = c * c * x by rw [hc2]; ring]
  rw [show c * c * x * (Real.sqrt c * TauCeti.hermiteFunction n (c * x)) +
      Real.sqrt c * c * deriv (TauCeti.hermiteFunction n) (c * x) =
      Real.sqrt c * c * ((c * x) * TauCeti.hermiteFunction n (c * x) +
        deriv (TauCeti.hermiteFunction n) (c * x)) by ring,
    TauCeti.mul_add_deriv_hermiteFunction, ← hcoeff]
  ring

/-- Creation ladder identity `(γ * x / 2) * φ_n(x) - φ_n'(x) = √((n + 1) * γ) * φ_{n+1}(x)`. -/
theorem stationaryOUEigenfn_sub_deriv {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (x : ℝ) :
    (γ * x / 2) * stationaryOUEigenfn γ n x - deriv (stationaryOUEigenfn γ n) x =
      Real.sqrt (((n : ℝ) + 1) * γ) * stationaryOUEigenfn γ (n + 1) x := by
  let c : ℝ := Real.sqrt (γ / 2)
  have hc2 : c * c = γ / 2 := Real.mul_self_sqrt (by positivity)
  have hcoeff : c * Real.sqrt (2 * ((n : ℝ) + 1)) = Real.sqrt (((n : ℝ) + 1) * γ) := by
    rw [show c = Real.sqrt (γ / 2) from rfl, ← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [(hasDerivAt_stationaryOUEigenfn γ n x).deriv, stationaryOUEigenfn_def,
    stationaryOUEigenfn_def]
  rw [show γ * x / 2 = c * c * x by rw [hc2]; ring]
  rw [show c * c * x * (Real.sqrt c * TauCeti.hermiteFunction n (c * x)) -
      Real.sqrt c * c * deriv (TauCeti.hermiteFunction n) (c * x) =
      Real.sqrt c * c * ((c * x) * TauCeti.hermiteFunction n (c * x) -
        deriv (TauCeti.hermiteFunction n) (c * x)) by ring,
    TauCeti.mul_sub_deriv_hermiteFunction, ← hcoeff]
  ring

private lemma abs_hermiteFunction_le_of_exp {r : ℝ} (hr : 0 < r) (k : ℕ) (u : ℝ) :
    |TauCeti.hermiteFunction k u| ≤
      Real.sqrt (Real.sqrt (Real.pi * (1 - Real.exp (-r / 2) ^ 2)))⁻¹ *
        Real.exp (r / 4) ^ k := by
  let w : ℝ := Real.exp (-r / 2)
  let M : ℝ := (Real.sqrt (Real.pi * (1 - w ^ 2)))⁻¹
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum := Real.hasSum_hermiteFunction_bilinear (by rw [abs_of_pos hw0]; exact hw1) u u
  have hle_kern : w ^ k * TauCeti.hermiteFunction k u ^ 2 ≤ Real.mehlerKernel w u u := by
    rw [sq, ← mul_assoc]
    exact le_hasSum hsum k fun m _ ↦ by
      rw [mul_assoc, ← sq]; exact mul_nonneg (pow_nonneg hw0.le m) (sq_nonneg _)
  have h1w2 : 0 < 1 - w ^ 2 := sub_pos.mpr (by nlinarith)
  have hexp_le : Real.exp (-(((1 + w ^ 2) * (u ^ 2 + u ^ 2) - 4 * w * u * u) /
      (2 * (1 - w ^ 2)))) ≤ 1 := Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <| by
    rw [show (1 + w ^ 2) * (u ^ 2 + u ^ 2) - 4 * w * u * u = 2 * (1 - w) ^ 2 * u ^ 2 by ring]
    positivity
  have hbound : w ^ k * TauCeti.hermiteFunction k u ^ 2 ≤ M := by
    refine hle_kern.trans ?_
    rw [Real.mehlerKernel_def, one_div]
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (mul_one _)
  have hwinv : (w ^ k)⁻¹ = (Real.exp (r / 4) ^ k) ^ 2 := by
    dsimp only [w]; rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; ring
  have hsq : TauCeti.hermiteFunction k u ^ 2 ≤
      (Real.sqrt (Real.sqrt (Real.pi * (1 - Real.exp (-r / 2) ^ 2)))⁻¹ *
        Real.exp (r / 4) ^ k) ^ 2 := by
    calc TauCeti.hermiteFunction k u ^ 2
        = (w ^ k)⁻¹ * (w ^ k * TauCeti.hermiteFunction k u ^ 2) := by
          field_simp [(pow_pos hw0 k).ne']
      _ ≤ (w ^ k)⁻¹ * M := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by
        dsimp only [M]; rw [hwinv, mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

private lemma abs_stationaryOUHermite_pair_le {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    {n k : ℕ} (hk : k ≤ n + 1) (u : ℝ) :
    |stationaryOUHermiteCoeff n| * |TauCeti.hermiteFunction k u| * Real.exp (-(n : ℝ) * γ * t) ≤
      ((Real.sqrt (Real.pi * (1 - Real.exp (-(γ * t) / 2) ^ 2)))⁻¹ /
          TauCeti.hermiteFunction 0 0 * Real.exp (γ * t / 4)) *
        Real.exp (-(γ * t) / 2) ^ n := by
  let r : ℝ := γ * t
  have hr : 0 < r := mul_pos hγ ht
  let w₁ : ℝ := Real.exp (-r / 2)
  let M : ℝ := (Real.sqrt (Real.pi * (1 - w₁ ^ 2)))⁻¹
  have hψ₀0 : 0 < TauCeti.hermiteFunction 0 0 := hermiteFunction_zero_at_zero_pos
  have hpow_le : Real.exp (r / 4) ^ k ≤ Real.exp (r / 4) ^ (n + 1) :=
    pow_le_pow_right₀ (Real.one_le_exp (by linarith)) hk
  have hexp_pair : Real.exp (r / 4) ^ n * Real.exp (r / 4) ^ (n + 1) * Real.exp (-(n : ℝ) * γ * t) =
      Real.exp (r / 4) * w₁ ^ n := by
    dsimp only [w₁, r]; rw [pow_succ, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    rw [show Real.exp ((n : ℝ) * (γ * t / 4)) *
          (Real.exp ((n : ℝ) * (γ * t / 4)) * Real.exp (γ * t / 4)) *
          Real.exp (-(n : ℝ) * γ * t) = Real.exp (γ * t / 4) *
          (Real.exp ((n : ℝ) * (γ * t / 4)) * Real.exp ((n : ℝ) * (γ * t / 4)) *
            Real.exp (-(n : ℝ) * γ * t)) by ring, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hcn := abs_hermiteFunction_le_of_exp hr n 0
  have hψk := abs_hermiteFunction_le_of_exp hr k u
  rw [stationaryOUHermiteCoeff_def, abs_div, abs_of_pos hψ₀0]
  calc |TauCeti.hermiteFunction n 0| / TauCeti.hermiteFunction 0 0 *
        |TauCeti.hermiteFunction k u| * Real.exp (-(n : ℝ) * γ * t)
      ≤ (Real.sqrt M * Real.exp (r / 4) ^ n) / TauCeti.hermiteFunction 0 0 *
          (Real.sqrt M * Real.exp (r / 4) ^ k) * Real.exp (-(n : ℝ) * γ * t) := by gcongr
    _ = ((Real.sqrt M * Real.sqrt M) / TauCeti.hermiteFunction 0 0) *
          (Real.exp (r / 4) ^ n * Real.exp (r / 4) ^ k * Real.exp (-(n : ℝ) * γ * t)) := by ring
    _ ≤ (M / TauCeti.hermiteFunction 0 0) *
          (Real.exp (r / 4) ^ n * Real.exp (r / 4) ^ (n + 1) * Real.exp (-(n : ℝ) * γ * t)) := by
        rw [Real.mul_self_sqrt (by dsimp only [M]; positivity)]; gcongr
    _ = (M / TauCeti.hermiteFunction 0 0 * Real.exp (r / 4)) * w₁ ^ n := by rw [hexp_pair]; ring

private lemma summable_linear_geometric {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * w ^ n) := by
  have hw_norm : ‖w‖ < 1 := by rw [Real.norm_of_nonneg hw0]; exact hw1
  simpa [pow_one, add_mul, one_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 hw_norm).add
      (summable_geometric_of_lt_one hw0 hw1)

private lemma stationaryOU_exp_mul_P0_eq_tsum {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (y : ℝ) :
    Real.exp (γ * y ^ 2 / 4) * stationaryOUP0 γ (y, t) =
      Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0 *
        ∑' n : ℕ, stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n y *
          Real.exp (-(n : ℝ) * γ * t) := by
  rw [(hasSum_stationaryOUP0_hermite hγ ht y).tsum_eq.symm,
    show (fun n : ℕ ↦ stationaryOUHermiteCoeff n *
        (stationaryOUEigenfn γ 0 y * stationaryOUEigenfn γ n y) * Real.exp (-(n : ℝ) * γ * t)) =
      fun n : ℕ ↦ stationaryOUEigenfn γ 0 y * (stationaryOUHermiteCoeff n *
        stationaryOUEigenfn γ n y * Real.exp (-(n : ℝ) * γ * t)) from funext fun _ ↦ by ring,
    tsum_mul_left, ← mul_assoc, exp_half_mul_stationaryOUEigenfn_zero hγ y]

private lemma stationaryOU_hermite_hasDerivAt {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑' n : ℕ,
        stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n y * Real.exp (-(n : ℝ) * γ * t))
      (∑' n : ℕ,
        stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) x *
          Real.exp (-(n : ℝ) * γ * t)) x ∧
    Summable (fun n : ℕ ↦
      stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n x * Real.exp (-(n : ℝ) * γ * t)) ∧
    Summable (fun n : ℕ ↦
      stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) x *
        Real.exp (-(n : ℝ) * γ * t)) := by
  let c : ℝ := Real.sqrt (γ / 2)
  let w₁ : ℝ := Real.exp (-(γ * t) / 2)
  let B : ℝ := (Real.sqrt (Real.pi * (1 - w₁ ^ 2)))⁻¹ /
      TauCeti.hermiteFunction 0 0 * Real.exp (γ * t / 4)
  have hw₁_nn : 0 ≤ w₁ := (Real.exp_pos _).le
  have hw₁_lt : w₁ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  let u : ℕ → ℝ := fun n ↦ (2 * Real.sqrt c * c * B) * (((n : ℝ) + 1) * w₁ ^ n)
  have hu : Summable u := (summable_linear_geometric hw₁_nn hw₁_lt).mul_left _
  have hbase : ∀ y : ℝ, Summable (fun n : ℕ ↦
      stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n y * Real.exp (-(n : ℝ) * γ * t)) := by
    intro y
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hw₁_nn hw₁_lt).mul_left (Real.sqrt c * B)) fun n ↦ ?_
    rw [Real.norm_eq_abs, stationaryOUEigenfn_def,
      show |stationaryOUHermiteCoeff n * (Real.sqrt c * TauCeti.hermiteFunction n (c * y)) *
          Real.exp (-(n : ℝ) * γ * t)| = Real.sqrt c * (|stationaryOUHermiteCoeff n| *
          |TauCeti.hermiteFunction n (c * y)| * Real.exp (-(n : ℝ) * γ * t)) by
        simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]; ring]
    exact (mul_le_mul_of_nonneg_left
      (abs_stationaryOUHermite_pair_le hγ ht (Nat.le_succ n) (c * y)) (Real.sqrt_nonneg c)).trans_eq
      (by dsimp only [w₁, B]; ring)
  have hg' : ∀ (n : ℕ) (y : ℝ),
      ‖stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) y *
          Real.exp (-(n : ℝ) * γ * t)‖ ≤ u n := fun n y ↦ by
    rw [Real.norm_eq_abs, (hasDerivAt_stationaryOUEigenfn γ n y).deriv]
    have hsqrt_le : ∀ m : ℕ, m ≤ n + 1 → Real.sqrt ((m : ℝ) / 2) ≤ (n : ℝ) + 1 := fun m hm ↦ by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hmn : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm
      nlinarith
    have hd_abs : |deriv (TauCeti.hermiteFunction n) (c * y)| ≤ ((n : ℝ) + 1) *
        (|TauCeti.hermiteFunction (n - 1) (c * y)| +
          |TauCeti.hermiteFunction (n + 1) (c * y)|) := by
      rw [TauCeti.deriv_hermiteFunction]
      have htri := abs_sub (Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) (c * y))
        (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) (c * y))
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)] at htri
      have hs1 := hsqrt_le n (Nat.le_succ n)
      have hs2 := hsqrt_le (n + 1) le_rfl
      push_cast at hs2
      refine htri.trans ?_
      calc Real.sqrt ((n : ℝ) / 2) * |TauCeti.hermiteFunction (n - 1) (c * y)| +
            Real.sqrt (((n : ℝ) + 1) / 2) * |TauCeti.hermiteFunction (n + 1) (c * y)|
          ≤ ((n : ℝ) + 1) * |TauCeti.hermiteFunction (n - 1) (c * y)| +
            ((n : ℝ) + 1) * |TauCeti.hermiteFunction (n + 1) (c * y)| := by gcongr
        _ = _ := by ring
    have hb1 := abs_stationaryOUHermite_pair_le hγ ht (by omega : n - 1 ≤ n + 1) (c * y)
    have hb2 := abs_stationaryOUHermite_pair_le hγ ht (le_rfl : n + 1 ≤ n + 1) (c * y)
    rw [show |stationaryOUHermiteCoeff n * (Real.sqrt c * c *
        deriv (TauCeti.hermiteFunction n) (c * y)) * Real.exp (-(n : ℝ) * γ * t)| =
        Real.sqrt c * c * (|stationaryOUHermiteCoeff n| *
          |deriv (TauCeti.hermiteFunction n) (c * y)| * Real.exp (-(n : ℝ) * γ * t)) by
      simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hc_nn,
        abs_of_pos (Real.exp_pos _)]; ring]
    have hinner : |stationaryOUHermiteCoeff n| * |deriv (TauCeti.hermiteFunction n) (c * y)| *
        Real.exp (-(n : ℝ) * γ * t) ≤ 2 * ((n : ℝ) + 1) * (B * w₁ ^ n) := by
      calc _ ≤ |stationaryOUHermiteCoeff n| * (((n : ℝ) + 1) *
            (|TauCeti.hermiteFunction (n - 1) (c * y)| +
              |TauCeti.hermiteFunction (n + 1) (c * y)|)) *
            Real.exp (-(n : ℝ) * γ * t) := by gcongr
        _ = ((n : ℝ) + 1) * (|stationaryOUHermiteCoeff n| *
              |TauCeti.hermiteFunction (n - 1) (c * y)| * Real.exp (-(n : ℝ) * γ * t) +
            |stationaryOUHermiteCoeff n| * |TauCeti.hermiteFunction (n + 1) (c * y)| *
              Real.exp (-(n : ℝ) * γ * t)) := by ring
        _ ≤ ((n : ℝ) + 1) * (B * w₁ ^ n + B * w₁ ^ n) := by gcongr
        _ = 2 * ((n : ℝ) + 1) * (B * w₁ ^ n) := by ring
    calc Real.sqrt c * c * (|stationaryOUHermiteCoeff n| *
          |deriv (TauCeti.hermiteFunction n) (c * y)| * Real.exp (-(n : ℝ) * γ * t))
        ≤ Real.sqrt c * c * (2 * ((n : ℝ) + 1) * (B * w₁ ^ n)) := by gcongr
      _ = u n := by dsimp only [u]; ring
  have hderiv_eig : ∀ (n : ℕ) (y : ℝ),
      HasDerivAt (stationaryOUEigenfn γ n) (deriv (stationaryOUEigenfn γ n) y) y :=
    fun n y ↦ (hasDerivAt_stationaryOUEigenfn γ n y).differentiableAt.hasDerivAt
  have hd := hasDerivAt_tsum hu (fun n y ↦
    ((hderiv_eig n y).const_mul (stationaryOUHermiteCoeff n)).mul_const _) hg' (hbase 0) x
  exact ⟨hd, hbase x, Summable.of_norm_bounded hu fun n ↦ hg' n x⟩

private lemma summable_stationaryOU_ladder_mode {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (x : ℝ) (m k : ℕ → ℕ) (hm : ∀ n, m n ≤ n + 1) (hk : ∀ n, k n ≤ n + 1) :
    Summable (fun n : ℕ ↦
      stationaryOUHermiteCoeff n * (Real.sqrt ((m n : ℝ) * γ) * stationaryOUEigenfn γ (k n) x) *
        Real.exp (-(n : ℝ) * γ * t)) := by
  have hw₁_nn : 0 ≤ Real.exp (-(γ * t) / 2) := (Real.exp_pos _).le
  have hw₁_lt : Real.exp (-(γ * t) / 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hB_nn : 0 ≤ (Real.sqrt (Real.pi * (1 - Real.exp (-(γ * t) / 2) ^ 2)))⁻¹ /
      TauCeti.hermiteFunction 0 0 * Real.exp (γ * t / 4) := by
    have hψ := hermiteFunction_zero_at_zero_pos
    positivity
  refine Summable.of_norm_bounded ((summable_linear_geometric hw₁_nn hw₁_lt).mul_left
    (Real.sqrt γ * Real.sqrt (Real.sqrt (γ / 2)) *
      ((Real.sqrt (Real.pi * (1 - Real.exp (-(γ * t) / 2) ^ 2)))⁻¹ /
        TauCeti.hermiteFunction 0 0 * Real.exp (γ * t / 4)))) fun n ↦ ?_
  rw [Real.norm_eq_abs, stationaryOUEigenfn_def]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
  have hs : Real.sqrt ((m n : ℝ) * γ) ≤ Real.sqrt γ * ((n : ℝ) + 1) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm (Real.sqrt (m n : ℝ))]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      (Real.sqrt_nonneg _)
    have hmn : ((m n : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm n
    nlinarith
  have hb := abs_stationaryOUHermite_pair_le hγ ht (hk n) (Real.sqrt (γ / 2) * x)
  calc |stationaryOUHermiteCoeff n| * (Real.sqrt ((m n : ℝ) * γ) *
          (Real.sqrt (Real.sqrt (γ / 2)) *
            |TauCeti.hermiteFunction (k n) (Real.sqrt (γ / 2) * x)|)) *
        Real.exp (-(n : ℝ) * γ * t)
      = Real.sqrt (Real.sqrt (γ / 2)) * (Real.sqrt ((m n : ℝ) * γ) *
          (|stationaryOUHermiteCoeff n| *
            |TauCeti.hermiteFunction (k n) (Real.sqrt (γ / 2) * x)| *
            Real.exp (-(n : ℝ) * γ * t))) := by ring
    _ ≤ Real.sqrt (Real.sqrt (γ / 2)) * ((Real.sqrt γ * ((n : ℝ) + 1)) *
          ((Real.sqrt (Real.pi * (1 - Real.exp (-(γ * t) / 2) ^ 2)))⁻¹ /
            TauCeti.hermiteFunction 0 0 * Real.exp (γ * t / 4) *
            Real.exp (-(γ * t) / 2) ^ n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hs hb (by positivity) (by positivity))
          (Real.sqrt_nonneg _)
    _ = _ := by ring

private lemma summable_stationaryOU_ladder_modes {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (x : ℝ) :
    Summable (fun n : ℕ ↦
      stationaryOUHermiteCoeff n * (Real.sqrt ((n : ℝ) * γ) * stationaryOUEigenfn γ (n - 1) x) *
        Real.exp (-(n : ℝ) * γ * t)) ∧
    Summable (fun n : ℕ ↦
      stationaryOUHermiteCoeff n *
        (Real.sqrt (((n : ℝ) + 1) * γ) * stationaryOUEigenfn γ (n + 1) x) *
        Real.exp (-(n : ℝ) * γ * t)) :=
  ⟨summable_stationaryOU_ladder_mode hγ ht x id (fun n ↦ n - 1) (fun _ ↦ Nat.le_succ _)
      (fun n ↦ by omega),
    (summable_stationaryOU_ladder_mode hγ ht x (fun n ↦ n + 1) (fun n ↦ n + 1)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).congr fun n ↦ by rw [Nat.cast_add, Nat.cast_one]⟩

private lemma partialFst_exp_mul_P0_hermite {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (x : ℝ) :
    partialFst (fun q ↦ Real.exp (γ * q.1 ^ 2 / 4) * stationaryOUP0 γ q) (x, t) =
      (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0) *
        ∑' n : ℕ, stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) x *
          Real.exp (-(n : ℝ) * γ * t) := by
  obtain ⟨hd, _⟩ := stationaryOU_hermite_hasDerivAt hγ ht x
  rw [partialFst_def, show (fun y : ℝ ↦ Real.exp (γ * y ^ 2 / 4) * stationaryOUP0 γ (y, t)) =
    fun y : ℝ ↦ (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0) *
      ∑' n : ℕ, stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n y *
        Real.exp (-(n : ℝ) * γ * t) from funext (stationaryOU_exp_mul_P0_eq_tsum hγ ht),
    (hd.const_mul _).deriv]

private lemma exp_pre_hermite_cancel {γ : ℝ} (hγ : 0 < γ) (x t : ℝ) :
    Real.exp (-(γ * x ^ 2 / 4 - γ * t)) *
        (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0) * Real.exp (-γ * t) =
      stationaryOUEigenfn γ 0 x ∧
    Real.exp (-(γ * x ^ 2 / 4 + γ * t)) *
        (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0) =
      stationaryOUEigenfn γ 0 x * Real.exp (-γ * t) := by
  rw [← exp_half_mul_stationaryOUEigenfn_zero hγ x]
  refine ⟨?_, ?_⟩
  · have h1 : Real.exp (-(γ * x ^ 2 / 4 - γ * t)) * Real.exp (γ * x ^ 2 / 4) *
        Real.exp (-γ * t) = 1 := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    calc _ = (Real.exp (-(γ * x ^ 2 / 4 - γ * t)) * Real.exp (γ * x ^ 2 / 4) *
            Real.exp (-γ * t)) * stationaryOUEigenfn γ 0 x := by ring
      _ = _ := by rw [h1, one_mul]
  · have h1 : Real.exp (-(γ * x ^ 2 / 4 + γ * t)) * Real.exp (γ * x ^ 2 / 4) =
        Real.exp (-γ * t) := by rw [← Real.exp_add]; ring_nf
    calc _ = (Real.exp (-(γ * x ^ 2 / 4 + γ * t)) * Real.exp (γ * x ^ 2 / 4)) *
            stationaryOUEigenfn γ 0 x := by ring
      _ = _ := by rw [h1]; ring

/-- **Hermite eigen-expansion of the first forward member `P₁`** (line 418). -/
theorem stationaryOUHierarchy_one_eq_hermite_tsum {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (x : ℝ) :
    stationaryOUHierarchy γ (stationaryOUP0 γ) 1 (x, t) =
      stationaryOUEigenfn γ 0 x *
        ∑' m : ℕ, stationaryOUHermiteCoeff (m + 1) * Real.sqrt (((m : ℝ) + 1) * γ) *
          stationaryOUEigenfn γ m x * Real.exp (-(m : ℝ) * γ * t) := by
  obtain ⟨_, hsum_fn, hsum_deriv⟩ := stationaryOU_hermite_hasDerivAt hγ ht x
  obtain ⟨hsum_ann, _⟩ := summable_stationaryOU_ladder_modes hγ ht x
  have hsum_x : Summable (fun n : ℕ ↦ (γ * x / 2) *
      (stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n x * Real.exp (-(n : ℝ) * γ * t))) :=
    hsum_fn.mul_left (γ * x / 2)
  have h0_1 : (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 := by ring
  rw [h0_1, stationaryOUHierarchy_ofNat_succ, Nat.cast_zero, stationaryOUHierarchy_zero,
    stationaryOUForwardStep_def, partialFst_exp_mul_P0_hermite hγ ht x,
    stationaryOU_exp_mul_P0_eq_tsum hγ ht x]
  have hcomb : (∑' n : ℕ, stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) x *
        Real.exp (-(n : ℝ) * γ * t)) +
      (γ * x / 2) * (∑' n : ℕ, stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n x *
        Real.exp (-(n : ℝ) * γ * t)) =
      ∑' n : ℕ, stationaryOUHermiteCoeff n *
        (Real.sqrt ((n : ℝ) * γ) * stationaryOUEigenfn γ (n - 1) x) *
        Real.exp (-(n : ℝ) * γ * t) := by
    rw [← tsum_mul_left, ← Summable.tsum_add hsum_deriv hsum_x]
    congr 1; ext n
    linear_combination (stationaryOUHermiteCoeff n * Real.exp (-(n : ℝ) * γ * t)) *
      stationaryOUEigenfn_add_deriv hγ.le n x
  have hshift : (∑' n : ℕ, stationaryOUHermiteCoeff n *
        (Real.sqrt ((n : ℝ) * γ) * stationaryOUEigenfn γ (n - 1) x) *
        Real.exp (-(n : ℝ) * γ * t)) =
      Real.exp (-γ * t) * ∑' m : ℕ, stationaryOUHermiteCoeff (m + 1) *
        Real.sqrt (((m : ℝ) + 1) * γ) * stationaryOUEigenfn γ m x *
        Real.exp (-(m : ℝ) * γ * t) := by
    rw [hsum_ann.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    rw [← tsum_mul_left]
    congr 1; ext m
    have hexp : Real.exp (-γ * t) * Real.exp (-(m : ℝ) * γ * t) =
        Real.exp (-((m : ℝ) + 1) * γ * t) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [show Real.exp (-(γ * x ^ 2 / 4 - γ * t)) *
      (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0 *
          (∑' n : ℕ, stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) x *
            Real.exp (-(n : ℝ) * γ * t)) +
        γ * x / 2 * (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0 *
          (∑' n : ℕ, stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n x *
            Real.exp (-(n : ℝ) * γ * t)))) =
      Real.exp (-(γ * x ^ 2 / 4 - γ * t)) *
        (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0) *
        ((∑' n : ℕ, stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) x *
            Real.exp (-(n : ℝ) * γ * t)) +
          γ * x / 2 * (∑' n : ℕ, stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n x *
            Real.exp (-(n : ℝ) * γ * t))) by ring,
    hcomb, hshift, ← mul_assoc, (exp_pre_hermite_cancel hγ x t).1]

/-- **Hermite eigen-expansion of the first backward member `P_{-1}`** (line 418), showing termwise
agreement with `P₁`. -/
theorem stationaryOUHierarchy_neg_one_eq_hermite_tsum {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (x : ℝ) :
    stationaryOUHierarchy γ (stationaryOUP0 γ) (-1) (x, t) =
      stationaryOUEigenfn γ 0 x *
        ∑' m : ℕ, stationaryOUHermiteCoeff (m + 1) * Real.sqrt (((m : ℝ) + 1) * γ) *
          stationaryOUEigenfn γ m x * Real.exp (-(m : ℝ) * γ * t) := by
  obtain ⟨_, hsum_fn, hsum_deriv⟩ := stationaryOU_hermite_hasDerivAt hγ ht x
  obtain ⟨_, hsum_cre⟩ := summable_stationaryOU_ladder_modes hγ ht x
  have hsum_x : Summable (fun n : ℕ ↦ (γ * x / 2) *
      (stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n x * Real.exp (-(n : ℝ) * γ * t))) :=
    hsum_fn.mul_left (γ * x / 2)
  have hm1 : (-1 : ℤ) = Int.negSucc 0 := rfl
  rw [hm1, stationaryOUHierarchy_negSucc, Nat.cast_zero, neg_zero, stationaryOUHierarchy_zero,
    stationaryOUBackwardStep_def, partialFst_exp_mul_P0_hermite hγ ht x,
    stationaryOU_exp_mul_P0_eq_tsum hγ ht x]
  have hcomb : (∑' n : ℕ, stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) x *
        Real.exp (-(n : ℝ) * γ * t)) -
      (γ * x / 2) * (∑' n : ℕ, stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n x *
        Real.exp (-(n : ℝ) * γ * t)) =
      ∑' n : ℕ, -(stationaryOUHermiteCoeff n *
        (Real.sqrt (((n : ℝ) + 1) * γ) * stationaryOUEigenfn γ (n + 1) x) *
        Real.exp (-(n : ℝ) * γ * t)) := by
    rw [← tsum_mul_left, ← Summable.tsum_sub hsum_deriv hsum_x]
    congr 1; ext n
    linear_combination -(stationaryOUHermiteCoeff n * Real.exp (-(n : ℝ) * γ * t)) *
      stationaryOUEigenfn_sub_deriv hγ.le n x
  have hterm : ∀ n : ℕ, Real.exp (-γ * t) * -(stationaryOUHermiteCoeff n *
      (Real.sqrt (((n : ℝ) + 1) * γ) * stationaryOUEigenfn γ (n + 1) x) *
      Real.exp (-(n : ℝ) * γ * t)) =
      stationaryOUHermiteCoeff (n + 1 + 1) * Real.sqrt ((((n + 1 : ℕ) : ℝ) + 1) * γ) *
        stationaryOUEigenfn γ (n + 1) x * Real.exp (-((n + 1 : ℕ) : ℝ) * γ * t) := fun n ↦ by
    have hcoeff := stationaryOUHermiteCoeff_succ_mul_sqrt γ (n + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hcoeff
    have hexp : Real.exp (-γ * t) * Real.exp (-(n : ℝ) * γ * t) =
        Real.exp (-((n + 1 : ℕ) : ℝ) * γ * t) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [show Real.exp (-γ * t) * -(stationaryOUHermiteCoeff n *
        (Real.sqrt (((n : ℝ) + 1) * γ) * stationaryOUEigenfn γ (n + 1) x) *
        Real.exp (-(n : ℝ) * γ * t)) =
      -(stationaryOUHermiteCoeff n * Real.sqrt (((n : ℝ) + 1) * γ)) *
        stationaryOUEigenfn γ (n + 1) x * (Real.exp (-γ * t) * Real.exp (-(n : ℝ) * γ * t)) by
      ring, ← hcoeff, hexp]
    simp only [Nat.cast_add, Nat.cast_one]
  have hsum_target : Summable (fun m : ℕ ↦ stationaryOUHermiteCoeff (m + 1) *
      Real.sqrt (((m : ℝ) + 1) * γ) * stationaryOUEigenfn γ m x *
      Real.exp (-(m : ℝ) * γ * t)) := by
    rw [← summable_nat_add_iff 1]
    exact ((Summable.neg hsum_cre).mul_left (Real.exp (-γ * t))).congr hterm
  have hshift : (∑' m : ℕ, stationaryOUHermiteCoeff (m + 1) * Real.sqrt (((m : ℝ) + 1) * γ) *
        stationaryOUEigenfn γ m x * Real.exp (-(m : ℝ) * γ * t)) =
      Real.exp (-γ * t) * ∑' n : ℕ, -(stationaryOUHermiteCoeff n *
        (Real.sqrt (((n : ℝ) + 1) * γ) * stationaryOUEigenfn γ (n + 1) x) *
        Real.exp (-(n : ℝ) * γ * t)) := by
    rw [hsum_target.tsum_eq_zero_add]
    simp only [zero_add, stationaryOUHermiteCoeff_one, zero_mul]
    rw [← tsum_mul_left]; congr 1; ext n; exact (hterm n).symm
  rw [show Real.exp (-(γ * x ^ 2 / 4 + γ * t)) *
      (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0 *
          (∑' n : ℕ, stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) x *
            Real.exp (-(n : ℝ) * γ * t)) -
        γ * x / 2 * (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0 *
          (∑' n : ℕ, stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n x *
            Real.exp (-(n : ℝ) * γ * t)))) =
      (Real.exp (-(γ * x ^ 2 / 4 + γ * t)) *
        (Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction 0 0)) *
        ((∑' n : ℕ, stationaryOUHermiteCoeff n * deriv (stationaryOUEigenfn γ n) x *
            Real.exp (-(n : ℝ) * γ * t)) -
          γ * x / 2 * (∑' n : ℕ, stationaryOUHermiteCoeff n * stationaryOUEigenfn γ n x *
            Real.exp (-(n : ℝ) * γ * t))) by ring,
    (exp_pre_hermite_cancel hγ x t).2, hcomb, mul_assoc, ← hshift]

/-- Concrete non-vacuity and sign-change witness for the stationary OU hierarchy at `γ = 1`:
`P₀`, all `P_k` (`k : ℤ`), `P₁`, `P₂`, and `P_{-2}` solve the OU FPE on `stationaryOUOmega`, `P₀`
has unit mass at `t = 1`, `P_{-1} = P_1`, and `P_1`, `P_2`, `P_{-2}` exhibit sign changes across
`(0, 1)`, `(1, 1)`, `(-1, 1)`, and `(5, 1)`. -/
theorem stationaryOU_one_witness :
    IsFokkerPlanckSolOn stationaryOUOmega (fun q ↦ -1 * q.1) 1 (stationaryOUP0 1) ∧
    (∀ k : ℤ, IsFokkerPlanckSolOn stationaryOUOmega (fun q ↦ -1 * q.1) 1
      (stationaryOUHierarchy 1 (stationaryOUP0 1) k)) ∧
    IsFokkerPlanckSolOn stationaryOUOmega (fun q ↦ -1 * q.1) 1 (stationaryOUP1Paper 1) ∧
    IsFokkerPlanckSolOn stationaryOUOmega (fun q ↦ -1 * q.1) 1 (stationaryOUP2Paper 1) ∧
    IsFokkerPlanckSolOn stationaryOUOmega (fun q ↦ -1 * q.1) 1 (stationaryOUM2Paper 1) ∧
    0 < stationaryOUP0 1 (1, 1) ∧ (∫ x : ℝ, stationaryOUP0 1 (x, 1)) = 1 ∧
    stationaryOUHierarchy 1 (stationaryOUP0 1) (-1) (1, 1) =
      stationaryOUHierarchy 1 (stationaryOUP0 1) 1 (1, 1) ∧
    stationaryOUHierarchy 1 (stationaryOUP0 1) 1 (1, 1) < 0 ∧
    0 < stationaryOUHierarchy 1 (stationaryOUP0 1) 1 (-1, 1) ∧
    stationaryOUHierarchy 1 (stationaryOUP0 1) 2 (1, 1) < 0 ∧
    0 < stationaryOUHierarchy 1 (stationaryOUP0 1) 2 (5, 1) ∧
    stationaryOUHierarchy 1 (stationaryOUP0 1) (-2) (0, 1) < 0 ∧
    0 < stationaryOUHierarchy 1 (stationaryOUP0 1) (-2) (1, 1) := by
  have hp0 : ((0 : ℝ), (1 : ℝ)) ∈ stationaryOUOmega := by simp
  have hp1 : ((1 : ℝ), (1 : ℝ)) ∈ stationaryOUOmega := by simp
  have hpm1 : ((-1 : ℝ), (1 : ℝ)) ∈ stationaryOUOmega := by simp
  have hp5 : ((5 : ℝ), (1 : ℝ)) ∈ stationaryOUOmega := by simp
  have hP0_11 := stationaryOUP0_pos one_pos hp1
  have hP0_m11 := stationaryOUP0_pos one_pos hpm1
  have hP0_01 := stationaryOUP0_pos one_pos hp0
  have hP0_51 := stationaryOUP0_pos one_pos hp5
  have hE_gt_3 : 3 < Real.exp (2 * 1 * (1 : ℝ)) := by
    have h2 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    simpa [mul_one] using h2
  have hE_lt_16 : Real.exp (2 * 1 * (1 : ℝ)) < 16 := by
    have hhalf_inv : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
      have h := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
      rw [Real.exp_neg] at h; linarith
    have he_half : Real.exp (1 / 2) < 2 := by
      have hmul := mul_lt_mul_of_pos_right hhalf_inv (Real.exp_pos (1 / 2))
      rw [inv_mul_cancel₀ (Real.exp_ne_zero _)] at hmul; linarith
    have hpow : Real.exp (1 / 2) ^ 4 < 2 ^ 4 :=
      pow_lt_pow_left₀ he_half (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; simpa [mul_one] using hpow
  have hE1_pos : 0 < Real.exp (2 * 1 * (1 : ℝ)) - 1 := by linarith
  refine ⟨isFokkerPlanckSolOn_stationaryOUP0 one_pos,
    fun k ↦ isFokkerPlanckSolOn_stationaryOUHierarchy isOpen_stationaryOUOmega
      (contDiffOn_stationaryOUP0 one_pos) (isFokkerPlanckSolOn_stationaryOUP0 one_pos) k,
    isFokkerPlanckSolOn_stationaryOUP1Paper one_pos,
    isFokkerPlanckSolOn_stationaryOUP2Paper one_pos,
    isFokkerPlanckSolOn_stationaryOUM2Paper one_pos, hP0_11,
    integral_stationaryOUP0 one_pos one_pos, stationaryOUHierarchy_neg_one_eq_one one_pos hp1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stationaryOUHierarchy_one_eq_neg_paper one_pos hp1, stationaryOUP1Paper_def]
    exact neg_lt_zero.mpr (by positivity)
  · rw [stationaryOUHierarchy_one_eq_neg_paper one_pos hpm1, stationaryOUP1Paper_def,
      show -(1 * (-1 : ℝ) / (Real.exp (2 * 1 * 1) - 1) * Real.exp (1 * 1) *
        stationaryOUP0 1 (-1, 1)) = 1 / (Real.exp (2 * 1 * 1) - 1) * Real.exp (1 * 1) *
          stationaryOUP0 1 (-1, 1) by ring]; positivity
  · rw [stationaryOUHierarchy_two_eq_paper one_pos hp1, stationaryOUP2Paper_def]
    have hneg : 1 * (1 + 1 * (1 : ℝ) ^ 2 - Real.exp (2 * 1 * 1)) < 0 := by linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg
      (pow_pos hE1_pos 2)) (Real.exp_pos _)) hP0_11
  · rw [stationaryOUHierarchy_two_eq_paper one_pos hp5, stationaryOUP2Paper_def]
    have hpos_num : 0 < 1 * (1 + 1 * (5 : ℝ) ^ 2 - Real.exp (2 * 1 * 1)) := by linarith
    positivity
  · rw [stationaryOUHierarchy_neg_two_eq_paper one_pos hp0, stationaryOUM2Paper_def]
    have hneg : 1 * (1 + (1 * (0 : ℝ) ^ 2 - 1) * Real.exp (2 * 1 * 1)) < 0 := by linarith
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg (pow_pos hE1_pos 2)) hP0_01
  · rw [stationaryOUHierarchy_neg_two_eq_paper one_pos hp1, stationaryOUM2Paper_def]
    have hpos_num : 0 < 1 * (1 + (1 * (1 : ℝ) ^ 2 - 1) * Real.exp (2 * 1 * 1)) := by norm_num
    positivity

end HermiteExpansion

end Papers.arxiv_2109_03854

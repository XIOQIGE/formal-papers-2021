module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Walker, Katherine Newhall,
   "Numerical computation of effective thermal equilibrium in Stochastically Switching Langevin
   Systems", arXiv:2104.13271 (v1), https://arxiv.org/abs/2104.13271, DOI:
   https://doi.org/10.1103/PhysRevE.105.064113. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import Papers.arxiv_2104_13271.WKBHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Deterministic Equilibria, Convex Lower Bounds, and Implicit Quasipotential Solver

Formalizes the deterministic-limit dynamics (Eq. (15)), the zero-momentum spectral
property `H(x, 0) = 0`, the variational lower bound on the switching-diffusion Hamiltonian
`H(x, p)`, the unique global minimality of `p = 0` at deterministic fixed points (Appendix B.3),
the first-order Magnus eigenvalue derivative formula at `p = 0` (Appendix B.2,
Eq. (B5)), and the Newton-Lagrange and orthogonal-projection fallback steps for solving
`H(x, p) = 0` with `∇_p H(x, p) ∥ dφ/ds` (Appendix C.1, Eqs. (C1)-(C4))
from `arXiv:2104.13271v1`.

## Main declarations

* `IsStationaryState`, `deterministicDrift`, `IsDeterministicFixedPoint`: stationary CTMC
  probability distributions `r` of `S(x)`, averaged drift `∑_s v_i^s(x) r_s`, and fixed points
  of the deterministic dynamics.
* `pencilMatrix_zero`, `switchingHamiltonian_zero`: reduction `M(x, 0) = S(x)` and `H(x, 0) = 0`.
* `switchingHamiltonian_ge_normSq_add_dotProduct`: log-concavity lower bound
  `∑_i p_i^2 + ∑_i F_det(x)_i p_i ≤ H(x, p)` for every CTMC generator `S(x)`.
* `switchingHamiltonian_eq_zero_iff_of_isDeterministicFixedPoint`: at any deterministic fixed
  point `x^d`, `∑_i p_i^2 ≤ H(x^d, p)`, `p = 0` is the unique global minimizer of `H(x^d, ·)`,
  and `H(x^d, p) = 0 ↔ p = 0`.
* `pencilMatrix_coord_hasDerivAt`, `magnusFirstOrderEigDeriv`,
  `magnusFirstOrderEigDeriv_pencilMatrix_zero_eq_deterministicDrift`,
  `hasDerivAt_switchingHamiltonian_zero_eq_deterministicDrift`: first-order sensitivity of `H`
  with respect to `p_i` at `p = 0` equals `deterministicDrift v r x i` and vanishes at `x^d`.
* `perpProj`, `projectedFallbackStep`, `projectedFallbackStep_orth`,
  `projectedFallbackStep_ascent`, `newtonLagrangeStep`, `newtonLagrangeMultiplier`,
  `newtonLagrangeStep_stationarity`, `newtonLagrangeStep_quadApprox_eq_zero`: geometric
  properties of the implicit solver updates in Appendix C.1.

## Source correspondence

`main.tex` (`arXiv:2104.13271v1`):
* Section II.B (Eq. (15)): `IsStationaryState`, `deterministicDrift`, `IsDeterministicFixedPoint`.
* Appendix B.2 (Eq. (B5)): `pencilMatrix_coord_hasDerivAt`, `magnusFirstOrderEigDeriv`.
* Appendix B.3: `pencilMatrix_zero`, `switchingHamiltonian_zero`,
  `switchingHamiltonian_ge_normSq_add_dotProduct`,
  `switchingHamiltonian_eq_zero_iff_of_isDeterministicFixedPoint`,
  `magnusFirstOrderEigDeriv_pencilMatrix_zero_eq_deterministicDrift`,
  `hasDerivAt_switchingHamiltonian_zero_eq_deterministicDrift`.
* Appendix C.1 (Eqs. (C1)-(C4)): `perpProj`,
  `projectedFallbackStep`, `projectedFallbackStep_orth`, `projectedFallbackStep_ascent`,
  `newtonLagrangeStep`, `newtonLagrangeMultiplier`, `newtonLagrangeStep_stationarity`,
  `newtonLagrangeStep_quadApprox_eq_zero`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix BigOperators

namespace Papers.arxiv_2104_13271

/-! ### 1. Stationary Distributions and Deterministic Fixed Points -/

section DeterministicDynamics

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- A probability vector `r : ι → ℝ` is a **stationary state** of a CTMC rate matrix `S` if
`r s ≥ 0` for all `s`, `∑ s, r s = 1`, and `S *ᵥ r = 0`. -/
def IsStationaryState (S : Matrix ι ι ℝ) (r : ι → ℝ) : Prop :=
  (∀ s, 0 ≤ r s) ∧ ∑ s, r s = 1 ∧ S *ᵥ r = 0

/-- Definitional expansion of `IsStationaryState`. -/
theorem isStationaryState_def (S : Matrix ι ι ℝ) (r : ι → ℝ) :
    IsStationaryState S r ↔ (∀ s, 0 ≤ r s) ∧ ∑ s, r s = 1 ∧ S *ᵥ r = 0 :=
  Iff.rfl

/-- Characterization of `IsStationaryState`. -/
@[simp]
theorem isStationaryState_iff {S : Matrix ι ι ℝ} {r : ι → ℝ} :
    IsStationaryState S r ↔ (∀ s, 0 ≤ r s) ∧ ∑ s, r s = 1 ∧ S *ᵥ r = 0 :=
  Iff.rfl

/-- Entrywise nonnegativity of a stationary distribution. -/
theorem IsStationaryState.nonneg {S : Matrix ι ι ℝ} {r : ι → ℝ}
    (hr : IsStationaryState S r) (s : ι) : 0 ≤ r s := hr.1 s

/-- Total probability normalization `∑ s, r s = 1` of a stationary distribution. -/
theorem IsStationaryState.sum_eq_one {S : Matrix ι ι ℝ} {r : ι → ℝ}
    (hr : IsStationaryState S r) : ∑ s, r s = 1 := hr.2.1

/-- Null-vector property `S *ᵥ r = 0` of a stationary distribution. -/
theorem IsStationaryState.mulVec_eq_zero {S : Matrix ι ι ℝ} {r : ι → ℝ}
    (hr : IsStationaryState S r) : S *ᵥ r = 0 := hr.2.2

/-- Existence of a stationary distribution implies `Nonempty ι`. -/
theorem IsStationaryState.nonempty {S : Matrix ι ι ℝ} {r : ι → ℝ}
    (hr : IsStationaryState S r) : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hsum := hr.sum_eq_one
  simp at hsum

/-- Deterministic-limit averaged drift `(F_det(x))_i = ∑_s v_i^s(x) r_s` with respect to state
weights `r` (Section II.B, Eq. (15)). -/
def deterministicDrift (v : Fin m → ι → (Fin m → ℝ) → ℝ) (r : ι → ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ s : ι, v i s x * r s

/-- Definitional expansion of `deterministicDrift`. -/
theorem deterministicDrift_def (v : Fin m → ι → (Fin m → ℝ) → ℝ) (r : ι → ℝ)
    (x : Fin m → ℝ) :
    deterministicDrift v r x = fun i ↦ ∑ s : ι, v i s x * r s := rfl

/-- Component evaluation of `deterministicDrift`. -/
@[simp]
theorem deterministicDrift_apply (v : Fin m → ι → (Fin m → ℝ) → ℝ) (r : ι → ℝ)
    (x : Fin m → ℝ) (i : Fin m) :
    deterministicDrift v r x i = ∑ s : ι, v i s x * r s := rfl

/-- A pair `(x, r)` is a **deterministic fixed point** if `r` is a stationary distribution of
`S(x)` and the averaged deterministic drift `deterministicDrift v r x` vanishes. -/
def IsDeterministicFixedPoint (v : Fin m → ι → (Fin m → ℝ) → ℝ)
    (S : (Fin m → ℝ) → Matrix ι ι ℝ) (x : Fin m → ℝ) (r : ι → ℝ) : Prop :=
  IsStationaryState (S x) r ∧ deterministicDrift v r x = 0

/-- Definitional expansion of `IsDeterministicFixedPoint`. -/
theorem isDeterministicFixedPoint_def (v : Fin m → ι → (Fin m → ℝ) → ℝ)
    (S : (Fin m → ℝ) → Matrix ι ι ℝ) (x : Fin m → ℝ) (r : ι → ℝ) :
    IsDeterministicFixedPoint v S x r ↔
      IsStationaryState (S x) r ∧ deterministicDrift v r x = 0 := Iff.rfl

/-- Characterization of `IsDeterministicFixedPoint`. -/
@[simp]
theorem isDeterministicFixedPoint_iff {v : Fin m → ι → (Fin m → ℝ) → ℝ}
    {S : (Fin m → ℝ) → Matrix ι ι ℝ} {x : Fin m → ℝ} {r : ι → ℝ} :
    IsDeterministicFixedPoint v S x r ↔
      IsStationaryState (S x) r ∧ deterministicDrift v r x = 0 := Iff.rfl

/-- Componentwise characterization of `IsDeterministicFixedPoint`. -/
theorem isDeterministicFixedPoint_iff_forall {v : Fin m → ι → (Fin m → ℝ) → ℝ}
    {S : (Fin m → ℝ) → Matrix ι ι ℝ} {x : Fin m → ℝ} {r : ι → ℝ} :
    IsDeterministicFixedPoint v S x r ↔
      IsStationaryState (S x) r ∧ ∀ i : Fin m, deterministicDrift v r x i = 0 := by
  simp [IsDeterministicFixedPoint, funext_iff]

end DeterministicDynamics

/-! ### 2. Zero-Momentum Hamiltonian and Variational Lower Bound -/

section HamiltonianLowerBound

variable {m : ℕ} {ι : Type*}

/-- At zero momentum `p = 0`, the diffusion and advection terms vanish and `M(x, 0) = S(x)`. -/
@[simp]
theorem pencilMatrix_zero [DecidableEq ι] (v : Fin m → ι → (Fin m → ℝ) → ℝ)
    (S : (Fin m → ℝ) → Matrix ι ι ℝ) (x : Fin m → ℝ) :
    pencilMatrix v S x 0 = S x := by
  ext s k; simp [pencilMatrix_apply]

/-- For every CTMC rate matrix `S(x)` on a nonempty finite state space, `H(x, 0) = 0`. -/
theorem switchingHamiltonian_zero [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ) {x : Fin m → ℝ}
    (hS : (S x).transpose.IsMarkovGenerator) :
    switchingHamiltonian v S x 0 = 0 := by
  rw [switchingHamiltonian_def, pencilMatrix_zero]
  have hSmetz : (S x).IsMetzler := Matrix.isMetzler_transpose_iff.mp hS.isMetzler
  obtain ⟨_, u, hu0, hune, hSu⟩ := hSmetz.exists_mulVec_eq_smul_spectralBound
  have hsum_u : 0 < ∑ s : ι, u s := by
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hune
    exact Finset.sum_pos' (fun s _ ↦ hu0 s)
      ⟨s₀, Finset.mem_univ s₀, lt_of_le_of_ne (hu0 s₀) hs₀.symm⟩
  have hprod : Matrix.spectralBound (S x) * ∑ s : ι, u s = 0 := by
    calc
      Matrix.spectralBound (S x) * ∑ s : ι, u s
        = ∑ s : ι, (Matrix.spectralBound (S x) • u) s := by simp [Finset.mul_sum]
      _ = ∑ s : ι, (S x *ᵥ u) s := by rw [hSu]
      _ = ∑ s : ι, ∑ k : ι, S x s k * u k := rfl
      _ = ∑ k : ι, (∑ s : ι, S x s k) * u k := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ k : ι, (∑ s : ι, (S x)ᵀ k s) * u k := rfl
      _ = 0 := by simp only [hS.row_sum, zero_mul, Finset.sum_const_zero]
  exact (mul_eq_zero.mp hprod).resolve_right hsum_u.ne'

private lemma sum_switching_ratio_nonneg [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.transpose.IsMarkovGenerator) {r u : ι → ℝ}
    (hr_pos : ∀ s, 0 < r s) (hr_stat : S *ᵥ r = 0) (hu_pos : ∀ s, 0 < u s) :
    0 ≤ ∑ s : ι, ∑ k : ι, S s k * r s * (u k / u s) := by
  have hterm : ∀ s k : ι,
      S s k * r k * (1 + Real.log (r s) + Real.log (u k) - Real.log (r k) - Real.log (u s)) ≤
        S s k * r s * (u k / u s) := by
    intro s k
    by_cases hsk : s = k
    · subst hsk
      have h1 : 1 + Real.log (r s) + Real.log (u s) - Real.log (r s) - Real.log (u s) = 1 := by ring
      rw [h1]; simp [(hu_pos s).ne']
    · have hSsk : 0 ≤ S s k := hS.offDiag (Ne.symm hsk)
      have hy : 0 < (r s * u k) / (r k * u s) :=
        div_pos (mul_pos (hr_pos s) (hu_pos k)) (mul_pos (hr_pos k) (hu_pos s))
      have hlog := Real.log_le_sub_one_of_pos hy
      rw [Real.log_div (mul_pos (hr_pos s) (hu_pos k)).ne'
            (mul_pos (hr_pos k) (hu_pos s)).ne',
          Real.log_mul (hr_pos s).ne' (hu_pos k).ne',
          Real.log_mul (hr_pos k).ne' (hu_pos s).ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left
        (show 1 + Real.log (r s) + Real.log (u k) - Real.log (r k) - Real.log (u s) ≤
            (r s * u k) / (r k * u s) by linarith)
        (mul_nonneg hSsk (hr_pos k).le)
      have hrk : r k ≠ 0 := (hr_pos k).ne'
      have hus : u s ≠ 0 := (hu_pos s).ne'
      have heq : S s k * r k * ((r s * u k) / (r k * u s)) = S s k * r s * (u k / u s) := by
        field_simp [hrk, hus]
      rwa [heq] at hmul
  have hzero :
      (∑ s : ι, ∑ k : ι,
        S s k * r k * (1 + Real.log (r s) + Real.log (u k) - Real.log (r k) - Real.log (u s))) =
      0 := by
    have hsplit : ∀ s k : ι,
        S s k * r k * (1 + Real.log (r s) + Real.log (u k) - Real.log (r k) - Real.log (u s)) =
          (S s k * r k) * (1 + Real.log (r s) - Real.log (u s)) +
            S s k * (r k * (Real.log (u k) - Real.log (r k))) := fun s k ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ s : ι, ∑ k : ι, (S s k * r k) * (1 + Real.log (r s) - Real.log (u s))) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [← Finset.sum_mul]
      have hs : (∑ k : ι, S s k * r k) = 0 := congrFun hr_stat s
      rw [hs, zero_mul]
    have h2 : (∑ s : ι, ∑ k : ι, S s k * (r k * (Real.log (u k) - Real.log (r k)))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.sum_mul]
      have hk : (∑ s : ι, S s k) = 0 := hS.row_sum k
      rw [hk, zero_mul]
    rw [h1, h2, add_zero]
  exact hzero ▸ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun k _ ↦ hterm s k

private lemma lowerBound_le_of_pos_perturbed_eigenvector [Fintype ι] [DecidableEq ι]
    {v : Fin m → ι → (Fin m → ℝ) → ℝ} {S : (Fin m → ℝ) → Matrix ι ι ℝ}
    {x p : Fin m → ℝ} {r u : ι → ℝ} {δ μ : ℝ}
    (hS : (S x).transpose.IsMarkovGenerator) (hr_pos : ∀ s, 0 < r s)
    (hr_sum : ∑ s : ι, r s = 1) (hr_stat : S x *ᵥ r = 0)
    (hδ : 0 < δ) (hu_pos : ∀ s, 0 < u s)
    (heig : (pencilMatrix v S x p + δ • Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ u = μ • u) :
    (∑ i : Fin m, p i ^ 2) + (∑ i : Fin m, deterministicDrift v r x i * p i) ≤ μ := by
  have hrow : ∀ s : ι,
      r s * ((∑ i : Fin m, p i ^ 2) + ∑ i : Fin m, v i s x * p i) +
        (∑ k : ι, S x s k * r s * (u k / u s)) +
        δ * (∑ k : ι, u k) * (r s / u s) = μ * r s := by
    intro s
    have hs := congrFun heig s
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, pencilMatrix_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, Pi.smul_apply,
      add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hs
    have hus : u s ≠ 0 := (hu_pos s).ne'
    have hmul := congrArg (fun z ↦ z * (r s / u s)) hs
    have hlhs :
        ((∑ i : Fin m, p i ^ 2) * u s + (∑ i : Fin m, v i s x * p i) * u s +
            ∑ k : ι, S x s k * u k + ∑ k : ι, δ * u k) * (r s / u s) =
          r s * ((∑ i : Fin m, p i ^ 2) + ∑ i : Fin m, v i s x * p i) +
            (∑ k : ι, S x s k * r s * (u k / u s)) +
            δ * (∑ k : ι, u k) * (r s / u s) := by
      have h1 :
          ((∑ i : Fin m, p i ^ 2) * u s + (∑ i : Fin m, v i s x * p i) * u s) * (r s / u s) =
            r s * ((∑ i : Fin m, p i ^ 2) + ∑ i : Fin m, v i s x * p i) := by
        calc
          ((∑ i : Fin m, p i ^ 2) * u s + (∑ i : Fin m, v i s x * p i) * u s) * (r s / u s)
            = ((∑ i : Fin m, p i ^ 2) + ∑ i : Fin m, v i s x * p i) * (u s * (r s / u s)) := by
                ring
          _ = r s * ((∑ i : Fin m, p i ^ 2) + ∑ i : Fin m, v i s x * p i) := by
                rw [mul_div_cancel₀ _ hus, mul_comm]
      have h2 : (∑ k : ι, S x s k * u k) * (r s / u s) = ∑ k : ι, S x s k * r s * (u k / u s) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hus]
      have h3 : (∑ k : ι, δ * u k) * (r s / u s) = δ * (∑ k : ι, u k) * (r s / u s) := by
        rw [← Finset.mul_sum]
      calc
        ((∑ i : Fin m, p i ^ 2) * u s + (∑ i : Fin m, v i s x * p i) * u s +
            ∑ k : ι, S x s k * u k + ∑ k : ι, δ * u k) * (r s / u s)
          = ((∑ i : Fin m, p i ^ 2) * u s + (∑ i : Fin m, v i s x * p i) * u s) * (r s / u s) +
              (∑ k : ι, S x s k * u k) * (r s / u s) +
              (∑ k : ι, δ * u k) * (r s / u s) := by ring
        _ = r s * ((∑ i : Fin m, p i ^ 2) + ∑ i : Fin m, v i s x * p i) +
              (∑ k : ι, S x s k * r s * (u k / u s)) +
              δ * (∑ k : ι, u k) * (r s / u s) := by rw [h1, h2, h3]
    have hrhs : (μ * u s) * (r s / u s) = μ * r s := by field_simp [hus]
    linarith
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ ↦ hrow s
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hr_sum, mul_one] at hsum
  have hdrift :
      (∑ s : ι, r s * ((∑ i : Fin m, p i ^ 2) + ∑ i : Fin m, v i s x * p i)) =
        (∑ i : Fin m, p i ^ 2) + (∑ i : Fin m, deterministicDrift v r x i * p i) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hr_sum, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [deterministicDrift_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hsw : 0 ≤ ∑ s : ι, ∑ k : ι, S x s k * r s * (u k / u s) :=
    sum_switching_ratio_nonneg hS hr_pos hr_stat hu_pos
  have hpert : 0 ≤ δ * (∑ k : ι, u k) * ∑ s : ι, r s / u s :=
    mul_nonneg (mul_nonneg hδ.le (Finset.sum_nonneg fun k _ ↦ (hu_pos k).le))
      (Finset.sum_nonneg fun s _ ↦ div_nonneg (hr_pos s).le (hu_pos s).le)
  linarith

private lemma switchingHamiltonian_ge_of_pos_stationary [Fintype ι] [DecidableEq ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    {x : Fin m → ℝ} (hS : (S x).transpose.IsMarkovGenerator)
    {r : ι → ℝ} (hr : IsStationaryState (S x) r) (hr_pos : ∀ s, 0 < r s)
    (p : Fin m → ℝ) :
    (∑ i : Fin m, p i ^ 2) + (∑ i : Fin m, deterministicDrift v r x i * p i) ≤
      switchingHamiltonian v S x p := by
  have _ : Nonempty ι := hr.nonempty
  set M : Matrix ι ι ℝ := pencilMatrix v S x p
  set J : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1
  set C : ℝ := (∑ i : Fin m, p i ^ 2) + (∑ i : Fin m, deterministicDrift v r x i * p i)
  let δ : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ))⁻¹
  let A : ℕ → Matrix ι ι ℝ := fun n ↦ M + δ n • J
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
  have hδ_le_one : ∀ n : ℕ, δ n ≤ 1 :=
    fun n ↦ inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hA_bound : ∀ n : ℕ, C ≤ Matrix.spectralBound (A n) := by
    intro n
    have hA_metz : (A n).IsMetzler :=
      (pencilMatrix_isMetzler v S hS p).add
        ((Matrix.IsEntrywiseNonneg.smul (hδ_pos n).le (fun _ _ ↦ zero_le_one)).isMetzler)
    have hA_irr : (A n).IsBlockIrreducible := by
      refine ⟨inferInstance, ?_⟩
      rintro ⟨s, hs_ne, hs_univ, hzero⟩
      have hcompl : (Finset.univ \ s).Nonempty := by
        rw [Finset.sdiff_nonempty]
        exact fun hsub ↦ hs_univ (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
      obtain ⟨i, hi⟩ := hcompl
      rw [Finset.mem_sdiff] at hi
      obtain ⟨j, hj⟩ := hs_ne
      have hij : i ≠ j := fun h ↦ hi.2 (h ▸ hj)
      have hpos : 0 < (A n) i j := by
        have hMij : 0 ≤ M i j := (pencilMatrix_isMetzler v S hS p).offDiag hij
        simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, J]
        linarith [hδ_pos n]
      exact hpos.ne' (hzero i hi.2 j hj)
    obtain ⟨_, _, u, hu_pos, heig, _⟩ :=
      hA_metz.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hA_irr
    exact lowerBound_le_of_pos_perturbed_eigenvector hS hr_pos hr.sum_eq_one
      hr.mulVec_eq_zero (hδ_pos n) hu_pos heig
  choose μ hμ_spec hμ_re using fun n : ℕ ↦ Matrix.exists_mem_spectrum_re_eq_spectralBound (A n)
  set R : ℝ := ∑ s : ι, ∑ k : ι, (|M s k| + 1)
  have hμ_ball : ∀ n : ℕ, μ n ∈ Metric.closedBall (0 : ℂ) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨z, hzne, hz_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp (hμ_spec n)
    obtain ⟨s₀, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s ↦ ‖z s‖) Finset.univ_nonempty
    have hz₀_pos : 0 < ‖z s₀‖ := by
      obtain ⟨s₁, hs₁⟩ := Function.ne_iff.mp hzne
      exact lt_of_lt_of_le (norm_pos_iff.mpr hs₁) (hs₀.2 s₁ (Finset.mem_univ s₁))
    have hnorm_row : ‖μ n‖ * ‖z s₀‖ ≤ (∑ k : ι, ‖(A n) s₀ k‖) * ‖z s₀‖ := by
      rw [← norm_mul, ← smul_eq_mul, ← Pi.smul_apply, ← hz_eig, Matrix.mulVec, dotProduct]
      calc
        ‖∑ k : ι, ((A n) s₀ k : ℂ) * z k‖
          ≤ ∑ k : ι, ‖((A n) s₀ k : ℂ) * z k‖ := norm_sum_le _ _
        _ = ∑ k : ι, ‖(A n) s₀ k‖ * ‖z k‖ :=
              Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, Complex.norm_real]
        _ ≤ ∑ k : ι, ‖(A n) s₀ k‖ * ‖z s₀‖ :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hs₀.2 k (Finset.mem_univ k)) (norm_nonneg _)
        _ = (∑ k : ι, ‖(A n) s₀ k‖) * ‖z s₀‖ := (Finset.sum_mul _ _ _).symm
    refine (le_of_mul_le_mul_right hnorm_row hz₀_pos).trans ?_
    refine (Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
      (Finset.mem_univ s₀)).trans ?_
    refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    rw [Real.norm_eq_abs]
    simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, J]
    calc
      |M s k + δ n| ≤ |M s k| + |δ n| := abs_add_le _ _
      _ = |M s k| + δ n := by rw [abs_of_pos (hδ_pos n)]
      _ ≤ |M s k| + 1 := add_le_add_right (hδ_le_one n) _
  obtain ⟨μ₀, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hμ_ball
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hA_lim : Tendsto (fun k : ℕ ↦ (A (φ k)).map Complex.ofReal) atTop
      (𝓝 (M.map Complex.ofReal)) := by
    have hcont : Continuous (fun B : Matrix ι ι ℝ ↦ B.map Complex.ofReal) :=
      continuous_pi fun s ↦ continuous_pi fun t ↦
        Complex.continuous_ofReal.comp ((continuous_apply t).comp (continuous_apply s))
    refine hcont.continuousAt.tendsto.comp ?_
    refine tendsto_pi_nhds.mpr fun s ↦ tendsto_pi_nhds.mpr fun t ↦ ?_
    simpa [A, J] using tendsto_const_nhds.add (hδ_lim.comp hφ_mono.tendsto_atTop)
  have hdet_lim : Tendsto
      (fun k : ℕ ↦ (Matrix.scalar ι (μ (φ k)) - (A (φ k)).map Complex.ofReal).det)
      atTop (𝓝 (Matrix.scalar ι μ₀ - M.map Complex.ofReal).det) := by
    refine (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp (Tendsto.sub ?_ hA_lim)
    have hcont_sc : Continuous (fun z : ℂ ↦ Matrix.scalar ι z) := by
      refine continuous_pi fun s ↦ continuous_pi fun t ↦ ?_
      change Continuous (fun z : ℂ ↦ if s = t then z else 0)
      by_cases hst : s = t
      · simp only [hst, ↓reduceIte]; exact continuous_id
      · simp only [hst, ↓reduceIte]; exact continuous_const
    exact hcont_sc.continuousAt.tendsto.comp hφ_lim
  have hdet_zero : ∀ k : ℕ, (Matrix.scalar ι (μ (φ k)) - (A (φ k)).map Complex.ofReal).det = 0 :=
    fun k ↦ by
      rw [← Matrix.eval_charpoly]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp (hμ_spec (φ k))
  have hμ₀_spec : μ₀ ∈ spectrum ℂ (M.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
    exact tendsto_nhds_unique hdet_lim (tendsto_const_nhds.congr fun k ↦ (hdet_zero k).symm)
  have hC_le_re : C ≤ μ₀.re :=
    ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hφ_lim) fun k ↦ by
      dsimp
      rw [hμ_re (φ k)]
      exact hA_bound (φ k)
  rw [switchingHamiltonian_def]
  exact hC_le_re.trans (Matrix.re_le_spectralBound hμ₀_spec)

/-- **Variational Convexity Lower Bound on the Switching Hamiltonian** (Appendix B.3):
For every CTMC rate matrix `S(x)` and stationary distribution `r` of `S(x)`, the Hamiltonian
satisfies `∑ᵢ pᵢ² + ∑ᵢ (F_det(x))ᵢ pᵢ ≤ H(x, p)` for all momenta `p : Fin m → ℝ`. -/
theorem switchingHamiltonian_ge_normSq_add_dotProduct [Fintype ι] [DecidableEq ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    {x : Fin m → ℝ} (hS : (S x).transpose.IsMarkovGenerator)
    {r : ι → ℝ} (hr : IsStationaryState (S x) r) (p : Fin m → ℝ) :
    (∑ i : Fin m, p i ^ 2) + (∑ i : Fin m, deterministicDrift v r x i * p i) ≤
      switchingHamiltonian v S x p := by
  let supp : Finset ι := Finset.univ.filter fun s ↦ 0 < r s
  have hr_zero : ∀ {s : ι}, s ∉ supp → r s = 0 := by
    intro s hs
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
    exact le_antisymm hs (hr.nonneg s)
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum := hr.sum_eq_one
    have h0 : ∑ s : ι, r s = 0 := Finset.sum_eq_zero fun s _ ↦ hr_zero (by simp [hemp])
    linarith
  have hdecouple : ∀ {s k : ι}, s ∉ supp → k ∈ supp → S x s k = 0 := by
    intro s k hs hk
    have hrs : r s = 0 := hr_zero hs
    have hrk : 0 < r k := (Finset.mem_filter.mp hk).2
    have hsk : k ≠ s := fun h ↦ hs (h ▸ hk)
    have hstat_s : (∑ j : ι, S x s j * r j) = 0 := congrFun hr.mulVec_eq_zero s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hrs, mul_zero, zero_add] at hstat_s
    have hnonneg : ∀ j ∈ Finset.univ.erase s, 0 ≤ S x s j * r j :=
      fun j hj ↦ mul_nonneg (hS.offDiag (Finset.ne_of_mem_erase hj)) (hr.nonneg j)
    have hprod0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hstat_s k
      (Finset.mem_erase.mpr ⟨hsk, Finset.mem_univ k⟩)
    exact (mul_eq_zero.mp hprod0).resolve_right hrk.ne'
  let κ := {s : ι // s ∈ supp}
  obtain ⟨s₀, hs₀⟩ := hsupp_ne
  have _ : Nonempty κ := ⟨⟨s₀, hs₀⟩⟩
  let v₀ : Fin m → κ → (Fin m → ℝ) → ℝ := fun i s y ↦ v i s.1 y
  let S₀ : (Fin m → ℝ) → Matrix κ κ ℝ := fun y ↦ (S y).submatrix Subtype.val Subtype.val
  let r₀ : κ → ℝ := fun s ↦ r s.1
  have hsum_supp : ∀ (f : ι → ℝ), (∀ s ∉ supp, f s = 0) → (∑ s : κ, f s.1) = ∑ s : ι, f s := by
    intro f hf
    have hsub : (∑ s : κ, f s.1) = ∑ s ∈ supp, f s :=
      (Finset.sum_subtype supp (fun _ ↦ Iff.rfl) f).symm
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ supp) f).symm
    have hfilt : Finset.univ.filter (· ∈ supp) = supp := by ext s; simp
    have hout : (∑ s ∈ Finset.univ.filter (fun s ↦ s ∉ supp), f s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ hf s (Finset.mem_filter.mp hs).2
    rw [hsub, hsplit, hfilt, hout, add_zero]
  have hS₀ : (S₀ x).transpose.IsMarkovGenerator := by
    refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦
      hS.offDiag (fun h ↦ hij (Subtype.ext h)), fun k ↦ ?_⟩
    simpa [S₀] using
      (hsum_supp (fun s ↦ S x s k.1) (fun s hs ↦ hdecouple hs k.2)).trans (hS.row_sum k.1)
  have hr₀ : IsStationaryState (S₀ x) r₀ := by
    refine ⟨fun s ↦ hr.nonneg s.1,
      (hsum_supp r (fun s hs ↦ hr_zero hs)).trans hr.sum_eq_one, ?_⟩
    ext s
    have hsub := hsum_supp (fun k ↦ S x s.1 k * r k) (fun k hk ↦ by rw [hr_zero hk, mul_zero])
    simpa [S₀, r₀, Matrix.mulVec, dotProduct] using hsub.trans (congrFun hr.mulVec_eq_zero s.1)
  have hdrift_eq : deterministicDrift v₀ r₀ x = deterministicDrift v r x := by
    ext i; exact hsum_supp (fun s ↦ v i s x * r s) (fun s hs ↦ by rw [hr_zero hs, mul_zero])
  have hsub_bound := switchingHamiltonian_ge_of_pos_stationary v₀ S₀ hS₀ hr₀
    (fun s ↦ (Finset.mem_filter.mp s.2).2) p
  rw [hdrift_eq] at hsub_bound
  refine hsub_bound.trans ?_
  rw [switchingHamiltonian_def, switchingHamiltonian_def]
  obtain ⟨μ, hμ_spec, hμ_re⟩ :=
    Matrix.exists_mem_spectrum_re_eq_spectralBound (pencilMatrix v₀ S₀ x p)
  rw [← hμ_re]
  refine Matrix.re_le_spectralBound ?_
  obtain ⟨z₀, hz₀_ne, hz₀_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
  let z : ι → ℂ := fun s ↦ if hs : s ∈ supp then z₀ ⟨s, hs⟩ else 0
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨z, fun hz0 ↦ hz₀_ne (funext fun s ↦ by simpa [z, s.2] using congrFun hz0 s.1), ?_⟩
  ext s
  by_cases hs : s ∈ supp
  · have hs₀ := congrFun hz₀_eig ⟨s, hs⟩
    have hlhs : ((pencilMatrix v S x p).map Complex.ofReal *ᵥ z) s =
        ((pencilMatrix v₀ S₀ x p).map Complex.ofReal *ᵥ z₀) ⟨s, hs⟩ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ supp)]
      have hout :
          (∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ supp),
            (pencilMatrix v S x p s k : ℂ) * z k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [z, (Finset.mem_filter.mp hk).2]
      have hfilt : Finset.univ.filter (· ∈ supp) = supp := by ext k; simp
      have hin :
          (∑ k : κ, (pencilMatrix v₀ S₀ x p ⟨s, hs⟩ k : ℂ) * z₀ k) =
            ∑ k ∈ supp, (pencilMatrix v S x p s k : ℂ) * z k := by
        have hsub_sum :
            (∑ k ∈ supp, (pencilMatrix v S x p s k : ℂ) * z k) =
              ∑ k : κ, (pencilMatrix v S x p s k.1 : ℂ) * z k.1 :=
          Finset.sum_subtype supp (fun _ ↦ Iff.rfl)
            (fun k ↦ (pencilMatrix v S x p s k : ℂ) * z k)
        rw [hsub_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hment : pencilMatrix v₀ S₀ x p ⟨s, hs⟩ k = pencilMatrix v S x p s k.1 := by
          simp only [pencilMatrix_apply, v₀, S₀, Matrix.submatrix_apply]
          rcases eq_or_ne (⟨s, hs⟩ : κ) k with rfl | h1
          · simp only [↓reduceIte]
          · have h2 : s ≠ k.1 := fun h ↦ h1 (Subtype.ext h)
            simp only [h1, h2, ↓reduceIte]
        rw [hment]
        simp [z, k.2]
      rw [hfilt, hout, add_zero, hin]
    rw [hlhs, hs₀]; simp [z, hs]
  · have hlhs : ((pencilMatrix v S x p).map Complex.ofReal *ᵥ z) s = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ supp
      · have hsk : s ≠ k := fun h ↦ hs (h ▸ hk)
        simp only [pencilMatrix_apply, hsk, ↓reduceIte, zero_add, hdecouple hs hk,
          Complex.ofReal_zero, zero_mul]
      · simp [z, hk]
    simp [hlhs, z, hs]

/-- **Main Theorem on Deterministic Fixed Points** (Section II.B & Appendix B.3):
At any fixed point `x^d` of the deterministic dynamics (`IsDeterministicFixedPoint v S x^d r^d`),
`H(x^d, 0) = 0`, `∑ᵢ pᵢ² ≤ H(x^d, p)` for all `p`, `p = 0` is the unique global minimizer of
`H(x^d, ·)`, and `H(x^d, p) = 0 ↔ p = 0`. -/
theorem switchingHamiltonian_eq_zero_iff_of_isDeterministicFixedPoint [Fintype ι] [DecidableEq ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    {x : Fin m → ℝ} {r_stat : ι → ℝ}
    (hS : (S x).transpose.IsMarkovGenerator)
    (hfp : IsDeterministicFixedPoint v S x r_stat) :
    switchingHamiltonian v S x 0 = 0 ∧
      (∀ p : Fin m → ℝ, ∑ i : Fin m, p i ^ 2 ≤ switchingHamiltonian v S x p) ∧
      (∀ p : Fin m → ℝ, switchingHamiltonian v S x p = 0 ↔ p = 0) ∧
      (∀ p : Fin m → ℝ, (∀ q : Fin m → ℝ,
        switchingHamiltonian v S x p ≤ switchingHamiltonian v S x q) ↔ p = 0) := by
  have _ : Nonempty ι := hfp.1.nonempty
  have hzero : switchingHamiltonian v S x 0 = 0 := switchingHamiltonian_zero v S hS
  have hquad : ∀ p : Fin m → ℝ, ∑ i : Fin m, p i ^ 2 ≤ switchingHamiltonian v S x p := by
    intro p
    have hlb := switchingHamiltonian_ge_normSq_add_dotProduct v S hS hfp.1 p
    have hdrift : ∀ i : Fin m, deterministicDrift v r_stat x i = 0 :=
      (isDeterministicFixedPoint_iff_forall.mp hfp).2
    simp only [hdrift, zero_mul, Finset.sum_const_zero, add_zero] at hlb
    exact hlb
  have hiff0 : ∀ p : Fin m → ℝ, switchingHamiltonian v S x p = 0 ↔ p = 0 := by
    intro p
    refine ⟨fun hp0 ↦ ?_, fun hp0 ↦ hp0 ▸ hzero⟩
    have hsum_eq : ∑ i : Fin m, p i ^ 2 = 0 :=
      le_antisymm (hp0 ▸ hquad p) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (p i))
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ p j ^ 2 := fun j _ ↦ sq_nonneg (p j)
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq i (Finset.mem_univ i))
  refine ⟨hzero, hquad, hiff0, fun p ↦ ⟨fun hmin ↦ ?_, fun hp0 ↦ ?_⟩⟩
  · have hle0 : switchingHamiltonian v S x p ≤ 0 := hzero ▸ hmin 0
    have hge0 : 0 ≤ switchingHamiltonian v S x p :=
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (p i)).trans (hquad p)
    exact (hiff0 p).mp (le_antisymm hle0 hge0)
  · intro q; rw [hp0, hzero]; exact (Finset.sum_nonneg fun i _ ↦ sq_nonneg (q i)).trans (hquad q)

end HamiltonianLowerBound

/-! ### 3. First-Order Eigenvalue Sensitivity at Zero Momentum -/

section EigenvalueSensitivity

variable {m : ℕ} {ι : Type*}

/-- Partial derivative of the WKB matrix pencil `p ↦ M(x, p)` with respect to `p_i` is
`2 p_i I + diag_s(v_i^s(x))` (Appendix B.2 & Appendix B.3). -/
theorem pencilMatrix_coord_hasDerivAt [DecidableEq ι] (v : Fin m → ι → (Fin m → ℝ) → ℝ)
    (S : (Fin m → ℝ) → Matrix ι ι ℝ) (x p : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ pencilMatrix v S x (Function.update p i t))
      ((2 * p i) • (1 : Matrix ι ι ℝ) + Matrix.diagonal (fun s ↦ v i s x)) (p i) := by
  have hentry : ∀ (s k : ι),
      HasDerivAt (fun t : ℝ ↦ pencilMatrix v S x (Function.update p i t) s k)
        (((2 * p i) • (1 : Matrix ι ι ℝ) + Matrix.diagonal (fun s ↦ v i s x)) s k) (p i) := by
    intro s k
    by_cases hsk : s = k
    · subst hsk
      have hsum_p2 : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin m, Function.update p i t j ^ 2)
          (2 * p i) (p i) := by
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
            HasDerivAt (fun t : ℝ ↦ Function.update p i t j ^ 2)
              (if j = i then 2 * p i else 0) (p i) := by
          intro j _
          by_cases hji : j = i
          · subst hji
            simpa using HasDerivAt.fun_pow (hasDerivAt_id (p j)) 2
          · simp [hji, hasDerivAt_const]
        simpa using HasDerivAt.fun_sum hterm
      have hsum_v : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin m, v j s x * Function.update p i t j)
          (v i s x) (p i) := by
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
            HasDerivAt (fun t : ℝ ↦ v j s x * Function.update p i t j)
              (if j = i then v i s x else 0) (p i) := by
          intro j _
          by_cases hji : j = i
          · subst hji
            simpa using HasDerivAt.const_mul (v j s x) (hasDerivAt_id (p j))
          · simp [hji, hasDerivAt_const]
        simpa using HasDerivAt.fun_sum hterm
      simpa [pencilMatrix_apply, Matrix.one_apply, Matrix.diagonal_apply] using
        (hsum_p2.add hsum_v).add_const (S x s s)
    · simpa [pencilMatrix_apply, hsk, Matrix.one_apply, Matrix.diagonal_apply] using
        hasDerivAt_const (p i) (S x s k)
  change HasDerivAt (fun t : ℝ ↦ fun s k ↦ pencilMatrix v S x (Function.update p i t) s k)
    (fun s k ↦ ((2 * p i) • (1 : Matrix ι ι ℝ) + Matrix.diagonal (fun s ↦ v i s x)) s k) (p i)
  refine HasFDerivAt.of_isLittleOTVS ?_
  rw [Asymptotics.isLittleOTVS_pi]
  intro s
  rw [Asymptotics.isLittleOTVS_pi]
  intro k
  have hlt := (hentry s k).hasFDerivAt.isLittleOTVS
  simpa only [ContinuousLinearMap.toSpanSingleton_apply] using hlt.congr
    (fun x' ↦ by simp only [Function.update_eq_self, ContinuousLinearMap.toSpanSingleton_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (fun _ ↦ rfl)

/-- At `p = 0`, the partial derivative of `p ↦ M(x, p)` with respect to `p_i` reduces to
`diag_s(v_i^s(x))` (Appendix B.3). -/
theorem pencilMatrix_coord_hasDerivAt_zero [DecidableEq ι] (v : Fin m → ι → (Fin m → ℝ) → ℝ)
    (S : (Fin m → ℝ) → Matrix ι ι ℝ) (x : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ pencilMatrix v S x (Function.update 0 i t))
      (Matrix.diagonal (fun s ↦ v i s x)) 0 := by
  simpa using pencilMatrix_coord_hasDerivAt v S x 0 i

/-- Magnus first-order eigenvalue perturbation formula `(v₀ ⬝ᵥ (dM *ᵥ u₀)) / (v₀ ⬝ᵥ u₀)` for a
simple eigenvalue with left eigenvector `v₀` and right eigenvector `u₀` (Appendix B.2, Eq. (B5)). -/
noncomputable def magnusFirstOrderEigDeriv [Fintype ι] (v₀ u₀ : ι → ℝ) (dM : Matrix ι ι ℝ) : ℝ :=
  (v₀ ⬝ᵥ (dM *ᵥ u₀)) / (v₀ ⬝ᵥ u₀)

/-- Definitional expansion of `magnusFirstOrderEigDeriv`. -/
theorem magnusFirstOrderEigDeriv_def [Fintype ι] (v₀ u₀ : ι → ℝ) (dM : Matrix ι ι ℝ) :
    magnusFirstOrderEigDeriv v₀ u₀ dM = (v₀ ⬝ᵥ (dM *ᵥ u₀)) / (v₀ ⬝ᵥ u₀) := rfl

/-- Evaluation of `magnusFirstOrderEigDeriv`. -/
@[simp]
theorem magnusFirstOrderEigDeriv_apply [Fintype ι] (v₀ u₀ : ι → ℝ) (dM : Matrix ι ι ℝ) :
    magnusFirstOrderEigDeriv v₀ u₀ dM = (v₀ ⬝ᵥ (dM *ᵥ u₀)) / (v₀ ⬝ᵥ u₀) := rfl

/-- Evaluating Magnus's first-order derivative formula at `p = 0` with left eigenvector `1` and
right stationary eigenvector `r` of `S(x)` yields `deterministicDrift v r x i`
(Appendix B.2 Eq. (B5) & Appendix B.3). -/
theorem magnusFirstOrderEigDeriv_pencilMatrix_zero_eq_deterministicDrift
    [Fintype ι] [DecidableEq ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) {S : (Fin m → ℝ) → Matrix ι ι ℝ}
    {x : Fin m → ℝ} {r : ι → ℝ} (hr : IsStationaryState (S x) r) (i : Fin m) :
    magnusFirstOrderEigDeriv (fun _ : ι ↦ (1 : ℝ)) r (Matrix.diagonal (fun s ↦ v i s x)) =
      deterministicDrift v r x i := by
  have hnum :
      ((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal (fun s ↦ v i s x) *ᵥ r)) =
        deterministicDrift v r x i := by
    simp [dotProduct, Matrix.mulVec_diagonal, deterministicDrift_apply]
  have hden : ((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ r) = 1 := by
    simpa [dotProduct] using hr.sum_eq_one
  rw [magnusFirstOrderEigDeriv_apply, hnum, hden, div_one]

/-- At any deterministic fixed point `x^d`, the first-order Magnus derivative of `H(x^d, p)` at
`p = 0` vanishes for every coordinate `i` (Appendix B.3). -/
theorem magnusFirstOrderEigDeriv_pencilMatrix_zero_eq_zero_of_isDeterministicFixedPoint
    [Fintype ι] [DecidableEq ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) {S : (Fin m → ℝ) → Matrix ι ι ℝ}
    {x : Fin m → ℝ} {r : ι → ℝ} (hfp : IsDeterministicFixedPoint v S x r) (i : Fin m) :
    magnusFirstOrderEigDeriv (fun _ : ι ↦ (1 : ℝ)) r (Matrix.diagonal (fun s ↦ v i s x)) = 0 := by
  rw [magnusFirstOrderEigDeriv_pencilMatrix_zero_eq_deterministicDrift v hfp.1 i]
  exact (isDeterministicFixedPoint_iff_forall.mp hfp).2 i

/-- Whenever `t ↦ H(x, Function.update 0 i t)` is differentiable at `0`, its derivative equals
`deterministicDrift v r x i` unconditionally from the variational lower bound. -/
theorem hasDerivAt_switchingHamiltonian_zero_eq_deterministicDrift
    [Fintype ι] [DecidableEq ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    {x : Fin m → ℝ} (hS : (S x).transpose.IsMarkovGenerator)
    {r : ι → ℝ} (hr : IsStationaryState (S x) r) (i : Fin m)
    {d : ℝ} (hd : HasDerivAt (fun t : ℝ ↦ switchingHamiltonian v S x (Function.update 0 i t)) d 0) :
    d = deterministicDrift v r x i := by
  have _ : Nonempty ι := hr.nonempty
  let g : ℝ → ℝ := fun t ↦
    switchingHamiltonian v S x (Function.update 0 i t) - deterministicDrift v r x i * t
  have hg_min : IsLocalMin g 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hlb := switchingHamiltonian_ge_normSq_add_dotProduct v S hS hr (Function.update 0 i t)
    have hup0 : Function.update (0 : Fin m → ℝ) i 0 = 0 := by
      ext j; by_cases hji : j = i <;> simp [hji]
    have hzero : g 0 = 0 := by
      change switchingHamiltonian v S x (Function.update 0 i 0) - deterministicDrift v r x i * 0 = 0
      rw [hup0, switchingHamiltonian_zero v S hS, mul_zero, sub_zero]
    have hsum1 : (∑ j : Fin m, Function.update (0 : Fin m → ℝ) i t j ^ 2) = t ^ 2 := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    have hsum2 :
        (∑ j : Fin m, deterministicDrift v r x j * Function.update (0 : Fin m → ℝ) i t j) =
          deterministicDrift v r x i * t := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    rw [hsum1, hsum2] at hlb
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hgt : t ^ 2 ≤ g t := by
      change t ^ 2 ≤
        switchingHamiltonian v S x (Function.update 0 i t) - deterministicDrift v r x i * t
      linarith
    linarith
  have hgd : HasDerivAt g (d - deterministicDrift v r x i) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ deterministicDrift v r x i * t)
        (deterministicDrift v r x i) 0 := by
      simpa using HasDerivAt.const_mul (deterministicDrift v r x i) (hasDerivAt_id (0 : ℝ))
    exact hd.sub hlin
  exact sub_eq_zero.mp (hg_min.hasDerivAt_eq_zero hgd)

end EigenvalueSensitivity

/-! ### 4. Quasipotential Implicit Solver Geometry (Appendix C.1) -/

section ImplicitSolverGeometry

variable {m : ℕ}

/-- Orthogonal projection of `dφ` onto the hyperplane orthogonal to `H_p`,
`proj_{⊥ H_p}(dφ) = dφ - ((dφ · H_p) / ‖H_p‖²) H_p` (Appendix C.1). -/
noncomputable def perpProj (H_p dφ : Fin m → ℝ) : Fin m → ℝ :=
  dφ - ((∑ i : Fin m, dφ i * H_p i) / (∑ i : Fin m, H_p i ^ 2)) • H_p

/-- Definitional expansion of `perpProj`. -/
theorem perpProj_def (H_p dφ : Fin m → ℝ) :
    perpProj H_p dφ = dφ - ((∑ i : Fin m, dφ i * H_p i) / (∑ i : Fin m, H_p i ^ 2)) • H_p := rfl

/-- Component evaluation of `perpProj`. -/
@[simp]
theorem perpProj_apply (H_p dφ : Fin m → ℝ) (i : Fin m) :
    perpProj H_p dφ i =
      dφ i - ((∑ j : Fin m, dφ j * H_p j) / (∑ j : Fin m, H_p j ^ 2)) * H_p i := rfl

/-- `perpProj H_p dφ` is orthogonal to `H_p` whenever `∑ i, H_p i ^ 2 ≠ 0`. -/
theorem perpProj_dot_self_eq_zero {H_p : Fin m → ℝ} (hH : ∑ i : Fin m, H_p i ^ 2 ≠ 0)
    (dφ : Fin m → ℝ) :
    ∑ i : Fin m, H_p i * perpProj H_p dφ i = 0 := by
  set c : ℝ := (∑ j : Fin m, dφ j * H_p j) / (∑ j : Fin m, H_p j ^ 2)
  have hc : c * (∑ i : Fin m, H_p i ^ 2) = ∑ i : Fin m, H_p i * dφ i := by
    rw [div_mul_cancel₀ _ hH]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  calc
    ∑ i : Fin m, H_p i * perpProj H_p dφ i
      = ∑ i : Fin m, (H_p i * dφ i - c * H_p i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [perpProj_apply, c]; ring
    _ = (∑ i : Fin m, H_p i * dφ i) - c * (∑ i : Fin m, H_p i ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 0 := sub_eq_zero.mpr hc.symm

/-- Inner product of `dφ` with `perpProj H_p dφ` equals `‖perpProj H_p dφ‖²` when `H_p ≠ 0`. -/
theorem dot_perpProj_eq_normSq {H_p : Fin m → ℝ} (hH : ∑ i : Fin m, H_p i ^ 2 ≠ 0)
    (dφ : Fin m → ℝ) :
    ∑ i : Fin m, dφ i * perpProj H_p dφ i = ∑ i : Fin m, perpProj H_p dφ i ^ 2 := by
  set c : ℝ := (∑ j : Fin m, dφ j * H_p j) / (∑ j : Fin m, H_p j ^ 2)
  have horth : c * ∑ i : Fin m, H_p i * perpProj H_p dφ i = 0 := by
    rw [perpProj_dot_self_eq_zero hH dφ, mul_zero]
  calc
    ∑ i : Fin m, dφ i * perpProj H_p dφ i
      = ∑ i : Fin m, (perpProj H_p dφ i ^ 2 + c * (H_p i * perpProj H_p dφ i)) :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [perpProj_apply, c]; ring
    _ = (∑ i : Fin m, perpProj H_p dφ i ^ 2) +
          c * ∑ i : Fin m, H_p i * perpProj H_p dφ i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i : Fin m, perpProj H_p dφ i ^ 2 := by rw [horth, add_zero]

/-- Orthogonal-projection fallback predictor step `p_n^* = p_n + κ proj_{⊥ H_p}(dφ/ds)`
(Appendix C.1). -/
noncomputable def projectedFallbackStep (H_p dφ p : Fin m → ℝ) (κ : ℝ) : Fin m → ℝ :=
  p + κ • perpProj H_p dφ

/-- Definitional expansion of `projectedFallbackStep`. -/
theorem projectedFallbackStep_def (H_p dφ p : Fin m → ℝ) (κ : ℝ) :
    projectedFallbackStep H_p dφ p κ = p + κ • perpProj H_p dφ := rfl

/-- Component evaluation of `projectedFallbackStep`. -/
@[simp]
theorem projectedFallbackStep_apply (H_p dφ p : Fin m → ℝ) (κ : ℝ) (i : Fin m) :
    projectedFallbackStep H_p dφ p κ i = p i + κ * perpProj H_p dφ i := rfl

/-- Tangent orthogonality of the fallback predictor displacement `p_n^* - p_n` to `H_p`
(Appendix C.1). -/
theorem projectedFallbackStep_orth {H_p : Fin m → ℝ} (hH : ∑ i : Fin m, H_p i ^ 2 ≠ 0)
    (dφ p : Fin m → ℝ) (κ : ℝ) :
    ∑ i : Fin m, H_p i * (projectedFallbackStep H_p dφ p κ i - p i) = 0 := by
  calc
    ∑ i : Fin m, H_p i * (projectedFallbackStep H_p dφ p κ i - p i)
      = κ * ∑ i : Fin m, H_p i * perpProj H_p dφ i := by
          simp only [projectedFallbackStep_apply, add_sub_cancel_left, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [perpProj_dot_self_eq_zero hH dφ, mul_zero]

/-- Guaranteed ascent of the objective `p · dφ` along the fallback predictor step for `κ ≥ 0`
(Appendix C.1). -/
theorem projectedFallbackStep_ascent {H_p : Fin m → ℝ} (hH : ∑ i : Fin m, H_p i ^ 2 ≠ 0)
    (dφ p : Fin m → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    (∑ i : Fin m, dφ i * (projectedFallbackStep H_p dφ p κ i - p i) =
        κ * ∑ i : Fin m, perpProj H_p dφ i ^ 2) ∧
      0 ≤ ∑ i : Fin m, dφ i * (projectedFallbackStep H_p dφ p κ i - p i) := by
  have heq :
      ∑ i : Fin m, dφ i * (projectedFallbackStep H_p dφ p κ i - p i) =
        κ * ∑ i : Fin m, perpProj H_p dφ i ^ 2 := by
    calc
      ∑ i : Fin m, dφ i * (projectedFallbackStep H_p dφ p κ i - p i)
        = κ * ∑ i : Fin m, dφ i * perpProj H_p dφ i := by
            simp only [projectedFallbackStep_apply, add_sub_cancel_left, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = κ * ∑ i : Fin m, perpProj H_p dφ i ^ 2 := by rw [dot_perpProj_eq_normSq hH dφ]
  exact ⟨heq, heq ▸ mul_nonneg hκ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)⟩

/-- Newton-Lagrange momentum update `p_{n+1} = p_n + H_{pp}⁻¹ (λ_n dφ/ds - H_p)`
(Appendix C.1, Eq. (C1)). -/
noncomputable def newtonLagrangeStep (H_pp : Matrix (Fin m) (Fin m) ℝ)
    (H_p dφ p : Fin m → ℝ) (lam : ℝ) : Fin m → ℝ :=
  p + H_pp⁻¹ *ᵥ (lam • dφ - H_p)

/-- Definitional expansion of `newtonLagrangeStep`. -/
theorem newtonLagrangeStep_def (H_pp : Matrix (Fin m) (Fin m) ℝ)
    (H_p dφ p : Fin m → ℝ) (lam : ℝ) :
    newtonLagrangeStep H_pp H_p dφ p lam = p + H_pp⁻¹ *ᵥ (lam • dφ - H_p) := rfl

/-- Lagrange multiplier `λ_n = √((H_p · H_{pp}⁻¹ H_p - 2 H) / (dφ · H_{pp}⁻¹ dφ))`
(Appendix C.1, Eq. (C2)). -/
noncomputable def newtonLagrangeMultiplier (H : ℝ) (H_p dφ : Fin m → ℝ)
    (H_pp : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.sqrt (((H_p ⬝ᵥ (H_pp⁻¹ *ᵥ H_p)) - 2 * H) / (dφ ⬝ᵥ (H_pp⁻¹ *ᵥ dφ)))

/-- Definitional expansion of `newtonLagrangeMultiplier`. -/
theorem newtonLagrangeMultiplier_def (H : ℝ) (H_p dφ : Fin m → ℝ)
    (H_pp : Matrix (Fin m) (Fin m) ℝ) :
    newtonLagrangeMultiplier H H_p dφ H_pp =
      Real.sqrt (((H_p ⬝ᵥ (H_pp⁻¹ *ᵥ H_p)) - 2 * H) / (dφ ⬝ᵥ (H_pp⁻¹ *ᵥ dφ))) := rfl

/-- Linearized KKT stationarity equation `H_p + H_{pp} (p_{n+1} - p_n) = λ_n dφ/ds` satisfied by
`newtonLagrangeStep` when `H_{pp}` is nonsingular (Appendix C.1, Eq. (C1)). -/
theorem newtonLagrangeStep_stationarity {H_pp : Matrix (Fin m) (Fin m) ℝ}
    (hdet : IsUnit H_pp.det) (H_p dφ p : Fin m → ℝ) (lam : ℝ) :
    H_p + H_pp *ᵥ (newtonLagrangeStep H_pp H_p dφ p lam - p) = lam • dφ := by
  have hsub : newtonLagrangeStep H_pp H_p dφ p lam - p = H_pp⁻¹ *ᵥ (lam • dφ - H_p) :=
    add_sub_cancel_left p _
  rw [hsub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H_pp hdet, Matrix.one_mulVec]
  exact add_sub_cancel H_p (lam • dφ)

/-- Fixed points of `newtonLagrangeStep` for nonsingular `H_{pp}` are precisely points satisfying
the collinearity condition `H_p = λ dφ/ds` (Section II.B Eq. (14) & Appendix C.1 Eq. (C1)). -/
theorem newtonLagrangeStep_eq_self_iff {H_pp : Matrix (Fin m) (Fin m) ℝ}
    (hdet : IsUnit H_pp.det) (H_p dφ p : Fin m → ℝ) (lam : ℝ) :
    newtonLagrangeStep H_pp H_p dφ p lam = p ↔ H_p = lam • dφ := by
  refine ⟨fun hfix ↦ ?_, fun hcol ↦ ?_⟩
  · have hstat := newtonLagrangeStep_stationarity hdet H_p dφ p lam
    rw [hfix, sub_self, Matrix.mulVec_zero, add_zero] at hstat
    exact hstat
  · rw [newtonLagrangeStep_def, hcol, sub_self, Matrix.mulVec_zero, add_zero]

/-- With `λ_n = newtonLagrangeMultiplier H H_p dφ H_pp` and symmetric nonsingular `H_{pp}`, the
Newton-Lagrange step `Δp = p_{n+1} - p_n` satisfies the quadratic constraint equation
`H + H_p · Δp + (1/2) Δp · (H_{pp} Δp) = 0` (Appendix C.1, Eqs. (C1)-(C2)). -/
theorem newtonLagrangeStep_quadApprox_eq_zero {H : ℝ} {H_p dφ p : Fin m → ℝ}
    {H_pp : Matrix (Fin m) (Fin m) ℝ} (hdet : IsUnit H_pp.det) (hsymm : H_pp.IsSymm)
    (hden : 0 < dφ ⬝ᵥ (H_pp⁻¹ *ᵥ dφ))
    (hnum : 0 ≤ (H_p ⬝ᵥ (H_pp⁻¹ *ᵥ H_p)) - 2 * H) :
    let lam := newtonLagrangeMultiplier H H_p dφ H_pp
    let dp := newtonLagrangeStep H_pp H_p dφ p lam - p
    H + (H_p ⬝ᵥ dp) + (1 / 2 : ℝ) * (dp ⬝ᵥ (H_pp *ᵥ dp)) = 0 := by
  intro lam dp
  have hdp : dp = H_pp⁻¹ *ᵥ (lam • dφ - H_p) := add_sub_cancel_left p _
  have hHpp_dp : H_pp *ᵥ dp = lam • dφ - H_p := by
    rw [hdp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H_pp hdet, Matrix.one_mulVec]
  have hinv_symm : H_pp⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]
  have hcross : dφ ⬝ᵥ (H_pp⁻¹ *ᵥ H_p) = H_p ⬝ᵥ (H_pp⁻¹ *ᵥ dφ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_symm.eq, dotProduct_comm]
  have hlin : H_p ⬝ᵥ dp =
      lam * (H_p ⬝ᵥ (H_pp⁻¹ *ᵥ dφ)) - (H_p ⬝ᵥ (H_pp⁻¹ *ᵥ H_p)) := by
    rw [hdp, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hquad : dp ⬝ᵥ (H_pp *ᵥ dp) =
      lam ^ 2 * (dφ ⬝ᵥ (H_pp⁻¹ *ᵥ dφ)) - 2 * lam * (H_p ⬝ᵥ (H_pp⁻¹ *ᵥ dφ)) +
        (H_p ⬝ᵥ (H_pp⁻¹ *ᵥ H_p)) := by
    rw [hHpp_dp, hdp, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
      dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [dotProduct_comm (H_pp⁻¹ *ᵥ dφ) dφ, dotProduct_comm (H_pp⁻¹ *ᵥ dφ) H_p,
      dotProduct_comm (H_pp⁻¹ *ᵥ H_p) dφ, dotProduct_comm (H_pp⁻¹ *ᵥ H_p) H_p, hcross]
    ring
  have hlam_sq : lam ^ 2 * (dφ ⬝ᵥ (H_pp⁻¹ *ᵥ dφ)) = (H_p ⬝ᵥ (H_pp⁻¹ *ᵥ H_p)) - 2 * H := by
    have hsq : lam ^ 2 = ((H_p ⬝ᵥ (H_pp⁻¹ *ᵥ H_p)) - 2 * H) / (dφ ⬝ᵥ (H_pp⁻¹ *ᵥ dφ)) :=
      Real.sq_sqrt (div_nonneg hnum hden.le)
    rw [hsq, div_mul_cancel₀ _ hden.ne']
  rw [hlin, hquad]
  linarith

end ImplicitSolverGeometry

end Papers.arxiv_2104_13271

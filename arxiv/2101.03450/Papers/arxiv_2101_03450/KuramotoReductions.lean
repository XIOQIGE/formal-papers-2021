module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2101_03450.SubsystemsAndRealLS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three Reductions to the Kuramoto Model with Adaptive Couplings

Formalization of the Kuramoto model with adaptive couplings (`(2.11)`–`(2.15)`) and the three
bidirectional reductions from the real Lohe sphere model (`d = 1`), Subsystem A (`d = 0`), and
Subsystem B (`d = 0`) under standard Lean axioms.

## Main declarations

- `kuramotoACStateRHS`, `IsKuramotoACSol`, `kuramotoCouplingFromDist`: the Kuramoto model with
  adaptive couplings `(2.11)`–`(2.15)` and chordal-distance coupling kernel.
- `isRealLoheSphereKuramoto_iff`, `isRealLoheSphereSol_kuramoto_iff`: first reduction (from the
  real Lohe sphere model on `ℝ²` to Kuramoto-AC).
- `isSubsystemAKuramoto_iff`, `isSubsystemASol_kuramoto_iff`: second reduction (from Subsystem A
  on `ℂ¹` to Kuramoto-AC).
- `isSubsystemBKuramoto_iff`, `isSubsystemBSol_kuramoto_iff`: third reduction (from Subsystem B
  on `ℂ¹` to Kuramoto-AC).

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 2.2 (`B-6`, `B-6-1`, `B-7`, `B-6-2`, `B-8`, lines 440–562)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter Matrix Set Topology WithLp
open scoped ComplexConjugate InnerProductSpace Matrix

section Helpers

private lemma continuousOn_of_coord_real {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ}
    (hf : ∀ i : Fin n, ContinuousOn (fun t ↦ f t i) s) :
    ContinuousOn f s :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).toHomeomorph.comp_continuousOn_iff f s).mp
    (continuousOn_pi.mpr hf)

private lemma continuousOn_of_coord_complex {n : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin n)} {s : Set ℝ}
    (hf : ∀ i : Fin n, ContinuousOn (fun t ↦ f t i) s) :
    ContinuousOn f s :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℂ).toHomeomorph.comp_continuousOn_iff f s).mp
    (continuousOn_pi.mpr hf)

private lemma hasDerivAt_of_coord_real {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : ∀ i : Fin n, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr hf)

private lemma hasDerivAt_of_coord_complex {n : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin n)} {f' : EuclideanSpace ℂ (Fin n)} {t : ℝ}
    (hf : ∀ i : Fin n, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℂ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr hf)

private lemma piLp2_sum_apply {E ι κ : Type*} [AddCommGroup E] {s : Finset κ}
    (f : κ → PiLp 2 (fun _ : ι ↦ E)) (i : ι) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  change (∑ k ∈ s, f k).ofLp i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma hasDerivAt_ofReal {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (g s : ℂ)) (g' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hg

end Helpers

section KuramotoReductions

variable {N : ℕ}

/-- Right-hand side of the phase evolution equation in the Kuramoto model with natural
frequencies `ν` and adaptive coupling gains `κ`. -/
noncomputable def kuramotoACStateRHS (ν : Fin N → ℝ) (κ : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ν j + (N : ℝ)⁻¹ * ∑ l : Fin N, κ j l * Real.sin (θ l - θ j)

theorem kuramotoACStateRHS_def (ν : Fin N → ℝ) (κ : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    kuramotoACStateRHS ν κ θ j =
      ν j + (N : ℝ)⁻¹ * ∑ l : Fin N, κ j l * Real.sin (θ l - θ j) := by rfl

/-- Classical solution predicate on `[0, ∞)` for the Kuramoto model with adaptive couplings. -/
def IsKuramotoACSol (ν : Fin N → ℝ) (γ μ : ℝ) (Γ : ℝ → ℝ)
    (θ : Fin N → ℝ → ℝ) (κ : Fin N → Fin N → ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (θ j) (Ici 0)) ∧
  (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
  (∀ j, ∀ t > 0, HasDerivAt (θ j)
    (kuramotoACStateRHS ν (fun i l ↦ κ i l t) (fun i ↦ θ i t) j) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ (θ k t - θ j t)) t)

theorem isKuramotoACSol_def :
    (@IsKuramotoACSol N) = fun ν γ μ Γ θ κ ↦
      (∀ j, ContinuousOn (θ j) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (θ j)
        (kuramotoACStateRHS ν (fun i l ↦ κ i l t) (fun i ↦ θ i t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ (θ k t - θ j t)) t) := by
  rfl

@[simp]
theorem isKuramotoACSol_iff (ν : Fin N → ℝ) (γ μ : ℝ) (Γ : ℝ → ℝ)
    (θ : Fin N → ℝ → ℝ) (κ : Fin N → Fin N → ℝ → ℝ) :
    IsKuramotoACSol ν γ μ Γ θ κ ↔
      (∀ j, ContinuousOn (θ j) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (θ j)
        (kuramotoACStateRHS ν (fun i l ↦ κ i l t) (fun i ↦ θ i t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ (θ k t - θ j t)) t) := by
  rfl

/-- Phase coupling kernel `Γ̂(θ) = Γ̃(2 |sin(θ / 2)|)` induced by a radial chordal-distance law
`Γ(x, y) = Γ̃(‖x - y‖)` on the unit circle. -/
noncomputable def kuramotoCouplingFromDist (Γtilde : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Γtilde (2 * |Real.sin (θ / 2)|)

theorem kuramotoCouplingFromDist_def :
    kuramotoCouplingFromDist = fun Γtilde θ ↦ Γtilde (2 * |Real.sin (θ / 2)|) := by rfl

@[simp]
theorem kuramotoCouplingFromDist_apply (Γtilde : ℝ → ℝ) (θ : ℝ) :
    kuramotoCouplingFromDist Γtilde θ = Γtilde (2 * |Real.sin (θ / 2)|) := by rfl

theorem kuramotoCouplingFromDist_neg (Γtilde : ℝ → ℝ) (θ : ℝ) :
    kuramotoCouplingFromDist Γtilde (-θ) = kuramotoCouplingFromDist Γtilde θ := by
  simp [kuramotoCouplingFromDist_apply, neg_div, Real.sin_neg, abs_neg]

theorem kuramotoCouplingFromDist_add_two_pi (Γtilde : ℝ → ℝ) (θ : ℝ) :
    kuramotoCouplingFromDist Γtilde (θ + 2 * Real.pi) = kuramotoCouplingFromDist Γtilde θ := by
  have hdiv : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  rw [kuramotoCouplingFromDist_apply, kuramotoCouplingFromDist_apply, hdiv,
    Real.sin_add_pi, abs_neg]

/-- Point `(cos θ, sin θ)` on the real unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def realCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

theorem realCircleVec_def : realCircleVec = fun θ ↦ !₂[Real.cos θ, Real.sin θ] := by rfl
@[simp] theorem realCircleVec_apply_zero (θ : ℝ) : realCircleVec θ 0 = Real.cos θ := by rfl
@[simp] theorem realCircleVec_apply_one (θ : ℝ) : realCircleVec θ 1 = Real.sin θ := by rfl

/-- Unit tangent vector `(-sin θ, cos θ)` to the real unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def realCircleTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin θ, Real.cos θ]

@[simp] theorem realCircleTangent_apply_zero (θ : ℝ) : realCircleTangent θ 0 = -Real.sin θ := by rfl
@[simp] theorem realCircleTangent_apply_one (θ : ℝ) : realCircleTangent θ 1 = Real.cos θ := by rfl

/-- Skew-symmetric `2 × 2` planar rotation generator with natural frequency `ν`. -/
def kuramotoRotMatrix (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -ν) else (if j = 0 then ν else 0)

@[simp] theorem kuramotoRotMatrix_zero_zero (ν : ℝ) : kuramotoRotMatrix ν 0 0 = 0 := by rfl
@[simp] theorem kuramotoRotMatrix_zero_one (ν : ℝ) : kuramotoRotMatrix ν 0 1 = -ν := by rfl
@[simp] theorem kuramotoRotMatrix_one_zero (ν : ℝ) : kuramotoRotMatrix ν 1 0 = ν := by rfl
@[simp] theorem kuramotoRotMatrix_one_one (ν : ℝ) : kuramotoRotMatrix ν 1 1 = 0 := by rfl

theorem kuramotoRotMatrix_transpose (ν : ℝ) :
    (kuramotoRotMatrix ν)ᵀ = -kuramotoRotMatrix ν := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kuramotoRotMatrix]

/-- Point `e^{i θ}` on the one-dimensional complex unit sphere `EuclideanSpace ℂ (Fin 1)`. -/
noncomputable def complexCircleVec (θ : ℝ) : EuclideanSpace ℂ (Fin 1) :=
  toLp 2 fun _ : Fin 1 ↦ Complex.exp (Complex.I * (θ : ℂ))

theorem complexCircleVec_def :
    complexCircleVec = fun (θ : ℝ) ↦ toLp 2 fun _ : Fin 1 ↦ Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

@[simp]
theorem complexCircleVec_apply (θ : ℝ) (i : Fin 1) :
    complexCircleVec θ i = Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- Skew-Hermitian `1 × 1` complex frequency matrix `[i ν]`. -/
noncomputable def kuramotoComplexFreqMatrix (ν : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ Complex.I * (ν : ℂ)

@[simp]
theorem kuramotoComplexFreqMatrix_apply (ν : ℝ) (i j : Fin 1) :
    kuramotoComplexFreqMatrix ν i j = Complex.I * (ν : ℂ) := by rfl

theorem kuramotoComplexFreqMatrix_conjTranspose (ν : ℝ) :
    (kuramotoComplexFreqMatrix ν)ᴴ = -kuramotoComplexFreqMatrix ν := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- Chordal distance formula on `EuclideanSpace ℝ (Fin 2)` for unit-circle vectors. -/
theorem norm_realCircleVec_sub (θ₁ θ₂ : ℝ) :
    ‖realCircleVec θ₁ - realCircleVec θ₂‖ = 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hsq : ‖realCircleVec θ₁ - realCircleVec θ₂‖ ^ 2 =
      (2 * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, realCircleVec_apply_zero, realCircleVec_apply_one, mul_pow, sq_abs]
    have hc1 := Real.cos_sq_add_sin_sq θ₁
    have hc2 := Real.cos_sq_add_sin_sq θ₂
    have hch := Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)
    have hcos_sub := Real.cos_sub θ₁ θ₂
    have hdouble : Real.cos (θ₁ - θ₂) =
        Real.cos ((θ₁ - θ₂) / 2) ^ 2 - Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      conv_lhs => rw [show θ₁ - θ₂ = 2 * ((θ₁ - θ₂) / 2) by ring]
      exact Real.cos_two_mul' ((θ₁ - θ₂) / 2)
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Chordal distance formula on `EuclideanSpace ℂ (Fin 1)` for complex unit-circle phases. -/
theorem norm_complexCircleVec_sub (θ₁ θ₂ : ℝ) :
    ‖complexCircleVec θ₁ - complexCircleVec θ₂‖ = 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hsq : ‖complexCircleVec θ₁ - complexCircleVec θ₂‖ ^ 2 =
      ‖realCircleVec θ₁ - realCircleVec θ₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, complexCircleVec_apply, realCircleVec_apply_zero,
      realCircleVec_apply_one, ← Complex.normSq_eq_norm_sq]
    have he (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [he θ₁, he θ₂, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, sub_zero, sq]
  rw [← norm_realCircleVec_sub]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Algebraic reduction of the real Lohe sphere vector field on `Fin 2` along the unit-circle
ansatz `x_j = (cos θ_j, sin θ_j)`. -/
theorem realLoheSphereRHS_realCircleVec (ν : Fin N → ℝ) (κ : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    realLoheSphereRHS (kuramotoRotMatrix (ν j)) (fun i ↦ realCircleVec (θ i)) κ j =
      kuramotoACStateRHS ν κ θ j • realCircleTangent (θ j) := by
  have hip_self : inner ℝ (realCircleVec (θ j)) (realCircleVec (θ j)) = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change Real.cos (θ j) * Real.cos (θ j) + Real.sin (θ j) * Real.sin (θ j) = 1
    linarith [Real.cos_sq_add_sin_sq (θ j)]
  have hip : ∀ k : Fin N,
      inner ℝ (realCircleVec (θ k)) (realCircleVec (θ j)) = Real.cos (θ k - θ j) := fun k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change Real.cos (θ j) * Real.cos (θ k) + Real.sin (θ j) * Real.sin (θ k) =
      Real.cos (θ k - θ j)
    linarith [Real.cos_sub (θ k) (θ j)]
  have htrig0 : ∀ k : Fin N, Real.cos (θ k) - Real.cos (θ k - θ j) * Real.cos (θ j) =
      -Real.sin (θ j) * Real.sin (θ k - θ j) := fun k ↦ by
    have h := Real.cos_add (θ j) (θ k - θ j)
    rw [show θ j + (θ k - θ j) = θ k by ring] at h; linarith
  have htrig1 : ∀ k : Fin N, Real.sin (θ k) - Real.cos (θ k - θ j) * Real.sin (θ j) =
      Real.cos (θ j) * Real.sin (θ k - θ j) := fun k ↦ by
    have h := Real.sin_add (θ j) (θ k - θ j)
    rw [show θ j + (θ k - θ j) = θ k by ring] at h; linarith
  ext i
  fin_cases i
  · change realLoheSphereRHS (kuramotoRotMatrix (ν j)) (fun l ↦ realCircleVec (θ l)) κ j 0 =
      (kuramotoACStateRHS ν κ θ j • realCircleTangent (θ j)) 0
    rw [realLoheSphereRHS_def, kuramotoACStateRHS_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, piLp2_sum_apply, PiLp.sub_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hip_self, hip, smul_eq_mul, one_mul]
    rw [Fin.sum_univ_two]
    simp only [kuramotoRotMatrix_zero_zero, kuramotoRotMatrix_zero_one, realCircleVec_apply_zero,
      realCircleVec_apply_one, realCircleTangent_apply_zero, htrig0, add_mul, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · change realLoheSphereRHS (kuramotoRotMatrix (ν j)) (fun l ↦ realCircleVec (θ l)) κ j 1 =
      (kuramotoACStateRHS ν κ θ j • realCircleTangent (θ j)) 1
    rw [realLoheSphereRHS_def, kuramotoACStateRHS_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, piLp2_sum_apply, PiLp.sub_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hip_self, hip, smul_eq_mul, one_mul]
    rw [Fin.sum_univ_two]
    simp only [kuramotoRotMatrix_one_zero, kuramotoRotMatrix_one_one, realCircleVec_apply_zero,
      realCircleVec_apply_one, realCircleTangent_apply_one, htrig1, add_mul, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_realCircleVec_of_hasDerivAt {φ : ℝ → ℝ} {φ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ realCircleVec (φ s)) (φ' • realCircleTangent (φ t)) t :=
  hasDerivAt_of_coord_real <| Fin.forall_fin_two.mpr
    ⟨hφ.cos.congr_deriv (by simp [smul_eq_mul]; ring),
     hφ.sin.congr_deriv (by simp [smul_eq_mul]; ring)⟩

/-- First Kuramoto reduction (both directions): for differentiable phase trajectories `θ` lifting
`x_j(t) = (cos θ_j(t), sin θ_j(t))` on `EuclideanSpace ℝ (Fin 2)` and radial distance coupling
`Γ(x, y) = Γ̃(‖x - y‖)`, the real Lohe sphere system with natural frequency matrices
`Ω_j = [0, -ν_j; ν_j, 0]` is equivalent to `IsKuramotoACSol`. -/
theorem isRealLoheSphereKuramoto_iff
    (ν : Fin N → ℝ) (γ μ : ℝ) (Γtilde : ℝ → ℝ)
    (θ : Fin N → ℝ → ℝ) (κ : Fin N → Fin N → ℝ → ℝ)
    (hθ_cont : ∀ j, ContinuousOn (θ j) (Ici 0))
    (hθ_diff : ∀ j, ∀ t > 0, DifferentiableAt ℝ (θ j) t) :
    ((∀ j, ContinuousOn (fun t ↦ realCircleVec (θ j t)) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (fun s ↦ realCircleVec (θ j s))
        (realLoheSphereRHS (kuramotoRotMatrix (ν j))
          (fun i ↦ realCircleVec (θ i t)) (fun i k ↦ κ i k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k)
        (-γ * κ j k t + μ * Γtilde ‖realCircleVec (θ j t) - realCircleVec (θ k t)‖) t)) ↔
    IsKuramotoACSol ν γ μ (kuramotoCouplingFromDist Γtilde) θ κ := by
  have hx_cont : ∀ j, ContinuousOn (fun t ↦ realCircleVec (θ j t)) (Ici 0) := fun j ↦
    continuousOn_of_coord_real <| Fin.forall_fin_two.mpr
      ⟨Real.continuous_cos.comp_continuousOn (hθ_cont j),
       Real.continuous_sin.comp_continuousOn (hθ_cont j)⟩
  have hgain_eq : ∀ j k t, Γtilde ‖realCircleVec (θ j t) - realCircleVec (θ k t)‖ =
      kuramotoCouplingFromDist Γtilde (θ k t - θ j t) := fun j k t ↦ by
    rw [norm_realCircleVec_sub, ← kuramotoCouplingFromDist_apply Γtilde (θ j t - θ k t),
      ← kuramotoCouplingFromDist_neg]
    congr 1; ring
  rw [isKuramotoACSol_iff]
  constructor
  · rintro ⟨_, hκ_cont, hx_deriv, hκ_deriv⟩
    refine ⟨hθ_cont, hκ_cont, ?_, fun j k t ht ↦ by simpa only [hgain_eq] using hκ_deriv j k t ht⟩
    intro j t ht
    have hd_θ := (hθ_diff j t ht).hasDerivAt
    have hd_x2 := hx_deriv j t ht
    rw [realLoheSphereRHS_realCircleVec] at hd_x2
    have heq := (hasDerivAt_realCircleVec_of_hasDerivAt hd_θ).unique hd_x2
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [PiLp.smul_apply, realCircleTangent_apply_zero, realCircleTangent_apply_one,
      smul_eq_mul] at h0 h1
    have hs := congrArg (· * (-Real.sin (θ j t))) h0
    have hc := congrArg (· * Real.cos (θ j t)) h1
    have hscalar : deriv (θ j) t =
        kuramotoACStateRHS ν (fun i l ↦ κ i l t) (fun i ↦ θ i t) j := by
      have hunit := Real.cos_sq_add_sin_sq (θ j t)
      calc deriv (θ j) t
          = deriv (θ j) t * (Real.cos (θ j t) ^ 2 + Real.sin (θ j t) ^ 2) := by rw [hunit, mul_one]
        _ = deriv (θ j) t * Real.cos (θ j t) * Real.cos (θ j t) +
              (deriv (θ j) t * -Real.sin (θ j t)) * -Real.sin (θ j t) := by ring
        _ = kuramotoACStateRHS ν (fun i l ↦ κ i l t) (fun i ↦ θ i t) j *
              (Real.cos (θ j t) ^ 2 + Real.sin (θ j t) ^ 2) := by linarith
        _ = kuramotoACStateRHS ν (fun i l ↦ κ i l t) (fun i ↦ θ i t) j := by rw [hunit, mul_one]
    exact hd_θ.congr_deriv hscalar
  · rintro ⟨_, hκ_cont, hθ_deriv, hκ_deriv⟩
    refine ⟨hx_cont, hκ_cont, ?_, fun j k t ht ↦ by simpa only [hgain_eq] using hκ_deriv j k t ht⟩
    intro j t ht
    rw [realLoheSphereRHS_realCircleVec]
    exact hasDerivAt_realCircleVec_of_hasDerivAt (hθ_deriv j t ht)

/-- Homogeneous-frequency specialization of the first Kuramoto reduction directly on
`IsRealLoheSphereSol` (`d = 1`). -/
theorem isRealLoheSphereSol_kuramoto_iff (ν₀ γ μ : ℝ) (Γtilde : ℝ → ℝ)
    (θ : Fin N → ℝ → ℝ) (κ : Fin N → Fin N → ℝ → ℝ)
    (hθ_cont : ∀ j, ContinuousOn (θ j) (Ici 0))
    (hθ_diff : ∀ j, ∀ t > 0, DifferentiableAt ℝ (θ j) t) :
    IsRealLoheSphereSol (d := 1) (kuramotoRotMatrix ν₀) γ μ
      (fun x y ↦ Γtilde ‖x - y‖) (fun j t ↦ realCircleVec (θ j t)) κ ↔
    IsKuramotoACSol (fun _ ↦ ν₀) γ μ (kuramotoCouplingFromDist Γtilde) θ κ := by
  simpa only [isRealLoheSphereSol_iff] using
    isRealLoheSphereKuramoto_iff (fun _ ↦ ν₀) γ μ Γtilde θ κ hθ_cont hθ_diff

private lemma exp_sub_exp_neg_I_mul (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ)) =
      ((2 * Real.sin φ : ℝ) : ℂ) * Complex.I := by
  have h1 : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    have harg : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]; push_cast; ring

/-- Algebraic reduction of `subsystemAStateRHS` on `Fin 1` (`d = 0`) along the phase ansatz
`z_j = e^{i θ_j}` and `Ω_j = [i ν_j]`, yielding doubled coupling gain `2 κ_{jk}`. -/
theorem subsystemAStateRHS_complexCircleVec (ν : Fin N → ℝ) (κ : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ) (j : Fin N) (i₀ : Fin 1) :
    subsystemAStateRHS (kuramotoComplexFreqMatrix (ν j))
        (fun l ↦ complexCircleVec (θ l)) κ j i₀ =
      Complex.I * (kuramotoACStateRHS ν (fun a b ↦ 2 * κ a b) θ j : ℂ) *
        Complex.exp (Complex.I * (θ j : ℂ)) := by
  have hip_self : inner ℂ (complexCircleVec (θ j)) (complexCircleVec (θ j)) = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp only [Pi.star_apply, RCLike.star_def, complexCircleVec_apply, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    ring_nf; exact Complex.exp_zero
  have hterm : ∀ k : Fin N,
      (inner ℂ (complexCircleVec (θ j)) (complexCircleVec (θ j)) • complexCircleVec (θ k) -
        inner ℂ (complexCircleVec (θ k)) (complexCircleVec (θ j)) • complexCircleVec (θ j)) i₀ =
        ((2 * Real.sin (θ k - θ j) : ℝ) : ℂ) * Complex.I *
          Complex.exp (Complex.I * (θ j : ℂ)) := fun k ↦ by
    rw [hip_self, one_smul, PiLp.sub_apply, PiLp.smul_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp only [Pi.star_apply, RCLike.star_def, complexCircleVec_apply, smul_eq_mul,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hsplit1 : Complex.I * (θ k : ℂ) =
        Complex.I * ((θ k - θ j : ℝ) : ℂ) + Complex.I * (θ j : ℂ) := by push_cast; ring
    have hsplit2 : Complex.I * (θ j : ℂ) + -Complex.I * (θ k : ℂ) + Complex.I * (θ j : ℂ) =
        (-Complex.I * ((θ k - θ j : ℝ) : ℂ)) + Complex.I * (θ j : ℂ) := by push_cast; ring
    rw [hsplit1, hsplit2, Complex.exp_add, Complex.exp_add, ← sub_mul,
      exp_sub_exp_neg_I_mul (θ k - θ j)]
  rw [subsystemAStateRHS_def, kuramotoACStateRHS_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, piLp2_sum_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, smul_eq_mul, hterm]
  rw [Fin.sum_univ_one]
  simp only [kuramotoComplexFreqMatrix_apply, complexCircleVec_apply]
  have hcast : ((ν j + (N : ℝ)⁻¹ * ∑ l : Fin N, 2 * κ j l * Real.sin (θ l - θ j) : ℝ) : ℂ) =
      (ν j : ℂ) +
        (N : ℂ)⁻¹ * ∑ l : Fin N, (2 : ℂ) * (κ j l : ℂ) * (Real.sin (θ l - θ j) : ℂ) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · push_cast; rfl
  rw [hcast]; simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- Algebraic reduction of `subsystemBStateRHS` on `Fin 1` (`d = 0`) along the phase ansatz
`z_j = e^{i θ_j}` and `Ω_j = [i ν_j]`, yielding doubled coupling gain `2 λ_{jk}`. -/
theorem subsystemBStateRHS_complexCircleVec (ν : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ) (j : Fin N) (i₀ : Fin 1) :
    subsystemBStateRHS (kuramotoComplexFreqMatrix (ν j))
        (fun l ↦ complexCircleVec (θ l)) lam j i₀ =
      Complex.I * (kuramotoACStateRHS ν (fun a b ↦ 2 * lam a b) θ j : ℂ) *
        Complex.exp (Complex.I * (θ j : ℂ)) := by
  have hterm : ∀ k : Fin N,
      ((inner ℂ (complexCircleVec (θ j)) (complexCircleVec (θ k)) -
        inner ℂ (complexCircleVec (θ k)) (complexCircleVec (θ j))) •
          complexCircleVec (θ j)) i₀ =
        ((2 * Real.sin (θ k - θ j) : ℝ) : ℂ) * Complex.I *
          Complex.exp (Complex.I * (θ j : ℂ)) := fun k ↦ by
    rw [PiLp.smul_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Pi.star_apply, RCLike.star_def, complexCircleVec_apply, smul_eq_mul,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have h1 : Complex.I * (θ k : ℂ) + -Complex.I * (θ j : ℂ) =
        Complex.I * ((θ k - θ j : ℝ) : ℂ) := by push_cast; ring
    have h2 : Complex.I * (θ j : ℂ) + -Complex.I * (θ k : ℂ) =
        -Complex.I * ((θ k - θ j : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, exp_sub_exp_neg_I_mul (θ k - θ j)]
  rw [subsystemBStateRHS_def, kuramotoACStateRHS_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, piLp2_sum_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, smul_eq_mul, hterm]
  rw [Fin.sum_univ_one]
  simp only [kuramotoComplexFreqMatrix_apply, complexCircleVec_apply]
  have hcast : ((ν j + (N : ℝ)⁻¹ * ∑ l : Fin N, 2 * lam j l * Real.sin (θ l - θ j) : ℝ) : ℂ) =
      (ν j : ℂ) +
        (N : ℂ)⁻¹ * ∑ l : Fin N, (2 : ℂ) * (lam j l : ℂ) * (Real.sin (θ l - θ j) : ℂ) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · push_cast; rfl
  rw [hcast]; simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

private lemma hasDerivAt_complexCircleVec_of_hasDerivAt {φ : ℝ → ℝ} {φ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ complexCircleVec (φ s))
      (toLp 2 fun _ : Fin 1 ↦
        Complex.I * (φ' : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))) t :=
  hasDerivAt_of_coord_complex fun _ ↦ by
    simpa [mul_comm] using ((hasDerivAt_ofReal hφ).const_mul Complex.I).cexp

/-- Second Kuramoto reduction (Subsystem A on `d = 0`, both directions): for differentiable
phase trajectories `θ` lifting `z_j(t) = e^{i θ_j(t)}` on `EuclideanSpace ℂ (Fin 1)` and
distance coupling `Γ₀(z, w) = Γ̃(‖z - w‖)`, Subsystem A with `Ω_j = [i ν_j]` is equivalent to
`IsKuramotoACSol` for `(θ, 2 κ)` with scaled parameter `2 μ₀`. -/
theorem isSubsystemAKuramoto_iff
    (ν : Fin N → ℝ) (γ₀ μ₀ : ℝ) (Γtilde : ℝ → ℝ)
    (θ : Fin N → ℝ → ℝ) (κ : Fin N → Fin N → ℝ → ℝ)
    (hθ_cont : ∀ j, ContinuousOn (θ j) (Ici 0))
    (hθ_diff : ∀ j, ∀ t > 0, DifferentiableAt ℝ (θ j) t) :
    ((∀ j, ContinuousOn (fun t ↦ complexCircleVec (θ j t)) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (fun s ↦ complexCircleVec (θ j s))
        (subsystemAStateRHS (kuramotoComplexFreqMatrix (ν j))
          (fun l ↦ complexCircleVec (θ l t)) (fun l k ↦ κ l k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k)
        (-γ₀ * κ j k t + μ₀ * Γtilde ‖complexCircleVec (θ j t) - complexCircleVec (θ k t)‖) t)) ↔
    IsKuramotoACSol ν γ₀ (2 * μ₀) (kuramotoCouplingFromDist Γtilde) θ
      (fun j k t ↦ 2 * κ j k t) := by
  have hz_cont : ∀ j, ContinuousOn (fun t ↦ complexCircleVec (θ j t)) (Ici 0) := fun j ↦
    continuousOn_of_coord_complex fun _ ↦ Complex.continuous_exp.comp_continuousOn <|
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hθ_cont j))
  have hgain_eq : ∀ j k t, Γtilde ‖complexCircleVec (θ j t) - complexCircleVec (θ k t)‖ =
      kuramotoCouplingFromDist Γtilde (θ k t - θ j t) := fun j k t ↦ by
    rw [norm_complexCircleVec_sub, ← kuramotoCouplingFromDist_apply Γtilde (θ j t - θ k t),
      ← kuramotoCouplingFromDist_neg]
    congr 1; ring
  rw [isKuramotoACSol_iff]
  constructor
  · rintro ⟨_, hκ_cont, hz_deriv, hκ_deriv⟩
    refine ⟨hθ_cont, fun j k ↦ (continuous_const_mul 2).comp_continuousOn (hκ_cont j k), ?_, ?_⟩
    · intro j t ht
      have hd1 := hasDerivAt_complexCircleVec_of_hasDerivAt (hθ_diff j t ht).hasDerivAt
      have heq0 := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) (hd1.unique (hz_deriv j t ht))
      rw [subsystemAStateRHS_complexCircleVec] at heq0
      have hmul := mul_right_cancel₀ (Complex.exp_ne_zero _) heq0
      have hcast := mul_left_cancel₀ Complex.I_ne_zero hmul
      exact (hθ_diff j t ht).hasDerivAt.congr_deriv (Complex.ofReal_injective hcast)
    · intro j k t ht
      have hd := (hκ_deriv j k t ht).const_mul 2
      rw [hgain_eq] at hd; exact hd.congr_deriv (by ring)
  · rintro ⟨_, h2κ_cont, hθ_deriv, h2κ_deriv⟩
    refine ⟨hz_cont, ?_, ?_, ?_⟩
    · intro j k
      have hc := (continuous_const_mul (2⁻¹ : ℝ)).comp_continuousOn (h2κ_cont j k)
      simpa only [Function.comp_def, inv_mul_cancel_left₀ (two_ne_zero' ℝ)] using hc
    · intro j t ht
      refine (hasDerivAt_complexCircleVec_of_hasDerivAt (hθ_deriv j t ht)).congr_deriv ?_
      ext i₀
      exact (subsystemAStateRHS_complexCircleVec ν (fun l k ↦ κ l k t) (fun l ↦ θ l t) j i₀).symm
    · intro j k t ht
      have hd := (h2κ_deriv j k t ht).const_mul (2⁻¹ : ℝ)
      rw [← hgain_eq] at hd
      have hfun : (fun x ↦ (2 : ℝ)⁻¹ * (2 * κ j k x)) = κ j k := funext fun _ ↦ by ring
      rw [hfun] at hd; exact hd.congr_deriv (by ring)

/-- Homogeneous-frequency specialization of the second Kuramoto reduction directly on
`IsSubsystemASol` (`d = 0`). -/
theorem isSubsystemASol_kuramoto_iff
    (ν₀ γ₀ μ₀ : ℝ) (Γtilde : ℝ → ℝ)
    (θ : Fin N → ℝ → ℝ) (κ : Fin N → Fin N → ℝ → ℝ)
    (hθ_cont : ∀ j, ContinuousOn (θ j) (Ici 0))
    (hθ_diff : ∀ j, ∀ t > 0, DifferentiableAt ℝ (θ j) t) :
    IsSubsystemASol (d := 0) (kuramotoComplexFreqMatrix ν₀) γ₀ μ₀
      (fun z w ↦ Γtilde ‖z - w‖) (fun j t ↦ complexCircleVec (θ j t)) κ ↔
    IsKuramotoACSol (fun _ ↦ ν₀) γ₀ (2 * μ₀) (kuramotoCouplingFromDist Γtilde) θ
      (fun j k t ↦ 2 * κ j k t) := by
  simpa only [isSubsystemASol_iff] using
    isSubsystemAKuramoto_iff (fun _ ↦ ν₀) γ₀ μ₀ Γtilde θ κ hθ_cont hθ_diff

/-- Third Kuramoto reduction (Subsystem B on `d = 0`, both directions): for differentiable phase
trajectories `θ` lifting `z_j(t) = e^{i θ_j(t)}` on `EuclideanSpace ℂ (Fin 1)` and distance
coupling `Γ₁(z, w) = Γ̃(‖z - w‖)`, Subsystem B with `Ω_j = [i ν_j]` is equivalent to
`IsKuramotoACSol` for `(θ, 2 λ)` with scaled parameter `2 μ₁`. -/
theorem isSubsystemBKuramoto_iff
    (ν : Fin N → ℝ) (γ₁ μ₁ : ℝ) (Γtilde : ℝ → ℝ)
    (θ : Fin N → ℝ → ℝ) (lam : Fin N → Fin N → ℝ → ℝ)
    (hθ_cont : ∀ j, ContinuousOn (θ j) (Ici 0))
    (hθ_diff : ∀ j, ∀ t > 0, DifferentiableAt ℝ (θ j) t) :
    ((∀ j, ContinuousOn (fun t ↦ complexCircleVec (θ j t)) (Ici 0)) ∧
      (∀ j k, ContinuousOn (lam j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (fun s ↦ complexCircleVec (θ j s))
        (subsystemBStateRHS (kuramotoComplexFreqMatrix (ν j))
          (fun l ↦ complexCircleVec (θ l t)) (fun l k ↦ lam l k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (lam j k)
        (-γ₁ * lam j k t + μ₁ * Γtilde ‖complexCircleVec (θ j t) - complexCircleVec (θ k t)‖) t)) ↔
    IsKuramotoACSol ν γ₁ (2 * μ₁) (kuramotoCouplingFromDist Γtilde) θ
      (fun j k t ↦ 2 * lam j k t) := by
  have heq : ∀ j t,
      subsystemBStateRHS (kuramotoComplexFreqMatrix (ν j))
        (fun l ↦ complexCircleVec (θ l t)) (fun l k ↦ lam l k t) j =
      subsystemAStateRHS (kuramotoComplexFreqMatrix (ν j))
        (fun l ↦ complexCircleVec (θ l t)) (fun l k ↦ lam l k t) j := fun j t ↦ by
    ext i₀
    rw [subsystemBStateRHS_complexCircleVec, subsystemAStateRHS_complexCircleVec]
  simpa only [heq] using isSubsystemAKuramoto_iff ν γ₁ μ₁ Γtilde θ lam hθ_cont hθ_diff

/-- Homogeneous-frequency specialization of the third Kuramoto reduction directly on
`IsSubsystemBSol` (`d = 0`). -/
theorem isSubsystemBSol_kuramoto_iff
    (ν₀ γ₁ μ₁ : ℝ) (Γtilde : ℝ → ℝ)
    (θ : Fin N → ℝ → ℝ) (lam : Fin N → Fin N → ℝ → ℝ)
    (hθ_cont : ∀ j, ContinuousOn (θ j) (Ici 0))
    (hθ_diff : ∀ j, ∀ t > 0, DifferentiableAt ℝ (θ j) t) :
    IsSubsystemBSol (d := 0) (kuramotoComplexFreqMatrix ν₀) γ₁ μ₁
      (fun z w ↦ Γtilde ‖z - w‖) (fun j t ↦ complexCircleVec (θ j t)) lam ↔
    IsKuramotoACSol (fun _ ↦ ν₀) γ₁ (2 * μ₁) (kuramotoCouplingFromDist Γtilde) θ
      (fun j k t ↦ 2 * lam j k t) := by
  simpa only [isSubsystemBSol_iff] using
    isSubsystemBKuramoto_iff (fun _ ↦ ν₀) γ₁ μ₁ Γtilde θ lam hθ_cont hθ_diff

end KuramotoReductions

end Papers.arxiv_2101_03450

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

public import Papers.arxiv_2101_03450.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_03450.ODETools
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Subsystems A and B and Reduction to the Real Lohe Sphere Model

Subsystems A and B of the Lohe hermitian sphere model with adaptive couplings (LHS-AC),
propagation of real-valued state coordinates along Subsystem A, and reduction of Subsystem A
to the real Lohe sphere model with adaptive couplings under standard Lean axioms.

## Main declarations

- `subsystemAStateRHS`, `IsSubsystemASol`, `isSubsystemASol_of_isLHSSol`: Subsystem A `(2.8)`.
- `subsystemBStateRHS`, `IsSubsystemBSol`, `isSubsystemBSol_of_isLHSSol`,
  `subsystemBStateRHS_eq_freeFlow_of_im_eq_zero`,
  `isSubsystemBSol_hasDerivAt_freeFlow_of_im_eq_zero`: Subsystem B `(2.9)` and its reduction to
  the linear free flow on real-valued states.
- `subsystemA_real_propagated`: Lemma 2.4 (propagation of real-valuedness along Subsystem A).
- `realLoheSphereRHS`, `IsRealLoheSphereSol`, `realToComplexVec`, `complexToRealPart`,
  `isRealLoheSphereSol_of_isSubsystemASol`: reduction of Subsystem A to the real Lohe sphere
  model `(2.10)`.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 2.1–2.2 (`B-2`, `B-3`, `B-3-0`, `L2.4`, `B-4`, lines 359–436)

## Formalization Notes

None; note that `subsystemA_real_propagated` (Lemma 2.4) holds without requiring coupling-gain
symmetry `κ_{jk} = κ_{kj}`.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter Matrix Set Topology WithLp
open scoped ComplexConjugate InnerProductSpace Matrix

section EuclideanHelpers

private lemma continuousOn_coord_complex {n : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin n)} {s : Set ℝ} (hf : ContinuousOn f s) (i : Fin n) :
    ContinuousOn (fun t ↦ f t i) s :=
  continuousOn_pi.mp
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℂ).continuous.comp_continuousOn hf) i

private lemma continuousOn_of_coord_real {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ}
    (hf : ∀ i : Fin n, ContinuousOn (fun t ↦ f t i) s) :
    ContinuousOn f s :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).toHomeomorph.comp_continuousOn_iff f s).mp
    (continuousOn_pi.mpr hf)

private lemma hasDerivAt_of_coord_real {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : ∀ i : Fin n, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr hf)

private lemma hasDerivAt_coord_complex {n : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin n)} {f' : EuclideanSpace ℂ (Fin n)} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin n) : HasDerivAt (fun s ↦ f s i) (f' i) t :=
  hasDerivAt_pi.mp
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℂ).hasFDerivAt.comp_hasDerivAt t hf) i

private lemma piLp2_sum_apply {E ι κ : Type*} [AddCommGroup E] {s : Finset κ}
    (f : κ → PiLp 2 (fun _ : ι ↦ E)) (i : ι) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  change (∑ k ∈ s, f k).ofLp i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma hasDerivAt_re {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (g s).re) g'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_im {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (g s).im) g'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma continuousOn_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {u : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end EuclideanHelpers

/-! ## Subsystems A and B -/

section SubsystemsAB

variable {N d : ℕ}

/-- Right-hand side of the state evolution equation for Subsystem A (Lohe sphere coupling gains
only, zero rotational coupling gains). -/
noncomputable def subsystemAStateRHS (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (κ : Fin N → Fin N → ℝ) (j : Fin N) :
    EuclideanSpace ℂ (Fin (d + 1)) :=
  Matrix.toLpLin 2 2 Ω (z j) + (N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) •
    (inner ℂ (z j) (z j) • z k - inner ℂ (z k) (z j) • z j)

theorem subsystemAStateRHS_def (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (κ : Fin N → Fin N → ℝ) (j : Fin N) :
    subsystemAStateRHS Ω z κ j = Matrix.toLpLin 2 2 Ω (z j) +
      (N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) •
        (inner ℂ (z j) (z j) • z k - inner ℂ (z k) (z j) • z j) := by rfl

/-- Classical solution predicate on `[0, ∞)` for Subsystem A. -/
def IsSubsystemASol (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (γ₀ μ₀ : ℝ)
    (Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))) (κ : Fin N → Fin N → ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (z j) (Ici 0)) ∧ (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
  (∀ j, ∀ t > 0, HasDerivAt (z j)
    (subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ₀ * κ j k t + μ₀ * Γ₀ (z j t) (z k t)) t)

theorem isSubsystemASol_def : (@IsSubsystemASol N d) = fun Ω γ₀ μ₀ Γ₀ z κ ↦
    (∀ j, ContinuousOn (z j) (Ici 0)) ∧ (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
    (∀ j, ∀ t > 0, HasDerivAt (z j)
      (subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j) t) ∧
    (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ₀ * κ j k t + μ₀ * Γ₀ (z j t) (z k t)) t) := by rfl

@[simp] theorem isSubsystemASol_iff (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (γ₀ μ₀ : ℝ)
    (Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))) (κ : Fin N → Fin N → ℝ → ℝ) :
    IsSubsystemASol Ω γ₀ μ₀ Γ₀ z κ ↔
      (∀ j, ContinuousOn (z j) (Ici 0)) ∧ (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (z j)
        (subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ₀ * κ j k t + μ₀ * Γ₀ (z j t) (z k t)) t) := by rfl

/-- Imposing `μ₁ = 0` and `λ_{jk}(0) = 0` on LHS-AC forces `λ_{jk}(t) = 0` for all `t ≥ 0` and
reduces the dynamics to Subsystem A. -/
theorem isSubsystemASol_of_isLHSSol
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {γ₀ γ₁ μ₀ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ₀ γ₁ μ₀ 0 Γ₀ Γ₁ z κ lam) (hlam0 : ∀ j k, lam j k 0 = 0) :
    (∀ j k, ∀ t ≥ 0, lam j k t = 0) ∧ IsSubsystemASol Ω γ₀ μ₀ Γ₀ z κ := by
  rw [isLHSSol_iff] at hsol
  rcases hsol with ⟨hz_cont, hκ_cont, hlam_cont, hz_deriv, hκ_deriv, hlam_deriv⟩
  have hlam_zero : ∀ j k, ∀ t ≥ 0, lam j k t = 0 := fun j k t ht ↦ by
    simpa [hlam0 j k] using linear_ode_eq_exp (hlam_cont j k)
      (fun s hs ↦ by simpa using hlam_deriv j k s hs) t ht
  refine ⟨hlam_zero, hz_cont, hκ_cont, fun j t ht ↦ ?_, hκ_deriv⟩
  have hrhs : lhsStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ lam i k t) j =
      subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j := by
    rw [lhsStateRHS_def, subsystemAStateRHS_def]
    have hsum : ∑ k : Fin N, (lam j k t : ℂ) •
        ((inner ℂ (z j t) (z k t) - inner ℂ (z k t) (z j t)) • z j t) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hlam_zero j k t ht.le]
    rw [hsum, smul_zero, add_zero]
  simpa only [hrhs] using hz_deriv j t ht

/-- Right-hand side of the state evolution equation for Subsystem B (rotational coupling gains
only, zero Lohe sphere coupling gains). -/
noncomputable def subsystemBStateRHS (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (lam : Fin N → Fin N → ℝ) (j : Fin N) :
    EuclideanSpace ℂ (Fin (d + 1)) :=
  Matrix.toLpLin 2 2 Ω (z j) + (N : ℂ)⁻¹ • ∑ k : Fin N, (lam j k : ℂ) •
    ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j)

theorem subsystemBStateRHS_def (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (lam : Fin N → Fin N → ℝ) (j : Fin N) :
    subsystemBStateRHS Ω z lam j = Matrix.toLpLin 2 2 Ω (z j) +
      (N : ℂ)⁻¹ • ∑ k : Fin N, (lam j k : ℂ) •
        ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j) := by rfl

/-- Classical solution predicate on `[0, ∞)` for Subsystem B. -/
def IsSubsystemBSol (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (γ₁ μ₁ : ℝ)
    (Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))) (lam : Fin N → Fin N → ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (z j) (Ici 0)) ∧ (∀ j k, ContinuousOn (lam j k) (Ici 0)) ∧
  (∀ j, ∀ t > 0, HasDerivAt (z j)
    (subsystemBStateRHS Ω (fun i ↦ z i t) (fun i k ↦ lam i k t) j) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (lam j k) (-γ₁ * lam j k t + μ₁ * Γ₁ (z j t) (z k t)) t)

theorem isSubsystemBSol_def : (@IsSubsystemBSol N d) = fun Ω γ₁ μ₁ Γ₁ z lam ↦
    (∀ j, ContinuousOn (z j) (Ici 0)) ∧ (∀ j k, ContinuousOn (lam j k) (Ici 0)) ∧
    (∀ j, ∀ t > 0, HasDerivAt (z j)
      (subsystemBStateRHS Ω (fun i ↦ z i t) (fun i k ↦ lam i k t) j) t) ∧
    (∀ j k, ∀ t > 0, HasDerivAt (lam j k) (-γ₁ * lam j k t + μ₁ * Γ₁ (z j t) (z k t)) t) := by rfl

@[simp] theorem isSubsystemBSol_iff (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (γ₁ μ₁ : ℝ)
    (Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))) (lam : Fin N → Fin N → ℝ → ℝ) :
    IsSubsystemBSol Ω γ₁ μ₁ Γ₁ z lam ↔
      (∀ j, ContinuousOn (z j) (Ici 0)) ∧ (∀ j k, ContinuousOn (lam j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (z j)
        (subsystemBStateRHS Ω (fun i ↦ z i t) (fun i k ↦ lam i k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (lam j k) (-γ₁ * lam j k t + μ₁ * Γ₁ (z j t) (z k t)) t) := by rfl

/-- Imposing `μ₀ = 0` and `κ_{jk}(0) = 0` on LHS-AC forces `κ_{jk}(t) = 0` for all `t ≥ 0` and
reduces the dynamics to Subsystem B. -/
theorem isSubsystemBSol_of_isLHSSol
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {γ₀ γ₁ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ₀ γ₁ 0 μ₁ Γ₀ Γ₁ z κ lam) (hκ0 : ∀ j k, κ j k 0 = 0) :
    (∀ j k, ∀ t ≥ 0, κ j k t = 0) ∧ IsSubsystemBSol Ω γ₁ μ₁ Γ₁ z lam := by
  rw [isLHSSol_iff] at hsol
  rcases hsol with ⟨hz_cont, hκ_cont, hlam_cont, hz_deriv, hκ_deriv, hlam_deriv⟩
  have hκ_zero : ∀ j k, ∀ t ≥ 0, κ j k t = 0 := fun j k t ht ↦ by
    simpa [hκ0 j k] using linear_ode_eq_exp (hκ_cont j k)
      (fun s hs ↦ by simpa using hκ_deriv j k s hs) t ht
  refine ⟨hκ_zero, hz_cont, hlam_cont, fun j t ht ↦ ?_, hlam_deriv⟩
  have hrhs : lhsStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ lam i k t) j =
      subsystemBStateRHS Ω (fun i ↦ z i t) (fun i k ↦ lam i k t) j := by
    rw [lhsStateRHS_def, subsystemBStateRHS_def]
    have hsum : ∑ k : Fin N, (κ j k t : ℂ) •
        (inner ℂ (z j t) (z j t) • z k t - inner ℂ (z k t) (z j t) • z j t) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hκ_zero j k t ht.le]
    rw [hsum, smul_zero, add_zero]
  simpa only [hrhs] using hz_deriv j t ht

/-- For vectors with real coordinates, the skew-symmetric Hermitian inner-product difference
`⟨u, v⟩ - ⟨v, u⟩` vanishes. -/
theorem inner_sub_swap_eq_zero_of_im_eq_zero {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ∀ α, (u α).im = 0) (hv : ∀ α, (v α).im = 0) : inner ℂ u v - inner ℂ v u = 0 := by
  rw [inner_sub_swap]
  have him : (inner ℂ u v).im = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.im_sum]
    exact Finset.sum_eq_zero fun α _ ↦ by simp [hu α, hv α]
  simp [him]

/-- For real-valued state configurations, the interaction term in Subsystem B vanishes and the
state vector field reduces to the linear free flow `Ω z_j`. -/
theorem subsystemBStateRHS_eq_freeFlow_of_im_eq_zero (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} (lam : Fin N → Fin N → ℝ)
    (hz : ∀ j α, (z j α).im = 0) (j : Fin N) :
    subsystemBStateRHS Ω z lam j = Matrix.toLpLin 2 2 Ω (z j) := by
  rw [subsystemBStateRHS_def]
  have hsum : ∑ k : Fin N, (lam j k : ℂ) •
      ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [inner_sub_swap_eq_zero_of_im_eq_zero (hz j) (hz k), zero_smul, smul_zero]
  rw [hsum, smul_zero, add_zero]

/-- Any solution of Subsystem B whose state coordinates have zero imaginary part for `t > 0`
evolves according to the decoupled free flow `ż_j = Ω z_j`. -/
theorem isSubsystemBSol_hasDerivAt_freeFlow_of_im_eq_zero
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {γ₁ μ₁ : ℝ}
    {Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSubsystemBSol Ω γ₁ μ₁ Γ₁ z lam) (hz_im : ∀ t > 0, ∀ j α, (z j t α).im = 0) :
    ∀ j, ∀ t > 0, HasDerivAt (z j) (Matrix.toLpLin 2 2 Ω (z j t)) t := fun j t ht ↦ by
  simpa only [subsystemBStateRHS_eq_freeFlow_of_im_eq_zero Ω (fun i k ↦ lam i k t) (hz_im t ht) j]
    using hsol.2.2.1 j t ht

end SubsystemsAB

/-! ## Propagation of Real-Valuedness and Reduction to the Real Lohe Sphere Model -/

section RealLoheSphereReduction

variable {N d : ℕ}

private lemma im_subsystemAStateRHS_abs_le
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hΩ_im : ∀ α β, (Ω α β).im = 0)
    {u : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {K : Fin N → Fin N → ℝ}
    {Bz Bκ S : ℝ} (hBz : 0 ≤ Bz) (hBκ : 0 ≤ Bκ) (hS : 0 ≤ S)
    (hu_norm : ∀ i, ‖u i‖ ≤ Bz) (hK_abs : ∀ i k, |K i k| ≤ Bκ)
    (hu_im : ∀ i β, |(u i β).im| ≤ S) (j : Fin N) (α : Fin (d + 1)) :
    |(subsystemAStateRHS Ω u K j α).im| ≤
      ((∑ β : Fin (d + 1), ‖Ω α β‖) + Bκ * (2 * (d + 2 : ℝ) * Bz ^ 2)) * S := by
  have h_re : ∀ i β, |(u i β).re| ≤ Bz := fun i β ↦
    (Complex.abs_re_le_norm (u i β)).trans ((PiLp.norm_apply_le (u i) β).trans (hu_norm i))
  have h1 : |(Matrix.toLpLin 2 2 Ω (u j) α).im| ≤ (∑ β : Fin (d + 1), ‖Ω α β‖) * S := by
    have him : (Matrix.toLpLin 2 2 Ω (u j) α).im =
        ∑ β : Fin (d + 1), (Ω α β).re * (u j β).im := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Complex.im_sum, hΩ_im]
    rw [him, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) (hu_im j β) (abs_nonneg _) (norm_nonneg _)
  have h_ip_im : ∀ k, |(inner ℂ (u k) (u j)).im| ≤ (d + 1 : ℝ) * (2 * Bz * S) := fun k ↦ by
    have him : (inner ℂ (u k) (u j)).im =
        ∑ β : Fin (d + 1), ((u j β).re * (-(u k β).im) + (u j β).im * (u k β).re) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.im_sum]
    rw [him]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ β : Fin (d + 1),
        |(u j β).re * (-(u k β).im) + (u j β).im * (u k β).re| ≤ 2 * Bz * S := fun β ↦ by
      have ha : |(u j β).re * (-(u k β).im)| ≤ Bz * S := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (h_re j β) (hu_im k β) (abs_nonneg _) hBz
      have hb : |(u j β).im * (u k β).re| ≤ S * Bz := by
        rw [abs_mul]
        exact mul_le_mul (hu_im j β) (h_re k β) (abs_nonneg _) hS
      linarith [abs_add_le ((u j β).re * (-(u k β).im)) ((u j β).im * (u k β).re)]
    calc ∑ β : Fin (d + 1), |(u j β).re * (-(u k β).im) + (u j β).im * (u k β).re|
        ≤ ∑ _β : Fin (d + 1), (2 * Bz * S) := Finset.sum_le_sum fun β _ ↦ hterm β
      _ = (d + 1 : ℝ) * (2 * Bz * S) := by simp [Nat.cast_add, Nat.cast_one]
  have h2_term : ∀ k : Fin N,
      |K j k * ((inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j) α).im| ≤
        Bκ * (2 * (d + 2 : ℝ) * Bz ^ 2) * S := fun k ↦ by
    have hself : inner ℂ (u j) (u j) = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hnorm_sq : ‖u j‖ ^ 2 ≤ Bz ^ 2 := (sq_le_sq₀ (norm_nonneg _) hBz).mpr (hu_norm j)
    have hre_ip : |(inner ℂ (u k) (u j)).re| ≤ Bz ^ 2 :=
      (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
        (mul_le_mul (hu_norm k) (hu_norm j) (norm_nonneg _) hBz).trans_eq (sq Bz).symm
    have hdiff_im : ((inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j) α).im =
        ‖u j‖ ^ 2 * (u k α).im -
          ((inner ℂ (u k) (u j)).re * (u j α).im + (inner ℂ (u k) (u j)).im * (u j α).re) := by
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, hself]
      simp only [smul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    have p1 : |‖u j‖ ^ 2 * (u k α).im| ≤ Bz ^ 2 * S := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hnorm_sq (hu_im k α) (abs_nonneg _) (sq_nonneg _)
    have p2 : |(inner ℂ (u k) (u j)).re * (u j α).im| ≤ Bz ^ 2 * S := by
      rw [abs_mul]; exact mul_le_mul hre_ip (hu_im j α) (abs_nonneg _) (sq_nonneg _)
    have p3 : |(inner ℂ (u k) (u j)).im * (u j α).re| ≤ (d + 1 : ℝ) * (2 * Bz * S) * Bz := by
      rw [abs_mul]; exact mul_le_mul (h_ip_im k) (h_re j α) (abs_nonneg _) (by positivity)
    have hdiff_abs : |((inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j) α).im| ≤
        (2 * (d + 2 : ℝ) * Bz ^ 2) * S := by
      rw [hdiff_im]
      have ht1 := abs_sub (‖u j‖ ^ 2 * (u k α).im)
        ((inner ℂ (u k) (u j)).re * (u j α).im + (inner ℂ (u k) (u j)).im * (u j α).re)
      have ht2 := abs_add_le ((inner ℂ (u k) (u j)).re * (u j α).im)
        ((inner ℂ (u k) (u j)).im * (u j α).re)
      linarith
    rw [abs_mul]
    calc |K j k| * |((inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j) α).im|
        ≤ Bκ * ((2 * (d + 2 : ℝ) * Bz ^ 2) * S) :=
          mul_le_mul (hK_abs j k) hdiff_abs (abs_nonneg _) hBκ
      _ = Bκ * (2 * (d + 2 : ℝ) * Bz ^ 2) * S := by ring
  have h2 : |(((N : ℂ)⁻¹ • ∑ k : Fin N, (K j k : ℂ) •
      (inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j)) α).im| ≤
      Bκ * (2 * (d + 2 : ℝ) * Bz ^ 2) * S := by
    have hinv : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ ∧ ((N : ℂ)⁻¹).im = 0 := by
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
        exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
    have him2 : (((N : ℂ)⁻¹ • ∑ k : Fin N, (K j k : ℂ) •
        (inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j)) α).im =
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          K j k * ((inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j) α).im := by
      rw [PiLp.smul_apply, piLp2_sum_apply]
      simp [smul_eq_mul, hinv.1, hinv.2, Complex.im_sum]
    rw [him2, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    have hsum_le : |∑ k : Fin N,
        K j k * ((inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j) α).im| ≤
        (N : ℝ) * (Bκ * (2 * (d + 2 : ℝ) * Bz ^ 2) * S) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun k _ ↦ h2_term k).trans_eq (by simp)
    rcases eq_or_ne N 0 with rfl | hN
    · rw [Nat.cast_zero, _root_.inv_zero, zero_mul]; positivity
    · calc (N : ℝ)⁻¹ * |∑ k : Fin N,
            K j k * ((inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j) α).im|
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (Bκ * (2 * (d + 2 : ℝ) * Bz ^ 2) * S)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = Bκ * (2 * (d + 2 : ℝ) * Bz ^ 2) * S :=
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN) _
  rw [subsystemAStateRHS_def, PiLp.add_apply, Complex.add_im]
  linarith [abs_add_le (Matrix.toLpLin 2 2 Ω (u j) α).im
    (((N : ℂ)⁻¹ • ∑ k : Fin N, (K j k : ℂ) •
      (inner ℂ (u j) (u j) • u k - inner ℂ (u k) (u j) • u j)) α).im]

/-- Propagation of real-valued state coordinates along Subsystem A: if the initial state vectors
and the frequency matrix `Ω` have zero imaginary part, then `z_j(t)` remains real-valued for all
`t ≥ 0`. -/
theorem subsystemA_real_propagated
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {γ₀ μ₀ : ℝ}
    {Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSubsystemASol Ω γ₀ μ₀ Γ₀ z κ)
    (hz0_im : ∀ j α, (z j 0 α).im = 0) (hΩ_im : ∀ α β, (Ω α β).im = 0) :
    ∀ t ≥ 0, ∀ j α, (z j t α).im = 0 := by
  rcases hsol with ⟨hz_cont, hκ_cont, hz_deriv, _⟩
  intro T hT j₀ α₀
  set E : ℝ → ℝ := fun t ↦ ∑ j : Fin N, ∑ α : Fin (d + 1), (z j t α).im ^ 2
  have hsub : Icc 0 T ⊆ Ici 0 := Icc_subset_Ici_self
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    continuousOn_sum_real Finset.univ fun j _ ↦
      continuousOn_sum_real Finset.univ fun α _ ↦
        (continuous_pow 2).comp_continuousOn <| Complex.continuous_im.comp_continuousOn <|
          (continuousOn_coord_complex (hz_cont j) α).mono hsub
  have hE0 : E 0 = 0 := by simp [E, hz0_im]
  have hEnn : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz_bdd_i : ∀ i : Fin N, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖z i t‖ ≤ C := fun i ↦
    isCompact_Icc.exists_bound_of_continuousOn ((hz_cont i).mono hsub)
  choose Cz hCz using hz_bdd_i
  set Bz : ℝ := ∑ i : Fin N, |Cz i|
  have hBz_nn : 0 ≤ Bz := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hBz : ∀ t ∈ Icc 0 T, ∀ i : Fin N, ‖z i t‖ ≤ Bz := fun t ht i ↦
    (hCz i t ht).trans <| (le_abs_self (Cz i)).trans <|
      Finset.single_le_sum (f := fun j ↦ |Cz j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hκ_bdd_ik : ∀ p : Fin N × Fin N, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖κ p.1 p.2 t‖ ≤ C := fun p ↦
    isCompact_Icc.exists_bound_of_continuousOn ((hκ_cont p.1 p.2).mono hsub)
  choose Cκ hCκ using hκ_bdd_ik
  set Bκ : ℝ := ∑ p : Fin N × Fin N, |Cκ p|
  have hBκ_nn : 0 ≤ Bκ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hBκ : ∀ t ∈ Icc 0 T, ∀ i k : Fin N, |κ i k t| ≤ Bκ := fun t ht i k ↦ by
    have h1 : |κ i k t| ≤ Cκ (i, k) := by simpa [Real.norm_eq_abs] using hCκ (i, k) t ht
    exact h1.trans <| (le_abs_self _).trans <|
      Finset.single_le_sum (f := fun p ↦ |Cκ p|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (i, k))
  set BΩ : ℝ := ∑ α : Fin (d + 1), ∑ β : Fin (d + 1), ‖Ω α β‖
  set M : ℝ := BΩ + Bκ * (2 * (d + 2 : ℝ) * Bz ^ 2)
  have hM_nn : 0 ≤ M := by
    have hBΩ : 0 ≤ BΩ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  have hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E
      (∑ j : Fin N, ∑ α : Fin (d + 1),
        2 * (z j t α).im *
          (subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j α).im) t := by
    intro t ht
    refine hasDerivAt_sum_real Finset.univ fun j _ ↦
      hasDerivAt_sum_real Finset.univ fun α _ ↦ ?_
    have him := hasDerivAt_im (hasDerivAt_coord_complex (hz_deriv j t ht.1) α)
    have hmul : HasDerivAt (fun x ↦ (z j x α).im * (z j x α).im) _ t := him.mul him
    simpa only [sq] using hmul.congr_deriv (by ring)
  have hE_ineq : ∀ t ∈ Ioo 0 T, deriv E t ≤ ((N : ℝ) * (d + 1 : ℝ) * (2 * M)) * E t := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    rw [(hE_deriv t ht).deriv]
    set S : ℝ := Real.sqrt (E t)
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_sq : S * S = E t := Real.mul_self_sqrt (hEnn t ht_Icc)
    have hu_im : ∀ i β, |(z i t β).im| ≤ S := fun i β ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt <|
        (Finset.single_le_sum (f := fun γ ↦ (z i t γ).im ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ β)).trans <|
        Finset.single_le_sum (f := fun l ↦ ∑ γ : Fin (d + 1), (z l t γ).im ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hterm : ∀ j : Fin N, ∀ α : Fin (d + 1),
        2 * (z j t α).im *
          (subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j α).im ≤
          (2 * M) * E t := fun j α ↦ by
      have hrhs := im_subsystemAStateRHS_abs_le hΩ_im hBz_nn hBκ_nn hS_nn
        (hBz t ht_Icc) (hBκ t ht_Icc) hu_im j α
      have hBΩ_le : ∑ β : Fin (d + 1), ‖Ω α β‖ ≤ BΩ :=
        Finset.single_le_sum (f := fun γ ↦ ∑ β : Fin (d + 1), ‖Ω γ β‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ α)
      have hrhs_M : |(subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j α).im| ≤
          M * S := hrhs.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hS_nn)
      have hprod : |(z j t α).im| *
          |(subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j α).im| ≤
          S * (M * S) :=
        mul_le_mul (hu_im j α) hrhs_M (abs_nonneg _) hS_nn
      have hSM : S * (M * S) = M * E t := by
        calc S * (M * S) = M * (S * S) := by ring
          _ = M * E t := by rw [hS_sq]
      have hle_abs : (z j t α).im *
          (subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j α).im ≤
          |(z j t α).im| *
            |(subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j α).im| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith
    calc ∑ j : Fin N, ∑ α : Fin (d + 1),
          2 * (z j t α).im *
            (subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j α).im
        ≤ ∑ _j : Fin N, ∑ _α : Fin (d + 1), (2 * M) * E t :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun α _ ↦ hterm j α
      _ = ((N : ℝ) * (d + 1 : ℝ) * (2 * M)) * E t := by simp [Nat.cast_add, Nat.cast_one]; ring
  have hET : E T = 0 := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE0 hEnn hE_ineq (right_mem_Icc.mpr hT)
  have hsq_le : (z j₀ T α₀).im ^ 2 ≤ E T :=
    (Finset.single_le_sum (f := fun α ↦ (z j₀ T α).im ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ α₀)).trans <|
    Finset.single_le_sum (f := fun j ↦ ∑ α : Fin (d + 1), (z j T α).im ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  exact sq_eq_zero_iff.mp (le_antisymm (hET ▸ hsq_le) (sq_nonneg _))

/-- Right-hand side of the state evolution equation for the real Lohe sphere model with adaptive
couplings on `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def realLoheSphereRHS (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ) (j : Fin N) : EuclideanSpace ℝ (Fin (d + 1)) :=
  Matrix.toLpLin 2 2 Ω (x j) +
    (N : ℝ)⁻¹ • ∑ k : Fin N, κ j k •
      (inner ℝ (x j) (x j) • x k - inner ℝ (x k) (x j) • x j)

theorem realLoheSphereRHS_def (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ) (j : Fin N) :
    realLoheSphereRHS Ω x κ j =
      Matrix.toLpLin 2 2 Ω (x j) +
        (N : ℝ)⁻¹ • ∑ k : Fin N, κ j k •
          (inner ℝ (x j) (x j) • x k - inner ℝ (x k) (x j) • x j) := by rfl

/-- Classical solution predicate on `[0, ∞)` for the real Lohe sphere model with adaptive
couplings. -/
def IsRealLoheSphereSol (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (γ μ : ℝ)
    (Γ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (x j) (Ici 0)) ∧
  (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
  (∀ j, ∀ t > 0, HasDerivAt (x j)
    (realLoheSphereRHS Ω (fun i ↦ x i t) (fun i k ↦ κ i k t) j) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ (x j t) (x k t)) t)

theorem isRealLoheSphereSol_def :
    (@IsRealLoheSphereSol N d) = fun Ω γ μ Γ x κ ↦
      (∀ j, ContinuousOn (x j) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (x j)
        (realLoheSphereRHS Ω (fun i ↦ x i t) (fun i k ↦ κ i k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ (x j t) (x k t)) t) := by
  rfl

@[simp]
theorem isRealLoheSphereSol_iff (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (γ μ : ℝ)
    (Γ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ → ℝ) :
    IsRealLoheSphereSol Ω γ μ Γ x κ ↔
      (∀ j, ContinuousOn (x j) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (x j)
        (realLoheSphereRHS Ω (fun i ↦ x i t) (fun i k ↦ κ i k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ (x j t) (x k t)) t) := by
  rfl

/-- Canonical isometric embedding of `ℝ^{d+1}` into `ℂ^{d+1}` by coordinatewise real coercion. -/
noncomputable def realToComplexVec
    (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℂ (Fin (d + 1)) :=
  toLp 2 fun α ↦ (x α : ℂ)

theorem realToComplexVec_def :
    (@realToComplexVec d) = fun x ↦ toLp 2 fun α ↦ (x α : ℂ) := by rfl

@[simp] theorem realToComplexVec_apply (x : EuclideanSpace ℝ (Fin (d + 1))) (α : Fin (d + 1)) :
    realToComplexVec x α = (x α : ℂ) := by rfl

/-- Coordinatewise real-part projection from `ℂ^{d+1}` to `ℝ^{d+1}`. -/
noncomputable def complexToRealPart
    (z : EuclideanSpace ℂ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  toLp 2 fun α ↦ (z α).re

theorem complexToRealPart_def :
    (@complexToRealPart d) = fun z ↦ toLp 2 fun α ↦ (z α).re := by rfl

@[simp] theorem complexToRealPart_apply (z : EuclideanSpace ℂ (Fin (d + 1))) (α : Fin (d + 1)) :
    complexToRealPart z α = (z α).re := by rfl

theorem complexToRealPart_realToComplexVec (x : EuclideanSpace ℝ (Fin (d + 1))) :
    complexToRealPart (realToComplexVec x) = x := by ext α; simp

theorem realToComplexVec_complexToRealPart {z : EuclideanSpace ℂ (Fin (d + 1))}
    (hz : ∀ α, (z α).im = 0) : realToComplexVec (complexToRealPart z) = z := by
  ext α; exact Complex.ext (by simp) (by simp [hz α])

theorem inner_realToComplexVec (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    inner ℂ (realToComplexVec x) (realToComplexVec y) = (inner ℝ x y : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    realToComplexVec_apply, RCLike.star_def, Complex.conj_ofReal, star_trivial,
    Complex.ofReal_sum, Complex.ofReal_mul]

theorem norm_realToComplexVec (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖realToComplexVec x‖ = ‖x‖ := by
  have hsq : ‖realToComplexVec x‖ ^ 2 = ‖x‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Reduction of Subsystem A to the real Lohe sphere model: any solution `(z, κ)` of Subsystem A
with real initial states and a real frequency matrix projects via `complexToRealPart` to a
solution of the real Lohe sphere model with adaptive couplings. -/
theorem isRealLoheSphereSol_of_isSubsystemASol
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {γ₀ μ₀ : ℝ}
    {Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSubsystemASol Ω γ₀ μ₀ Γ₀ z κ)
    (hz0_im : ∀ j α, (z j 0 α).im = 0) (hΩ_im : ∀ α β, (Ω α β).im = 0) :
    IsRealLoheSphereSol (Ω.map Complex.re) γ₀ μ₀
      (fun x y ↦ Γ₀ (realToComplexVec x) (realToComplexVec y))
      (fun j t ↦ complexToRealPart (z j t)) κ := by
  have hz_im := subsystemA_real_propagated hsol hz0_im hΩ_im
  rcases hsol with ⟨hz_cont, hκ_cont, hz_deriv, hκ_deriv⟩
  refine ⟨fun j ↦ continuousOn_of_coord_real fun α ↦ ?_, hκ_cont, ?_, ?_⟩
  · exact Complex.continuous_re.comp_continuousOn (continuousOn_coord_complex (hz_cont j) α)
  · intro j t ht
    refine hasDerivAt_of_coord_real fun α ↦ ?_
    have hre := hasDerivAt_re (hasDerivAt_coord_complex (hz_deriv j t ht) α)
    have hvec_eq : ∀ i : Fin N, z i t = realToComplexVec (complexToRealPart (z i t)) := fun i ↦
      (realToComplexVec_complexToRealPart (hz_im t ht.le i)).symm
    have hrhs_eq : (subsystemAStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) j α).re =
        realLoheSphereRHS (Ω.map Complex.re)
          (fun i ↦ complexToRealPart (z i t)) (fun i k ↦ κ i k t) j α := by
      have hΩ_eq : ∀ α' β', Ω α' β' = ((Ω α' β').re : ℂ) := fun α' β' ↦
        Complex.ext rfl (by simp [hΩ_im α' β'])
      have hinv : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ ∧ ((N : ℂ)⁻¹).im = 0 := by
        rcases eq_or_ne N 0 with rfl | hN
        · simp
        · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
          exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
      conv_lhs => rw [show (fun i ↦ z i t) =
        fun i ↦ realToComplexVec (complexToRealPart (z i t)) from funext hvec_eq]
      rw [subsystemAStateRHS_def, realLoheSphereRHS_def]
      simp only [PiLp.add_apply, PiLp.smul_apply, piLp2_sum_apply, PiLp.sub_apply,
        inner_realToComplexVec, realToComplexVec_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.map_apply]
      conv_lhs =>
        arg 1; arg 1
        rw [Finset.sum_congr rfl fun β _ ↦ by rw [hΩ_eq α β]]
      have hpow : (((‖complexToRealPart (z j t)‖ : ℂ) ^ 2)).re =
          ‖complexToRealPart (z j t)‖ ^ 2 := by norm_cast
      simp [smul_eq_mul, hinv.1, hinv.2, Complex.re_sum, hpow]
    exact hre.congr_deriv hrhs_eq
  · intro j k t ht
    have hjk : ∀ i, realToComplexVec (complexToRealPart (z i t)) = z i t := fun i ↦
      realToComplexVec_complexToRealPart (hz_im t ht.le i)
    simpa only [hjk j, hjk k] using hκ_deriv j k t ht

end RealLoheSphereReduction

end Papers.arxiv_2101_03450

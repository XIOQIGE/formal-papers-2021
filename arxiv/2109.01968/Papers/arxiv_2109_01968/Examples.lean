module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Nicolas Garcia, Christoph Kawan, and Serdar Yüksel,
"Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints:
Refined Bounds via Splitting", arXiv:2109.01968 (v1), https://arxiv.org/abs/2109.01968.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2109_01968.CapacityBound

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Motivating Examples and Decoupling Counterexamples

Formalization of Examples 1 and 2 from Section I-B and concrete counterexamples illustrating the
decoupling condition (`IsComplementUncoupled` in `splittingGamma`) versus the uncoupled-unrestricted
index family (`unsplitGamma`) from Section III / Section IV-B of Nicolas Garcia, Christoph Kawan,
and Serdar Yüksel, *Ergodicity of Controlled Stochastic Nonlinear Systems under Information
Constraints: Refined Bounds via Splitting* (`arXiv:2109.01968v1`).

## Main declarations

- **Example 1 (diagonal linear system with stable and unstable modes)**:
  - `ex1Dynamics`, `ex1Dynamics_contDiff`, `ex1Dynamics_injective`: the 2D linear system
    $(x_{t+1}, y_{t+1}) = (2 x_t, \tfrac{1}{2} y_t) + w_t + u_t$.
  - `partialJacobianDet_univ_ex1Dynamics`, `logb_partialJacobianDet_univ_ex1Dynamics`: the full
    Jacobian determinant equals $1$, so $\log_2 |\det D f_w| = 0$ (vacuous bound $0 \le C$).
  - `mem_splittingGamma_ex1Dynamics`, `partialJacobianDet_zero_ex1Dynamics`,
    `logb_partialJacobianDet_zero_ex1Dynamics`, `ex1Dynamics_capacity_bound`: $\{0\} \in \Gamma$
    with partial Jacobian determinant $2$, recovering the tight unstable-eigenvalue bound
    $1 \le C$.
- **Example 2 (triangular nonlinear system with coupled stable state)**:
  - `ex2Dynamics`, `ex2Dynamics_contDiff`, `ex2Dynamics_injective`: the 2D triangular system
    $(x_{t+1}, y_{t+1}) = ((x_t^3 + x_t)(1 + y_t^2), \tfrac{1}{2} y_t + w_t) + u_t$.
  - `mem_splittingGamma_ex2Dynamics`, `partialJacobianDet_zero_ex2Dynamics`,
    `partialJacobianDet_univ_ex2Dynamics`, `logb_partialJacobianDet_ex2Dynamics_refinement`,
    `ex2Dynamics_capacity_bound`: $\{0\} \in \Gamma$ and
    $\log_2 |\det D f_w^{\{0\}}| = \log_2 |\det D f_w| + 1$ (strict $1$-bit refinement).
- **Counterexamples to uncoupled-unrestricted `unsplitGamma`**:
  - `coupledDiffeoDynamics`, `coupledDiffeoDynamics_contDiff`, `coupledDiffeoDynamics_injective`,
    `mem_unsplitGamma_coupledDiffeoDynamics`, `not_injective_partialMap_coupledDiffeoDynamics`,
    `not_mem_splittingGamma_coupledDiffeoDynamics`: $C^1$ global diffeomorphism on $\mathbb{R}^3$
    with $\{0, 1\} \in \Gamma_{\mathrm{unsplit}}$ whose partial map $f^{\{0,1\}}(\cdot, 0)$ fails
    to be injective, so $\{0, 1\} \notin \Gamma$.
  - `coupledLinearDynamics`, `coupledLinearDynamics_contDiff`, `coupledLinearDynamics_injective`,
    `mem_unsplitGamma_coupledLinearDynamics`, `openLoopState_coupledLinearDynamics_six`,
    `closedLoopState_coupledLinearDynamics_zero`, `isAMSErgodicWith_dirac_zero`,
    `channelCapacity_unit_lt_coupledLinearDynamics`: $6$-periodic linear system on $\mathbb{R}^2$
    with $\{0\} \in \Gamma_{\mathrm{unsplit}}$ and $\log_2 |\det D f^{\{0\}}| = 1 > 0 =
    \log_2 |\mathrm{Unit}|$ under a stationary ergodic zero-state trajectory.

## Source correspondence

Corresponds to `GKYJournal2021.tex` (`arXiv:2109.01968v1`):
- Section I-B, Example 1 (`\label{ex1bd}`, lines 187--196): `ex1Dynamics`,
  `partialJacobianDet_univ_ex1Dynamics`, `mem_splittingGamma_ex1Dynamics`,
  `logb_partialJacobianDet_zero_ex1Dynamics`.
- Section I-B, Example 2 (`\label{ex2bd}`, lines 198--216): `ex2Dynamics`,
  `mem_splittingGamma_ex2Dynamics`, `logb_partialJacobianDet_ex2Dynamics_refinement`.
- Section III assumption (v) & Section IV-B (lines 257, 464--505): `coupledDiffeoDynamics`,
  `coupledLinearDynamics`.

## Formalization Notes

In `arXiv:2109.01968v1`, assumption (v) defines $\Gamma$ (`unsplitGamma`) solely via uniform
positivity of $|\det D f_w^p|$, whereas the volume-growth recursion in Section IV-B (lines 464--505)
requires the partial maps $f_{w_t}^p(\cdot, y_t)$ along a $p$-independent complement trajectory
$y_t$ to be injective. `coupledDiffeoDynamics` shows that a global $C^1$ diffeomorphism in
`unsplitGamma` can have a non-injective partial map $f^p(\cdot, 0)$, and `coupledLinearDynamics`
shows that the unsplit bound
$\max_{p \in \Gamma_{\mathrm{unsplit}}} \int \log_2 |\det D f_w^p| \le C$ fails ($1 > 0$) for an
AMS-ergodic closed-loop trajectory over a $1$-symbol channel.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2109_01968

/-! ### Jacobian determinant and coordinate-splitting helpers -/

section Helpers

private lemma fderiv_det_eq_matrix_det {m : ℕ} {h : (Fin m → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin m → ℝ} {L : Fin m → (Fin m → ℝ) →L[ℝ] ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hderiv : ∀ i : Fin m, HasFDerivAt (fun x ↦ h x i) (L i) x₀)
    (hentry : ∀ i j : Fin m, L i (Pi.single j 1) = A i j) :
    (fderiv ℝ h x₀).det = A.det := by
  have hf : HasFDerivAt h (ContinuousLinearMap.pi L) x₀ := hasFDerivAt_pi.mpr hderiv
  rw [hf.fderiv]
  change (ContinuousLinearMap.pi L).toLinearMap.det = A.det
  let b := Pi.basisFun ℝ (Fin m)
  rw [← LinearMap.det_toMatrix b]
  congr 1; ext i j; simp [b, hentry]

private lemma det_matrix_fin_one_eq {n : ℕ} (hn : n = 1) (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det = A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  subst hn; exact Matrix.det_fin_one A

private lemma det_matrix_fin_two_eq {n : ℕ} (hn : n = 2) (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det =
      A ⟨0, by omega⟩ ⟨0, by omega⟩ * A ⟨1, by omega⟩ ⟨1, by omega⟩ -
        A ⟨0, by omega⟩ ⟨1, by omega⟩ * A ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  subst hn; exact Matrix.det_fin_two A

private lemma orderEmb_fin2_zero :
    ({0} : Finset (Fin 2)).orderEmbOfFin rfl ⟨0, by decide⟩ = 0 :=
  Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({0} : Finset (Fin 2)) rfl ⟨0, by decide⟩)

private lemma orderEmb_fin2_zero_compl :
    ({0} : Finset (Fin 2))ᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ = 1 := by
  have hm := Finset.orderEmbOfFin_mem ({0} : Finset (Fin 2))ᶜ rfl ⟨0, by decide⟩
  generalize ({0} : Finset (Fin 2))ᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ = v at hm ⊢
  fin_cases v <;> simp_all

private lemma coordSplitEquiv_symm_fin2_zero
    (x : Fin #({0} : Finset (Fin 2)) → ℝ) (y : Fin #(({0} : Finset (Fin 2))ᶜ) → ℝ) :
    (coordSplitEquiv ({0} : Finset (Fin 2))).symm (x, y) =
      ![x ⟨0, by decide⟩, y ⟨0, by decide⟩] := by
  apply (coordSplitEquiv ({0} : Finset (Fin 2))).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  · fin_cases i; dsimp [coordSplitEquiv_apply, coordProj_apply]; rw [orderEmb_fin2_zero]; rfl
  · fin_cases i; dsimp [coordSplitEquiv_apply, coordProj_apply]; rw [orderEmb_fin2_zero_compl]; rfl

private lemma partialMap_fin2_zero (g : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (y : Fin #(({0} : Finset (Fin 2))ᶜ) → ℝ) (x : Fin #({0} : Finset (Fin 2)) → ℝ) :
    partialMap ({0} : Finset (Fin 2)) g y x = ![g ![x ⟨0, by decide⟩, y ⟨0, by decide⟩] 0] := by
  ext i; fin_cases i
  dsimp [partialMap_apply, coordProj_apply]
  rw [coordSplitEquiv_symm_fin2_zero, orderEmb_fin2_zero]; rfl

private lemma orderEmb_fin3_pair :
    ({0, 1} : Finset (Fin 3)).orderEmbOfFin rfl ⟨0, by decide⟩ = 0 ∧
      ({0, 1} : Finset (Fin 3)).orderEmbOfFin rfl ⟨1, by decide⟩ = 1 := by
  let p : Finset (Fin 3) := {0, 1}
  have hm0 : p.orderEmbOfFin rfl ⟨0, by decide⟩ ∈ p := Finset.orderEmbOfFin_mem p rfl ⟨0, by decide⟩
  have hm1 : p.orderEmbOfFin rfl ⟨1, by decide⟩ ∈ p := Finset.orderEmbOfFin_mem p rfl ⟨1, by decide⟩
  have hlt : p.orderEmbOfFin rfl ⟨0, by decide⟩ < p.orderEmbOfFin rfl ⟨1, by decide⟩ :=
    (p.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide))
  simp only [p, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · exfalso; rw [h0, h1] at hlt; exact lt_irrefl _ hlt
  · exact ⟨h0, h1⟩
  · exfalso; rw [h0, h1] at hlt; exact absurd hlt (by decide)
  · exfalso; rw [h0, h1] at hlt; exact lt_irrefl _ hlt

private lemma orderEmb_fin3_pair_compl :
    ({0, 1} : Finset (Fin 3))ᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ = 2 := by
  have hm := Finset.orderEmbOfFin_mem ({0, 1} : Finset (Fin 3))ᶜ rfl ⟨0, by decide⟩
  generalize ({0, 1} : Finset (Fin 3))ᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ = v at hm ⊢
  fin_cases v <;> simp_all

private lemma coordSplitEquiv_symm_fin3_pair
    (x : Fin #({0, 1} : Finset (Fin 3)) → ℝ) (y : Fin #(({0, 1} : Finset (Fin 3))ᶜ) → ℝ) :
    (coordSplitEquiv ({0, 1} : Finset (Fin 3))).symm (x, y) =
      ![x ⟨0, by decide⟩, x ⟨1, by decide⟩, y ⟨0, by decide⟩] := by
  obtain ⟨hp0, hp1⟩ := orderEmb_fin3_pair
  have hc0 := orderEmb_fin3_pair_compl
  apply (coordSplitEquiv ({0, 1} : Finset (Fin 3))).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  · fin_cases i
    · dsimp [coordSplitEquiv_apply, coordProj_apply]; rw [hp0]; rfl
    · dsimp [coordSplitEquiv_apply, coordProj_apply]; rw [hp1]; rfl
  · fin_cases i; dsimp [coordSplitEquiv_apply, coordProj_apply]; rw [hc0]; rfl

private lemma partialMap_fin3_pair (g : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (y : Fin #(({0, 1} : Finset (Fin 3))ᶜ) → ℝ) (x : Fin #({0, 1} : Finset (Fin 3)) → ℝ) :
    partialMap ({0, 1} : Finset (Fin 3)) g y x =
      ![g ![x ⟨0, by decide⟩, x ⟨1, by decide⟩, y ⟨0, by decide⟩] 0,
        g ![x ⟨0, by decide⟩, x ⟨1, by decide⟩, y ⟨0, by decide⟩] 1] := by
  obtain ⟨hp0, hp1⟩ := orderEmb_fin3_pair
  ext i; fin_cases i
  · dsimp [partialMap_apply, coordProj_apply]; rw [coordSplitEquiv_symm_fin3_pair, hp0]; rfl
  · dsimp [partialMap_apply, coordProj_apply]; rw [coordSplitEquiv_symm_fin3_pair, hp1]; rfl

end Helpers

/-! ### Example 1: 2D linear system with stable and unstable modes -/

section Example1

/-- Plant dynamics $f(z, w) = (2 z_0 + w_0, \tfrac{1}{2} z_1 + w_1)$ of Example 1
(`\label{ex1bd}`, lines 187--196 of `GKYJournal2021.tex`). -/
noncomputable def ex1Dynamics (zw : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![2 * zw.1 0 + zw.2 0, (1 / 2 : ℝ) * zw.1 1 + zw.2 1]

/-- For every noise vector `w`, `z ↦ ex1Dynamics (z, w)` is $C^1$. -/
theorem ex1Dynamics_contDiff (w : Fin 2 → ℝ) :
    ContDiff ℝ 1 (fun z ↦ ex1Dynamics (z, w)) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · simpa [ex1Dynamics] using
      ((contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff).add
        contDiff_const)
  · simpa [ex1Dynamics] using
      ((contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).add
        contDiff_const)

/-- For every noise vector `w`, `z ↦ ex1Dynamics (z, w)` is injective. -/
theorem ex1Dynamics_injective (w : Fin 2 → ℝ) :
    Function.Injective (fun z ↦ ex1Dynamics (z, w)) := by
  intro z₁ z₂ h; ext i; fin_cases i <;> dsimp
  · have h0 := congrFun h 0; simp only [ex1Dynamics, Matrix.cons_val_zero] at h0; linarith
  · have h1 := congrFun h 1
    simp only [ex1Dynamics, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1; linarith

/-- The full Jacobian determinant of `ex1Dynamics (·, w)` is identically `1`. -/
theorem partialJacobianDet_univ_ex1Dynamics (w z : Fin 2 → ℝ) :
    partialJacobianDet Finset.univ (fun z' ↦ ex1Dynamics (z', w)) z = 1 := by
  rw [partialJacobianDet_univ]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 2 else 1 / 2) else 0
  let L : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ if i = 0 then (2 : ℝ) • p0 else (1 / 2 : ℝ) • p1
  have hdet : (fderiv ℝ (fun z' ↦ ex1Dynamics (z', w)) z).det = A.det := by
    refine fderiv_det_eq_matrix_det (L := L) (A := A) (fun i ↦ ?_) (fun i j ↦ ?_)
    · fin_cases i
      · simpa [ex1Dynamics, L, p0] using (p0.hasFDerivAt.const_mul (2 : ℝ)).add_const (w 0)
      · simpa [ex1Dynamics, L, p1] using (p1.hasFDerivAt.const_mul (1 / 2 : ℝ)).add_const (w 1)
    · fin_cases i <;> fin_cases j <;> simp [L, A, p0, p1]
  rw [hdet, Matrix.det_fin_two]; simp [A]

/-- On the full coordinate set `Finset.univ`, `Real.logb 2 |det D f_w(z)| = 0`, showing that the
unsplit capacity lower bound `0 ≤ C` is vacuous for Example 1. -/
theorem logb_partialJacobianDet_univ_ex1Dynamics (w z : Fin 2 → ℝ) :
    Real.logb 2 |partialJacobianDet Finset.univ (fun z' ↦ ex1Dynamics (z', w)) z| = 0 := by
  rw [partialJacobianDet_univ_ex1Dynamics, abs_one, Real.logb_one]

/-- The partial Jacobian determinant of `ex1Dynamics` on the unstable coordinate `{0}` is `2`. -/
theorem partialJacobianDet_zero_ex1Dynamics (w z : Fin 2 → ℝ) :
    partialJacobianDet ({0} : Finset (Fin 2)) (fun z' ↦ ex1Dynamics (z', w)) z = 2 := by
  rw [partialJacobianDet_def]
  let p0 : (Fin #({0} : Finset (Fin 2)) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, by decide⟩
  let A : Matrix (Fin #({0} : Finset (Fin 2))) (Fin #({0} : Finset (Fin 2))) ℝ :=
    Matrix.of fun _ _ ↦ 2
  let L : Fin #({0} : Finset (Fin 2)) → (Fin #({0} : Finset (Fin 2)) → ℝ) →L[ℝ] ℝ :=
    fun _ ↦ (2 : ℝ) • p0
  have hdet :
      (fderiv ℝ (partialMap ({0} : Finset (Fin 2)) (fun z' ↦ ex1Dynamics (z', w))
        (coordProj ({0} : Finset (Fin 2))ᶜ z))
        (coordProj ({0} : Finset (Fin 2)) z)).det = A.det := by
    refine fderiv_det_eq_matrix_det (L := L) (A := A) (fun i ↦ ?_) (fun i j ↦ ?_)
    · fin_cases i
      simp only [partialMap_fin2_zero]
      convert (p0.hasFDerivAt.const_mul (2 : ℝ)).add_const (w 0) using 1
      ext x; simp only [ex1Dynamics, p0, ContinuousLinearMap.proj_apply]; rfl
    · fin_cases i; fin_cases j; simp [L, A, p0]
  rw [hdet, det_matrix_fin_one_eq (n := #({0} : Finset (Fin 2))) rfl]; rfl

/-- In Example 1, the unstable coordinate singleton `{0}` belongs to `splittingGamma ex1Dynamics`.
-/
theorem mem_splittingGamma_ex1Dynamics :
    ({0} : Finset (Fin 2)) ∈ splittingGamma ex1Dynamics := by
  rw [mem_splittingGamma_iff]
  refine ⟨⟨⟨0, Finset.mem_singleton_self 0⟩, 1, zero_lt_one, fun z w ↦ ?_⟩, fun w x₁ x₂ y ↦ ?_⟩
  · rw [partialJacobianDet_zero_ex1Dynamics]; norm_num
  · ext i; fin_cases i; dsimp [coordProj_apply]
    rw [coordSplitEquiv_symm_fin2_zero, coordSplitEquiv_symm_fin2_zero, orderEmb_fin2_zero_compl]
    simp [ex1Dynamics]

/-- Evaluating `Real.logb 2 |partialJacobianDet {0} ...|` in Example 1 recovers the tight
unstable-eigenvalue capacity bound `1 ≤ C`. -/
theorem logb_partialJacobianDet_zero_ex1Dynamics (w z : Fin 2 → ℝ) :
    Real.logb 2
      |partialJacobianDet ({0} : Finset (Fin 2)) (fun z' ↦ ex1Dynamics (z', w)) z| = 1 := by
  rw [partialJacobianDet_zero_ex1Dynamics, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- Applying `capacity_bound_of_mem_splittingGamma` on `{0}` to Example 1 yields
`1 ≤ channelCapacity 𝓜` whenever a causal policy renders the closed-loop system AMS ergodic. -/
theorem ex1Dynamics_capacity_bound {N' : ℕ} {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype 𝓜]
    (B : Matrix (Fin 2) (Fin N') ℝ) (γ : CodingControlPolicy 2 N' 𝓜)
    {x₀ : Ω → Fin 2 → ℝ} {w : ℕ → Ω → Fin 2 → ℝ} {ν : Measure (Fin 2 → ℝ)}
    {Q : Measure (ℕ → Fin 2 → ℝ)}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState ex1Dynamics B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    (hcond : HasCondBoundedDensity ({0} : Finset (Fin 2)) x₀ P) :
    1 ≤ channelCapacity 𝓜 := by
  have hQ_prob : IsProbabilityMeasure Q :=
    ((isAMSErgodicWith_iff _ _).mp hAMS).1.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [← hν 0, Measure.map_apply (hw 0) MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  have hf : Measurable ex1Dynamics := by
    refine Continuous.measurable (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_const.mul ((continuous_apply 0).comp continuous_fst)).add
        ((continuous_apply 0).comp continuous_snd)
    · exact (continuous_const.mul ((continuous_apply 1).comp continuous_fst)).add
        ((continuous_apply 1).comp continuous_snd)
  have hbound :=
    (capacity_bound_of_mem_splittingGamma B γ hf hx₀ hw hind_w hν hind_x₀
      ex1Dynamics_contDiff ex1Dynamics_injective hAMS mem_splittingGamma_ex1Dynamics hcond).2
  have hconst :
      (fun zw : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        Real.logb 2
          |partialJacobianDet ({0} : Finset (Fin 2))
            (fun z' ↦ ex1Dynamics (z', zw.2)) zw.1|) = fun _ ↦ (1 : ℝ) := by
    ext zw
    exact logb_partialJacobianDet_zero_ex1Dynamics zw.2 zw.1
  rw [hconst, integral_const, probReal_univ, one_smul] at hbound
  exact hbound

end Example1

/-! ### Example 2: 2D triangular nonlinear system -/

section Example2

/-- Plant dynamics $f(z, w) = ((z_0^3 + z_0)(1 + z_1^2), \tfrac{1}{2} z_1 + w)$ of Example 2
(`\label{ex2bd}`, lines 198--216 of `GKYJournal2021.tex`). -/
noncomputable def ex2Dynamics (zw : (Fin 2 → ℝ) × ℝ) : Fin 2 → ℝ :=
  ![((zw.1 0) ^ 3 + zw.1 0) * (1 + (zw.1 1) ^ 2), (1 / 2 : ℝ) * zw.1 1 + zw.2]

/-- For every scalar noise value `w`, `z ↦ ex2Dynamics (z, w)` is $C^1$. -/
theorem ex2Dynamics_contDiff (w : ℝ) :
    ContDiff ℝ 1 (fun z ↦ ex2Dynamics (z, w)) := by
  let c0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  let c1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  rw [contDiff_pi]; intro i; fin_cases i
  · simpa [ex2Dynamics] using ((c0.pow 3).add c0).mul (contDiff_const.add (c1.pow 2))
  · simpa [ex2Dynamics] using (contDiff_const.mul c1).add contDiff_const

/-- For every scalar noise value `w`, `z ↦ ex2Dynamics (z, w)` is globally injective. -/
theorem ex2Dynamics_injective (w : ℝ) :
    Function.Injective (fun z ↦ ex2Dynamics (z, w)) := by
  intro z₁ z₂ h
  have h1 := congrFun h 1
  simp only [ex2Dynamics, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  have hy : z₁ 1 = z₂ 1 := by linarith
  have h0 := congrFun h 0; simp only [ex2Dynamics, Matrix.cons_val_zero, hy] at h0
  have hpos : 0 < 1 + (z₂ 1) ^ 2 := by positivity
  have hcube : (z₁ 0) ^ 3 + z₁ 0 = (z₂ 0) ^ 3 + z₂ 0 := mul_right_cancel₀ hpos.ne' h0
  have hfact : ((z₁ 0) - z₂ 0) * ((z₁ 0) ^ 2 + z₁ 0 * z₂ 0 + (z₂ 0) ^ 2 + 1) = 0 := by
    linear_combination hcube
  have hquad : 0 < (z₁ 0) ^ 2 + z₁ 0 * z₂ 0 + (z₂ 0) ^ 2 + 1 := by
    nlinarith [sq_nonneg (z₁ 0 + z₂ 0 / 2), sq_nonneg (z₂ 0)]
  have hx : z₁ 0 = z₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hquad.ne')
  ext i; fin_cases i
  · exact hx
  · exact hy

/-- Partial Jacobian determinant of `ex2Dynamics` on `{0}`:
$\det D f_w^{\{0\}}(z) = (3 z_0^2 + 1)(1 + z_1^2)$. -/
theorem partialJacobianDet_zero_ex2Dynamics (w : ℝ) (z : Fin 2 → ℝ) :
    partialJacobianDet ({0} : Finset (Fin 2)) (fun z' ↦ ex2Dynamics (z', w)) z =
      (3 * (z 0) ^ 2 + 1) * (1 + (z 1) ^ 2) := by
  rw [partialJacobianDet_def]
  let p0 : (Fin #({0} : Finset (Fin 2)) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, by decide⟩
  let d : ℝ := (3 * (z 0) ^ 2 + 1) * (1 + (z 1) ^ 2)
  let A : Matrix (Fin #({0} : Finset (Fin 2))) (Fin #({0} : Finset (Fin 2))) ℝ :=
    Matrix.of fun _ _ ↦ d
  let L : Fin #({0} : Finset (Fin 2)) → (Fin #({0} : Finset (Fin 2)) → ℝ) →L[ℝ] ℝ :=
    fun _ ↦ d • p0
  have hdet :
      (fderiv ℝ (partialMap ({0} : Finset (Fin 2)) (fun z' ↦ ex2Dynamics (z', w))
        (coordProj ({0} : Finset (Fin 2))ᶜ z))
        (coordProj ({0} : Finset (Fin 2)) z)).det = A.det := by
    refine fderiv_det_eq_matrix_det (L := L) (A := A) (fun i ↦ ?_) (fun i j ↦ ?_)
    · fin_cases i
      simp only [partialMap_fin2_zero]
      let x₀ : Fin #({0} : Finset (Fin 2)) → ℝ := coordProj ({0} : Finset (Fin 2)) z
      have hx₀ : x₀ ⟨0, by decide⟩ = z 0 := by dsimp [x₀, coordProj_apply]; rw [orderEmb_fin2_zero]
      have hy₀ : (coordProj ({0} : Finset (Fin 2))ᶜ z) ⟨0, by decide⟩ = z 1 := by
        dsimp [coordProj_apply]; rw [orderEmb_fin2_zero_compl]
      have hproj : HasFDerivAt (fun x : Fin #({0} : Finset (Fin 2)) → ℝ ↦ x ⟨0, by decide⟩)
          p0 x₀ := p0.hasFDerivAt
      have hpow3 : HasFDerivAt (fun x : Fin #({0} : Finset (Fin 2)) → ℝ ↦ (x ⟨0, by decide⟩) ^ 3)
          (((3 : ℝ) * (x₀ ⟨0, by decide⟩) ^ 2) • p0) x₀ := by
        simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one] using
          (hasDerivAt_pow 3 (x₀ ⟨0, by decide⟩)).comp_hasFDerivAt x₀ hproj
      have hcub : HasFDerivAt
          (fun x : Fin #({0} : Finset (Fin 2)) → ℝ ↦ (x ⟨0, by decide⟩) ^ 3 + x ⟨0, by decide⟩)
          (((3 : ℝ) * (x₀ ⟨0, by decide⟩) ^ 2 + 1) • p0) x₀ := by
        convert hpow3.add hproj using 1; ext v; simp [add_smul]
      have hmul := hcub.mul_const (1 + (z 1) ^ 2)
      have hscale : (1 + (z 1) ^ 2) • (((3 : ℝ) * (x₀ ⟨0, by decide⟩) ^ 2 + 1) • p0) =
          L ⟨0, by decide⟩ := by ext v; simp [L, d, hx₀]; ring
      rw [hscale] at hmul
      convert hmul using 1
      ext x
      change ((x ⟨0, by decide⟩) ^ 3 + x ⟨0, by decide⟩) *
          (1 + ((coordProj ({0} : Finset (Fin 2))ᶜ z) ⟨0, by decide⟩) ^ 2) =
        ((x ⟨0, by decide⟩) ^ 3 + x ⟨0, by decide⟩) * (1 + (z 1) ^ 2)
      rw [hy₀]
    · fin_cases i; fin_cases j; simp [L, A, p0]
  rw [hdet, det_matrix_fin_one_eq (n := #({0} : Finset (Fin 2))) rfl]; rfl

/-- In Example 2, `{0} ∈ splittingGamma ex2Dynamics`: the complement `{1}` is uncoupled from `{0}`
and $|\det D f_w^{\{0\}}(z)| = (3 z_0^2 + 1)(1 + z_1^2) \ge 1 > \tfrac{1}{2} > 0$. -/
theorem mem_splittingGamma_ex2Dynamics :
    ({0} : Finset (Fin 2)) ∈ splittingGamma ex2Dynamics := by
  rw [mem_splittingGamma_iff]
  refine ⟨⟨⟨0, Finset.mem_singleton_self 0⟩, 1 / 2, by norm_num, fun z w ↦ ?_⟩, fun w x₁ x₂ y ↦ ?_⟩
  · rw [partialJacobianDet_zero_ex2Dynamics]
    have hpos : 0 < (3 * (z 0) ^ 2 + 1) * (1 + (z 1) ^ 2) := by positivity
    rw [abs_of_pos hpos]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  · ext i; fin_cases i; dsimp [coordProj_apply]
    rw [coordSplitEquiv_symm_fin2_zero, coordSplitEquiv_symm_fin2_zero, orderEmb_fin2_zero_compl]
    simp [ex2Dynamics]

/-- Full Jacobian determinant of `ex2Dynamics` on `Finset.univ`:
$\det D f_w(z) = \tfrac{1}{2} (3 z_0^2 + 1)(1 + z_1^2)$. -/
theorem partialJacobianDet_univ_ex2Dynamics (w : ℝ) (z : Fin 2 → ℝ) :
    partialJacobianDet Finset.univ (fun z' ↦ ex2Dynamics (z', w)) z =
      (1 / 2 : ℝ) * ((3 * (z 0) ^ 2 + 1) * (1 + (z 1) ^ 2)) := by
  rw [partialJacobianDet_univ]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let a00 : ℝ := (3 * (z 0) ^ 2 + 1) * (1 + (z 1) ^ 2)
  let a01 : ℝ := ((z 0) ^ 3 + z 0) * (2 * z 1)
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a00 else a01) else (if j = 0 then 0 else 1 / 2)
  let L : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦
    if i = 0 then a00 • p0 + a01 • p1 else (1 / 2 : ℝ) • p1
  have hdet : (fderiv ℝ (fun z' ↦ ex2Dynamics (z', w)) z).det = A.det := by
    refine fderiv_det_eq_matrix_det (L := L) (A := A) (fun i ↦ ?_) (fun i j ↦ ?_)
    · fin_cases i
      · have hp0 : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ z' 0) p0 z := p0.hasFDerivAt
        have hp1 : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ z' 1) p1 z := p1.hasFDerivAt
        have hpow3 : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ (z' 0) ^ 3)
            (((3 : ℝ) * (z 0) ^ 2) • p0) z := by
          simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one] using
            (hasDerivAt_pow 3 (z 0)).comp_hasFDerivAt z hp0
        have hf1 : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ (z' 0) ^ 3 + z' 0)
            (((3 : ℝ) * (z 0) ^ 2 + 1) • p0) z := by
          convert hpow3.add hp0 using 1; ext v; simp [add_smul]
        have hf2 : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ 1 + (z' 1) ^ 2)
            (((2 : ℝ) * z 1) • p1) z := by
          have hsq : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ (z' 1) ^ 2)
              (((2 : ℝ) * z 1) • p1) z := by
            simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
              (hasDerivAt_pow 2 (z 1)).comp_hasFDerivAt z hp1
          simpa using hsq.const_add (1 : ℝ)
        have hmul := hf1.mul hf2
        have hlin : ((z 0) ^ 3 + z 0) • (((2 : ℝ) * z 1) • p1) +
            (1 + (z 1) ^ 2) • (((3 : ℝ) * (z 0) ^ 2 + 1) • p0) = L 0 := by
          ext v; simp [L, a00, a01]; ring
        rw [hlin] at hmul
        convert hmul using 1
        · ext x; rfl
        · rfl
      · simpa [ex2Dynamics, L, p1] using (p1.hasFDerivAt.const_mul (1 / 2 : ℝ)).add_const w
    · fin_cases i <;> fin_cases j <;> simp [L, A, p0, p1]
  rw [hdet, Matrix.det_fin_two]; simp [A, a00]; ring

/-- Strict $1$-bit refinement in Example 2: for every state `z` and noise `w`,
$\log_2 |\det D f_w^{\{0\}}(z)| = \log_2 |\det D f_w(z)| + 1$. -/
theorem logb_partialJacobianDet_ex2Dynamics_refinement (w : ℝ) (z : Fin 2 → ℝ) :
    Real.logb 2 |partialJacobianDet ({0} : Finset (Fin 2)) (fun z' ↦ ex2Dynamics (z', w)) z| =
      Real.logb 2 |partialJacobianDet Finset.univ (fun z' ↦ ex2Dynamics (z', w)) z| + 1 := by
  rw [partialJacobianDet_zero_ex2Dynamics, partialJacobianDet_univ_ex2Dynamics]
  set D : ℝ := (3 * (z 0) ^ 2 + 1) * (1 + (z 1) ^ 2)
  have hD : 0 < D := by positivity
  have hhalf : 0 < (1 / 2 : ℝ) * D := by positivity
  rw [abs_of_pos hD, abs_of_pos hhalf]
  have hsplit : D = 2 * ((1 / 2 : ℝ) * D) := by ring
  conv_lhs => rw [hsplit]
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hhalf.ne',
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- Applying `capacity_bound_of_mem_splittingGamma` and `hasCondBoundedDensity_of_iIndepFun` to
Example 2 yields Bochner integrability and the sharpened capacity bound
`∫ zw, Real.logb 2 ((3 * (zw.1 0) ^ 2 + 1) * (1 + (zw.1 1) ^ 2)) ∂((coordMarginal Q).prod ν) ≤ C`.
-/
theorem ex2Dynamics_capacity_bound {N' : ℕ} {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype 𝓜]
    (B : Matrix (Fin 2) (Fin N') ℝ) (γ : CodingControlPolicy 2 N' 𝓜)
    {x₀ : Ω → Fin 2 → ℝ} {w : ℕ → Ω → ℝ} {ν : Measure ℝ}
    {Q : Measure (ℕ → Fin 2 → ℝ)}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_coord : iIndepFun (fun i ω ↦ x₀ ω i) P)
    (hbd_coord : ∀ i : Fin 2, AdmitsBoundedDensity (P.map (fun ω ↦ x₀ ω i)))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState ex2Dynamics B γ (x₀ ω) (fun r ↦ w r ω) t)) Q) :
    Integrable
        (fun zw : (Fin 2 → ℝ) × ℝ ↦
          Real.logb 2 ((3 * (zw.1 0) ^ 2 + 1) * (1 + (zw.1 1) ^ 2)))
        ((coordMarginal Q).prod ν) ∧
      ∫ zw : (Fin 2 → ℝ) × ℝ,
        Real.logb 2 ((3 * (zw.1 0) ^ 2 + 1) * (1 + (zw.1 1) ^ 2))
          ∂((coordMarginal Q).prod ν) ≤ channelCapacity 𝓜 := by
  have hf : Measurable ex2Dynamics := by
    refine Continuous.measurable (continuous_pi fun i ↦ ?_)
    fin_cases i
    · have hc0 : Continuous (fun zw : (Fin 2 → ℝ) × ℝ ↦ zw.1 0) :=
        (continuous_apply 0).comp continuous_fst
      have hc1 : Continuous (fun zw : (Fin 2 → ℝ) × ℝ ↦ zw.1 1) :=
        (continuous_apply 1).comp continuous_fst
      exact ((hc0.pow 3).add hc0).mul (continuous_const.add (hc1.pow 2))
    · exact (continuous_const.mul ((continuous_apply 1).comp continuous_fst)).add continuous_snd
  have hcond := hasCondBoundedDensity_of_iIndepFun hx₀ hind_coord hbd_coord
  have hbound :=
    capacity_bound_of_mem_splittingGamma B γ hf hx₀ hw hind_w hν hind_x₀
      ex2Dynamics_contDiff ex2Dynamics_injective hAMS mem_splittingGamma_ex2Dynamics (hcond {0})
  have heq :
      (fun zw : (Fin 2 → ℝ) × ℝ ↦
        Real.logb 2
          |partialJacobianDet ({0} : Finset (Fin 2))
            (fun z' ↦ ex2Dynamics (z', zw.2)) zw.1|) =
        fun zw : (Fin 2 → ℝ) × ℝ ↦
          Real.logb 2 ((3 * (zw.1 0) ^ 2 + 1) * (1 + (zw.1 1) ^ 2)) := by
    ext zw
    rw [partialJacobianDet_zero_ex2Dynamics, abs_of_pos (by positivity)]
  rwa [heq] at hbound

end Example2

/-! ### Erratum Counterexample A: global diffeomorphism in `unsplitGamma` with non-injective slice
-/

section CounterexampleA

/-- $3$-dimensional noise-free $C^1$ global diffeomorphism
$f(z) = (e^{z_0} \cos(z_1 e^{-2 z_0}), e^{z_0} \sin(z_1 e^{-2 z_0}),
\tfrac{1}{2} z_1 e^{-2 z_0} + \arctan(z_2))$
whose partial map $f^{\{0, 1\}}(\cdot, 0)$ wraps the plane around the punctured plane infinitely
many times. -/
noncomputable def coupledDiffeoDynamics (zw : (Fin 3 → ℝ) × Unit) : Fin 3 → ℝ :=
  ![Real.exp (zw.1 0) * Real.cos (zw.1 1 * Real.exp (-2 * zw.1 0)),
    Real.exp (zw.1 0) * Real.sin (zw.1 1 * Real.exp (-2 * zw.1 0)),
    (1 / 2 : ℝ) * (zw.1 1 * Real.exp (-2 * zw.1 0)) + Real.arctan (zw.1 2)]

/-- `z ↦ coupledDiffeoDynamics (z, w)` is $C^1$ on `Fin 3 → ℝ`. -/
theorem coupledDiffeoDynamics_contDiff (w : Unit) :
    ContDiff ℝ 1 (fun z ↦ coupledDiffeoDynamics (z, w)) := by
  let c0 : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
  let c1 : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
  let c2 : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
  have hθ : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1 * Real.exp (-2 * z 0)) :=
    c1.mul (Real.contDiff_exp.comp (contDiff_const.mul c0))
  rw [contDiff_pi]; intro i; fin_cases i
  · simpa [coupledDiffeoDynamics] using (Real.contDiff_exp.comp c0).mul (Real.contDiff_cos.comp hθ)
  · simpa [coupledDiffeoDynamics] using (Real.contDiff_exp.comp c0).mul (Real.contDiff_sin.comp hθ)
  · simpa [coupledDiffeoDynamics] using (contDiff_const.mul hθ).add (Real.contDiff_arctan.comp c2)

/-- `z ↦ coupledDiffeoDynamics (z, w)` is globally injective on `Fin 3 → ℝ`. -/
theorem coupledDiffeoDynamics_injective (w : Unit) :
    Function.Injective (fun z ↦ coupledDiffeoDynamics (z, w)) := by
  intro z₁ z₂ h
  let θ₁ : ℝ := z₁ 1 * Real.exp (-2 * z₁ 0)
  let θ₂ : ℝ := z₂ 1 * Real.exp (-2 * z₂ 0)
  have h0 : Real.exp (z₁ 0) * Real.cos θ₁ = Real.exp (z₂ 0) * Real.cos θ₂ := congrFun h 0
  have h1 : Real.exp (z₁ 0) * Real.sin θ₁ = Real.exp (z₂ 0) * Real.sin θ₂ := congrFun h 1
  have h2 : (1 / 2 : ℝ) * θ₁ + Real.arctan (z₁ 2) = (1 / 2 : ℝ) * θ₂ + Real.arctan (z₂ 2) :=
    congrFun h 2
  have hsq : (Real.exp (z₁ 0)) ^ 2 = (Real.exp (z₂ 0)) ^ 2 := by
    calc (Real.exp (z₁ 0)) ^ 2
        = (Real.exp (z₁ 0)) ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = (Real.exp (z₁ 0) * Real.cos θ₁) ^ 2 + (Real.exp (z₁ 0) * Real.sin θ₁) ^ 2 := by ring
      _ = (Real.exp (z₂ 0) * Real.cos θ₂) ^ 2 + (Real.exp (z₂ 0) * Real.sin θ₂) ^ 2 := by
          rw [h0, h1]
      _ = (Real.exp (z₂ 0)) ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) := by ring
      _ = (Real.exp (z₂ 0)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hexp_eq : Real.exp (z₁ 0) = Real.exp (z₂ 0) := by
    have he1 : 0 < Real.exp (z₁ 0) := Real.exp_pos _
    have he2 : 0 < Real.exp (z₂ 0) := Real.exp_pos _
    nlinarith
  have hz0 : z₁ 0 = z₂ 0 := Real.exp_injective hexp_eq
  have hcos : Real.cos θ₁ = Real.cos θ₂ :=
    mul_left_cancel₀ (Real.exp_ne_zero _) (h0.trans (by rw [hexp_eq]))
  have hsin : Real.sin θ₁ = Real.sin θ₂ :=
    mul_left_cancel₀ (Real.exp_ne_zero _) (h1.trans (by rw [hexp_eq]))
  have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hat1_lt : Real.arctan (z₁ 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hat1_gt : -(Real.pi / 2) < Real.arctan (z₁ 2) := Real.neg_pi_div_two_lt_arctan _
  have hat2_lt : Real.arctan (z₂ 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hat2_gt : -(Real.pi / 2) < Real.arctan (z₂ 2) := Real.neg_pi_div_two_lt_arctan _
  have hdiff_lo : -(2 * Real.pi) < θ₁ - θ₂ := by linarith
  have hdiff_hi : θ₁ - θ₂ < 2 * Real.pi := by linarith
  have hθ : θ₁ = θ₂ :=
    sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hdiff_lo hdiff_hi).mp hcos_sub)
  have hz1 : z₁ 1 = z₂ 1 := by
    have hmul : z₁ 1 * Real.exp (-2 * z₂ 0) = z₂ 1 * Real.exp (-2 * z₂ 0) := by
      simpa [θ₁, θ₂, hz0] using hθ
    exact mul_right_cancel₀ (Real.exp_ne_zero _) hmul
  have hz2 : z₁ 2 = z₂ 2 := by
    have hat_eq : Real.arctan (z₁ 2) = Real.arctan (z₂ 2) := by linarith
    exact Real.arctan_injective hat_eq
  ext i; fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2

/-- On `p = {0, 1}`, the partial Jacobian determinant of `coupledDiffeoDynamics` is identically
`1`. -/
theorem partialJacobianDet_pair_coupledDiffeoDynamics (w : Unit) (z : Fin 3 → ℝ) :
    partialJacobianDet ({0, 1} : Finset (Fin 3))
      (fun z' ↦ coupledDiffeoDynamics (z', w)) z = 1 := by
  rw [partialJacobianDet_def]
  let x₀ : Fin #({0, 1} : Finset (Fin 3)) → ℝ := coordProj ({0, 1} : Finset (Fin 3)) z
  let u : ℝ := x₀ ⟨0, by decide⟩
  let v : ℝ := x₀ ⟨1, by decide⟩
  let θ : ℝ := v * Real.exp (-2 * u)
  let a00 : ℝ := Real.exp u * (Real.cos θ + 2 * θ * Real.sin θ)
  let a01 : ℝ := -(Real.exp (-u) * Real.sin θ)
  let a10 : ℝ := Real.exp u * (Real.sin θ - 2 * θ * Real.cos θ)
  let a11 : ℝ := Real.exp (-u) * Real.cos θ
  let p0 : (Fin #({0, 1} : Finset (Fin 3)) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, by decide⟩
  let p1 : (Fin #({0, 1} : Finset (Fin 3)) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨1, by decide⟩
  let A : Matrix (Fin #({0, 1} : Finset (Fin 3))) (Fin #({0, 1} : Finset (Fin 3))) ℝ :=
    Matrix.of fun i j ↦
      if i = ⟨0, by decide⟩ then (if j = ⟨0, by decide⟩ then a00 else a01)
      else (if j = ⟨0, by decide⟩ then a10 else a11)
  let L : Fin #({0, 1} : Finset (Fin 3)) → (Fin #({0, 1} : Finset (Fin 3)) → ℝ) →L[ℝ] ℝ :=
    fun i ↦ if i = ⟨0, by decide⟩ then a00 • p0 + a01 • p1 else a10 • p0 + a11 • p1
  have hp0 : HasFDerivAt (fun x : Fin #({0, 1} : Finset (Fin 3)) → ℝ ↦ x ⟨0, by decide⟩) p0 x₀ :=
    p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin #({0, 1} : Finset (Fin 3)) → ℝ ↦ x ⟨1, by decide⟩) p1 x₀ :=
    p1.hasFDerivAt
  have hexp_u : HasFDerivAt
      (fun x : Fin #({0, 1} : Finset (Fin 3)) → ℝ ↦ Real.exp (x ⟨0, by decide⟩))
      (Real.exp u • p0) x₀ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_exp u).comp_hasFDerivAt x₀ hp0
  have hexp_neg2u : HasFDerivAt
      (fun x : Fin #({0, 1} : Finset (Fin 3)) → ℝ ↦ Real.exp (-2 * x ⟨0, by decide⟩))
      ((-2 * Real.exp (-2 * u)) • p0) x₀ := by
    have hlin : HasFDerivAt (fun x : Fin #({0, 1} : Finset (Fin 3)) → ℝ ↦ -2 * x ⟨0, by decide⟩)
        ((-2 : ℝ) • p0) x₀ := hp0.const_mul (-2 : ℝ)
    simpa only [Function.comp_def, smul_smul, mul_comm] using
      (Real.hasDerivAt_exp (-2 * u)).comp_hasFDerivAt x₀ hlin
  have hθ_deriv : HasFDerivAt
      (fun x : Fin #({0, 1} : Finset (Fin 3)) → ℝ ↦
        x ⟨1, by decide⟩ * Real.exp (-2 * x ⟨0, by decide⟩))
      ((-2 * θ) • p0 + Real.exp (-2 * u) • p1) x₀ := by
    have hmul := hp1.mul hexp_neg2u
    have hlin : v • ((-2 * Real.exp (-2 * u)) • p0) + Real.exp (-2 * u) • p1 =
        (-2 * θ) • p0 + Real.exp (-2 * u) • p1 := by ext w'; simp [θ, u, v]; ring
    rwa [hlin] at hmul
  have hcos_deriv : HasFDerivAt
      (fun x : Fin #({0, 1} : Finset (Fin 3)) → ℝ ↦
        Real.cos (x ⟨1, by decide⟩ * Real.exp (-2 * x ⟨0, by decide⟩)))
      ((-Real.sin θ) • ((-2 * θ) • p0 + Real.exp (-2 * u) • p1)) x₀ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos θ).comp_hasFDerivAt x₀ hθ_deriv
  have hsin_deriv : HasFDerivAt
      (fun x : Fin #({0, 1} : Finset (Fin 3)) → ℝ ↦
        Real.sin (x ⟨1, by decide⟩ * Real.exp (-2 * x ⟨0, by decide⟩)))
      ((Real.cos θ) • ((-2 * θ) • p0 + Real.exp (-2 * u) • p1)) x₀ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin θ).comp_hasFDerivAt x₀ hθ_deriv
  have hexp_prod : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  have hne : (⟨1, by decide⟩ : Fin #({0, 1} : Finset (Fin 3))) ≠ ⟨0, by decide⟩ := by decide
  have hdet :
      (fderiv ℝ (partialMap ({0, 1} : Finset (Fin 3)) (fun z' ↦ coupledDiffeoDynamics (z', w))
        (coordProj ({0, 1} : Finset (Fin 3))ᶜ z)) x₀).det = A.det := by
    refine fderiv_det_eq_matrix_det (L := L) (A := A) (fun i ↦ ?_) (fun i j ↦ ?_)
    · fin_cases i
      · simp only [partialMap_fin3_pair]
        have hprod := hexp_u.mul hcos_deriv
        have hlin : Real.exp u • ((-Real.sin θ) • ((-2 * θ) • p0 + Real.exp (-2 * u) • p1)) +
            Real.cos θ • (Real.exp u • p0) = L ⟨0, by decide⟩ := by
          ext w'; simp only [L, ↓reduceIte, add_apply, smul_apply, smul_eq_mul, a00, a01]
          calc Real.exp u * (-Real.sin θ * (-2 * θ * p0 w' + Real.exp (-2 * u) * p1 w')) +
                Real.cos θ * (Real.exp u * p0 w')
              = Real.exp u * (Real.cos θ + 2 * θ * Real.sin θ) * p0 w' +
                  -((Real.exp u * Real.exp (-2 * u)) * Real.sin θ) * p1 w' := by ring
            _ = Real.exp u * (Real.cos θ + 2 * θ * Real.sin θ) * p0 w' +
                  -(Real.exp (-u) * Real.sin θ) * p1 w' := by rw [hexp_prod]
        rw [hlin] at hprod; convert hprod using 1; ext x; rfl
      · simp only [partialMap_fin3_pair]
        have hprod := hexp_u.mul hsin_deriv
        have hlin : Real.exp u • ((Real.cos θ) • ((-2 * θ) • p0 + Real.exp (-2 * u) • p1)) +
            Real.sin θ • (Real.exp u • p0) = L ⟨1, by decide⟩ := by
          ext w'; simp only [L, hne, ↓reduceIte, add_apply, smul_apply, smul_eq_mul, a10, a11]
          calc Real.exp u * (Real.cos θ * (-2 * θ * p0 w' + Real.exp (-2 * u) * p1 w')) +
                Real.sin θ * (Real.exp u * p0 w')
              = Real.exp u * (Real.sin θ - 2 * θ * Real.cos θ) * p0 w' +
                  ((Real.exp u * Real.exp (-2 * u)) * Real.cos θ) * p1 w' := by ring
            _ = Real.exp u * (Real.sin θ - 2 * θ * Real.cos θ) * p0 w' +
                  (Real.exp (-u) * Real.cos θ) * p1 w' := by rw [hexp_prod]
        rw [hlin] at hprod; convert hprod using 1; ext x; rfl
    · fin_cases i <;> fin_cases j <;> simp [L, A, p0, p1, hne]
  rw [hdet, det_matrix_fin_two_eq (n := #({0, 1} : Finset (Fin 3))) rfl]
  simp only [A, Matrix.of_apply, ↓reduceIte, hne, a00, a01, a10, a11]
  have hexp_inv : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (Real.exp u * (Real.cos θ + 2 * θ * Real.sin θ)) * (Real.exp (-u) * Real.cos θ) -
        -(Real.exp (-u) * Real.sin θ) * (Real.exp u * (Real.sin θ - 2 * θ * Real.cos θ))
      = (Real.exp u * Real.exp (-u)) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = 1 * 1 := by rw [hexp_inv, Real.cos_sq_add_sin_sq]
    _ = 1 := mul_one 1

/-- `{0, 1}` belongs to the uncoupled-unrestricted family `unsplitGamma coupledDiffeoDynamics`. -/
theorem mem_unsplitGamma_coupledDiffeoDynamics :
    ({0, 1} : Finset (Fin 3)) ∈ unsplitGamma coupledDiffeoDynamics := by
  rw [mem_unsplitGamma_iff]
  refine ⟨⟨0, Finset.mem_insert_self 0 _⟩, 1 / 2, by norm_num, fun z w ↦ ?_⟩
  rw [partialJacobianDet_pair_coupledDiffeoDynamics]; norm_num

/-- Despite `coupledDiffeoDynamics (·, ())` being globally injective and `{0, 1} ∈ unsplitGamma`,
the partial map `partialMap {0, 1} (fun z ↦ coupledDiffeoDynamics (z, ())) 0` is NOT injective:
`(0, 0)` and `(0, 2π)` both map to `(1, 0)`. -/
theorem not_injective_partialMap_coupledDiffeoDynamics :
    ¬ Function.Injective
      (partialMap ({0, 1} : Finset (Fin 3)) (fun z ↦ coupledDiffeoDynamics (z, ())) 0) := by
  intro hinj
  let x₁ : Fin #({0, 1} : Finset (Fin 3)) → ℝ := fun _ ↦ 0
  let x₂ : Fin #({0, 1} : Finset (Fin 3)) → ℝ :=
    fun i ↦ if i = ⟨0, by decide⟩ then 0 else 2 * Real.pi
  have hne : (⟨1, by decide⟩ : Fin #({0, 1} : Finset (Fin 3))) ≠ ⟨0, by decide⟩ := by decide
  have heq :
      partialMap ({0, 1} : Finset (Fin 3)) (fun z ↦ coupledDiffeoDynamics (z, ())) 0 x₁ =
        partialMap ({0, 1} : Finset (Fin 3)) (fun z ↦ coupledDiffeoDynamics (z, ())) 0 x₂ := by
    simp only [partialMap_fin3_pair]; ext i; fin_cases i
    · simp [coupledDiffeoDynamics, x₁, x₂, hne, Real.cos_two_pi]
    · simp [coupledDiffeoDynamics, x₁, x₂, hne, Real.sin_two_pi]
  have hx := congrFun (hinj heq) ⟨1, by decide⟩
  simp only [x₁, x₂, hne, ↓reduceIte] at hx
  linarith [Real.two_pi_pos]

/-- Consequently, `{0, 1}` does NOT belong to `splittingGamma coupledDiffeoDynamics`. -/
theorem not_mem_splittingGamma_coupledDiffeoDynamics :
    ({0, 1} : Finset (Fin 3)) ∉ splittingGamma coupledDiffeoDynamics := by
  intro hmem; rw [mem_splittingGamma_iff] at hmem
  exact not_injective_partialMap_coupledDiffeoDynamics
    (injective_partialMap_of_isComplementUncoupled
      (coupledDiffeoDynamics_injective ()) (hmem.2 ()) 0)

end CounterexampleA

/-! ### Erratum Counterexample B: $6$-periodic linear system refuting `unsplitGamma` bound -/

section CounterexampleB

/-- $2$-dimensional noise-free linear system $f(z) = (2 z_0 + 3 z_1, -z_0 - z_1)$ with matrix
$\begin{bmatrix} 2 & 3 \\ -1 & -1 \end{bmatrix}$ of order $6$ ($A^6 = I$). -/
def coupledLinearDynamics (zw : (Fin 2 → ℝ) × Unit) : Fin 2 → ℝ :=
  ![2 * zw.1 0 + 3 * zw.1 1, -zw.1 0 - zw.1 1]

/-- `z ↦ coupledLinearDynamics (z, w)` is $C^1$ on `Fin 2 → ℝ`. -/
theorem coupledLinearDynamics_contDiff (w : Unit) :
    ContDiff ℝ 1 (fun z ↦ coupledLinearDynamics (z, w)) := by
  let c0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  let c1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  rw [contDiff_pi]; intro i; fin_cases i
  · simpa [coupledLinearDynamics] using (contDiff_const.mul c0).add (contDiff_const.mul c1)
  · simpa [coupledLinearDynamics] using c0.neg.sub c1

/-- `z ↦ coupledLinearDynamics (z, w)` is globally injective on `Fin 2 → ℝ`. -/
theorem coupledLinearDynamics_injective (w : Unit) :
    Function.Injective (fun z ↦ coupledLinearDynamics (z, w)) := by
  intro z₁ z₂ h
  have h0 : 2 * z₁ 0 + 3 * z₁ 1 = 2 * z₂ 0 + 3 * z₂ 1 := congrFun h 0
  have h1 : -z₁ 0 - z₁ 1 = -z₂ 0 - z₂ 1 := congrFun h 1
  ext i; fin_cases i <;> dsimp <;> linarith

/-- On `p = {0}`, the partial Jacobian determinant of `coupledLinearDynamics` is identically `2`. -/
theorem partialJacobianDet_zero_coupledLinearDynamics (w : Unit) (z : Fin 2 → ℝ) :
    partialJacobianDet ({0} : Finset (Fin 2)) (fun z' ↦ coupledLinearDynamics (z', w)) z = 2 := by
  rw [partialJacobianDet_def]
  let p0 : (Fin #({0} : Finset (Fin 2)) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, by decide⟩
  let A : Matrix (Fin #({0} : Finset (Fin 2))) (Fin #({0} : Finset (Fin 2))) ℝ :=
    Matrix.of fun _ _ ↦ 2
  let L : Fin #({0} : Finset (Fin 2)) → (Fin #({0} : Finset (Fin 2)) → ℝ) →L[ℝ] ℝ :=
    fun _ ↦ (2 : ℝ) • p0
  have hdet :
      (fderiv ℝ (partialMap ({0} : Finset (Fin 2)) (fun z' ↦ coupledLinearDynamics (z', w))
        (coordProj ({0} : Finset (Fin 2))ᶜ z))
        (coordProj ({0} : Finset (Fin 2)) z)).det = A.det := by
    refine fderiv_det_eq_matrix_det (L := L) (A := A) (fun i ↦ ?_) (fun i j ↦ ?_)
    · fin_cases i
      simp only [partialMap_fin2_zero]
      convert (p0.hasFDerivAt.const_mul (2 : ℝ)).add_const
        (3 * (coordProj ({0} : Finset (Fin 2))ᶜ z) ⟨0, by decide⟩) using 1
      ext x; rfl
    · fin_cases i; fin_cases j; simp [L, A, p0]
  rw [hdet, det_matrix_fin_one_eq (n := #({0} : Finset (Fin 2))) rfl]; rfl

/-- `{0}` belongs to `unsplitGamma coupledLinearDynamics`. -/
theorem mem_unsplitGamma_coupledLinearDynamics :
    ({0} : Finset (Fin 2)) ∈ unsplitGamma coupledLinearDynamics := by
  rw [mem_unsplitGamma_iff]
  refine ⟨⟨0, Finset.mem_singleton_self 0⟩, 1, zero_lt_one, fun z w ↦ ?_⟩
  rw [partialJacobianDet_zero_coupledLinearDynamics]; norm_num

/-- With zero input matrix `B = 0`, every trajectory of `coupledLinearDynamics` is $6$-periodic:
`openLoopState coupledLinearDynamics 0 z₀ u w 6 = z₀`. -/
theorem openLoopState_coupledLinearDynamics_six {N' : ℕ} (z₀ : Fin 2 → ℝ)
    (u : ℕ → Fin N' → ℝ) (w : ℕ → Unit) :
    openLoopState coupledLinearDynamics (0 : Matrix (Fin 2) (Fin N') ℝ) z₀ u w 6 = z₀ := by
  simp only [openLoopState_succ, openLoopState_zero, Matrix.zero_mulVec, add_zero]
  ext i; fin_cases i <;> simp [coupledLinearDynamics] <;> ring

/-- With zero input matrix `B = 0` and any causal policy `γ`, the closed-loop trajectory initialized
at `0` stays identically at `0`. -/
theorem closedLoopState_coupledLinearDynamics_zero {N' : ℕ}
    (γ : CodingControlPolicy 2 N' Unit) (w : ℕ → Unit) (t : ℕ) :
    closedLoopState coupledLinearDynamics (0 : Matrix (Fin 2) (Fin N') ℝ) γ 0 w t = 0 := by
  induction t with
  | zero => exact closedLoopState_zero _ _ _ _ _
  | succ t ih =>
    simp only [closedLoopState_succ, ih, Matrix.zero_mulVec, add_zero]
    ext i; fin_cases i
    · exact show (2 * (0 : ℝ) + 3 * 0) = 0 by norm_num
    · exact show (-(0 : ℝ) - 0) = 0 by norm_num

/-- The Dirac measure at the constant zero path `0 : ℕ → Fin 2 → ℝ` is stationary, ergodic, and
hence `IsAMSErgodicWith (Measure.dirac 0) (Measure.dirac 0)`. -/
theorem isAMSErgodicWith_dirac_zero :
    IsAMSErgodicWith (Measure.dirac (0 : ℕ → Fin 2 → ℝ)) (Measure.dirac (0 : ℕ → Fin 2 → ℝ)) := by
  have hshift0 : TauCeti.Probability.shift (Fin 2 → ℝ) (0 : ℕ → Fin 2 → ℝ) = 0 := by
    ext t i; simp [TauCeti.Probability.shift_apply]
  have hstat : IsStationaryMeasure (Measure.dirac (0 : ℕ → Fin 2 → ℝ)) := by
    intro A hA
    rw [Measure.dirac_apply' _ (hA.preimage TauCeti.Probability.measurable_shift),
      Measure.dirac_apply' _ hA]
    by_cases h0 : (0 : ℕ → Fin 2 → ℝ) ∈ A
    · simp [hshift0, h0]
    · simp [hshift0, h0]
  have herg : IsErgodicMeasure (Measure.dirac (0 : ℕ → Fin 2 → ℝ)) := by
    refine ⟨hstat, fun A hA _ ↦ ?_⟩
    rw [Measure.dirac_apply' _ hA]
    by_cases h0 : (0 : ℕ → Fin 2 → ℝ) ∈ A
    · exact Or.inr (by simp [h0])
    · exact Or.inl (by simp [h0])
  exact ⟨HasAsymptoticMean.of_isStationaryMeasure hstat, herg⟩

/-- Over a $1$-symbol channel `𝓜 = Unit`, `channelCapacity Unit = 0`, whereas the partial Jacobian
log-determinant of `coupledLinearDynamics` on `{0} ∈ unsplitGamma coupledLinearDynamics` is
`1 > 0 = channelCapacity Unit`. -/
theorem channelCapacity_unit_lt_coupledLinearDynamics :
    channelCapacity Unit <
      Real.logb 2
        |partialJacobianDet ({0} : Finset (Fin 2)) (fun z ↦ coupledLinearDynamics (z, ())) 0| := by
  have hcap : channelCapacity Unit = 0 := by
    rw [channelCapacity_def]
    simp
  rw [hcap, partialJacobianDet_zero_coupledLinearDynamics, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact zero_lt_one

end CounterexampleB

end Papers.arxiv_2109_01968

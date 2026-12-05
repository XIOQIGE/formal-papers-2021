module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.Basic
public import PaperLib.Dynamics.Hamiltonian.SuperintegrabilityExt

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Generalized Sundman Transformations and Liouville Systems

Formalization under standard Lean axioms of the generalized Sundman transformation for mechanical
Lagrangians, the conformal Hamiltonian vector field decomposition `X_{fH} = f X_H + Y` with
`i(Y) ω₀ = H df`, and general `n`-dimensional Liouville integrable systems from Section 1
(Introduction) of Cariñena, Rañada, and Santander (`arXiv:2109.04937v1`).

## Main declarations

- **Generalized Sundman transformation of mechanical Lagrangians**: `mechanicalLagrangian`,
  `sundmanLagrangian`, `sundmanLagrangian_mechanical`.
- **Conformal Hamiltonian vector field decomposition**: `hamiltonianVectorField_mul`,
  `flat_conformal_discrepancy`.
- **General `n`-dimensional Liouville systems**: `liouvilleWeight`, `liouvilleDomain`,
  `liouvilleHamiltonian`, `liouvilleIntegral`, `liouville_sum_integrals_eq_zero`,
  `liouville_isFirstIntegral`.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### 1. Generalized Sundman Transformation of Mechanical Lagrangians -/

/-- Mechanical-type Lagrangian `L(q, v) = (1 / 2) g_q(v, v) - V(q)` on `Q × V` determined by a
position-dependent bilinear form `g` and potential `V`. -/
def mechanicalLagrangian {Q V : Type*} [AddCommMonoid V] [Module ℝ V]
    (g : Q → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Vpot : Q → ℝ) (q : Q) (v : V) : ℝ :=
  (1 / 2 : ℝ) * g q v v - Vpot q

/-- Definitional formula for `mechanicalLagrangian`. -/
theorem mechanicalLagrangian_def {Q V : Type*} [AddCommMonoid V] [Module ℝ V]
    (g : Q → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Vpot : Q → ℝ) :
    mechanicalLagrangian g Vpot = fun q v ↦ (1 / 2 : ℝ) * g q v v - Vpot q := by
  rfl

/-- Evaluation lemma for `mechanicalLagrangian`. -/
@[simp, grind =]
theorem mechanicalLagrangian_apply {Q V : Type*} [AddCommMonoid V] [Module ℝ V]
    (g : Q → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Vpot : Q → ℝ) (q : Q) (v : V) :
    mechanicalLagrangian g Vpot q v = (1 / 2 : ℝ) * g q v v - Vpot q := by
  rfl

/-- Generalized Sundman transformation `L̄(q, v̄) = f(q) L(q, v̄ / f(q))` of a Lagrangian `L`
associated with the infinitesimal time reparametrization `dt = f(q) dτ`. -/
def sundmanLagrangian {Q V : Type*} [SMul ℝ V] (f : Q → ℝ) (L : Q → V → ℝ) (q : Q) (vbar : V) :
    ℝ :=
  f q * L q ((f q)⁻¹ • vbar)

/-- Definitional formula for `sundmanLagrangian`. -/
theorem sundmanLagrangian_def {Q V : Type*} [SMul ℝ V] (f : Q → ℝ) (L : Q → V → ℝ) :
    sundmanLagrangian f L = fun q vbar ↦ f q * L q ((f q)⁻¹ • vbar) := by
  rfl

/-- Evaluation lemma for `sundmanLagrangian`. -/
@[simp, grind =]
theorem sundmanLagrangian_apply {Q V : Type*} [SMul ℝ V] (f : Q → ℝ) (L : Q → V → ℝ)
    (q : Q) (vbar : V) :
    sundmanLagrangian f L q vbar = f q * L q ((f q)⁻¹ • vbar) := by
  rfl

/-- Under a generalized Sundman transformation with `f(q) ≠ 0`, a mechanical Lagrangian
`L(q, v) = (1 / 2) g_q(v, v) - V(q)` transforms into the mechanical Lagrangian with conformally
rescaled metric `(1 / f) g` and potential `V̄ = f V`. -/
theorem sundmanLagrangian_mechanical {Q V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Q → ℝ) (g : Q → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Vpot : Q → ℝ)
    {q : Q} (hq : f q ≠ 0) (vbar : V) :
    sundmanLagrangian f (mechanicalLagrangian g Vpot) q vbar =
      mechanicalLagrangian (fun q' ↦ (f q')⁻¹ • g q') (fun q' ↦ f q' * Vpot q') q vbar := by
  simp only [sundmanLagrangian_apply, mechanicalLagrangian_apply]
  have h1 : g q ((f q)⁻¹ • vbar) ((f q)⁻¹ • vbar) = ((f q)⁻¹ * (f q)⁻¹) * g q vbar vbar := by
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h2 : ((f q)⁻¹ • g q) vbar vbar = (f q)⁻¹ * g q vbar vbar := rfl
  rw [h1, h2]
  field_simp [hq]

/-! ### 2. Conformal Hamiltonian Vector Field Decomposition -/

/-- **Conformal Hamiltonian vector field identity**: on a symplectic manifold `(M, σ)`, for
differentiable functions `f, H : M → ℝ`,
`X_{f H}(x) = f(x) • X_H(x) + H(x) • X_f(x)`. -/
theorem hamiltonianVectorField_mul
    {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    (σ : TauCeti.SmoothTwoForm I M) {f H : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hH : MDifferentiableAt I 𝓘(ℝ) H x) :
    σ.hamiltonianVectorField (fun y ↦ f y * H y) x =
      f x • σ.hamiltonianVectorField H x + H x • σ.hamiltonianVectorField f x := by
  have hmv : mvfderiv I (fun y ↦ f y * H y) x = f x • mvfderiv I H x + H x • mvfderiv I f x :=
    mvfderiv_mul hf hH
  rw [TauCeti.SmoothTwoForm.hamiltonianVectorField_def,
    TauCeti.SmoothTwoForm.hamiltonianVectorField_def,
    TauCeti.SmoothTwoForm.hamiltonianVectorField_def, hmv, map_add, map_smul, map_smul]

/-- **Conformal discrepancy covector identity**: for a fiberwise nondegenerate two-form `σ` on a
finite-dimensional manifold, the discrepancy vector field `Y(x) = H(x) • X_f(x)` appearing in
`X_{f H} = f X_H + Y` satisfies `σ♭(Y x) = H(x) • df_x` (`ι_Y σ = H df`). -/
theorem flat_conformal_discrepancy
    {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (f H : M → ℝ) (x : M) :
    σ.flat x (H x • σ.hamiltonianVectorField f x) = H x • mvfderiv I f x := by
  rw [map_smul, hσ.flat_hamiltonianVectorField]

/-! ### 3. General `n`-Dimensional Liouville Systems -/

section Liouville

/-- Configuration space `ℝ^n` for an `n`-dimensional Liouville system. -/
abbrev ConfN (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Canonical phase space `T^* ℝ^n ≅ ℝ^n × ℝ^n`. -/
abbrev PhaseN (n : ℕ) := ConfN n × ConfN n

/-- Liouville Stäckel-type weight sum `W(q) = ∑ i, W_i(q_i)`. -/
def liouvilleWeight {n : ℕ} (W : Fin n → ℝ → ℝ) (q : ConfN n) : ℝ :=
  ∑ i : Fin n, W i (q i)

/-- Definitional formula for `liouvilleWeight`. -/
theorem liouvilleWeight_def {n : ℕ} (W : Fin n → ℝ → ℝ) :
    liouvilleWeight W = fun q ↦ ∑ i : Fin n, W i (q i) := by
  rfl

/-- Evaluation lemma for `liouvilleWeight`. -/
@[simp, grind =]
theorem liouvilleWeight_apply {n : ℕ} (W : Fin n → ℝ → ℝ) (q : ConfN n) :
    liouvilleWeight W q = ∑ i : Fin n, W i (q i) := by
  rfl

/-- Open phase-space domain `{z : PhaseN n | 0 < W(z.1)}` where the Liouville denominator `W` is
strictly positive. -/
def liouvilleDomain {n : ℕ} (W : Fin n → ℝ → ℝ) (hW : ∀ i, Continuous (W i)) :
    TopologicalSpace.Opens (PhaseN n) where
  carrier := {z : PhaseN n | 0 < liouvilleWeight W z.1}
  is_open' := by
    refine isOpen_lt continuous_const ?_
    change Continuous (fun z : PhaseN n ↦ ∑ i : Fin n, W i (z.1 i))
    fun_prop

/-- Membership characterization for `liouvilleDomain`. -/
@[simp, grind =]
theorem mem_liouvilleDomain_iff {n : ℕ} (W : Fin n → ℝ → ℝ) (hW : ∀ i, Continuous (W i))
    (z : PhaseN n) :
    z ∈ liouvilleDomain W hW ↔ 0 < liouvilleWeight W z.1 := by
  rfl

/-- Liouville system Hamiltonian
`H(q, p) = (1 / W(q)) * (∑ i, (1 / 2) a_i(q_i) p_i^2 + ∑ i, V_i(q_i))`. -/
def liouvilleHamiltonian {n : ℕ} (a V W : Fin n → ℝ → ℝ) (z : PhaseN n) : ℝ :=
  (1 / liouvilleWeight W z.1) *
    ((∑ i : Fin n, (1 / 2 : ℝ) * a i (z.1 i) * z.2 i ^ 2) + ∑ i : Fin n, V i (z.1 i))

/-- Definitional formula for `liouvilleHamiltonian`. -/
theorem liouvilleHamiltonian_def {n : ℕ} (a V W : Fin n → ℝ → ℝ) :
    liouvilleHamiltonian a V W = fun z ↦
      (1 / liouvilleWeight W z.1) *
        ((∑ i : Fin n, (1 / 2 : ℝ) * a i (z.1 i) * z.2 i ^ 2) + ∑ i : Fin n, V i (z.1 i)) := by
  rfl

/-- Evaluation lemma for `liouvilleHamiltonian`. -/
@[simp, grind =]
theorem liouvilleHamiltonian_apply {n : ℕ} (a V W : Fin n → ℝ → ℝ) (z : PhaseN n) :
    liouvilleHamiltonian a V W z =
      (1 / liouvilleWeight W z.1) *
        ((∑ i : Fin n, (1 / 2 : ℝ) * a i (z.1 i) * z.2 i ^ 2) + ∑ i : Fin n, V i (z.1 i)) := by
  rfl

/-- `i`-th Liouville integral
`F_i(q, p) = (1 / 2) a_i(q_i) p_i^2 + V_i(q_i) - W_i(q_i) H(q, p)`. -/
def liouvilleIntegral {n : ℕ} (a V W : Fin n → ℝ → ℝ) (i : Fin n) (z : PhaseN n) : ℝ :=
  (1 / 2 : ℝ) * a i (z.1 i) * z.2 i ^ 2 + V i (z.1 i) -
    W i (z.1 i) * liouvilleHamiltonian a V W z

/-- Definitional formula for `liouvilleIntegral`. -/
theorem liouvilleIntegral_def {n : ℕ} (a V W : Fin n → ℝ → ℝ) (i : Fin n) :
    liouvilleIntegral a V W i = fun z ↦
      (1 / 2 : ℝ) * a i (z.1 i) * z.2 i ^ 2 + V i (z.1 i) -
        W i (z.1 i) * liouvilleHamiltonian a V W z := by
  rfl

/-- Evaluation lemma for `liouvilleIntegral`. -/
@[simp, grind =]
theorem liouvilleIntegral_apply {n : ℕ} (a V W : Fin n → ℝ → ℝ) (i : Fin n) (z : PhaseN n) :
    liouvilleIntegral a V W i z =
      (1 / 2 : ℝ) * a i (z.1 i) * z.2 i ^ 2 + V i (z.1 i) -
        W i (z.1 i) * liouvilleHamiltonian a V W z := by
  rfl

/-- The `n` Liouville integrals satisfy the linear relation `∑ i, F_i(q, p) = 0` everywhere on
`liouvilleDomain W hW`. -/
theorem liouville_sum_integrals_eq_zero {n : ℕ} (a V W : Fin n → ℝ → ℝ)
    (hW : ∀ i, Continuous (W i)) {z : PhaseN n} (hz : z ∈ liouvilleDomain W hW) :
    ∑ i : Fin n, liouvilleIntegral a V W i z = 0 := by
  have hWne : liouvilleWeight W z.1 ≠ 0 := (mem_liouvilleDomain_iff W hW z |>.mp hz).ne'
  simp only [liouvilleIntegral_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← liouvilleWeight_apply W z.1, liouvilleHamiltonian_apply]
  field_simp [hWne]
  ring

private def eN {n : ℕ} (i : Fin n) : ConfN n := EuclideanSpace.single i 1

@[simp]
private theorem inner_eN_left {n : ℕ} (i : Fin n) (v : ConfN n) : ⟪eN i, v⟫ = v i :=
  EuclideanSpace.inner_single_left i 1 v |>.trans (by simp)

private theorem hasFDerivAt_coordN_fst {n : ℕ} (i : Fin n) (z : PhaseN n) :
    HasFDerivAt (fun y : PhaseN n ↦ y.1 i) ((innerSL ℝ (eN i)).coprod 0) z := by
  have hclm : HasFDerivAt
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (ConfN n) (ConfN n)))
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (ConfN n) (ConfN n))) z :=
    ContinuousLinearMap.hasFDerivAt _
  refine hclm.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp

private theorem hasFDerivAt_coordN_snd {n : ℕ} (i : Fin n) (z : PhaseN n) :
    HasFDerivAt (fun y : PhaseN n ↦ y.2 i) ((innerSL ℝ (0 : ConfN n)).coprod (innerSL ℝ (eN i)))
      z := by
  have hclm : HasFDerivAt
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ (ConfN n) (ConfN n)))
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ (ConfN n) (ConfN n))) z :=
    ContinuousLinearMap.hasFDerivAt _
  refine hclm.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp

private theorem hasFDerivAt_comp_fst_coord {n : ℕ} {g : ℝ → ℝ} (i : Fin n) {z : PhaseN n}
    (hg : DifferentiableAt ℝ g (z.1 i)) :
    HasFDerivAt (fun y : PhaseN n ↦ g (y.1 i))
      ((innerSL ℝ (deriv g (z.1 i) • eN i)).coprod (innerSL ℝ (0 : ConfN n))) z := by
  have hc := hg.hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_coordN_fst i z)
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, zero_apply,
    add_zero, smul_eq_mul, inner_smul_left, inner_eN_left, inner_zero_left, conj_trivial]

private theorem hasFDerivAt_liouvilleTerm {n : ℕ} {a V : Fin n → ℝ → ℝ}
    (ha : ∀ j, Differentiable ℝ (a j)) (hV : ∀ j, Differentiable ℝ (V j))
    (j : Fin n) (z : PhaseN n) :
    HasFDerivAt (fun y : PhaseN n ↦ (1 / 2 : ℝ) * a j (y.1 j) * y.2 j ^ 2 + V j (y.1 j))
      ((innerSL ℝ (((1 / 2 : ℝ) * deriv (a j) (z.1 j) * z.2 j ^ 2 +
          deriv (V j) (z.1 j)) • eN j)).coprod
        (innerSL ℝ ((a j (z.1 j) * z.2 j) • eN j))) z := by
  have ha_fst := hasFDerivAt_comp_fst_coord j (ha j (z.1 j))
  have hV_fst := hasFDerivAt_comp_fst_coord j (hV j (z.1 j))
  have hp_sq : HasFDerivAt (fun y : PhaseN n ↦ y.2 j ^ 2)
      ((innerSL ℝ (0 : ConfN n)).coprod (innerSL ℝ ((2 * z.2 j) • eN j))) z := by
    refine ((hasFDerivAt_coordN_snd j z).pow 2).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left,
      zero_add, smul_eq_mul, inner_smul_left, inner_eN_left, conj_trivial]
    ring
  have hmul := (ha_fst.const_mul (1 / 2 : ℝ)).mul hp_sq
  refine (hmul.add hV_fst).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    inner_zero_left, zero_add, add_zero, smul_eq_mul, inner_smul_left, inner_eN_left,
    conj_trivial]
  ring

private theorem hasFDerivAt_liouvilleHamiltonian {n : ℕ} {a V W : Fin n → ℝ → ℝ}
    (ha : ∀ i, Differentiable ℝ (a i)) (hV : ∀ i, Differentiable ℝ (V i))
    (hW : ∀ i, Differentiable ℝ (W i)) {z : PhaseN n} (hz : 0 < liouvilleWeight W z.1) :
    let K : PhaseN n → ℝ := fun y ↦
      (∑ i : Fin n, (1 / 2 : ℝ) * a i (y.1 i) * y.2 i ^ 2) + ∑ i : Fin n, V i (y.1 i)
    let Kq : ConfN n := ∑ i : Fin n,
      ((1 / 2 : ℝ) * deriv (a i) (z.1 i) * z.2 i ^ 2 + deriv (V i) (z.1 i)) • eN i
    let Kp : ConfN n := ∑ i : Fin n, (a i (z.1 i) * z.2 i) • eN i
    let Wq : ConfN n := ∑ i : Fin n, deriv (W i) (z.1 i) • eN i
    HasFDerivAt (liouvilleHamiltonian a V W)
      ((innerSL ℝ ((1 / liouvilleWeight W z.1) • Kq -
          (K z / liouvilleWeight W z.1 ^ 2) • Wq)).coprod
        (innerSL ℝ ((1 / liouvilleWeight W z.1) • Kp))) z := by
  intro K Kq Kp Wq
  have hK : HasFDerivAt K ((innerSL ℝ Kq).coprod (innerSL ℝ Kp)) z := by
    have hsum1 :
        HasFDerivAt (fun y : PhaseN n ↦ ∑ i : Fin n, (1 / 2 : ℝ) * a i (y.1 i) * y.2 i ^ 2)
          ((innerSL ℝ (∑ i : Fin n,
              ((1 / 2 : ℝ) * deriv (a i) (z.1 i) * z.2 i ^ 2) • eN i)).coprod
            (innerSL ℝ Kp)) z := by
      have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        ((hasFDerivAt_comp_fst_coord i (ha i (z.1 i))).const_mul (1 / 2 : ℝ)).mul
          ((hasFDerivAt_coordN_snd i z).pow 2)
      refine hs.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
        innerSL_apply_apply, inner_zero_left, zero_add, add_zero, smul_eq_mul, sum_inner,
        inner_smul_left, inner_eN_left, conj_trivial, Kp, nsmul_eq_mul, Nat.cast_ofNat]
      norm_num [pow_one]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum2 : HasFDerivAt (fun y : PhaseN n ↦ ∑ i : Fin n, V i (y.1 i))
        ((innerSL ℝ (∑ i : Fin n, deriv (V i) (z.1 i) • eN i)).coprod (innerSL ℝ (0 : ConfN n)))
        z := by
      have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        hasFDerivAt_comp_fst_coord i (hV i (z.1 i))
      refine hs.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
      simp only [sum_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
        inner_zero_left, add_zero, sum_inner, inner_smul_left, inner_eN_left, conj_trivial]
    refine (hsum1.add hsum2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left,
      add_zero, sum_inner, inner_smul_left, inner_eN_left, conj_trivial, Kq, Kp]
    have hq_sum : ∑ i : Fin n, (1 / 2 : ℝ) * deriv (a i) (z.1 i) * z.2 i ^ 2 * dq i +
        ∑ i : Fin n, deriv (V i) (z.1 i) * dq i =
        ∑ i : Fin n, ((1 / 2 : ℝ) * deriv (a i) (z.1 i) * z.2 i ^ 2 + deriv (V i) (z.1 i)) *
          dq i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hW_deriv : HasFDerivAt (fun y : PhaseN n ↦ liouvilleWeight W y.1)
      ((innerSL ℝ Wq).coprod (innerSL ℝ (0 : ConfN n))) z := by
    have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasFDerivAt_comp_fst_coord i (hW i (z.1 i))
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [sum_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left,
      add_zero, sum_inner, inner_smul_left, inner_eN_left, conj_trivial, Wq]
  have hinvW : HasFDerivAt (fun y : PhaseN n ↦ 1 / liouvilleWeight W y.1)
      ((-(liouvilleWeight W z.1 ^ 2)⁻¹) •
        ((innerSL ℝ Wq).coprod (innerSL ℝ (0 : ConfN n)))) z := by
    have hfun : (fun y : PhaseN n ↦ 1 / liouvilleWeight W y.1) =
        fun y ↦ (liouvilleWeight W y.1)⁻¹ := by
      ext y; rw [one_div]
    rw [hfun]
    exact (hasDerivAt_inv hz.ne').comp_hasFDerivAt z hW_deriv
  have hHfun : liouvilleHamiltonian a V W = fun y : PhaseN n ↦
      (1 / liouvilleWeight W y.1) * K y := by
    ext y; rfl
  rw [hHfun]
  refine (hinvW.mul hK).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    inner_zero_left, add_zero, smul_eq_mul, inner_sub_left, inner_smul_left, conj_trivial]
  rw [one_div]
  ring

/-- Each Liouville function `F_i` is a first integral of the Liouville Hamiltonian `H` on the open
phase-space domain `W(q) > 0`: `{F_i, H} = 0` under `Dynamics.stdSymplecticFormOn`. -/
theorem liouville_isFirstIntegral {n : ℕ} (a V W : Fin n → ℝ → ℝ)
    (ha : ∀ i, Differentiable ℝ (a i)) (hV : ∀ i, Differentiable ℝ (V i))
    (hW : ∀ i, Differentiable ℝ (W i)) (i : Fin n) :
    (Dynamics.stdSymplecticFormOn (ConfN n)
        (liouvilleDomain W fun j ↦ (hW j).continuous)).IsFirstIntegral
      (Set.domRestrict (liouvilleDomain W fun j ↦ (hW j).continuous)
        (liouvilleHamiltonian a V W))
      (Set.domRestrict (liouvilleDomain W fun j ↦ (hW j).continuous)
        (liouvilleIntegral a V W i)) := by
  let Ω := liouvilleDomain W fun j ↦ (hW j).continuous
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro z
  have hz : 0 < liouvilleWeight W z.1.1 := (mem_liouvilleDomain_iff W _ z.1).mp z.2
  set Wval := liouvilleWeight W z.1.1
  have hWne : Wval ≠ 0 := hz.ne'
  set K : PhaseN n → ℝ := fun y ↦
    (∑ j : Fin n, (1 / 2 : ℝ) * a j (y.1 j) * y.2 j ^ 2) + ∑ j : Fin n, V j (y.1 j)
  set Kq : ConfN n := ∑ j : Fin n,
    ((1 / 2 : ℝ) * deriv (a j) (z.1.1 j) * z.1.2 j ^ 2 + deriv (V j) (z.1.1 j)) • eN j
  set Kp : ConfN n := ∑ j : Fin n, (a j (z.1.1 j) * z.1.2 j) • eN j
  set Wq : ConfN n := ∑ j : Fin n, deriv (W j) (z.1.1 j) • eN j
  have hH := hasFDerivAt_liouvilleHamiltonian ha hV hW hz
  set Hq : ConfN n := (1 / Wval) • Kq - (K z.1 / Wval ^ 2) • Wq
  set Hp : ConfN n := (1 / Wval) • Kp
  have hTi := hasFDerivAt_liouvilleTerm ha hV i z.1
  have hWi := hasFDerivAt_comp_fst_coord i (hW i (z.1.1 i))
  set Tq : ConfN n :=
    ((1 / 2 : ℝ) * deriv (a i) (z.1.1 i) * z.1.2 i ^ 2 + deriv (V i) (z.1.1 i)) • eN i
  set Tp : ConfN n := (a i (z.1.1 i) * z.1.2 i) • eN i
  set Wiq : ConfN n := deriv (W i) (z.1.1 i) • eN i
  have hFi : HasFDerivAt (liouvilleIntegral a V W i)
      ((innerSL ℝ (Tq - (W i (z.1.1 i) • Hq + liouvilleHamiltonian a V W z.1 • Wiq))).coprod
        (innerSL ℝ (Tp - W i (z.1.1 i) • Hp))) z.1 := by
    have hmul := hWi.mul hH
    have hsub := hTi.sub hmul
    refine hsub.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
      innerSL_apply_apply, inner_zero_left, add_zero, smul_eq_mul, inner_sub_left, inner_add_left,
      inner_smul_left, conj_trivial, Hq, Hp, Tq, Tp, Wiq]
    ring
  change (Dynamics.stdSymplecticFormOn (ConfN n) Ω).poissonBracket
    (fun y ↦ liouvilleIntegral a V W i y.1)
    (fun y ↦ liouvilleHamiltonian a V W y.1) z = 0
  rw [Dynamics.stdSymplecticFormOn_poissonBracket (ConfN n) (fun _ ↦ rfl) (fun _ ↦ rfl) hFi hH]
  have heN_orth (j : Fin n) : ⟪eN i, eN j⟫ = if j = i then 1 else 0 := by
    rw [inner_eN_left]
    simp [eN, PiLp.single_apply, eq_comm]
  have hTq_Hp : ⟪Tq, Hp⟫ =
      (1 / Wval) * (a i (z.1.1 i) * z.1.2 i) *
        ((1 / 2 : ℝ) * deriv (a i) (z.1.1 i) * z.1.2 i ^ 2 + deriv (V i) (z.1.1 i)) := by
    simp only [Tq, Hp, Kp, inner_smul_left, inner_smul_right, inner_sum, heN_orth, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conj_trivial]
    ring
  have hTp_Kq : ⟪Tp, Kq⟫ =
      (a i (z.1.1 i) * z.1.2 i) *
        ((1 / 2 : ℝ) * deriv (a i) (z.1.1 i) * z.1.2 i ^ 2 + deriv (V i) (z.1.1 i)) := by
    simp only [Tp, Kq, inner_smul_left, inner_smul_right, inner_sum, heN_orth, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conj_trivial]
    ring
  have hTp_Wq : ⟪Tp, Wq⟫ = (a i (z.1.1 i) * z.1.2 i) * deriv (W i) (z.1.1 i) := by
    simp only [Tp, Wq, inner_smul_left, inner_smul_right, inner_sum, heN_orth, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conj_trivial]
    ring
  have hWiq_Hp : ⟪Wiq, Hp⟫ = (1 / Wval) * (a i (z.1.1 i) * z.1.2 i) * deriv (W i) (z.1.1 i) := by
    simp only [Wiq, Hp, Kp, inner_smul_left, inner_smul_right, inner_sum, heN_orth, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conj_trivial]
    ring
  have hH_val : liouvilleHamiltonian a V W z.1 = K z.1 / Wval := by
    simp [liouvilleHamiltonian_apply, K, Wval, div_eq_mul_inv, mul_comm]
  have h_eval :
      ⟪Tq - (W i (z.1.1 i) • Hq + liouvilleHamiltonian a V W z.1 • Wiq), Hp⟫ -
        ⟪Tp - W i (z.1.1 i) • Hp, Hq⟫ = 0 := by
    simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
    rw [real_inner_comm Hp Hq]
    have hTp_Hq : ⟪Tp, Hq⟫ =
        (1 / Wval) * ⟪Tp, Kq⟫ - (K z.1 / Wval ^ 2) * ⟪Tp, Wq⟫ := by
      simp only [Hq, inner_sub_right, inner_smul_right]
    rw [hTp_Hq, hTq_Hp, hTp_Kq, hTp_Wq, hWiq_Hp, hH_val]
    field_simp [hWne]
    ring
  exact h_eval

end Liouville

end Papers.arxiv_2109_04937

end

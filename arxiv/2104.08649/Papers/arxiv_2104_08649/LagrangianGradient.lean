module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan H. Vogt and Sarah Strikwerda, "Solving
   Bang-Bang Problems Using The Immersed Interface Method and Integer Programming",
   arXiv:2104.08649 (v1), https://arxiv.org/abs/2104.08649. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2104_08649.ModelProblem

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Bang-Bang Optimal Control: Formal Lagrangian, Gateaux Variations, and Adjoint Gradient

Formalization of Section 2 of Vogt and Strikwerda: the formal Lagrangian
$\mathcal{L}(T, \lambda, v)$, weak state and weak adjoint equations over piecewise-$C^1$ test
functions, Gateaux variational derivatives $\mathcal{L}_\lambda[\tilde{\lambda}]$ and
$\mathcal{L}_T[\tilde{T}]$ (including boundary terms when $\tilde{T}(0)$ is unconstrained), and
the reduced-space adjoint gradient formula for `reducedTrackingObj`.

## Main declarations

- **Formal Lagrangian**: `controlLagrangian`, `controlLagrangian_def`,
  `controlLagrangian_eq_trackingObj`, `controlLagrangian_exactState_eq_trackingObj`.
- **Weak formulations**: `IsWeakStateSol`, `isWeakStateSol_def`,
  `isWeakStateSol_iff`, `IsWeakAdjointSol`, `isWeakAdjointSol_def`,
  `isWeakAdjointSol_iff`, `isWeakStateSol_exactState`, `isWeakAdjointSol_exactAdjoint`.
- **Gateaux variations**: `hasDerivAt_controlLagrangian_lambda`,
  `hasDerivAt_controlLagrangian_state_general`, `hasDerivAt_controlLagrangian_state`,
  `isWeakStateSol_iff_hasDerivAt_controlLagrangian_lambda`.
- **Reduced adjoint gradient**: `reducedGradComponent`,
  `reducedGradComponent_def`, `reducedGradVec`, `reducedGradVec_def`,
  `reducedGradVec_apply`, `integral_mul_bangControl_eq_sum`,
  `hasDerivAt_controlLagrangian_coord`, `hasDerivAt_controlLagrangian_coord_of_isPiecewiseC1On`,
  `hasDerivAt_controlLagrangian_update`, `hasDerivAt_reducedTrackingObj_dir`,
  `hasDerivAt_reducedTrackingObj_coord`, `hasFDerivAt_reducedTrackingObj`,
  `hasGradientAt_reducedTrackingObj`, `reducedTrackingObj_add_eq`.
- **Concrete witness**: `witness_reducedGrad_two_piece`.

## Source correspondence

`paper.tex`, Section 2 (`\label{s:laggrad}`, lines 51–89):
- Line 54: `controlLagrangian`, `controlLagrangian_eq_trackingObj`.
- Lines 58–67: `IsWeakStateSol`, `IsWeakAdjointSol`, `isWeakStateSol_exactState`,
  `isWeakAdjointSol_exactAdjoint`, `hasDerivAt_controlLagrangian_lambda`,
  `hasDerivAt_controlLagrangian_state_general`, `hasDerivAt_controlLagrangian_state`.
- Lines 83–87: `reducedGradComponent`, `reducedGradVec`, `hasDerivAt_controlLagrangian_coord`,
  `hasDerivAt_reducedTrackingObj_dir`, `hasDerivAt_reducedTrackingObj_coord`,
  `hasFDerivAt_reducedTrackingObj`, `hasGradientAt_reducedTrackingObj`.

## Formalization Notes

- In `\label{s:laggrad}` (line 66), the weak adjoint equation states
  `\forall \tilde{T} \in H^1(\Omega)` without recording the essential admissibility condition
  `\tilde{T}(0) = 0` arising from the fixed initial state `T(0) = T_0`. Varying `T + \varepsilon
  \tilde{T}` in `\mathcal{L}` with `\lambda(t_{\mathrm{final}}) = 0` yields an extra boundary
  term `-\lambda(0) \tilde{T}(0)` (`hasDerivAt_controlLagrangian_state_general`), which vanishes
  for admissible variations `\tilde{T}(0) = 0` (`hasDerivAt_controlLagrangian_state`); meanwhile
  `exactAdjoint` satisfies the strong adjoint ODE a.e., so `IsWeakAdjointSol` holds for all
  `TauCeti.IsPiecewiseC1On` test functions (`isWeakAdjointSol_exactAdjoint`).
- We use `TauCeti.IsPiecewiseC1On` on `0..tFinal` as the variational/test space in place of
  `H^1(\Omega)`.
- Statements differentiating `trackingObj` or `controlLagrangian` with respect to `T` or `v` require
  `IntervalIntegrable (fun t ↦ THat t ^ 2) volume 0 tFinal` (i.e. `\hat{T} \in L^2(0, tFinal)`)
  for `trackingObj`, and residual integrability (e.g. `TauCeti.IsPiecewiseC1On T 0 tFinal` and
  `IntervalIntegrable f volume 0 tFinal`) for `controlLagrangian` coordinate derivatives, because
  Mathlib's `intervalIntegral` evaluates non-integrable integrals to `0`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2104_08649

/-! ### 1. Formal Lagrangian -/

section FormalLagrangian

/-- Formal Lagrangian functional `\mathcal{L}(T, \lambda, v)` for the temperature tracking
bang-bang optimal control problem (`\label{s:laggrad}`, line 54). -/
noncomputable def controlLagrangian (K C Ts tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (T lam : ℝ → ℝ) (v : Fin N → ℝ) : ℝ :=
  trackingObj tFinal THat T +
    ∫ t in (0 : ℝ)..tFinal, lam t * (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t)
/-- Definitional unfolding of `controlLagrangian`. -/
theorem controlLagrangian_def (K C Ts tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (T lam : ℝ → ℝ) (v : Fin N → ℝ) :
    controlLagrangian K C Ts tFinal τ N f THat T lam v = trackingObj tFinal THat T +
      ∫ t in (0 : ℝ)..tFinal,
        lam t * (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t) := rfl

private lemma ae_notMem_finset (F : Finset ℝ) : ∀ᵐ t ∂volume, t ∉ (F : Set ℝ) :=
  F.countable_toSet.ae_notMem volume
private lemma ae_notMem_finset_uIoc {a b : ℝ} (F : Finset ℝ) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → t ∈ Set.Ioo (min a b) (max a b) \ (F : Set ℝ) := by
  filter_upwards [ae_notMem_finset (insert (max a b) F)] with t ht htu
  rw [Set.uIoc] at htu
  exact ⟨⟨htu.1, htu.2.lt_of_ne fun heq ↦ ht (heq ▸ Finset.mem_insert_self _ _)⟩,
    fun hmem ↦ ht (Finset.mem_insert_of_mem hmem)⟩
private lemma intervalIntegrable_exp_mul_self {a b : ℝ} (k : ℝ) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume a b) :
    IntervalIntegrable (fun s ↦ Real.exp (k * s) * h s) volume a b :=
  hh.continuousOn_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
private lemma hasDerivAt_exp_mul_self (k t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (k * u)) (Real.exp (k * t) * k) t := by
  simpa using ((hasDerivAt_id t).const_mul k).exp
private lemma intervalIntegrable_stateIntegrand_self {K C Ts tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {f : ℝ → ℝ} {v : Fin N → ℝ} (hf : IntervalIntegrable f volume 0 tFinal) :
    IntervalIntegrable
      (fun s ↦ Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + f s)) volume 0 tFinal :=
  intervalIntegrable_exp_mul_self K (((intervalIntegrable_const (c := K * Ts)).add
    ((intervalIntegrable_bangControl τ N v 0 tFinal).const_mul C)).add hf)
private lemma intervalIntegrable_adjointIntegrand_zero {K tFinal : ℝ} {T THat : ℝ → ℝ}
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal) :
    IntervalIntegrable (fun s ↦ Real.exp (-K * s) * (THat s - T s + 0)) volume 0 tFinal :=
  intervalIntegrable_exp_mul_self (-K) ((hTHat.sub hT).add (intervalIntegrable_const (c := 0)))
private lemma ae_hasDerivAt_exactState {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {f : ℝ → ℝ} (v : Fin N → ℝ) (hf : IntervalIntegrable f volume 0 tFinal) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 tFinal →
      HasDerivAt (exactState K C Ts T0 τ N f v)
        (-K * (exactState K C Ts T0 τ N f v t - Ts) + C * bangControl τ N v t + f t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + f s)
  have hg_int := intervalIntegrable_stateIntegrand_self (K := K) (C := C) (Ts := Ts) (τ := τ)
    (v := v) hf
  filter_upwards [hg_int.ae_hasDerivAt_integral] with t ht htu
  have hI : HasDerivAt (fun u ↦ T0 + ∫ s in (0 : ℝ)..u, g s) (g t) t := by
    simpa using (ht (Set.uIoc_subset_uIcc htu) 0 Set.left_mem_uIcc).const_add T0
  have hd : HasDerivAt (exactState K C Ts T0 τ N f v)
      ((Real.exp (-K * t) * (-K)) * (T0 + ∫ s in (0 : ℝ)..t, g s) + Real.exp (-K * t) * g t) t :=
    ((hasDerivAt_exp_mul_self (-K) t).mul hI).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp only [exactState_def, Pi.mul_apply, g])
  refine hd.congr_deriv ?_
  have hexp : Real.exp (-K * t) * Real.exp (K * t) = 1 := by
    rw [← Real.exp_add, show -K * t + K * t = 0 by ring, Real.exp_zero]
  rw [exactState_def]; dsimp only [g]
  linear_combination (K * Ts + C * bangControl τ N v t + f t) * hexp
private lemma ae_hasDerivAt_exactAdjoint {K tFinal : ℝ} {T THat : ℝ → ℝ}
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 tFinal →
      HasDerivAt (exactAdjoint K tFinal T THat 0)
        (K * exactAdjoint K tFinal T THat 0 t + (T t - THat t)) t := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * (THat s - T s + 0)
  filter_upwards [(intervalIntegrable_adjointIntegrand_zero (K := K) hT
    hTHat).ae_hasDerivAt_integral] with t ht htu
  have hI : HasDerivAt (fun u ↦ ∫ s in u..tFinal, φ s) (-φ t) t := by
    refine (ht (Set.uIoc_subset_uIcc htu) tFinal Set.right_mem_uIcc).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_symm]
  have hd : HasDerivAt (exactAdjoint K tFinal T THat 0)
      ((Real.exp (K * t) * K) * (∫ s in t..tFinal, φ s) + Real.exp (K * t) * (-φ t)) t :=
    ((hasDerivAt_exp_mul_self K t).mul hI).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp only [exactAdjoint_def, Pi.mul_apply,
        Pi.zero_apply, φ])
  refine hd.congr_deriv ?_
  have hexp : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
    rw [← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero]
  rw [exactAdjoint_def]; dsimp only [φ]; linear_combination -(THat t - T t) * hexp

/-- When `T` satisfies the strong state ODE off a finite set `F` on `(0, tFinal)` (`0 ≤ tFinal`),
the formal Lagrangian evaluates to the tracking objective `trackingObj tFinal THat T`. -/
theorem controlLagrangian_eq_trackingObj {K C Ts tFinal : ℝ} (htFinal : 0 ≤ tFinal)
    {τ : ℕ → ℝ} {N : ℕ} {f THat T lam : ℝ → ℝ} {v : Fin N → ℝ} {F : Finset ℝ}
    (hode : ∀ t ∈ Set.Ioo 0 tFinal \ (F : Set ℝ),
      HasDerivAt T (-K * (T t - Ts) + C * bangControl τ N v t + f t) t) :
    controlLagrangian K C Ts tFinal τ N f THat T lam v = trackingObj tFinal THat T := by
  rw [controlLagrangian_def]
  have hzero : ∫ t in (0 : ℝ)..tFinal,
      lam t * (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [ae_notMem_finset_uIoc (a := 0) (b := tFinal) F] with t ht htu
    rw [min_eq_left htFinal, max_eq_right htFinal] at ht; rw [(hode t (ht htu)).deriv]; ring
  rw [hzero, add_zero]

/-- Along `exactState`, `controlLagrangian` agrees with `trackingObj` for any multiplier `lam`. -/
theorem controlLagrangian_exactState_eq_trackingObj {K C Ts T0 tFinal : ℝ}
    {τ : ℕ → ℝ} {N : ℕ} {f THat lam : ℝ → ℝ} {v : Fin N → ℝ}
    (hf : IntervalIntegrable f volume 0 tFinal) :
    controlLagrangian K C Ts tFinal τ N f THat (exactState K C Ts T0 τ N f v) lam v =
      trackingObj tFinal THat (exactState K C Ts T0 τ N f v) := by
  rw [controlLagrangian_def]
  have hzero : ∫ t in (0 : ℝ)..tFinal,
      lam t * (deriv (exactState K C Ts T0 τ N f v) t +
        K * (exactState K C Ts T0 τ N f v t - Ts) - C * bangControl τ N v t - f t) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [ae_hasDerivAt_exactState (K := K) (C := C) (Ts := Ts) (T0 := T0) v hf]
      with t ht htu
    rw [(ht htu).deriv]; ring
  rw [hzero, add_zero]

end FormalLagrangian

/-! ### 2. Weak State and Weak Adjoint Equations -/

section WeakStateAdjoint

/-- Weak state equation (`\label{s:laggrad}`, line 65): the state ODE residual integrates to `0`
against every `TauCeti.IsPiecewiseC1On` multiplier variation `lamTilde` on `[0, tFinal]`. -/
def IsWeakStateSol (K C Ts tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) (v : Fin N → ℝ)
    (T : ℝ → ℝ) : Prop :=
  ∀ lamTilde : ℝ → ℝ, TauCeti.IsPiecewiseC1On lamTilde 0 tFinal →
    ∫ t in (0 : ℝ)..tFinal,
      (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t) * lamTilde t = 0
/-- Definitional unfolding of `IsWeakStateSol`. -/
theorem isWeakStateSol_def (K C Ts tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) (v : Fin N → ℝ)
    (T : ℝ → ℝ) : IsWeakStateSol K C Ts tFinal τ N f v T =
      (∀ lamTilde : ℝ → ℝ, TauCeti.IsPiecewiseC1On lamTilde 0 tFinal →
        ∫ t in (0 : ℝ)..tFinal,
          (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t) * lamTilde t = 0) := rfl
/-- Unfolding equivalence for `IsWeakStateSol`. -/
@[simp, grind =]
theorem isWeakStateSol_iff {K C Ts tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ} {f : ℝ → ℝ}
    {v : Fin N → ℝ} {T : ℝ → ℝ} : IsWeakStateSol K C Ts tFinal τ N f v T ↔
      ∀ lamTilde : ℝ → ℝ, TauCeti.IsPiecewiseC1On lamTilde 0 tFinal →
        ∫ t in (0 : ℝ)..tFinal,
          (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t) * lamTilde t = 0 := Iff.rfl

/-- Weak adjoint equation (`\label{s:laggrad}`, line 66): the adjoint ODE residual integrates to
`0` against every `TauCeti.IsPiecewiseC1On` state variation `TTilde` on `[0, tFinal]`. -/
def IsWeakAdjointSol (K tFinal : ℝ) (THat T lam : ℝ → ℝ) : Prop :=
  ∀ TTilde : ℝ → ℝ, TauCeti.IsPiecewiseC1On TTilde 0 tFinal →
    ∫ t in (0 : ℝ)..tFinal, (-deriv lam t + K * lam t + T t - THat t) * TTilde t = 0
/-- Definitional unfolding of `IsWeakAdjointSol`. -/
theorem isWeakAdjointSol_def (K tFinal : ℝ) (THat T lam : ℝ → ℝ) :
    IsWeakAdjointSol K tFinal THat T lam =
      (∀ TTilde : ℝ → ℝ, TauCeti.IsPiecewiseC1On TTilde 0 tFinal →
        ∫ t in (0 : ℝ)..tFinal, (-deriv lam t + K * lam t + T t - THat t) * TTilde t = 0) := rfl
/-- Unfolding equivalence for `IsWeakAdjointSol`. -/
@[simp, grind =]
theorem isWeakAdjointSol_iff {K tFinal : ℝ} {THat T lam : ℝ → ℝ} :
    IsWeakAdjointSol K tFinal THat T lam ↔
      ∀ TTilde : ℝ → ℝ, TauCeti.IsPiecewiseC1On TTilde 0 tFinal →
        ∫ t in (0 : ℝ)..tFinal, (-deriv lam t + K * lam t + T t - THat t) * TTilde t = 0 := Iff.rfl

/-- For any interval-integrable forcing `f` on `0..tFinal`, `exactState` satisfies the weak state
equation `IsWeakStateSol`. -/
theorem isWeakStateSol_exactState {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {f : ℝ → ℝ} (v : Fin N → ℝ) (hf : IntervalIntegrable f volume 0 tFinal) :
    IsWeakStateSol K C Ts tFinal τ N f v (exactState K C Ts T0 τ N f v) := by
  intro lamTilde _
  refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
  filter_upwards [ae_hasDerivAt_exactState (K := K) (C := C) (Ts := Ts) (T0 := T0) v hf]
    with t ht htu; rw [(ht htu).deriv]; ring

/-- For any interval-integrable `T` and `THat` on `0..tFinal`, the homogeneous exact adjoint
`exactAdjoint K tFinal T THat 0` (`g := 0`) satisfies the weak adjoint equation
`IsWeakAdjointSol`. -/
theorem isWeakAdjointSol_exactAdjoint {K tFinal : ℝ} {T THat : ℝ → ℝ}
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal) :
    IsWeakAdjointSol K tFinal THat T (exactAdjoint K tFinal T THat 0) := by
  intro TTilde _
  refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
  filter_upwards [ae_hasDerivAt_exactAdjoint (K := K) hT hTHat] with t ht htu
  rw [(ht htu).deriv]; ring

end WeakStateAdjoint

/-! ### 3. Gateaux Variational Derivatives of the Formal Lagrangian -/

section GateauxDerivatives

private lemma intervalIntegrable_stateResidual {K C tFinal : ℝ} (τ : ℕ → ℝ) {N : ℕ}
    (htFinal : 0 ≤ tFinal) {f T : ℝ → ℝ} (v : Fin N → ℝ) (Ts : ℝ)
    (hT : TauCeti.IsPiecewiseC1On T 0 tFinal) (hf : IntervalIntegrable f volume 0 tFinal) :
    IntervalIntegrable
      (fun t ↦ deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t) volume 0 tFinal :=
  ((hT.intervalIntegrable_deriv.add (((((uIcc_of_le htFinal ▸ hT.continuousOn).sub
    continuousOn_const).const_mul K)).intervalIntegrable_of_Icc htFinal)).sub
    ((intervalIntegrable_bangControl τ N v 0 tFinal).const_mul C)).sub hf
private lemma intervalIntegrable_trackingTerms {tFinal : ℝ} (htFinal : 0 ≤ tFinal)
    {T TTilde THat : ℝ → ℝ} (hT_cont : ContinuousOn T (Set.Icc 0 tFinal))
    (hTT_cont : ContinuousOn TTilde (Set.Icc 0 tFinal))
    (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hTHat_sq : IntervalIntegrable (fun t ↦ THat t ^ 2) volume 0 tFinal) :
    IntervalIntegrable (fun t ↦ (T t - THat t) ^ 2) volume 0 tFinal ∧
      IntervalIntegrable (fun t ↦ (T t - THat t) * TTilde t) volume 0 tFinal ∧
      IntervalIntegrable (fun t ↦ TTilde t ^ 2) volume 0 tFinal := by
  have hT2 : IntervalIntegrable (fun t ↦ T t ^ 2) volume 0 tFinal :=
    (hT_cont.pow 2).intervalIntegrable_of_Icc htFinal
  have hTT2 : IntervalIntegrable (fun t ↦ TTilde t ^ 2) volume 0 tFinal :=
    (hTT_cont.pow 2).intervalIntegrable_of_Icc htFinal
  have hT_TT : IntervalIntegrable (fun t ↦ T t * TTilde t) volume 0 tFinal :=
    (hT_cont.mul hTT_cont).intervalIntegrable_of_Icc htFinal
  refine ⟨?_, ?_, hTT2⟩
  · simpa only [sub_sq, mul_assoc] using
      (hT2.sub ((hTHat.continuousOn_mul (uIcc_of_le htFinal ▸ hT_cont)).const_mul 2)).add hTHat_sq
  · simpa only [sub_mul] using hT_TT.sub (hTHat.mul_continuousOn (uIcc_of_le htFinal ▸ hTT_cont))
private lemma trackingObj_add_smul {tFinal : ℝ} (htFinal : 0 ≤ tFinal)
    {T TTilde THat : ℝ → ℝ} (hT_cont : ContinuousOn T (Set.Icc 0 tFinal))
    (hTT_cont : ContinuousOn TTilde (Set.Icc 0 tFinal))
    (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hTHat_sq : IntervalIntegrable (fun t ↦ THat t ^ 2) volume 0 tFinal) (eps : ℝ) :
    trackingObj tFinal THat (T + eps • TTilde) = trackingObj tFinal THat T +
      eps * (∫ t in (0 : ℝ)..tFinal, (T t - THat t) * TTilde t) +
      eps ^ 2 * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..tFinal, TTilde t ^ 2) := by
  obtain ⟨hsq, hcross, hTT2⟩ :=
    intervalIntegrable_trackingTerms htFinal hT_cont hTT_cont hTHat hTHat_sq
  have hsplit : (fun t ↦ (T t + eps * TTilde t - THat t) ^ 2) = fun t ↦
      ((T t - THat t) ^ 2 + (2 * eps) * ((T t - THat t) * TTilde t)) + eps ^ 2 * (TTilde t ^ 2) :=
    funext fun t ↦ by ring
  rw [trackingObj_def, trackingObj_def]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsplit, intervalIntegral.integral_add (hsq.add (hcross.const_mul (2 * eps)))
    (hTT2.const_mul (eps ^ 2)), intervalIntegral.integral_add hsq (hcross.const_mul (2 * eps)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
private lemma hasDerivAt_quadratic_at_zero (a₀ a₁ a₂ : ℝ) :
    HasDerivAt (fun eps : ℝ ↦ a₀ + eps * a₁ + eps ^ 2 * a₂) a₁ 0 := by
  convert (((hasDerivAt_id (0 : ℝ)).mul_const a₁).const_add a₀).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a₂) using 1
  · ext eps; simp [add_assoc]
  · simp

/-- Gateaux derivative `\mathcal{L}_\lambda[\tilde{\lambda}]` of `controlLagrangian` with respect
to the adjoint variable `\lambda` (`\label{s:laggrad}`, lines 60 and 65). -/
theorem hasDerivAt_controlLagrangian_lambda {K C Ts tFinal : ℝ} (htFinal : 0 ≤ tFinal)
    {τ : ℕ → ℝ} {N : ℕ} {f THat T lam lamTilde : ℝ → ℝ} {v : Fin N → ℝ}
    (hT : TauCeti.IsPiecewiseC1On T 0 tFinal) (hf : IntervalIntegrable f volume 0 tFinal)
    (hlam : ContinuousOn lam (Set.Icc 0 tFinal))
    (hlamTilde : TauCeti.IsPiecewiseC1On lamTilde 0 tFinal) :
    HasDerivAt
      (fun eps : ℝ ↦ controlLagrangian K C Ts tFinal τ N f THat T (lam + eps • lamTilde) v)
      (∫ t in (0 : ℝ)..tFinal,
        (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t) * lamTilde t) 0 := by
  let R : ℝ → ℝ := fun t ↦ deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t
  have hR_int := intervalIntegrable_stateResidual (K := K) (C := C) τ htFinal v Ts hT hf
  have hlamR := hR_int.continuousOn_mul ((uIcc_of_le htFinal).symm ▸ hlam)
  have hlamTildeR := hR_int.mul_continuousOn hlamTilde.continuousOn
  have heq : (fun eps : ℝ ↦
      controlLagrangian K C Ts tFinal τ N f THat T (lam + eps • lamTilde) v) =
      fun eps : ℝ ↦ controlLagrangian K C Ts tFinal τ N f THat T lam v +
        eps * ∫ t in (0 : ℝ)..tFinal, R t * lamTilde t := funext fun eps ↦ by
    rw [controlLagrangian_def, controlLagrangian_def]
    have hsplit : (fun t ↦ (lam + eps • lamTilde) t * R t) =
        fun t ↦ lam t * R t + eps * (R t * lamTilde t) :=
      funext fun t ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, intervalIntegral.integral_add hlamR (hlamTildeR.const_mul eps),
      intervalIntegral.integral_const_mul]; ring
  rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (∫ t in (0 : ℝ)..tFinal, R t * lamTilde t)).const_add
    (controlLagrangian K C Ts tFinal τ N f THat T lam v)

/-- General Gateaux derivative `\mathcal{L}_T[\tilde{T}]` of `controlLagrangian` with respect to
the state variable `T` when `\lambda(t_{\mathrm{final}}) = 0` and `\tilde{T}(0)` is arbitrary:
produces the boundary term `-\lambda(0) \tilde{T}(0)` alongside the weak adjoint integral,
showing why `\tilde{T}(0) = 0` is required for admissible variations preserving `T(0) = T_0`. -/
theorem hasDerivAt_controlLagrangian_state_general {K C Ts tFinal : ℝ} (htFinal : 0 ≤ tFinal)
    {τ : ℕ → ℝ} {N : ℕ} {f THat T lam TTilde : ℝ → ℝ} {v : Fin N → ℝ}
    (hT : TauCeti.IsPiecewiseC1On T 0 tFinal) (hlam : TauCeti.IsPiecewiseC1On lam 0 tFinal)
    (hlam_end : lam tFinal = 0) (hTTilde : TauCeti.IsPiecewiseC1On TTilde 0 tFinal)
    (hf : IntervalIntegrable f volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hTHat_sq : IntervalIntegrable (fun t ↦ THat t ^ 2) volume 0 tFinal) :
    HasDerivAt (fun eps : ℝ ↦ controlLagrangian K C Ts tFinal τ N f THat (T + eps • TTilde) lam v)
      ((∫ t in (0 : ℝ)..tFinal, (-deriv lam t + K * lam t + T t - THat t) * TTilde t) -
        lam 0 * TTilde 0) 0 := by
  have hT_cont : ContinuousOn T (Set.Icc 0 tFinal) := uIcc_of_le htFinal ▸ hT.continuousOn
  have hlam_cont : ContinuousOn lam (Set.Icc 0 tFinal) := uIcc_of_le htFinal ▸ hlam.continuousOn
  have hTT_cont : ContinuousOn TTilde (Set.Icc 0 tFinal) :=
    uIcc_of_le htFinal ▸ hTTilde.continuousOn
  obtain ⟨FT, hFT⟩ := hT.exists_finset_differentiableAt
  obtain ⟨FTT, hFTT⟩ := hTTilde.exists_finset_differentiableAt
  obtain ⟨Flam, hFlam⟩ := hlam.exists_finset_differentiableAt
  have hlamR := (intervalIntegrable_stateResidual (K := K) (C := C) τ htFinal v Ts hT
    hf).continuousOn_mul hlam.continuousOn
  have hlamdTT := hTTilde.intervalIntegrable_deriv.continuousOn_mul hlam.continuousOn
  have hKlamTT : IntervalIntegrable (fun t ↦ lam t * (K * TTilde t)) volume 0 tFinal :=
    (hlam_cont.mul (hTT_cont.const_mul K)).intervalIntegrable_of_Icc htFinal
  have hlin_int : IntervalIntegrable (fun t ↦ lam t * (deriv TTilde t + K * TTilde t))
      volume 0 tFinal := by simpa only [mul_add] using hlamdTT.add hKlamTT
  have hderiv_add : ∀ eps : ℝ, ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 tFinal →
      lam t * (deriv (T + eps • TTilde) t + K * ((T + eps • TTilde) t - Ts) -
        C * bangControl τ N v t - f t) =
      lam t * (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t) +
        eps * (lam t * (deriv TTilde t + K * TTilde t)) := fun eps ↦ by
    filter_upwards [ae_notMem_finset_uIoc (a := 0) (b := tFinal) (FT ∪ FTT)] with t ht htu
    have hm := ht htu
    have htT := hFT t ⟨hm.1, fun h ↦ hm.2 (Finset.mem_coe.mpr (Finset.mem_union_left FTT h))⟩
    have htTT := hFTT t ⟨hm.1, fun h ↦ hm.2 (Finset.mem_coe.mpr (Finset.mem_union_right FT h))⟩
    have hd_sum : deriv (T + eps • TTilde) t = deriv T t + eps * deriv TTilde t := by
      simpa only [Pi.smul_apply, smul_eq_mul] using
        (htT.hasDerivAt.add (htTT.hasDerivAt.const_smul eps)).deriv
    rw [hd_sum]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    (H := ℝ) (a := 0) (b := tFinal) (F := FTT ∪ Flam) htFinal hTT_cont hlam_cont
    hTTilde.intervalIntegrable_deriv hlam.intervalIntegrable_deriv
    (fun t ht ↦ (hFTT t ⟨by simpa [min_eq_left htFinal, max_eq_right htFinal] using ht.1,
      fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left Flam h))⟩).hasDerivAt)
    (fun t ht ↦ (hFlam t ⟨by simpa [min_eq_left htFinal, max_eq_right htFinal] using ht.1,
      fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right FTT h))⟩).hasDerivAt)
  simp only [RCLike.inner_apply, conj_trivial, hlam_end, mul_zero, zero_sub] at hibp
  have hdlamTT := hlam.intervalIntegrable_deriv.mul_continuousOn hTTilde.continuousOn
  have hibp' : ∫ t in (0 : ℝ)..tFinal, lam t * deriv TTilde t =
      -lam 0 * TTilde 0 - ∫ t in (0 : ℝ)..tFinal, deriv lam t * TTilde t := by
    rw [show (fun t ↦ deriv TTilde t * lam t + TTilde t * deriv lam t) = fun t ↦
        lam t * deriv TTilde t + deriv lam t * TTilde t from funext fun t ↦ by ring,
      intervalIntegral.integral_add hlamdTT hdlamTT] at hibp; linarith
  obtain ⟨_, hT_THat_TT, _⟩ :=
    intervalIntegrable_trackingTerms htFinal hT_cont hTT_cont hTHat hTHat_sq
  have hadj_comb : (∫ t in (0 : ℝ)..tFinal, (T t - THat t) * TTilde t) +
        ∫ t in (0 : ℝ)..tFinal, lam t * (deriv TTilde t + K * TTilde t) =
      (∫ t in (0 : ℝ)..tFinal, (-deriv lam t + K * lam t + T t - THat t) * TTilde t) -
        lam 0 * TTilde 0 := by
    have h_rhs : ∫ t in (0 : ℝ)..tFinal, (-deriv lam t + K * lam t + T t - THat t) * TTilde t =
        (-∫ t in (0 : ℝ)..tFinal, deriv lam t * TTilde t) +
          (∫ t in (0 : ℝ)..tFinal, lam t * (K * TTilde t)) +
          ∫ t in (0 : ℝ)..tFinal, (T t - THat t) * TTilde t := by
      have h1 := intervalIntegral.integral_add (hdlamTT.neg.add hKlamTT) hT_THat_TT
      have h2 := intervalIntegral.integral_add hdlamTT.neg hKlamTT
      rw [show (fun t ↦ (-deriv lam t + K * lam t + T t - THat t) * TTilde t) = fun t ↦
          -(deriv lam t * TTilde t) + lam t * (K * TTilde t) + (T t - THat t) * TTilde t
          from funext fun t ↦ by ring]
      exact h1.trans (congrArg (· + _) (h2.trans (congrArg (· + _) intervalIntegral.integral_neg)))
    rw [show (fun t ↦ lam t * (deriv TTilde t + K * TTilde t)) = fun t ↦
        lam t * deriv TTilde t + lam t * (K * TTilde t) from funext fun t ↦ by ring,
      intervalIntegral.integral_add hlamdTT hKlamTT, hibp', h_rhs]; ring
  have hpoly : (fun eps : ℝ ↦
      controlLagrangian K C Ts tFinal τ N f THat (T + eps • TTilde) lam v) =
      fun eps : ℝ ↦ controlLagrangian K C Ts tFinal τ N f THat T lam v +
        eps * ((∫ t in (0 : ℝ)..tFinal, (-deriv lam t + K * lam t + T t - THat t) * TTilde t) -
          lam 0 * TTilde 0) +
        eps ^ 2 * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..tFinal, TTilde t ^ 2) := funext fun eps ↦ by
    rw [controlLagrangian_def, controlLagrangian_def,
      trackingObj_add_smul htFinal hT_cont hTT_cont hTHat hTHat_sq eps,
      intervalIntegral.integral_congr_ae (hderiv_add eps),
      intervalIntegral.integral_add hlamR (hlin_int.const_mul eps),
      intervalIntegral.integral_const_mul, ← hadj_comb]; ring
  rw [hpoly]; exact hasDerivAt_quadratic_at_zero _ _ _

/-- Gateaux derivative `\mathcal{L}_T[\tilde{T}]` of `controlLagrangian` along an admissible
piecewise-`C¹` state variation `\tilde{T}` satisfying `\tilde{T}(0) = 0`, when
`\lambda(t_{\mathrm{final}}) = 0` (`\label{s:laggrad}`, lines 61 and 66). -/
theorem hasDerivAt_controlLagrangian_state {K C Ts tFinal : ℝ} (htFinal : 0 ≤ tFinal)
    {τ : ℕ → ℝ} {N : ℕ} {f THat T lam TTilde : ℝ → ℝ} {v : Fin N → ℝ}
    (hT : TauCeti.IsPiecewiseC1On T 0 tFinal) (hlam : TauCeti.IsPiecewiseC1On lam 0 tFinal)
    (hlam_end : lam tFinal = 0) (hTTilde : TauCeti.IsPiecewiseC1On TTilde 0 tFinal)
    (hTTilde0 : TTilde 0 = 0) (hf : IntervalIntegrable f volume 0 tFinal)
    (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hTHat_sq : IntervalIntegrable (fun t ↦ THat t ^ 2) volume 0 tFinal) :
    HasDerivAt (fun eps : ℝ ↦ controlLagrangian K C Ts tFinal τ N f THat (T + eps • TTilde) lam v)
      (∫ t in (0 : ℝ)..tFinal, (-deriv lam t + K * lam t + T t - THat t) * TTilde t) 0 := by
  have hgen := hasDerivAt_controlLagrangian_state_general (K := K) (C := C) (Ts := Ts) (τ := τ)
    (v := v) htFinal hT hlam hlam_end hTTilde hf hTHat hTHat_sq
  rwa [hTTilde0, mul_zero, sub_zero] at hgen

/-- Equivalence between `IsWeakStateSol` and vanishing of the Gateaux derivative
`\mathcal{L}_\lambda[\tilde{\lambda}]` across all `TauCeti.IsPiecewiseC1On` test multipliers
`\tilde{\lambda}`. -/
theorem isWeakStateSol_iff_hasDerivAt_controlLagrangian_lambda {K C Ts tFinal : ℝ}
    (htFinal : 0 ≤ tFinal) {τ : ℕ → ℝ} {N : ℕ} {f THat T lam : ℝ → ℝ} {v : Fin N → ℝ}
    (hT : TauCeti.IsPiecewiseC1On T 0 tFinal) (hf : IntervalIntegrable f volume 0 tFinal)
    (hlam : ContinuousOn lam (Set.Icc 0 tFinal)) :
    IsWeakStateSol K C Ts tFinal τ N f v T ↔
      ∀ lamTilde : ℝ → ℝ, TauCeti.IsPiecewiseC1On lamTilde 0 tFinal →
        HasDerivAt (fun eps : ℝ ↦
          controlLagrangian K C Ts tFinal τ N f THat T (lam + eps • lamTilde) v) 0 0 := by
  constructor
  · intro hsol lamTilde hlt
    simpa [hsol lamTilde hlt] using
      hasDerivAt_controlLagrangian_lambda (K := K) (C := C) (Ts := Ts) (τ := τ) (THat := THat)
        (v := v) htFinal hT hf hlam hlt
  · exact fun hd lamTilde hlt ↦
      (hasDerivAt_controlLagrangian_lambda htFinal hT hf hlam hlt).unique (hd lamTilde hlt)

end GateauxDerivatives

/-! ### 4. Reduced-Space Adjoint Gradient Formula -/

section ReducedAdjointGradient

/-- `i`-th component `-C \int_{\Omega_i} \lambda(t)\,dt` of the reduced-space adjoint gradient
(`\label{s:laggrad}`, lines 84–86), evaluated at `exactState` and `exactAdjoint` (`g := 0`). -/
noncomputable def reducedGradComponent (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  -C * ∫ t in (τ i.1)..(τ (i.1 + 1)),
    exactAdjoint K tFinal (exactState K C Ts T0 τ N f v) THat 0 t
/-- Definitional unfolding of `reducedGradComponent`. -/
theorem reducedGradComponent_def (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (v : Fin N → ℝ) (i : Fin N) :
    reducedGradComponent K C Ts T0 tFinal τ N f THat v i =
      -C * ∫ t in (τ i.1)..(τ (i.1 + 1)),
        exactAdjoint K tFinal (exactState K C Ts T0 τ N f v) THat 0 t := rfl
/-- Full reduced-space gradient vector `i ↦ reducedGradComponent ... v i : Fin N → ℝ`. -/
noncomputable def reducedGradVec (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ reducedGradComponent K C Ts T0 tFinal τ N f THat v i
/-- Definitional unfolding of `reducedGradVec`. -/
theorem reducedGradVec_def (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (v : Fin N → ℝ) :
    reducedGradVec K C Ts T0 tFinal τ N f THat v =
      fun i ↦ reducedGradComponent K C Ts T0 tFinal τ N f THat v i := rfl
/-- Coordinate evaluation of `reducedGradVec`. -/
@[simp, grind =]
theorem reducedGradVec_apply (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (v : Fin N → ℝ) (i : Fin N) :
    reducedGradVec K C Ts T0 tFinal τ N f THat v i =
      reducedGradComponent K C Ts T0 tFinal τ N f THat v i := rfl

private lemma mul_indicator_Ioo_one_apply (a b : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    φ t * Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) t = Set.indicator (Set.Ioo a b) φ t := by
  by_cases ht : t ∈ Set.Ioo a b <;> simp [ht]
private lemma integral_mul_indicator_Ioo {tFinal a b : ℝ} {φ : ℝ → ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ tFinal) :
    ∫ t in (0 : ℝ)..tFinal, φ t * Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) t =
      ∫ t in a..b, φ t := by
  have hsub : Set.Ioo a b ⊆ Set.Ioc 0 tFinal := fun t ht ↦ ⟨ha0.trans_lt ht.1, ht.2.le.trans hbt⟩
  have heq : (fun t ↦ φ t * Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) t) =
      Set.indicator (Set.Ioo a b) φ := funext (mul_indicator_Ioo_one_apply a b φ)
  rw [heq, intervalIntegral.integral_of_le (ha0.trans (hab.trans hbt)),
    intervalIntegral.integral_of_le hab, MeasureTheory.integral_indicator measurableSet_Ioo,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub,
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]

/-- On a monotone partition `τ` inside `[0, tFinal]`, integrating `φ * bangControl τ N d` over
`0..tFinal` reduces to the finite sum `∑ i, d i * ∫ t in (τ i.1)..(τ (i.1 + 1)), φ t`. -/
theorem integral_mul_bangControl_eq_sum {tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 tFinal) (d : Fin N → ℝ) :
    ∫ t in (0 : ℝ)..tFinal, φ t * bangControl τ N d t =
      ∑ i : Fin N, d i * ∫ t in (τ i.1)..(τ (i.1 + 1)), φ t := by
  have hsplit : (fun t ↦ φ t * bangControl τ N d t) = fun t ↦ ∑ i : Fin N,
      d i * (φ t * Set.indicator (Set.Ioo (τ i.1) (τ (i.1 + 1))) (fun _ ↦ (1 : ℝ)) t) := by
    ext t; rw [bangControl_eq_sum_indicator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsplit, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_mul_indicator_Ioo]
    · exact hτ0.trans (hτ_mono (Nat.zero_le N) i.isLt.le (Nat.zero_le i.1))
    · exact hτ_mono i.isLt.le (Nat.succ_le_of_lt i.isLt) (Nat.le_succ i.1)
    · exact (hτ_mono (Nat.succ_le_of_lt i.isLt) (Set.mem_Iic.mpr le_rfl)
        (Nat.succ_le_of_lt i.isLt)).trans hτN
  · intro i _
    simp_rw [mul_indicator_Ioo_one_apply]
    exact ⟨(hφ.1.indicator measurableSet_Ioo).const_mul (d i),
      (hφ.2.indicator measurableSet_Ioo).const_mul (d i)⟩

private lemma le_tFinal_of_partition {tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) : 0 ≤ tFinal :=
  hτ0.trans ((hτ_mono (Nat.zero_le N) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le N)).trans hτN)

/-- Coordinate partial derivative of `controlLagrangian` with respect to `v i` (holding `T` and
`lam` fixed) under `0 ≤ τ 0`, `τ N ≤ tFinal`, `MonotoneOn τ (Set.Iic N)`, `ContinuousOn lam
(Set.Icc 0 tFinal)`, and residual interval-integrability. -/
theorem hasDerivAt_controlLagrangian_coord {K C Ts tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
    {f THat T lam : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Icc 0 tFinal))
    (v : Fin N → ℝ)
    (hres : IntervalIntegrable
      (fun t ↦ lam t * (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t))
      volume 0 tFinal) (i : Fin N) :
    HasDerivAt
      (fun eps : ℝ ↦
        controlLagrangian K C Ts tFinal τ N f THat T lam (v + eps • Pi.single i 1))
      (-C * ∫ t in (τ i.1)..(τ (i.1 + 1)), lam t) 0 := by
  have htFinal := le_tFinal_of_partition hτ0 hτN hτ_mono
  have hlam_int := hlam.intervalIntegrable_of_Icc (μ := volume) htFinal
  have hctrl_int := ((intervalIntegrable_bangControl τ N (Pi.single i 1) 0 tFinal).continuousOn_mul
    (uIcc_of_le htFinal ▸ hlam)).const_mul C
  have hsplit : (fun eps : ℝ ↦
      controlLagrangian K C Ts tFinal τ N f THat T lam (v + eps • Pi.single i 1)) =
      fun eps : ℝ ↦ controlLagrangian K C Ts tFinal τ N f THat T lam v +
        eps * (-C * ∫ t in (τ i.1)..(τ (i.1 + 1)), lam t) := funext fun eps ↦ by
    rw [controlLagrangian_def, controlLagrangian_def]
    have heq_int : (fun t ↦ lam t * (deriv T t + K * (T t - Ts) -
        C * bangControl τ N (v + eps • Pi.single i 1) t - f t)) =
        fun t ↦ lam t * (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t) -
          eps * (C * (lam t * bangControl τ N (Pi.single i 1) t)) :=
      funext fun t ↦ by rw [bangControl_add, bangControl_smul]; ring
    rw [heq_int, intervalIntegral.integral_sub hres (hctrl_int.const_mul eps),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_mul_bangControl_eq_sum hτ0 hτN hτ_mono hlam_int]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  rw [hsplit]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (-C * ∫ t in (τ i.1)..(τ (i.1 + 1)), lam t)).const_add
    (controlLagrangian K C Ts tFinal τ N f THat T lam v)

/-- Coordinate partial derivative of `controlLagrangian` with respect to `v i` when `T` is
`TauCeti.IsPiecewiseC1On` and `f` is interval-integrable on `0..tFinal`. -/
theorem hasDerivAt_controlLagrangian_coord_of_isPiecewiseC1On {K C Ts tFinal : ℝ}
    {τ : ℕ → ℝ} {N : ℕ} (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N)) {f THat T lam : ℝ → ℝ}
    (hT : TauCeti.IsPiecewiseC1On T 0 tFinal) (hf : IntervalIntegrable f volume 0 tFinal)
    (hlam : ContinuousOn lam (Set.Icc 0 tFinal)) (v : Fin N → ℝ) (i : Fin N) :
    HasDerivAt
      (fun eps : ℝ ↦
        controlLagrangian K C Ts tFinal τ N f THat T lam (v + eps • Pi.single i 1))
      (-C * ∫ t in (τ i.1)..(τ (i.1 + 1)), lam t) 0 :=
  hasDerivAt_controlLagrangian_coord hτ0 hτN hτ_mono hlam v
    ((intervalIntegrable_stateResidual (K := K) (C := C) τ
      (le_tFinal_of_partition hτ0 hτN hτ_mono) v Ts hT hf).continuousOn_mul
      (uIcc_of_le (le_tFinal_of_partition hτ0 hτN hτ_mono) ▸ hlam)) i

/-- Coordinate partial derivative of `controlLagrangian` expressed via `Function.update v i s` at
`s = v i`. -/
theorem hasDerivAt_controlLagrangian_update {K C Ts tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
    {f THat T lam : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Icc 0 tFinal)) (v : Fin N → ℝ)
    (hres : IntervalIntegrable
      (fun t ↦ lam t * (deriv T t + K * (T t - Ts) - C * bangControl τ N v t - f t))
      volume 0 tFinal) (i : Fin N) :
    HasDerivAt
      (fun s : ℝ ↦ controlLagrangian K C Ts tFinal τ N f THat T lam (Function.update v i s))
      (-C * ∫ t in (τ i.1)..(τ (i.1 + 1)), lam t) (v i) := by
  have hcomp := HasDerivAt.comp_of_eq (v i)
    (hasDerivAt_controlLagrangian_coord (K := K) (C := C) (Ts := Ts) (THat := THat)
      hτ0 hτN hτ_mono hlam v hres i) ((hasDerivAt_id (v i)).sub_const (v i)) (sub_self (v i)).symm
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  have hupd : v + (s - v i) • Pi.single i (1 : ℝ) = Function.update v i s := by
    ext j; by_cases hj : j = i <;> simp [hj, Function.update]
  simp only [Function.comp_apply, id_eq, hupd]

private lemma absolutelyContinuousOnInterval_exactState {K C Ts T0 tFinal : ℝ}
    {τ : ℕ → ℝ} {N : ℕ} {f : ℝ → ℝ} (v : Fin N → ℝ) (hf : IntervalIntegrable f volume 0 tFinal) :
    AbsolutelyContinuousOnInterval (exactState K C Ts T0 τ N f v) 0 tFinal := by
  have hexp : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (-K * t)) 0 tFinal :=
    (((contDiff_const (c := -K)).mul contDiff_id).exp.contDiffOn).absolutelyContinuousOnInterval
  have hint := ((contDiff_const (c := T0)).contDiffOn.absolutelyContinuousOnInterval).add
    ((intervalIntegrable_stateIntegrand_self (K := K) (C := C) (Ts := Ts) (τ := τ) (v := v)
      hf).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc)
  refine (hexp.mul hint).congr fun t _ ↦ ?_; rw [exactState_def]; rfl
private lemma absolutelyContinuousOnInterval_exactAdjoint {K tFinal : ℝ} {T THat : ℝ → ℝ}
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal) :
    AbsolutelyContinuousOnInterval (exactAdjoint K tFinal T THat 0) 0 tFinal := by
  have hexp : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (K * t)) 0 tFinal :=
    (((contDiff_const (c := K)).mul contDiff_id).exp.contDiffOn).absolutelyContinuousOnInterval
  have hint := ((intervalIntegrable_adjointIntegrand_zero (K := K) hT
    hTHat).absolutelyContinuousOnInterval_intervalIntegral Set.right_mem_uIcc).neg
  refine (hexp.mul hint).congr fun t _ ↦ ?_
  simp only [exactAdjoint_def, Pi.mul_apply, Pi.neg_apply, Pi.zero_apply]
  nth_rw 1 [intervalIntegral.integral_symm]; rw [neg_neg]
private lemma integral_stateDiff_mul_perturbation {K C Ts T0 tFinal : ℝ} (htFinal : 0 ≤ tFinal)
    {τ : ℕ → ℝ} {N : ℕ} (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N)) {f THat : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (v d : Fin N → ℝ) :
    ∫ t in (0 : ℝ)..tFinal,
      (exactState K C Ts T0 τ N f v t - THat t) * exactState K C 0 0 τ N 0 d t =
      ∑ i : Fin N, d i * reducedGradComponent K C Ts T0 tFinal τ N f THat v i := by
  let T := exactState K C Ts T0 τ N f v
  let lam := exactAdjoint K tFinal T THat 0
  let δT := exactState K C 0 0 τ N 0 d
  have hT_int := (continuousOn_exactState (K := K) (C := C) (Ts := Ts) (T0 := T0) (τ := τ)
    (v := v) hf).intervalIntegrable_of_Icc (μ := volume) htFinal
  have hlam_cont : ContinuousOn lam (Set.Icc 0 tFinal) :=
    continuousOn_exactAdjoint (K := K) hT_int hTHat (intervalIntegrable_const (c := 0))
  have hlam_int := hlam_cont.intervalIntegrable_of_Icc (μ := volume) htFinal
  have hδT_cont : ContinuousOn δT (Set.Icc 0 tFinal) :=
    continuousOn_exactState (intervalIntegrable_const (c := 0))
  have hlam_ac := absolutelyContinuousOnInterval_exactAdjoint (K := K) hT_int hTHat
  have hδT_ac := absolutelyContinuousOnInterval_exactState (K := K) (C := C) (Ts := 0)
    (T0 := 0) (tFinal := tFinal) (τ := τ) (N := N) d (intervalIntegrable_const (c := 0))
  have hibp := hlam_ac.integral_mul_deriv_eq_deriv_mul hδT_ac
  have hlam_end : lam tFinal = 0 := exactAdjoint_right K tFinal T THat 0
  have hδT_zero : δT 0 = 0 := exactState_zero K C 0 0 τ N 0 d
  change ∫ t in (0 : ℝ)..tFinal, lam t * deriv δT t =
      lam tFinal * δT tFinal - lam 0 * δT 0 - ∫ t in (0 : ℝ)..tFinal, deriv lam t * δT t at hibp
  rw [hlam_end, hδT_zero, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
  have hdlam_δT := hlam_ac.intervalIntegrable_deriv.mul_continuousOn (uIcc_of_le htFinal ▸ hδT_cont)
  have hKlam_δT : IntervalIntegrable (fun t ↦ K * lam t * δT t) volume 0 tFinal :=
    ((hlam_cont.const_mul K).mul hδT_cont).intervalIntegrable_of_Icc htFinal
  have hlam_dδT := hδT_ac.intervalIntegrable_deriv.continuousOn_mul (uIcc_of_le htFinal ▸ hlam_cont)
  have h1 : ∫ t in (0 : ℝ)..tFinal, (T t - THat t) * δT t =
      (∫ t in (0 : ℝ)..tFinal, deriv lam t * δT t) - ∫ t in (0 : ℝ)..tFinal, K * lam t * δT t := by
    rw [← intervalIntegral.integral_sub hdlam_δT hKlam_δT]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_hasDerivAt_exactAdjoint (K := K) hT_int hTHat] with t ht htu
    rw [(ht htu).deriv]; ring
  have h2 : ∫ t in (0 : ℝ)..tFinal, (T t - THat t) * δT t =
      -C * ∫ t in (0 : ℝ)..tFinal, lam t * bangControl τ N d t := by
    have hcomm : (fun t ↦ lam t * (deriv δT t + K * δT t)) =
        fun t ↦ lam t * deriv δT t + K * lam t * δT t := funext fun t ↦ by ring
    have hcongr : ∫ t in (0 : ℝ)..tFinal, lam t * (deriv δT t + K * δT t) =
        C * ∫ t in (0 : ℝ)..tFinal, lam t * bangControl τ N d t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_hasDerivAt_exactState (K := K) (C := C) (Ts := 0) (T0 := 0) (τ := τ) d
        (intervalIntegrable_const (c := 0))] with t ht htu
      have hdt := (ht htu).deriv; simp only [sub_zero, add_zero] at hdt
      change lam t * (deriv (exactState K C 0 0 τ N (fun _ ↦ 0) d) t +
          K * exactState K C 0 0 τ N (fun _ ↦ 0) d t) = C * (lam t * bangControl τ N d t)
      rw [hdt]; ring
    have hadd_neg : (-∫ t in (0 : ℝ)..tFinal, lam t * deriv δT t) -
        ∫ t in (0 : ℝ)..tFinal, K * lam t * δT t =
        -(∫ t in (0 : ℝ)..tFinal, lam t * (deriv δT t + K * δT t)) := by
      have h_int : ∫ t in (0 : ℝ)..tFinal, lam t * deriv δT t + K * lam t * δT t =
          (∫ t in (0 : ℝ)..tFinal, lam t * deriv δT t) +
            ∫ t in (0 : ℝ)..tFinal, K * lam t * δT t :=
        intervalIntegral.integral_add (by exact hlam_dδT) hKlam_δT
      rw [hcomm, h_int]; ring
    rw [h1, ← neg_eq_iff_eq_neg.mpr hibp, hadd_neg, hcongr]; ring
  rw [h2, neg_mul, integral_mul_bangControl_eq_sum hτ0 hτN hτ_mono hlam_int d, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [reducedGradComponent_def]; ring
private lemma exactState_add_eqOn {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 tFinal) (v h : Fin N → ℝ) :
    Set.EqOn (exactState K C Ts T0 τ N f (v + h))
      (exactState K C Ts T0 τ N f v + exactState K C 0 0 τ N 0 h) (Set.uIcc 0 tFinal) := by
  intro t ht
  have had := exactState_add_smul (K := K) (C := C) (Ts := Ts) (T0 := T0) (τ := τ) (N := N)
    v h 1 t (hf.mono_set (uIcc_subset_uIcc_left ht))
  rw [one_smul] at had
  have h0_eq : exactState K C 0 0 τ N 0 h t =
      Real.exp (-K * t) * ∫ s in (0 : ℝ)..t, Real.exp (K * s) * (C * bangControl τ N h s) := by
    rw [exactState_def]; simp
  rw [had, Pi.add_apply, one_mul, h0_eq]
/-- Exact quadratic Taylor expansion of `reducedTrackingObj` around `v` along perturbation
`h : Fin N → ℝ`, used to prove convexity and global 1-opt sufficiency on `[0, 1]^N`. -/
theorem reducedTrackingObj_add_eq {K C Ts T0 tFinal : ℝ} (htFinal : 0 ≤ tFinal)
    {τ : ℕ → ℝ} {N : ℕ} (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N)) {f THat : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hTHat_sq : IntervalIntegrable (fun t ↦ THat t ^ 2) volume 0 tFinal) (v h : Fin N → ℝ) :
    reducedTrackingObj K C Ts T0 tFinal τ N f THat (v + h) =
      reducedTrackingObj K C Ts T0 tFinal τ N f THat v +
        (∑ i : Fin N, h i * reducedGradComponent K C Ts T0 tFinal τ N f THat v i) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..tFinal, (exactState K C 0 0 τ N 0 h t) ^ 2 := by
  let T := exactState K C Ts T0 τ N f v
  let δT := exactState K C 0 0 τ N (0 : ℝ → ℝ) h
  rw [reducedTrackingObj_def, reducedTrackingObj_def,
    trackingObj_congr (exactState_add_eqOn hf v h),
    show T + δT = T + (1 : ℝ) • δT from by rw [one_smul],
    trackingObj_add_smul htFinal (continuousOn_exactState hf)
      (continuousOn_exactState (f := (0 : ℝ → ℝ)) (intervalIntegrable_const (c := 0)))
      hTHat hTHat_sq 1, one_mul, one_pow, one_mul,
    integral_stateDiff_mul_perturbation htFinal hτ0 hτN hτ_mono hf hTHat v h]
private lemma abs_bangControl_le_norm {τ : ℕ → ℝ} {N : ℕ} (hτ_mono : MonotoneOn τ (Set.Iic N))
    (h : Fin N → ℝ) (t : ℝ) : |bangControl τ N h t| ≤ ‖h‖ := by
  by_cases hmem : ∃ i : Fin N, t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))
  · obtain ⟨i, hi⟩ := hmem
    rw [bangControl_apply_of_mem_Ioo hτ_mono h hi, ← Real.norm_eq_abs]; exact norm_le_pi_norm h i
  · push Not at hmem
    have hzero : bangControl τ N h t = 0 := by
      rw [bangControl_def]; exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hm ↦ hmem i hm
    rw [hzero, abs_zero]; exact norm_nonneg h
private lemma abs_exactState_zero_le {K C tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    (hτ_mono : MonotoneOn τ (Set.Iic N)) (h : Fin N → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 tFinal) :
    |exactState K C 0 0 τ N 0 h t| ≤ (Real.exp (2 * (|K| * tFinal)) * |C| * tFinal) * ‖h‖ := by
  rw [exactState_def, zero_add, ← intervalIntegral.integral_const_mul]
  have hbound : ∀ s ∈ Set.uIoc 0 t,
      ‖Real.exp (-K * t) * (Real.exp (K * s) * (K * 0 + C * bangControl τ N h s + 0))‖ ≤
        Real.exp (2 * (|K| * tFinal)) * |C| * ‖h‖ := fun s hs ↦ by
    rw [Set.uIoc_of_le ht.1] at hs
    have h1 : Real.exp (-K * t) ≤ Real.exp (|K| * tFinal) := Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_right (abs_neg K ▸ le_abs_self (-K)) ht.1).trans
        (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg K))
    have h2 : Real.exp (K * s) ≤ Real.exp (|K| * tFinal) := Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_right (le_abs_self K) hs.1.le).trans
        (mul_le_mul_of_nonneg_left (hs.2.trans ht.2) (abs_nonneg K))
    have hexp : Real.exp (-K * t) * Real.exp (K * s) ≤ Real.exp (2 * (|K| * tFinal)) :=
      (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, ← two_mul])
    rw [mul_zero, zero_add, add_zero, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-K * t) * (Real.exp (K * s) * (|C| * |bangControl τ N h s|))
        = (Real.exp (-K * t) * Real.exp (K * s)) * (|C| * |bangControl τ N h s|) := by ring
      _ ≤ Real.exp (2 * (|K| * tFinal)) * (|C| * ‖h‖) := mul_le_mul hexp
        (mul_le_mul_of_nonneg_left (abs_bangControl_le_norm hτ_mono h s) (abs_nonneg C))
        (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 * (|K| * tFinal)) * |C| * ‖h‖ := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hnorm ⊢; rw [abs_of_nonneg ht.1] at hnorm
  exact (hnorm.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))).trans_eq (by ring)

section ReducedObjectiveDerivatives

variable {K C Ts T0 tFinal : ℝ} (htFinal : 0 ≤ tFinal) {τ : ℕ → ℝ} {N : ℕ}
  (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
  {f THat : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 tFinal)
  (hTHat : IntervalIntegrable THat volume 0 tFinal)
  (hTHat_sq : IntervalIntegrable (fun t ↦ THat t ^ 2) volume 0 tFinal)
include htFinal hτ0 hτN hτ_mono hf hTHat hTHat_sq

/-- Directional derivative of `reducedTrackingObj` along `d : Fin N → ℝ` (`\label{s:laggrad}`,
lines 83–87). -/
theorem hasDerivAt_reducedTrackingObj_dir (v d : Fin N → ℝ) :
    HasDerivAt (fun eps : ℝ ↦ reducedTrackingObj K C Ts T0 tFinal τ N f THat (v + eps • d))
      (∑ i : Fin N, d i * reducedGradComponent K C Ts T0 tFinal τ N f THat v i) 0 := by
  have hpoly : (fun eps : ℝ ↦ reducedTrackingObj K C Ts T0 tFinal τ N f THat (v + eps • d)) =
      fun eps : ℝ ↦ reducedTrackingObj K C Ts T0 tFinal τ N f THat v +
        eps * (∑ i : Fin N, d i * reducedGradComponent K C Ts T0 tFinal τ N f THat v i) +
        eps ^ 2 * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..tFinal, (exactState K C 0 0 τ N 0 d t) ^ 2) :=
    funext fun eps ↦ by
      rw [reducedTrackingObj_add_eq htFinal hτ0.symm.le hτN.le hτ_mono hf hTHat hTHat_sq v
        (eps • d)]
      have hsmul : (fun t ↦ (exactState K C 0 0 τ N 0 (eps • d) t) ^ 2) =
          fun t ↦ eps ^ 2 * (exactState K C 0 0 τ N 0 d t) ^ 2 := funext fun t ↦ by
        have had := exactState_add_smul (K := K) (C := C) (Ts := 0) (T0 := 0) (τ := τ) (N := N)
          (0 : Fin N → ℝ) d eps t (intervalIntegrable_const (c := 0))
        have hzero : exactState K C 0 0 τ N (fun _ ↦ 0) 0 t = 0 := by
          rw [exactState_def]; simp [bangControl_def]
        have h0d : exactState K C 0 0 τ N 0 (eps • d) t =
            exactState K C 0 0 τ N (fun _ ↦ 0) (eps • d) t := rfl
        rw [zero_add] at had; rw [h0d, had, hzero, zero_add, exactState_def]
        simp only [mul_zero, zero_add, Pi.zero_apply, add_zero]; ring
      have hsum : (∑ i : Fin N, (eps • d) i *
          reducedGradComponent K C Ts T0 tFinal τ N f THat v i) =
          eps * ∑ i : Fin N, d i * reducedGradComponent K C Ts T0 tFinal τ N f THat v i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hsum, hsmul, intervalIntegral.integral_const_mul]; ring
  rw [hpoly]; exact hasDerivAt_quadratic_at_zero _ _ _

/-- Coordinate partial derivative of `reducedTrackingObj` with respect to `v i`
(`\label{s:laggrad}`, equation (85)). -/
theorem hasDerivAt_reducedTrackingObj_coord (v : Fin N → ℝ) (i : Fin N) :
    HasDerivAt
      (fun eps : ℝ ↦ reducedTrackingObj K C Ts T0 tFinal τ N f THat (v + eps • Pi.single i 1))
      (reducedGradComponent K C Ts T0 tFinal τ N f THat v i) 0 := by
  simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using
    hasDerivAt_reducedTrackingObj_dir htFinal hτ0 hτN hτ_mono hf hTHat hTHat_sq v (Pi.single i 1)

/-- Fréchet derivative of `reducedTrackingObj` on `Fin N → ℝ`, given by the linear functional
pairing with `reducedGradVec`. -/
theorem hasFDerivAt_reducedTrackingObj (v : Fin N → ℝ) :
    HasFDerivAt (reducedTrackingObj K C Ts T0 tFinal τ N f THat)
      (∑ i : Fin N, reducedGradVec K C Ts T0 tFinal τ N f THat v i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let M₀ : ℝ := Real.exp (2 * (|K| * tFinal)) * |C| * tFinal
  let C₀ : ℝ := (1 / 2 : ℝ) * M₀ ^ 2 * tFinal
  have hrem : (fun h : Fin N → ℝ ↦
      reducedTrackingObj K C Ts T0 tFinal τ N f THat (v + h) -
        reducedTrackingObj K C Ts T0 tFinal τ N f THat v -
        (∑ i : Fin N, reducedGradVec K C Ts T0 tFinal τ N f THat v i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) h) =
      fun h : Fin N → ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..tFinal,
        (exactState K C 0 0 τ N 0 h t) ^ 2 := funext fun h ↦ by
    rw [reducedTrackingObj_add_eq htFinal hτ0.symm.le hτN.le hτ_mono hf hTHat hTHat_sq v h]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      reducedGradVec_apply]
    simp_rw [mul_comm (h _) (reducedGradComponent K C Ts T0 tFinal τ N f THat v _)]; ring
  rw [hrem]
  have hbig : (fun h : Fin N → ℝ ↦
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..tFinal, (exactState K C 0 0 τ N 0 h t) ^ 2) =O[𝓝 0]
      fun h : Fin N → ℝ ↦ ‖h‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C₀ (Filter.Eventually.of_forall fun h ↦ ?_)
    have hbd : ∀ t ∈ Set.uIoc 0 tFinal, ‖(exactState K C 0 0 τ N 0 h t) ^ 2‖ ≤ M₀ ^ 2 * ‖h‖ ^ 2 :=
      fun t ht ↦ by
        rw [Set.uIoc_of_le htFinal] at ht
        have hst := abs_exactState_zero_le (K := K) (C := C) hτ_mono h (Set.Ioc_subset_Icc_self ht)
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hst 2).trans_eq (by ring)
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg htFinal] at hint_bd
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hint_bd (by norm_num)).trans_eq (by dsimp only [C₀]; ring)
  exact hbig.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (E' := Fin N → ℝ) (by norm_num))

/-- Hilbert-space gradient of `x ↦ reducedTrackingObj ... x.ofLp` on `EuclideanSpace ℝ (Fin N)`
at `WithLp.toLp 2 v`, equal to `WithLp.toLp 2 (reducedGradVec ... v)`. -/
theorem hasGradientAt_reducedTrackingObj (v : Fin N → ℝ) :
    HasGradientAt
      (fun x : EuclideanSpace ℝ (Fin N) ↦ reducedTrackingObj K C Ts T0 tFinal τ N f THat x.ofLp)
      (WithLp.toLp 2 (reducedGradVec K C Ts T0 tFinal τ N f THat v)) (WithLp.toLp 2 v) := by
  have hf_lp := (hasFDerivAt_reducedTrackingObj (K := K) (C := C) (Ts := Ts) (T0 := T0)
    htFinal hτ0 hτN hτ_mono hf hTHat hTHat_sq v).comp
    (WithLp.toLp 2 v) (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]; convert hf_lp using 1
  · rfl
  · ext y
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
end ReducedObjectiveDerivatives
end ReducedAdjointGradient

/-! ### 5. Non-Vacuity Concrete Gradient Witness -/
section Witness
private lemma uniformNode_two_values :
    uniformNode 2 2 0 = 0 ∧ uniformNode 2 2 1 = 1 ∧ uniformNode 2 2 2 = 2 := by
  have h0 : uniformNode 2 2 0 = 0 := uniformNode_zero 2 2
  have h1 : uniformNode 2 2 1 = 1 := by
    have hsub := uniformNode_succ_sub 2 2 0; rw [h0] at hsub; norm_num at hsub; linarith
  exact ⟨h0, h1, uniformNode_self (by norm_num)⟩
private lemma integral_bangControl_two_piece (u : Fin 2 → ℝ) (i : Fin 2) {a t : ℝ}
    (ha : uniformNode 2 2 i.1 ≤ a) (hat : a ≤ t) (ht : t ≤ uniformNode 2 2 (i.1 + 1)) :
    ∫ s in a..t, bangControl (uniformNode 2 2) 2 u s = u i * (t - a) := by
  have hmono : MonotoneOn (uniformNode 2 2) (Set.Iic 2) :=
    (monotone_uniformNode (by norm_num) 2).monotoneOn _
  have hcongr : ∫ s in a..t, bangControl (uniformNode 2 2) 2 u s = ∫ s in a..t, u i := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_notMem_finset ({t} : Finset ℝ)] with s hs hsu
    rw [Set.uIoc_of_le hat] at hsu
    exact bangControl_apply_of_mem_Ioo hmono u (i := i)
      ⟨ha.trans_lt hsu.1, (hsu.2.lt_of_ne fun hst ↦ hs (Finset.mem_singleton.mpr hst)).trans_le ht⟩
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
private lemma exactState_two_piece_apply (u : Fin 2 → ℝ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, exactState 0 1 0 0 (uniformNode 2 2) 2 0 u t = u 0 * t) ∧
    (∀ t ∈ Set.Icc (1 : ℝ) 2,
      exactState 0 1 0 0 (uniformNode 2 2) 2 0 u t = u 0 + u 1 * (t - 1)) := by
  obtain ⟨hτ0, hτ1, hτ2⟩ := uniformNode_two_values
  have h0_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..t, bangControl (uniformNode 2 2) 2 u s = u 0 * t := fun t ht ↦ by
    simpa [sub_zero] using integral_bangControl_two_piece u 0 hτ0.le ht.1 (ht.2.trans hτ1.symm.le)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [exactState_def]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_add, Pi.zero_apply, add_zero]
    exact h0_int t ht
  · rw [exactState_def]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_add, Pi.zero_apply, add_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_bangControl (uniformNode 2 2) 2 u 0 1)
        (intervalIntegrable_bangControl (uniformNode 2 2) 2 u 1 t),
      h0_int 1 ⟨zero_le_one, le_rfl⟩, mul_one,
      integral_bangControl_two_piece u 1 hτ1.le ht.1
        (ht.2.trans (by simpa [show (1 + 1 : ℕ) = 2 by rfl] using hτ2.symm.le))]
private lemma integral_quad_poly (a b c x y : ℝ) :
    ∫ t in x..y, (a * t ^ 2 + b * t) + c =
      a * ((y ^ 3 - x ^ 3) / 3) + b * ((y ^ 2 - x ^ 2) / 2) + c * (y - x) := by
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ a * t ^ 2) volume x y :=
    (intervalIntegral.intervalIntegrable_pow 2).const_mul a
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ b * t) volume x y :=
    intervalIntegral.intervalIntegrable_id.const_mul b
  rw [intervalIntegral.integral_add (hi1.add hi2) intervalIntegrable_const,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring

/-- Non-vacuity witness on `N = 2, K = 0, C = 1, Ts = 0, T0 = 0, tFinal = 2, f = 0, THat = 1,
v = 0` with uniform partition `τ = uniformNode 2 2`: evaluates `exactState = 0`,
`exactAdjoint t = 2 - t`, `reducedGradComponent` (`-(3 / 2)` at `i = 0`, `-(1 / 2)` at `i = 1`),
the closed-form quadratic `reducedTrackingObj`, and `HasGradientAt` on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem witness_reducedGrad_two_piece :
    let τ := uniformNode 2 2
    let f : ℝ → ℝ := 0
    let THat : ℝ → ℝ := fun _ ↦ 1
    let v : Fin 2 → ℝ := 0
    (∀ t : ℝ, exactState 0 1 0 0 τ 2 f v t = 0) ∧
    (∀ t : ℝ, exactAdjoint 0 2 (exactState 0 1 0 0 τ 2 f v) THat 0 t = 2 - t) ∧
    reducedGradComponent 0 1 0 0 2 τ 2 f THat v 0 = -(3 / 2 : ℝ) ∧
    reducedGradComponent 0 1 0 0 2 τ 2 f THat v 1 = -(1 / 2 : ℝ) ∧
    (∀ u : Fin 2 → ℝ, reducedTrackingObj 0 1 0 0 2 τ 2 f THat u =
      (2 / 3 : ℝ) * u 0 ^ 2 + (1 / 2 : ℝ) * u 0 * u 1 + (1 / 6 : ℝ) * u 1 ^ 2 -
        (3 / 2 : ℝ) * u 0 - (1 / 2 : ℝ) * u 1 + 1) ∧
    HasGradientAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ reducedTrackingObj 0 1 0 0 2 τ 2 f THat x.ofLp)
      (WithLp.toLp 2 (reducedGradVec 0 1 0 0 2 τ 2 f THat v)) (WithLp.toLp 2 v) := by
  intro τ f THat v
  obtain ⟨hτ0, hτ1, hτ2⟩ := uniformNode_two_values
  have hT_zero : ∀ t : ℝ, exactState 0 1 0 0 τ 2 f v t = 0 := fun t ↦ by
    rw [exactState_def]; simp [f, bangControl_def, v]
  have hlam : ∀ t : ℝ, exactAdjoint 0 2 (exactState 0 1 0 0 τ 2 f v) THat 0 t = 2 - t := fun t ↦ by
    rw [exactAdjoint_def]; simp [hT_zero, THat]
  have hg0 : reducedGradComponent 0 1 0 0 2 τ 2 f THat v 0 = -(3 / 2 : ℝ) := by
    rw [reducedGradComponent_def]; simp only [Fin.val_zero, zero_add, hlam, neg_mul, one_mul]
    dsimp only [τ]; rw [hτ0, hτ1, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  have hg1 : reducedGradComponent 0 1 0 0 2 τ 2 f THat v 1 = -(1 / 2 : ℝ) := by
    rw [reducedGradComponent_def]
    simp only [Fin.val_one, show (1 + 1 : ℕ) = 2 by rfl, hlam, neg_mul, one_mul]
    dsimp only [τ]; rw [hτ1, hτ2, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  have hquad : ∀ u : Fin 2 → ℝ, reducedTrackingObj 0 1 0 0 2 τ 2 f THat u =
      (2 / 3 : ℝ) * u 0 ^ 2 + (1 / 2 : ℝ) * u 0 * u 1 + (1 / 6 : ℝ) * u 1 ^ 2 -
        (3 / 2 : ℝ) * u 0 - (1 / 2 : ℝ) * u 1 + 1 := fun u ↦ by
    obtain ⟨h0, h1⟩ := exactState_two_piece_apply u
    have hT_cont := continuousOn_exactState (K := 0) (C := 1) (Ts := 0) (T0 := 0) (tFinal := 2)
      (τ := τ) (N := 2) (v := u) (intervalIntegrable_const (c := 0))
    have hint01 : IntervalIntegrable (fun t ↦ (exactState 0 1 0 0 τ 2 f u t - THat t) ^ 2)
        volume 0 1 := (((hT_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).sub
          continuousOn_const).pow 2).intervalIntegrable_of_Icc (by norm_num)
    have hint12 : IntervalIntegrable (fun t ↦ (exactState 0 1 0 0 τ 2 f u t - THat t) ^ 2)
        volume 1 2 := (((hT_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).sub
          continuousOn_const).pow 2).intervalIntegrable_of_Icc (by norm_num)
    have hc01 : ∫ t in (0 : ℝ)..1, (exactState 0 1 0 0 τ 2 f u t - THat t) ^ 2 =
        ∫ t in (0 : ℝ)..1, (u 0 ^ 2 * t ^ 2 + (-2 * u 0) * t) + 1 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht; dsimp only [τ, f, THat]; rw [h0 t ht]; ring
    have hc12 : ∫ t in (1 : ℝ)..2, (exactState 0 1 0 0 τ 2 f u t - THat t) ^ 2 =
        ∫ t in (1 : ℝ)..2,
          (u 1 ^ 2 * t ^ 2 + (2 * u 1 * (u 0 - u 1 - 1)) * t) + (u 0 - u 1 - 1) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht; dsimp only [τ, f, THat]; rw [h1 t ht]; ring
    rw [reducedTrackingObj_def, trackingObj_def,
      ← intervalIntegral.integral_add_adjacent_intervals hint01 hint12,
      hc01, hc12, integral_quad_poly, integral_quad_poly]; ring
  exact ⟨hT_zero, hlam, hg0, hg1, hquad,
    hasGradientAt_reducedTrackingObj (K := 0) (C := 1) (Ts := 0) (T0 := 0) (tFinal := 2)
      (τ := τ) (N := 2) (by norm_num) hτ0 hτ2 ((monotone_uniformNode (by norm_num) 2).monotoneOn _)
      (f := f) (THat := THat) (intervalIntegrable_const (c := 0))
      (intervalIntegrable_const (c := 1)) (intervalIntegrable_const (c := 1 ^ 2)) v⟩
end Witness
end Papers.arxiv_2104_08649

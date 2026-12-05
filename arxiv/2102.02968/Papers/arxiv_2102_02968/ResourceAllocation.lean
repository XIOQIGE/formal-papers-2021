module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein A. Ammar, Raviraj Adve, Shahram
   Shahbazpanahi, Gary Boudreau, Kothapalli Srinivas, "Resource Allocation and Scheduling in
   Non-coherent User-centric Cell-free MIMO", arXiv:2102.02968 (v1),
   https://arxiv.org/abs/2102.02968. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.QuadraticTransformExt
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2102_02968.ProblemFormulation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Order
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Resource Allocation Updates, BCD Convergence, and Fairness Metrics (`arXiv:2102.02968v1`)

Formalizes the mathematical developments of Sections IV-A, IV-B, and V of
`main.tex` (`arXiv:2102.02968v1`):

1. **Section IV-A (closed-form updates & KKT sufficiency)**:
   - First-order and global optimality of `optBeta` (`\eqref{eq:beta_opt}`).
   - Hermiticity, positive semidefiniteness, and positive definiteness of `beamformerMatrix`.
   - Exact index-swapped quadratic decomposition `f4Lagrangian_eq_const_add_sum_quad`.
   - Global maximization, uniqueness, coordinate `ℝ`-Fréchet stationarity, and Lagrangian KKT
     global sufficiency for the repaired optimal beamformer `optBeamformer`
     (`\eqref{eq:beamformer_opt_2}`).
2. **Section IV-B (fixed-weight BCD monotonicity & convergence)**:
   - Regularized reweighting `updateWeights` (`\eqref{eq:weightsUpdate}`).
   - Fixed-weight BCD step predicate `IsBCDFixedWeightStep`, KKT realization, monotonicity of
     `wsrP2`, uniform Cauchy–Schwarz / power upper bound `wsrP2_le_upper_bound`, and convergence
     `tendsto_wsrP2_of_bcdSeq`.
3. **Section V (proportional fairness, EWMA, actual rate, and area pilot reuse)**:
   - `propFairWeight` (`\eqref{eq:UserWeight}`), `ewmaAvgRate`, `actualRate`
     (`\eqref{eq:ActualRate}`), and `areaPilotReuseFactor`.
-/

public section

namespace Papers.arxiv_2102_02968

open PaperLib
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder Topology

section OptimalUpdates

variable {B U : Type*} {M : ℕ}

private theorem hermQuadForm_sum {ι α : Type*} [Fintype ι] (s : Finset α)
    (A : α → Matrix ι ι ℂ) (x : ι → ℂ) :
    Matrix.hermQuadForm (∑ i ∈ s, A i) x = ∑ i ∈ s, Matrix.hermQuadForm (A i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem hermQuadForm_ofReal_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℂ)
    (x : ι → ℂ) :
    Matrix.hermQuadForm ((c : ℂ) • A) x = c * Matrix.hermQuadForm A x := by
  rw [Matrix.hermQuadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    RCLike.re_to_complex, Complex.re_ofReal_mul, Matrix.hermQuadForm_def, RCLike.re_to_complex]

private theorem hasFDerivAt_const_add_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (c : ℝ) (x : E) :
    HasFDerivAt (fun z ↦ f z + c) (0 : E →L[ℝ] ℝ) x ↔ HasFDerivAt f (0 : E →L[ℝ] ℝ) x := by
  constructor
  · intro h
    have hsub := h.sub (hasFDerivAt_const c x)
    rw [sub_zero] at hsub
    convert hsub using 1
    ext y
    simp
  · intro h
    exact h.add_const c

private theorem hermQuadForm_quadTransformTerm_eq (a : ℂ) (Bval : ℝ) (z : ℂ) :
    Optimization.FractionalProgramming.quadTransformTerm a Bval z =
      2 * RCLike.re (star (fun _ : Fin 1 ↦ z) ⬝ᵥ (fun _ ↦ a)) -
        Matrix.hermQuadForm (Matrix.diagonal fun _ : Fin 1 ↦ (Bval : ℂ)) (fun _ ↦ z) := by
  rw [Optimization.FractionalProgramming.quadTransformTerm_def, Matrix.hermQuadForm_diagonal]
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Pi.star_apply, RCLike.re_to_complex, Complex.ofReal_re]
  ring

/-- Global upper bound for `optBeta` in `f4Obj` (`\eqref{eq:beta_opt}`). -/
theorem f4Obj_le_optBeta [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 ≤ γ u)
    (β : B → U → ℂ) :
    f4Obj E hHat Θ σZSq δ w γ β ≤
      f4Obj E hHat Θ σZSq δ w γ (optBeta E hHat Θ σZSq δ w γ) := by
  rw [f4Obj_def, f4Obj_def]
  refine add_le_add_right (Finset.sum_le_sum fun r _ ↦ ?_) _
  rw [(f3Term_eq_f2Term_iff E hHat Θ hΘ hσ r w (fun u _ ↦ hδ u) (fun u _ ↦ hγ u)
    (optBeta E hHat Θ σZSq δ w γ r)).2 fun _ _ ↦ rfl]
  exact f3Term_le_f2Term E hHat Θ hΘ hσ r w (fun u _ ↦ hδ u) (fun u _ ↦ hγ u) (β r)

/-- Unique attainment in `β` for `f4Obj` at `optBeta` across active `(r, u)` pairs with `u ∈ E r`.
-/
theorem f4Obj_eq_optBeta_iff [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 ≤ γ u)
    (β : B → U → ℂ) :
    f4Obj E hHat Θ σZSq δ w γ β =
        f4Obj E hHat Θ σZSq δ w γ (optBeta E hHat Θ σZSq δ w γ) ↔
      ∀ r : B, ∀ u ∈ E r, β r u = optBeta E hHat Θ σZSq δ w γ r u := by
  rw [f4Obj_def, f4Obj_def, add_left_cancel_iff]
  have hopt : ∀ r : B,
      f3Term E hHat Θ σZSq δ r w γ (optBeta E hHat Θ σZSq δ w γ r) =
        f2Term E hHat Θ σZSq δ r w γ := fun r ↦
    (f3Term_eq_f2Term_iff E hHat Θ hΘ hσ r w (fun u _ ↦ hδ u) (fun u _ ↦ hγ u)
      (optBeta E hHat Θ σZSq δ w γ r)).2 fun _ _ ↦ rfl
  simp_rw [hopt]
  rw [Finset.sum_eq_sum_iff_of_le fun r _ ↦
    f3Term_le_f2Term E hHat Θ hΘ hσ r w (fun u _ ↦ hδ u) (fun u _ ↦ hγ u) (β r)]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun r ↦
    f3Term_eq_f2Term_iff E hHat Θ hΘ hσ r w (fun u _ ↦ hδ u) (fun u _ ↦ hγ u) (β r)

/-- First-order stationarity of `f4Obj` with respect to `β r u` (`\eqref{eq:beta_opt}`): for
`u ∈ E r`, PSD `Θ`, and `0 < σZSq`, the `ℝ`-Fréchet derivative of
`z ↦ f4Obj ... (Function.update β r (Function.update (β r) u z))` vanishes at `z` if and only if
`z = optBeta E hHat Θ σZSq δ w γ r u`. -/
theorem hasFDerivAt_f4Obj_beta_coord_zero_iff [Fintype B] [Fintype U] [DecidableEq B]
    [DecidableEq U] (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef)
    (hσ : 0 < σZSq) (δ : U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ)
    (β : B → U → ℂ) {r : B} {u : U} (hu : u ∈ E r) (z : ℂ) :
    HasFDerivAt
        (fun z' : ℂ ↦
          f4Obj E hHat Θ σZSq δ w γ (Function.update β r (Function.update (β r) u z')))
        (0 : ℂ →L[ℝ] ℝ) z ↔
      z = optBeta E hHat Θ σZSq δ w γ r u := by
  let a : ℂ := (Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ
  let Bval : ℝ := totalDenom E hHat Θ σZSq w u
  let c : ℝ := (∑ u' : U, δ u' * (Real.log (1 + γ u') - γ u')) +
    (∑ r' ∈ Finset.univ.erase r, f3Term E hHat Θ σZSq δ r' w γ (β r')) +
    ∑ u' ∈ (E r).erase u, Optimization.FractionalProgramming.quadTransformTerm
      ((Real.sqrt (δ u' * (1 + γ u')) : ℂ) * ⟪w r u', hHat r u'⟫_ℂ)
      (totalDenom E hHat Θ σZSq w u') (β r u')
  have hfn :
      (fun z' : ℂ ↦
        f4Obj E hHat Θ σZSq δ w γ (Function.update β r (Function.update (β r) u z'))) =
        fun z' : ℂ ↦ Optimization.FractionalProgramming.quadTransformTerm a Bval z' + c := by
    ext z'
    rw [f4Obj_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
    have hrest :
        ∑ r' ∈ Finset.univ.erase r,
            f3Term E hHat Θ σZSq δ r' w γ (Function.update β r (Function.update (β r) u z') r') =
          ∑ r' ∈ Finset.univ.erase r, f3Term E hHat Θ σZSq δ r' w γ (β r') :=
      Finset.sum_congr rfl fun r' hr' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
    have hcur :
        f3Term E hHat Θ σZSq δ r w γ (Function.update (β r) u z') =
          Optimization.FractionalProgramming.quadTransformTerm a Bval z' +
            ∑ u' ∈ (E r).erase u, Optimization.FractionalProgramming.quadTransformTerm
              ((Real.sqrt (δ u' * (1 + γ u')) : ℂ) * ⟪w r u', hHat r u'⟫_ℂ)
              (totalDenom E hHat Θ σZSq w u') (β r u') := by
      rw [f3Term_def, ← Finset.add_sum_erase (E r) _ hu, Function.update_self]
      congr 1
      · rw [Optimization.FractionalProgramming.quadTransformTerm_def]
      · refine Finset.sum_congr rfl fun u' hu' ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu'),
          Optimization.FractionalProgramming.quadTransformTerm_def]
    rw [hrest, hcur]
    dsimp only [c]
    ring
  rw [hfn, hasFDerivAt_const_add_iff]
  let e : ℂ ≃L[ℝ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
  have hcomp :
      Optimization.FractionalProgramming.quadTransformTerm a Bval =
        (fun x : Fin 1 → ℂ ↦
          2 * RCLike.re (star x ⬝ᵥ (fun _ ↦ a)) -
            Matrix.hermQuadForm (Matrix.diagonal fun _ : Fin 1 ↦ (Bval : ℂ)) x) ∘ e := by
    ext z'
    exact hermQuadForm_quadTransformTerm_eq a Bval z'
  have hQ : (Matrix.diagonal fun _ : Fin 1 ↦ (Bval : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr (totalDenom_pos E hHat Θ hΘ hσ w u)
  rw [hcomp]
  have heq_fderiv :
      HasFDerivAt
          ((fun x : Fin 1 → ℂ ↦
            2 * RCLike.re (star x ⬝ᵥ (fun _ ↦ a)) -
              Matrix.hermQuadForm (Matrix.diagonal fun _ : Fin 1 ↦ (Bval : ℂ)) x) ∘ e)
          (0 : ℂ →L[ℝ] ℝ) z ↔
        HasFDerivAt
          (fun x : Fin 1 → ℂ ↦
            2 * RCLike.re (star x ⬝ᵥ (fun _ ↦ a)) -
              Matrix.hermQuadForm (Matrix.diagonal fun _ : Fin 1 ↦ (Bval : ℂ)) x)
          (0 : (Fin 1 → ℂ) →L[ℝ] ℝ) (e z) := by
    constructor
    · intro h
      have hc := h.comp (e z) e.symm.toContinuousLinearMap.hasFDerivAt
      have hcirc :
          ((fun x : Fin 1 → ℂ ↦
            2 * RCLike.re (star x ⬝ᵥ (fun _ ↦ a)) -
              Matrix.hermQuadForm (Matrix.diagonal fun _ : Fin 1 ↦ (Bval : ℂ)) x) ∘ e) ∘
              (e.symm.toContinuousLinearMap : (Fin 1 → ℂ) → ℂ) =
            fun x : Fin 1 → ℂ ↦
              2 * RCLike.re (star x ⬝ᵥ (fun _ ↦ a)) -
                Matrix.hermQuadForm (Matrix.diagonal fun _ : Fin 1 ↦ (Bval : ℂ)) x := by
        ext x; simp
      rw [hcirc, ContinuousLinearMap.zero_comp] at hc
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using hc
    · intro h
      have hc := h.comp z e.toContinuousLinearMap.hasFDerivAt
      rw [ContinuousLinearMap.zero_comp] at hc
      simpa only [ContinuousLinearEquiv.coe_coe] using hc
  rw [heq_fderiv, Matrix.hasFDerivAt_zero_iff_eq_inv_mulVec hQ]
  have hinv :
      (Matrix.diagonal fun _ : Fin 1 ↦ (Bval : ℂ))⁻¹ *ᵥ (fun _ ↦ a) =
        fun _ ↦ a / (Bval : ℂ) := by
    ext i
    simp [Matrix.mulVec_diagonal, div_eq_inv_mul]
  rw [hinv, funext_iff, Fin.forall_fin_one]
  change z = a / (Bval : ℂ) ↔ z = optBeta E hHat Θ σZSq δ w γ r u
  rw [optBeta_def]

/-- Under Hermitian channel estimation error covariances `Θ`, `beamformerMatrix` is Hermitian. -/
theorem isHermitian_beamformerMatrix [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (α : B → U → ℝ) (μ lam : B → ℝ) (β : B → U → ℂ) (r : B) (u : U)
    (hΘ : ∀ r' u', (Θ r' u').IsHermitian) :
    (beamformerMatrix E hHat Θ α μ lam β r u).IsHermitian := by
  rw [beamformerMatrix_def]
  refine Matrix.IsHermitian.add ?_ ?_
  · refine isSelfAdjoint_sum Finset.univ fun r' _ ↦ ?_
    refine isSelfAdjoint_sum (E r') fun u' _ ↦ ?_
    rw [← Complex.ofReal_pow]
    exact IsSelfAdjoint.smul (Complex.conj_ofReal (‖β r' u'‖ ^ 2))
      ((Matrix.isHermitian_vecMulVec_self_star (hHat r u').ofLp).add (hΘ r u'))
  · exact IsSelfAdjoint.smul (Complex.conj_ofReal (μ r + lam r * α r u)) Matrix.isHermitian_one

/-- Under PSD channel estimation error covariances `Θ` and nonnegative diagonal shift
`0 ≤ μ r + lam r * α r u`, `beamformerMatrix` is positive semidefinite. -/
theorem posSemidef_beamformerMatrix [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (α : B → U → ℝ) (μ lam : B → ℝ) (β : B → U → ℂ) (r : B) (u : U)
    (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hμ : 0 ≤ μ r + lam r * α r u) :
    (beamformerMatrix E hHat Θ α μ lam β r u).PosSemidef := by
  rw [beamformerMatrix_def]
  refine Matrix.PosSemidef.add ?_ ?_
  · refine Matrix.posSemidef_sum Finset.univ fun r' _ ↦ Matrix.posSemidef_sum (E r') fun u' _ ↦ ?_
    rw [← Complex.ofReal_pow]
    exact ((Matrix.posSemidef_vecMulVec_self_star (hHat r u').ofLp).add (hΘ r u')).smul
      (Complex.zero_le_real.mpr (sq_nonneg _))
  · exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hμ)

/-- Under PSD channel estimation error covariances `Θ` and strictly positive diagonal shift
`0 < μ r + lam r * α r u`, `beamformerMatrix` is positive definite. -/
theorem posDef_beamformerMatrix [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (α : B → U → ℝ) (μ lam : B → ℝ) (β : B → U → ℂ) (r : B) (u : U)
    (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hμ : 0 < μ r + lam r * α r u) :
    (beamformerMatrix E hHat Θ α μ lam β r u).PosDef := by
  rw [beamformerMatrix_def]
  refine Matrix.PosDef.posSemidef_add ?_ ?_
  · refine Matrix.posSemidef_sum Finset.univ fun r' _ ↦ Matrix.posSemidef_sum (E r') fun u' _ ↦ ?_
    rw [← Complex.ofReal_pow]
    exact ((Matrix.posSemidef_vecMulVec_self_star (hHat r u').ofLp).add (hΘ r u')).smul
      (Complex.zero_le_real.mpr (sq_nonneg _))
  · have hdiag : ((μ r + lam r * α r u : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        Matrix.diagonal fun _ ↦ ((μ r + lam r * α r u : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hμ

/-- Exact index-swapped quadratic decomposition of `f4Lagrangian` in terms of `beamformerMatrix`
and the linear-term vectors `b r u = (sqrt(δ u * (1 + γ u)) * star (β r u)) • (hHat r u).ofLp`.
-/
theorem f4Lagrangian_eq_const_add_sum_quad [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M))
    (γ : U → ℝ) (β : B → U → ℂ) (μ lam : B → ℝ) :
    let b := fun r u ↦ ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • (hHat r u).ofLp
    f4Lagrangian E hHat Θ σZSq δ α p w γ β μ lam =
      (∑ u : U, δ u * (Real.log (1 + γ u) - γ u)) -
        σZSq * (∑ r' : B, ∑ u' ∈ E r', ‖β r' u'‖ ^ 2) +
        p * (∑ r : B, μ r) + (M : ℝ) * (∑ r : B, lam r) +
        ∑ r : B, ∑ u ∈ E r,
          (2 * RCLike.re (star (w r u).ofLp ⬝ᵥ b r u) -
            Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r u) (w r u).ofLp) := by
  dsimp only
  let K : B → U → Matrix (Fin M) (Fin M) ℂ := fun r u' ↦
    Matrix.vecMulVec (hHat r u').ofLp (star (hHat r u').ofLp) + Θ r u'
  have hlin : ∀ r u,
      star (β r u) * ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ) =
        star (w r u).ofLp ⬝ᵥ
          (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • (hHat r u).ofLp) := by
    intro r u
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct_smul, smul_eq_mul]
    ring
  have htd_swap :
      (∑ r' : B, ∑ u' ∈ E r', ‖β r' u'‖ ^ 2 * totalDenom E hHat Θ σZSq w u') =
        σZSq * (∑ r' : B, ∑ u' ∈ E r', ‖β r' u'‖ ^ 2) +
          ∑ r : B, ∑ u ∈ E r, Matrix.hermQuadForm
            (∑ r' : B, ∑ u' ∈ E r', ((‖β r' u'‖ ^ 2 : ℝ) : ℂ) • K r u') (w r u).ofLp := by
    have hsplit : ∀ r' : B, ∑ u' ∈ E r', ‖β r' u'‖ ^ 2 * totalDenom E hHat Θ σZSq w u' =
        (∑ u' ∈ E r', ∑ r : B, ∑ u ∈ E r,
          ‖β r' u'‖ ^ 2 * Matrix.hermQuadForm (K r u') (w r u).ofLp) +
          σZSq * ∑ u' ∈ E r', ‖β r' u'‖ ^ 2 := fun r' ↦ by
      have hterm : ∀ u' ∈ E r', ‖β r' u'‖ ^ 2 * totalDenom E hHat Θ σZSq w u' =
          (∑ r : B, ∑ u ∈ E r, ‖β r' u'‖ ^ 2 * Matrix.hermQuadForm (K r u') (w r u).ofLp) +
            σZSq * ‖β r' u'‖ ^ 2 := fun u' _ ↦ by
        rw [totalDenom_def, mul_add, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [mul_comm (‖β r' u'‖ ^ 2) σZSq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [add_comm, ← Finset.mul_sum]
    congr 1
    calc
      ∑ r' : B, ∑ u' ∈ E r', ∑ r : B, ∑ u ∈ E r,
          ‖β r' u'‖ ^ 2 * Matrix.hermQuadForm (K r u') (w r u).ofLp
          = ∑ r' : B, ∑ r : B, ∑ u' ∈ E r', ∑ u ∈ E r,
              ‖β r' u'‖ ^ 2 * Matrix.hermQuadForm (K r u') (w r u).ofLp := by
            refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_comm
      _ = ∑ r : B, ∑ r' : B, ∑ u' ∈ E r', ∑ u ∈ E r,
              ‖β r' u'‖ ^ 2 * Matrix.hermQuadForm (K r u') (w r u).ofLp := Finset.sum_comm
      _ = ∑ r : B, ∑ r' : B, ∑ u ∈ E r, ∑ u' ∈ E r',
              ‖β r' u'‖ ^ 2 * Matrix.hermQuadForm (K r u') (w r u).ofLp := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ Finset.sum_comm
      _ = ∑ r : B, ∑ u ∈ E r, ∑ r' : B, ∑ u' ∈ E r',
              ‖β r' u'‖ ^ 2 * Matrix.hermQuadForm (K r u') (w r u).ofLp := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ r : B, ∑ u ∈ E r, Matrix.hermQuadForm
              (∑ r' : B, ∑ u' ∈ E r', ((‖β r' u'‖ ^ 2 : ℝ) : ℂ) • K r u') (w r u).ofLp := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hermQuadForm_sum]
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            rw [hermQuadForm_sum]
            refine Finset.sum_congr rfl fun u' _ ↦ ?_
            exact (hermQuadForm_ofReal_smul (‖β r' u'‖ ^ 2) (K r u') (w r u).ofLp).symm
  have hQsplit : ∀ r u,
      Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r u) (w r u).ofLp =
        Matrix.hermQuadForm
          (∑ r' : B, ∑ u' ∈ E r', ((‖β r' u'‖ ^ 2 : ℝ) : ℂ) • K r u') (w r u).ofLp +
          (μ r + lam r * α r u) * ‖w r u‖ ^ 2 := by
    intro r u
    rw [beamformerMatrix_def, Matrix.hermQuadForm_add,
      hermQuadForm_ofReal_smul (μ r + lam r * α r u), Matrix.hermQuadForm_one,
      ← EuclideanSpace.norm_sq_eq (w r u)]
    simp only [← Complex.ofReal_pow]
    rfl
  have hpen1 :
      ∑ r : B, μ r * ((∑ u ∈ E r, ‖w r u‖ ^ 2) - p) =
        (∑ r : B, ∑ u ∈ E r, μ r * ‖w r u‖ ^ 2) - p * (∑ r : B, μ r) := by
    simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_comm _ p]
  have hpen2 :
      ∑ r : B, lam r * ((∑ u ∈ E r, α r u * ‖w r u‖ ^ 2) - (M : ℝ)) =
        (∑ r : B, ∑ u ∈ E r, (lam r * α r u) * ‖w r u‖ ^ 2) - (M : ℝ) * (∑ r : B, lam r) := by
    simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc, mul_comm _ (M : ℝ)]
  rw [f4Lagrangian_def, f4Obj_def]
  simp_rw [f3Term_def, hlin, Finset.sum_sub_distrib]
  rw [htd_swap, hpen1, hpen2]
  simp_rw [hQsplit, add_mul, Finset.sum_add_distrib]
  ring

private theorem optBeamformer_ofLp_eq [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (μ lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ) (r : B)
    (u : U) :
    (optBeamformer E hHat Θ δ α μ lam γ β r u).ofLp =
      (beamformerMatrix E hHat Θ α μ lam β r u)⁻¹ *ᵥ
        (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • (hHat r u).ofLp) := by
  rw [optBeamformer_def, Matrix.mulVec_smul]

/-- Global upper bound for `w ↦ f4Lagrangian ... w γ β μ lam`: whenever `beamformerMatrix` is
positive definite for all `r` and `u ∈ E r`, `optBeamformer` achieves the global maximum. -/
theorem f4Lagrangian_le_optBeamformer [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M))
    (γ : U → ℝ) (β : B → U → ℂ) (μ lam : B → ℝ)
    (hQ : ∀ r : B, ∀ u ∈ E r, (beamformerMatrix E hHat Θ α μ lam β r u).PosDef) :
    f4Lagrangian E hHat Θ σZSq δ α p w γ β μ lam ≤
      f4Lagrangian E hHat Θ σZSq δ α p (optBeamformer E hHat Θ δ α μ lam γ β) γ β μ lam := by
  rw [f4Lagrangian_eq_const_add_sum_quad, f4Lagrangian_eq_const_add_sum_quad]
  refine add_le_add_right (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun u hu ↦ ?_) _
  rw [optBeamformer_ofLp_eq]
  rw [(Matrix.two_re_dot_sub_hermQuadForm_eq_iff (hQ r u hu) _ _).2 rfl]
  exact Matrix.two_re_dot_sub_hermQuadForm_le (hQ r u hu) _ _

/-- Unique attainment across active coordinates `u ∈ E r`: when `beamformerMatrix` is positive
definite for all `r` and `u ∈ E r`, `f4Lagrangian ... w = f4Lagrangian ... optBeamformer` if and
only if `w r u = optBeamformer ... r u` for all `r : B` and `u ∈ E r`. -/
theorem f4Lagrangian_eq_optBeamformer_iff [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M))
    (γ : U → ℝ) (β : B → U → ℂ) (μ lam : B → ℝ)
    (hQ : ∀ r : B, ∀ u ∈ E r, (beamformerMatrix E hHat Θ α μ lam β r u).PosDef) :
    f4Lagrangian E hHat Θ σZSq δ α p w γ β μ lam =
        f4Lagrangian E hHat Θ σZSq δ α p (optBeamformer E hHat Θ δ α μ lam γ β) γ β μ lam ↔
      ∀ r : B, ∀ u ∈ E r, w r u = optBeamformer E hHat Θ δ α μ lam γ β r u := by
  rw [f4Lagrangian_eq_const_add_sum_quad, f4Lagrangian_eq_const_add_sum_quad, add_right_inj]
  have hle : ∀ r : B, ∀ u ∈ E r,
      2 * RCLike.re (star (w r u).ofLp ⬝ᵥ
          (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • (hHat r u).ofLp)) -
        Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r u) (w r u).ofLp ≤
      2 * RCLike.re (star (optBeamformer E hHat Θ δ α μ lam γ β r u).ofLp ⬝ᵥ
          (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • (hHat r u).ofLp)) -
        Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r u)
          (optBeamformer E hHat Θ δ α μ lam γ β r u).ofLp := fun r u hu ↦ by
    rw [optBeamformer_ofLp_eq]
    rw [(Matrix.two_re_dot_sub_hermQuadForm_eq_iff (hQ r u hu) _ _).2 rfl]
    exact Matrix.two_re_dot_sub_hermQuadForm_le (hQ r u hu) _ _
  rw [Finset.sum_eq_sum_iff_of_le (fun r _ ↦ Finset.sum_le_sum (hle r))]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun r ↦ ?_
  rw [Finset.sum_eq_sum_iff_of_le (hle r)]
  refine forall₂_congr fun u hu ↦ ?_
  rw [optBeamformer_ofLp_eq,
    (Matrix.two_re_dot_sub_hermQuadForm_eq_iff (hQ r u hu) _ _).2 rfl,
    Matrix.two_re_dot_sub_hermQuadForm_eq_iff (hQ r u hu), ← optBeamformer_ofLp_eq]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- Greatest-element characterization of `w ↦ f4Lagrangian ... w γ β μ lam`. -/
theorem isGreatest_range_f4Lagrangian_w [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ) (γ : U → ℝ) (β : B → U → ℂ)
    (μ lam : B → ℝ)
    (hQ : ∀ r : B, ∀ u ∈ E r, (beamformerMatrix E hHat Θ α μ lam β r u).PosDef) :
    IsGreatest (Set.range fun w ↦ f4Lagrangian E hHat Θ σZSq δ α p w γ β μ lam)
      (f4Lagrangian E hHat Θ σZSq δ α p (optBeamformer E hHat Θ δ α μ lam γ β) γ β μ lam) :=
  ⟨⟨optBeamformer E hHat Θ δ α μ lam γ β, rfl⟩,
    fun _ ⟨w, hw⟩ ↦ hw ▸ f4Lagrangian_le_optBeamformer E hHat Θ σZSq δ α p w γ β μ lam hQ⟩

/-- First-order `ℝ`-Fréchet stationarity for `f4Lagrangian` in the coordinate `w r u`
(`\eqref{eq:beamformer_opt_2}`): for fixed `r` and `u ∈ E r`, the derivative vanishes at `z`
if and only if `WithLp.toLp 2 z = optBeamformer E hHat Θ δ α μ lam γ β r u`. -/
theorem hasFDerivAt_f4Lagrangian_coord_zero_iff [Fintype B] [Fintype U] [DecidableEq B]
    [DecidableEq U] (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) (β : B → U → ℂ) (μ lam : B → ℝ)
    {r : B} {u : U} (hu : u ∈ E r)
    (hQ : (beamformerMatrix E hHat Θ α μ lam β r u).PosDef) (z : Fin M → ℂ) :
    HasFDerivAt
        (fun z' : Fin M → ℂ ↦
          f4Lagrangian E hHat Θ σZSq δ α p
            (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z'))) γ β μ lam)
        (0 : (Fin M → ℂ) →L[ℝ] ℝ) z ↔
      WithLp.toLp 2 z = optBeamformer E hHat Θ δ α μ lam γ β r u := by
  let b : B → U → Fin M → ℂ := fun r' u' ↦
    ((Real.sqrt (δ u' * (1 + γ u')) : ℂ) * star (β r' u')) • (hHat r' u').ofLp
  let term : B → U → EuclideanSpace ℂ (Fin M) → ℝ := fun r' u' v ↦
    2 * RCLike.re (star v.ofLp ⬝ᵥ b r' u') -
      Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r' u') v.ofLp
  let c : ℝ := (∑ u' : U, δ u' * (Real.log (1 + γ u') - γ u')) -
    σZSq * (∑ r' : B, ∑ u' ∈ E r', ‖β r' u'‖ ^ 2) +
    p * (∑ r' : B, μ r') + (M : ℝ) * (∑ r' : B, lam r') +
    ((∑ r' ∈ Finset.univ.erase r, ∑ u' ∈ E r', term r' u' (w r' u')) +
      ∑ u' ∈ (E r).erase u, term r u' (w r u'))
  have hfn :
      (fun z' : Fin M → ℂ ↦
        f4Lagrangian E hHat Θ σZSq δ α p
          (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z'))) γ β μ lam) =
        fun z' : Fin M → ℂ ↦
          (2 * RCLike.re (star z' ⬝ᵥ b r u) -
            Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r u) z') + c := by
    ext z'
    rw [f4Lagrangian_eq_const_add_sum_quad]
    have hsplit_sum :
        ∑ r' : B, ∑ u' ∈ E r',
            term r' u' (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z')) r' u') =
          (2 * RCLike.re (star z' ⬝ᵥ b r u) -
            Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r u) z') +
            ((∑ r' ∈ Finset.univ.erase r, ∑ u' ∈ E r', term r' u' (w r' u')) +
              ∑ u' ∈ (E r).erase u, term r u' (w r u')) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self,
        ← Finset.add_sum_erase (E r) _ hu, Function.update_self]
      have hrest :
          ∑ r' ∈ Finset.univ.erase r, ∑ u' ∈ E r',
              term r' u'
                (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z')) r' u') =
            ∑ r' ∈ Finset.univ.erase r, ∑ u' ∈ E r', term r' u' (w r' u') :=
        Finset.sum_congr rfl fun r' hr' ↦ Finset.sum_congr rfl fun u' _ ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
      have hcur :
          ∑ u' ∈ (E r).erase u, term r u' (Function.update (w r) u (WithLp.toLp 2 z') u') =
            ∑ u' ∈ (E r).erase u, term r u' (w r u') :=
        Finset.sum_congr rfl fun u' hu' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hu')]
      rw [hrest, hcur]
      dsimp only [term]
      ring
    change _ + ∑ r' : B, ∑ u' ∈ E r',
        term r' u' (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z')) r' u') =
      _ + c
    rw [hsplit_sum]
    dsimp only [c]
    ring
  rw [hfn, hasFDerivAt_const_add_iff, Matrix.hasFDerivAt_zero_iff_eq_inv_mulVec hQ]
  have heq : (beamformerMatrix E hHat Θ α μ lam β r u)⁻¹ *ᵥ b r u =
      (optBeamformer E hHat Θ δ α μ lam γ β r u).ofLp := by
    rw [optBeamformer_ofLp_eq]
  rw [heq]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 (by simp [h]),
    fun h ↦ by simpa only [WithLp.ofLp_toLp] using congrArg WithLp.ofLp h⟩

/-- Lagrangian KKT global sufficiency for `f4Obj` over `IsFeasibleP2 E α p`: if nonnegative
multipliers `μ, lam` satisfy complementary slackness at `w`, `beamformerMatrix` is positive
definite on active coordinates `u ∈ E r`, and `w r u = optBeamformer ... r u` for all `r` and
`u ∈ E r`, then `w` globally maximizes `w' ↦ f4Obj ... w' γ β` over `IsFeasibleP2`. -/
theorem f4Obj_le_of_kkt_optBeamformer [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M))
    (γ : U → ℝ) (β : B → U → ℂ) (μ lam : B → ℝ)
    (hμ : ∀ r : B, 0 ≤ μ r) (hlam : ∀ r : B, 0 ≤ lam r)
    (hμcs : ∀ r : B, μ r * ((∑ u ∈ E r, ‖w r u‖ ^ 2) - p) = 0)
    (hlamcs : ∀ r : B, lam r * ((∑ u ∈ E r, α r u * ‖w r u‖ ^ 2) - (M : ℝ)) = 0)
    (hQ : ∀ r : B, ∀ u ∈ E r, (beamformerMatrix E hHat Θ α μ lam β r u).PosDef)
    (hwopt : ∀ r : B, ∀ u ∈ E r, w r u = optBeamformer E hHat Θ δ α μ lam γ β r u)
    {w' : B → U → EuclideanSpace ℂ (Fin M)} (hw' : IsFeasibleP2 E α p w') :
    f4Obj E hHat Θ σZSq δ w' γ β ≤ f4Obj E hHat Θ σZSq δ w γ β := by
  rw [isFeasibleP2_iff] at hw'
  have hlag_w :
      f4Lagrangian E hHat Θ σZSq δ α p w γ β μ lam = f4Obj E hHat Θ σZSq δ w γ β := by
    rw [f4Lagrangian_def]
    simp_rw [hμcs, hlamcs, Finset.sum_const_zero, sub_zero]
  have hlag_w' :
      f4Obj E hHat Θ σZSq δ w' γ β ≤ f4Lagrangian E hHat Θ σZSq δ α p w' γ β μ lam := by
    rw [f4Lagrangian_def]
    have hs1 : ∑ r : B, μ r * ((∑ u ∈ E r, ‖w' r u‖ ^ 2) - p) ≤ 0 :=
      Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ r) (sub_nonpos.mpr (hw'.2 r))
    have hs2 : ∑ r : B, lam r * ((∑ u ∈ E r, α r u * ‖w' r u‖ ^ 2) - (M : ℝ)) ≤ 0 :=
      Finset.sum_nonpos fun r _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hlam r) (sub_nonpos.mpr (hw'.1 r))
    linarith
  have hmax :
      f4Lagrangian E hHat Θ σZSq δ α p w' γ β μ lam ≤
        f4Lagrangian E hHat Θ σZSq δ α p w γ β μ lam := by
    rw [(f4Lagrangian_eq_optBeamformer_iff E hHat Θ σZSq δ α p w γ β μ lam hQ).2 hwopt]
    exact f4Lagrangian_le_optBeamformer E hHat Θ σZSq δ α p w' γ β μ lam hQ
  linarith

end OptimalUpdates

section FixedWeightBCD

variable {B U : Type*} {M : ℕ}

/-- Regularized reweighting update
`\alpha_{ru}^{(i+1)} = (\|w_{ru}^{(i)}\|_2^2 + \varepsilon)^{-1}` in `\eqref{eq:weightsUpdate}`
and Algorithm 1 (`algortihm:w_using_weights`). -/
noncomputable def updateWeights (ε : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (r : B)
    (u : U) : ℝ :=
  (‖w r u‖ ^ 2 + ε)⁻¹

/-- Definitional unfolding of `updateWeights`. -/
theorem updateWeights_def (ε : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (r : B) (u : U) :
    updateWeights ε w r u = (‖w r u‖ ^ 2 + ε)⁻¹ := by
  rw [updateWeights]

/-- For positive regularization parameter `0 < ε`, every updated weight `updateWeights ε w r u`
is strictly positive. -/
theorem updateWeights_pos {ε : ℝ} (hε : 0 < ε) (w : B → U → EuclideanSpace ℂ (Fin M))
    (r : B) (u : U) : 0 < updateWeights ε w r u := by
  rw [updateWeights_def]
  positivity

/-- One fixed-weight BCD update step from `wCurr` to `wNext` in Algorithm 1: `wNext` is
`(P2)`-feasible and maximizes `w' ↦ f4Obj ... w' γNext βNext` over `IsFeasibleP2 E α p`, where
`γNext := sinrP2 ... wCurr` and `βNext := optBeta ... wCurr γNext`. -/
def IsBCDFixedWeightStep [Fintype B] [Fintype U] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ)
    (wCurr wNext : B → U → EuclideanSpace ℂ (Fin M)) : Prop :=
  IsFeasibleP2 E α p wNext ∧
    let γNext := sinrP2 C E hHat Θ σZSq wCurr
    let βNext := optBeta E hHat Θ σZSq δ wCurr γNext
    ∀ w', IsFeasibleP2 E α p w' →
      f4Obj E hHat Θ σZSq δ w' γNext βNext ≤ f4Obj E hHat Θ σZSq δ wNext γNext βNext

/-- Characterization of `IsBCDFixedWeightStep`. -/
@[simp, grind =]
theorem isBCDFixedWeightStep_iff [Fintype B] [Fintype U] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ)
    (wCurr wNext : B → U → EuclideanSpace ℂ (Fin M)) :
    IsBCDFixedWeightStep C E hHat Θ σZSq δ α p wCurr wNext ↔
      IsFeasibleP2 E α p wNext ∧
        let γNext := sinrP2 C E hHat Θ σZSq wCurr
        let βNext := optBeta E hHat Θ σZSq δ wCurr γNext
        ∀ w', IsFeasibleP2 E α p w' →
          f4Obj E hHat Θ σZSq δ w' γNext βNext ≤ f4Obj E hHat Θ σZSq δ wNext γNext βNext := by
  rw [IsBCDFixedWeightStep]

/-- Any `(P2)`-feasible KKT point constructed via `optBeamformer` at `(γNext, βNext)` realizes
`IsBCDFixedWeightStep`. -/
theorem isBCDFixedWeightStep_of_kkt_optBeamformer [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ)
    (wCurr wNext : B → U → EuclideanSpace ℂ (Fin M)) (μ lam : B → ℝ)
    (hwNext : IsFeasibleP2 E α p wNext) (hμ : ∀ r : B, 0 ≤ μ r) (hlam : ∀ r : B, 0 ≤ lam r)
    (hμcs : ∀ r : B, μ r * ((∑ u ∈ E r, ‖wNext r u‖ ^ 2) - p) = 0)
    (hlamcs : ∀ r : B, lam r * ((∑ u ∈ E r, α r u * ‖wNext r u‖ ^ 2) - (M : ℝ)) = 0)
    (hQ : let γNext := sinrP2 C E hHat Θ σZSq wCurr
      let βNext := optBeta E hHat Θ σZSq δ wCurr γNext
      ∀ r : B, ∀ u ∈ E r, (beamformerMatrix E hHat Θ α μ lam βNext r u).PosDef)
    (hwopt : let γNext := sinrP2 C E hHat Θ σZSq wCurr
      let βNext := optBeta E hHat Θ σZSq δ wCurr γNext
      ∀ r : B, ∀ u ∈ E r,
        wNext r u = optBeamformer E hHat Θ δ α μ lam γNext βNext r u) :
    IsBCDFixedWeightStep C E hHat Θ σZSq δ α p wCurr wNext := by
  rw [isBCDFixedWeightStep_iff]
  refine ⟨hwNext, fun w' hw' ↦ ?_⟩
  exact f4Obj_le_of_kkt_optBeamformer E hHat Θ σZSq δ α p wNext
    (sinrP2 C E hHat Θ σZSq wCurr)
    (optBeta E hHat Θ σZSq δ wCurr (sinrP2 C E hHat Θ σZSq wCurr))
    μ lam hμ hlam hμcs hlamcs hQ hwopt hw'

/-- Monotonicity of a single fixed-weight BCD step: `wsrP2` never decreases across
`IsBCDFixedWeightStep`. -/
theorem wsrP2_le_of_isBCDFixedWeightStep [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (α : B → U → ℝ) (p : ℝ)
    {wCurr wNext : B → U → EuclideanSpace ℂ (Fin M)} (hwCurr : IsFeasibleP2 E α p wCurr)
    (hstep : IsBCDFixedWeightStep C E hHat Θ σZSq δ α p wCurr wNext) :
    wsrP2 C E hHat Θ σZSq δ wCurr ≤ wsrP2 C E hHat Θ σZSq δ wNext := by
  rw [isBCDFixedWeightStep_iff] at hstep
  let γNext := sinrP2 C E hHat Θ σZSq wCurr
  let βNext := optBeta E hHat Θ σZSq δ wCurr γNext
  have hγ_nn : ∀ u, 0 ≤ γNext u := fun u ↦ sinrP2_nonneg C E hHat Θ hΘ hσ wCurr u
  have hγ_gt : ∀ u, -1 < γNext u := fun u ↦ by linarith [hγ_nn u]
  have hγ_ge : ∀ u, -1 ≤ γNext u := fun u ↦ (hγ_gt u).le
  calc
    wsrP2 C E hHat Θ σZSq δ wCurr
        = f1Obj C E hHat Θ σZSq δ wCurr γNext := (f1Obj_sinrP2 C E hCE hHat Θ hΘ hσ δ wCurr).symm
    _ = f4Obj E hHat Θ σZSq δ wCurr γNext βNext :=
          (f4Obj_optBeta C E hCE hHat Θ hΘ hσ hδ wCurr hγ_ge).symm
    _ ≤ f4Obj E hHat Θ σZSq δ wNext γNext βNext := hstep.2 wCurr hwCurr
    _ ≤ wsrP2 C E hHat Θ σZSq δ wNext := f4Obj_le_wsrP2 C E hCE hHat Θ hΘ hσ hδ wNext hγ_gt βNext

/-- Uniform upper bound on the `(P2)` weighted sum-rate `wsrP2` over all feasible beamformers
`IsFeasibleP2 E α p w`, proved via Cauchy–Schwarz and the per-RRH power constraint. -/
theorem wsrP2_le_upper_bound [Fintype B] [Fintype U] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hCE : ∀ r u, r ∈ C u → u ∈ E r)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (α : B → U → ℝ) {p : ℝ} (hp : 0 ≤ p)
    {w : B → U → EuclideanSpace ℂ (Fin M)} (hw : IsFeasibleP2 E α p w) :
    wsrP2 C E hHat Θ σZSq δ w ≤
      ∑ u : U, δ u * Real.log (1 + (p * ∑ r ∈ C u, ‖hHat r u‖ ^ 2) / σZSq) := by
  rw [isFeasibleP2_iff] at hw
  rw [wsrP2_def]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hδ u)
  have hsinr_nn : 0 ≤ sinrP2 C E hHat Θ σZSq w u := sinrP2_nonneg C E hHat Θ hΘ hσ w u
  refine Real.log_le_log (by linarith) ?_
  refine add_le_add_right ?_ 1
  have hsig_le : sigPower C hHat w u ≤ p * ∑ r ∈ C u, ‖hHat r u‖ ^ 2 := by
    rw [sigPower_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hcs : ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2 ≤ (‖hHat r u‖ * ‖w r u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (hHat r u) (w r u)) 2
    have hpow : ‖w r u‖ ^ 2 ≤ p :=
      (Finset.single_le_sum (fun u' _ ↦ sq_nonneg ‖w r u'‖) (hCE r u hr)).trans (hw.2 r)
    calc
      ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2 ≤ ‖hHat r u‖ ^ 2 * ‖w r u‖ ^ 2 := by
            simpa only [mul_pow] using hcs
      _ ≤ ‖hHat r u‖ ^ 2 * p := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = p * ‖hHat r u‖ ^ 2 := mul_comm _ _
  have hden_ge : σZSq ≤ denomB E hHat Θ σZSq w u := by
    rw [denomB_def]
    have h1 : 0 ≤ ∑ r' : B, ∑ u' ∈ (E r').erase u, ‖⟪hHat r' u, w r' u'⟫_ℂ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ r' : B, ∑ u' ∈ E r', Matrix.hermQuadForm (Θ r' u) (w r' u').ofLp :=
      Finset.sum_nonneg fun r' _ ↦ Finset.sum_nonneg fun _ _ ↦
        PaperLib.Matrix.PosSemidef.hermQuadForm_nonneg (hΘ r' u) _
    linarith
  rw [sinrP2_def]
  have hnum_nn : 0 ≤ p * ∑ r ∈ C u, ‖hHat r u‖ ^ 2 :=
    mul_nonneg hp (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact (div_le_div_of_nonneg_left hnum_nn hσ hden_ge).trans'
    (div_le_div_of_nonneg_right hsig_le (denomB_pos E hHat Θ hΘ hσ w u).le)

private theorem isFeasibleP2_bcdSeq [Fintype B] [Fintype U] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ)
    (wSeq : ℕ → B → U → EuclideanSpace ℂ (Fin M)) (hw0 : IsFeasibleP2 E α p (wSeq 0))
    (hstep : ∀ i : ℕ, IsBCDFixedWeightStep C E hHat Θ σZSq δ α p (wSeq i) (wSeq (i + 1))) :
    ∀ i : ℕ, IsFeasibleP2 E α p (wSeq i) := by
  intro i
  cases i with
  | zero => exact hw0
  | succ k => exact ((isBCDFixedWeightStep_iff C E hHat Θ σZSq δ α p _ _).mp (hstep k)).1

/-- Along any fixed-weight BCD sequence `wSeq` starting from a feasible beamformer, `wsrP2` is
monotone nondecreasing. -/
theorem monotone_wsrP2_of_bcdSeq [Fintype B] [Fintype U] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (α : B → U → ℝ) (p : ℝ)
    (wSeq : ℕ → B → U → EuclideanSpace ℂ (Fin M)) (hw0 : IsFeasibleP2 E α p (wSeq 0))
    (hstep : ∀ i : ℕ, IsBCDFixedWeightStep C E hHat Θ σZSq δ α p (wSeq i) (wSeq (i + 1))) :
    Monotone (fun i ↦ wsrP2 C E hHat Θ σZSq δ (wSeq i)) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  have hwi := isFeasibleP2_bcdSeq C E hHat Θ σZSq δ α p wSeq hw0 hstep i
  exact wsrP2_le_of_isBCDFixedWeightStep C E hCE hHat Θ hΘ hσ hδ α p hwi (hstep i)

/-- Along any fixed-weight BCD sequence `wSeq` starting from a feasible beamformer, `wsrP2` is
bounded above. -/
theorem bddAbove_wsrP2_of_bcdSeq [Fintype B] [Fintype U] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hCE : ∀ r u, r ∈ C u → u ∈ E r)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (α : B → U → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (wSeq : ℕ → B → U → EuclideanSpace ℂ (Fin M)) (hw0 : IsFeasibleP2 E α p (wSeq 0))
    (hstep : ∀ i : ℕ, IsBCDFixedWeightStep C E hHat Θ σZSq δ α p (wSeq i) (wSeq (i + 1))) :
    BddAbove (Set.range fun i ↦ wsrP2 C E hHat Θ σZSq δ (wSeq i)) := by
  refine ⟨∑ u : U, δ u * Real.log (1 + (p * ∑ r ∈ C u, ‖hHat r u‖ ^ 2) / σZSq), ?_⟩
  rintro _ ⟨i, rfl⟩
  have hwi := isFeasibleP2_bcdSeq C E hHat Θ σZSq δ α p wSeq hw0 hstep i
  exact wsrP2_le_upper_bound C E hCE hHat Θ hΘ hσ hδ α hp hwi

/-- Convergence of the fixed-weight BCD sequence: `i ↦ wsrP2 C E hHat Θ σZSq δ (wSeq i)` is
monotone, bounded above, and converges to its supremum `⨆ i, wsrP2 C E hHat Θ σZSq δ (wSeq i)`.
-/
theorem tendsto_wsrP2_of_bcdSeq [Fintype B] [Fintype U] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (α : B → U → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (wSeq : ℕ → B → U → EuclideanSpace ℂ (Fin M)) (hw0 : IsFeasibleP2 E α p (wSeq 0))
    (hstep : ∀ i : ℕ, IsBCDFixedWeightStep C E hHat Θ σZSq δ α p (wSeq i) (wSeq (i + 1))) :
    Monotone (fun i ↦ wsrP2 C E hHat Θ σZSq δ (wSeq i)) ∧
      BddAbove (Set.range fun i ↦ wsrP2 C E hHat Θ σZSq δ (wSeq i)) ∧
      Filter.Tendsto (fun i ↦ wsrP2 C E hHat Θ σZSq δ (wSeq i)) Filter.atTop
        (𝓝 (⨆ i, wsrP2 C E hHat Θ σZSq δ (wSeq i))) := by
  have hmono := monotone_wsrP2_of_bcdSeq C E hCE hHat Θ hΘ hσ hδ α p wSeq hw0 hstep
  have hbdd := bddAbove_wsrP2_of_bcdSeq C E (fun r u hr ↦ (hCE r u).2 hr) hHat Θ hΘ hσ hδ α hp
    wSeq hw0 hstep
  exact ⟨hmono, hbdd, tendsto_atTop_ciSup hmono hbdd⟩

end FixedWeightBCD

section FairnessAndEvaluation

variable {B U : Type*} {M : ℕ}

/-- Proportional fairness weight `\delta_u^{(t)} = 1 / \bar{R}_u^{(t)}` in
`\eqref{eq:UserWeight}`. -/
noncomputable def propFairWeight (rBar : ℝ) : ℝ :=
  rBar⁻¹

/-- Definitional unfolding of `propFairWeight`. -/
theorem propFairWeight_def (rBar : ℝ) : propFairWeight rBar = rBar⁻¹ := by
  rw [propFairWeight]

/-- For a strictly positive average rate `0 < rBar`, `propFairWeight rBar` is strictly positive.
-/
theorem propFairWeight_pos {rBar : ℝ} (hr : 0 < rBar) : 0 < propFairWeight rBar := by
  rw [propFairWeight_def]
  exact inv_pos.mpr hr

/-- Exponentially weighted moving average (EWMA) long-term rate update
`\bar{R}_u^{(t)} = \eta R_u^{(t)} + (1 - \eta) \bar{R}_u^{(t-1)}` in Section V. -/
def ewmaAvgRate (η rCurr rPrev : ℝ) : ℝ :=
  η * rCurr + (1 - η) * rPrev

/-- Definitional unfolding of `ewmaAvgRate`. -/
theorem ewmaAvgRate_def (η rCurr rPrev : ℝ) :
    ewmaAvgRate η rCurr rPrev = η * rCurr + (1 - η) * rPrev := by
  rw [ewmaAvgRate]

/-- For forgetting factor `η ∈ [0, 1]`, `ewmaAvgRate η rCurr rPrev` is bounded below by
`min rCurr rPrev`. -/
theorem ewmaAvgRate_ge_min {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (rCurr rPrev : ℝ) :
    min rCurr rPrev ≤ ewmaAvgRate η rCurr rPrev := by
  rw [ewmaAvgRate_def]
  nlinarith [min_le_left rCurr rPrev, min_le_right rCurr rPrev]

/-- For forgetting factor `η ∈ [0, 1]`, `ewmaAvgRate η rCurr rPrev` is bounded above by
`max rCurr rPrev`. -/
theorem ewmaAvgRate_le_max {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (rCurr rPrev : ℝ) :
    ewmaAvgRate η rCurr rPrev ≤ max rCurr rPrev := by
  rw [ewmaAvgRate_def]
  nlinarith [le_max_left rCurr rPrev, le_max_right rCurr rPrev]

/-- For `η ∈ [0, 1]` and nonnegative rates, `ewmaAvgRate η rCurr rPrev` is nonnegative. -/
theorem ewmaAvgRate_nonneg {η rCurr rPrev : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hc : 0 ≤ rCurr)
    (hp : 0 ≤ rPrev) : 0 ≤ ewmaAvgRate η rCurr rPrev := by
  rw [ewmaAvgRate_def]
  nlinarith

/-- Actual achievable downlink rate `R_u^{(t)}` evaluated on the true channel `hTrue` in
`\eqref{eq:ActualRate}`. -/
noncomputable def actualRate [Fintype B] [DecidableEq U] (C : U → Finset B) (E : B → Finset U)
    (hTrue : B → U → EuclideanSpace ℂ (Fin M)) (σZSq τd τp : ℝ) (s : B → U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) : ℝ :=
  ((τd - τp) / τd) * Real.log (1 +
    (∑ r ∈ C u, s r u * ‖⟪hTrue r u, w r u⟫_ℂ‖ ^ 2) /
      ((∑ r' : B, ∑ u' ∈ (E r').erase u, s r' u' * ‖⟪hTrue r' u, w r' u'⟫_ℂ‖ ^ 2) + σZSq))

/-- Definitional unfolding of `actualRate`. -/
theorem actualRate_def [Fintype B] [DecidableEq U] (C : U → Finset B) (E : B → Finset U)
    (hTrue : B → U → EuclideanSpace ℂ (Fin M)) (σZSq τd τp : ℝ) (s : B → U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    actualRate C E hTrue σZSq τd τp s w u =
      ((τd - τp) / τd) * Real.log (1 +
        (∑ r ∈ C u, s r u * ‖⟪hTrue r u, w r u⟫_ℂ‖ ^ 2) /
          ((∑ r' : B, ∑ u' ∈ (E r').erase u,
            s r' u' * ‖⟪hTrue r' u, w r' u'⟫_ℂ‖ ^ 2) + σZSq)) := by
  rw [actualRate]

/-- `actualRate` coincides with `effectiveRate` evaluated on `hTrue` with zero estimation error
covariance `Θ = 0`. -/
theorem actualRate_eq_effectiveRate_zero [Fintype B] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hTrue : B → U → EuclideanSpace ℂ (Fin M)) (σZSq τd τp : ℝ)
    (s : B → U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    actualRate C E hTrue σZSq τd τp s w u =
      effectiveRate C E hTrue 0 σZSq τd τp s w u := by
  rw [actualRate_def, effectiveRate_def, denomA_def]
  simp only [Pi.zero_apply, PaperLib.Matrix.hermQuadForm_zero, mul_zero, Finset.sum_const_zero,
    add_zero]

/-- Under valid frame parameters `0 < τd`, `τp ≤ τd`, nonnegative scheduling variables `s`, and
positive noise variance `0 < σZSq`, `actualRate` is nonnegative. -/
theorem actualRate_nonneg [Fintype B] [DecidableEq U] (C : U → Finset B) (E : B → Finset U)
    (hTrue : B → U → EuclideanSpace ℂ (Fin M)) {σZSq τd τp : ℝ} (hσ : 0 < σZSq)
    (hτd : 0 < τd) (hτp : τp ≤ τd) {s : B → U → ℝ} (hs : ∀ r' u', 0 ≤ s r' u')
    (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    0 ≤ actualRate C E hTrue σZSq τd τp s w u := by
  rw [actualRate_def]
  have hfrac_nn : 0 ≤ (τd - τp) / τd := div_nonneg (sub_nonneg.mpr hτp) hτd.le
  have hnum_nn : 0 ≤ ∑ r ∈ C u, s r u * ‖⟪hTrue r u, w r u⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hs r u) (sq_nonneg _)
  have hden_pos :
      0 < (∑ r' : B, ∑ u' ∈ (E r').erase u, s r' u' * ‖⟪hTrue r' u, w r' u'⟫_ℂ‖ ^ 2) + σZSq :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun r' _ ↦ Finset.sum_nonneg fun u' _ ↦
        mul_nonneg (hs r' u') (sq_nonneg _))
      hσ
  have hlog_nn :
      0 ≤ Real.log (1 + (∑ r ∈ C u, s r u * ‖⟪hTrue r u, w r u⟫_ℂ‖ ^ 2) /
        ((∑ r' : B, ∑ u' ∈ (E r').erase u, s r' u' * ‖⟪hTrue r' u, w r' u'⟫_ℂ‖ ^ 2) + σZSq)) :=
    Real.log_nonneg (by linarith [div_nonneg hnum_nn hden_pos.le])
  exact mul_nonneg hfrac_nn hlog_nn

/-- Area-based pilot-reuse factor `\xi_p = \tau_p / \lambda_{\mathrm{users}}` in Section V. -/
noncomputable def areaPilotReuseFactor (τp lamUsers : ℝ) : ℝ :=
  τp / lamUsers

/-- Definitional unfolding of `areaPilotReuseFactor`. -/
theorem areaPilotReuseFactor_def (τp lamUsers : ℝ) :
    areaPilotReuseFactor τp lamUsers = τp / lamUsers := by
  rw [areaPilotReuseFactor]

/-- For positive pilot length `0 < τp` and positive user density `0 < lamUsers`,
`areaPilotReuseFactor τp lamUsers` is strictly positive. -/
theorem areaPilotReuseFactor_pos {τp lamUsers : ℝ} (hτ : 0 < τp) (hlam : 0 < lamUsers) :
    0 < areaPilotReuseFactor τp lamUsers := by
  rw [areaPilotReuseFactor_def]
  exact div_pos hτ hlam

end FairnessAndEvaluation

end Papers.arxiv_2102_02968

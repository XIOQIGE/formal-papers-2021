module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Clairon, Adeline Samson, "Optimal
   control for parameter estimation in partially observed hypoelliptic stochastic differential
   equations", arXiv:2108.05775 (v1), https://arxiv.org/abs/2108.05775. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05775.OptimalControlPredictor

/-!
# Initial State Estimator, Nonlinear Pseudo-Linear Scheme, and Weight Selection Criterion

Continuation of `Papers.arxiv_2108_05775.OptimalControlPredictor`, formalizing under standard Lean
axioms:
- the profiled initial-state estimator $\widehat{Z}_0 = -E_0^{-1} h_0$, its observability
  characterization `posDef_riccatiMatE_zero_iff`, joint global optimality and uniqueness,
  parameter/observation continuity, and summation-index discrepancy witness at $n = 1$
  (`truncatedTikhonovControlCost_profile_ne_initialStateEstimator`);
- the nonlinear iterative pseudo-linear (SDRE) algorithm (`nonlinearPredictorIter`,
  `nonlinearControlIter`, `nonlinearInitEstIter`, `nonlinearPredictorProfiledIter`,
  `nonlinearControlProfiledIter`, `nonlinearIterResidual`, stepwise unique optimality, and
  single-step fixed-point exactness on linear SDEs); and
- the $\chi^2(d_U)$-based weight selection criterion $K(w)$ (`weightSelectionCriterion`), its
  norm-squared $\chi^2(d_U)$ law and density proportionality, equivalence of maximizing $K(w)$
  and minimizing $-\log K(w)$, uniqueness of the mode at $d_U - 2$, degeneracy witness for
  $\arg\min_w K(w)$, and the three-level nested estimation optimality predicate
  `IsNestedEstimatorTriple`.

## Main declarations

- **Initial state estimator and observability**:
  `tvTransitionProd`, `posDef_riccatiMatE_zero_iff`, `initialStateEstimator`,
  `optimalControlProfiled`, `statePredictorProfiled`, `tikhonovControlCost_profiled_le`,
  `tikhonovControlCost_profiled_eq_iff`, `tikhonovControlCost_joint_eq_iff`,
  `continuous_initialStateEstimator`, `continuous_optimalControlProfiled`,
  `continuous_statePredictorProfiled`, `continuous_riccatiMatE`, `continuous_riccatiVecH`,
  `continuous_optimalControlFixedInit`, `continuous_statePredictorFixedInit`,
  `truncatedTikhonovControlCost_profile_ne_initialStateEstimator`.
- **Iterative pseudo-linear (SDRE) algorithm for nonlinear models**:
  `pseudoLinearTransMat`, `pseudoLinearDiffMat`, `nonlinearPredictorIter`, `nonlinearControlIter`,
  `nonlinearInitEstIter`, `nonlinearPredictorProfiledIter`, `nonlinearControlProfiledIter`,
  `nonlinearIterResidual`, `nonlinearControlIter_le`, `nonlinearControlIter_eq_iff`,
  `nonlinearPredictorIter_const_two_eq_one`, `nonlinearIterResidual_const_two_one_lt`.
- **Weight selection criterion $K(w)$ and nested estimation summary**:
  `weightSelectionCriterion`, `hasLaw_norm_sq_chiSquaredMeasure`,
  `prod_chiSquaredPDFReal_eq_mul_weightSelectionCriterion`, `weightSelectionCriterion_pos`,
  `isMaxOn_weightSelectionCriterion_iff_isMinOn_neg_log`, `chiSqKernel_lt_mode`,
  `exists_optimalControl_argmin_weightSelectionCriterion_degenerate`, `IsNestedEstimatorTriple`,
  `isNestedEstimatorTriple_of_profiled`.

## Source correspondence

- Section 4.2.1 (`Manuscript.tex`, lines 552–556): initial condition estimator
  `initialStateEstimator`, observability characterization of `E₀.PosDef`, joint optimality, and
  continuity in parameters and observations.
- Section 4.2.2 (`Manuscript.tex`, lines 558–598): iterative pseudo-linear LQ scheme
  `nonlinearPredictorIter`, `nonlinearControlIter`, stopping residual `nonlinearIterResidual`,
  stepwise unique global optimality, and single-iteration exactness on state-independent models.
- Sections 4.3–4.4 (`Manuscript.tex`, lines 600–641): $\chi^2(d_U)$ norm-squared law and density
  proportionality for `weightSelectionCriterion`, equivalence between maximizing $K(w)$ and
  minimizing $-\log K(w)$, mode analysis at $d_U - 2$, and nested three-level estimation predicate
  `IsNestedEstimatorTriple`.

## Formalization Notes

- Continuation of the Section 4.1 / 4.2.1 / 4.3–4.4 errata documented in
  `Papers.arxiv_2108_05775.OptimalControlPredictor`:
  `truncatedTikhonovControlCost_profile_ne_initialStateEstimator` witnesses that omitting $i = 0$
  from the cost shifts the profiled $Z_0$ minimizer away from $-E_0^{-1} h_0$, while
  `chiSqKernel_lt_mode` and `exists_optimalControl_argmin_weightSelectionCriterion_degenerate`
  witness the $\max$ vs. $\arg\min$ discrepancy in $K(w)$ for $d_U > 2$.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_05775

section PrivateHelpers

private lemma euclidean_norm_sq_eq_dotProduct_local {n : Type*} [Fintype n]
    (x : EuclideanSpace ℝ n) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma ofLp_toEuclideanLin_local {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma posSemidef_transpose_mul_self_real_local {m n : Type*} [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self M

private lemma posSemidef_quad_nonneg_local {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff_local {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma continuous_matrix_inv_of_isUnit_local {Ψ m : Type*} [TopologicalSpace Ψ]
    [Fintype m] [DecidableEq m] {M : Ψ → Matrix m m ℝ} (hM : Continuous M)
    (hUnit : ∀ ψ, IsUnit (M ψ)) : Continuous fun ψ ↦ (M ψ)⁻¹ := by
  have hdet_ne : ∀ ψ, (M ψ).det ≠ 0 := fun ψ ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M ψ)).mp (hUnit ψ))
  have heq : (fun ψ ↦ (M ψ)⁻¹) = fun ψ ↦ ((M ψ).det)⁻¹ • (M ψ).adjugate := by
    ext ψ i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (hM.matrix_det.inv₀ hdet_ne).smul hM.matrix_adjugate

private lemma continuous_toLp_local {Ψ n : Type*} [TopologicalSpace Ψ]
    {f : Ψ → n → ℝ} (hf : Continuous f) :
    Continuous fun ψ ↦ (WithLp.toLp 2 (f ψ) : EuclideanSpace ℝ n) :=
  (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp hf

private lemma continuous_ofLp_local {Ψ n : Type*} [TopologicalSpace Ψ]
    {f : Ψ → EuclideanSpace ℝ n} (hf : Continuous f) :
    Continuous fun ψ ↦ (f ψ).ofLp :=
  (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).comp hf

end PrivateHelpers

/-! ### Initial State Estimator $\widehat{Z}_0 = -E_0^{-1} h_0$ and Observability -/

section InitialStateEstimatorAndObservability

variable {ι κ ο : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ο]

/-- Time-varying sequential left transition product $\Phi_i = A_{i-1} \cdots A_0$, with
$\Phi_0 = I$. -/
@[expose] def tvTransitionProd [DecidableEq ι] (A : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | i + 1 => A i * tvTransitionProd A i

/-- Structural recursion formula for `tvTransitionProd`. -/
theorem tvTransitionProd_def [DecidableEq ι] (A : ℕ → Matrix ι ι ℝ) :
    tvTransitionProd A = Nat.rec 1 (fun i Φi ↦ A i * Φi) := by
  funext i; induction i with
  | zero => rfl
  | succ i ih => simp only [tvTransitionProd, ih]

/-- Identity base case $\Phi_0 = I$ of `tvTransitionProd`. -/
@[simp, grind =]
lemma tvTransitionProd_zero [DecidableEq ι] (A : ℕ → Matrix ι ι ℝ) : tvTransitionProd A 0 = 1 :=
  rfl

/-- One-step left multiplication $\Phi_{i+1} = A_i \Phi_i$ of `tvTransitionProd`. -/
@[simp, grind =]
lemma tvTransitionProd_succ [DecidableEq ι] (A : ℕ → Matrix ι ι ℝ) (i : ℕ) :
    tvTransitionProd A (i + 1) = A i * tvTransitionProd A i := rfl

/-- **Exact observability characterization of `E₀.PosDef`**: for $w > 0$ and $\Delta \ge 0$,
`riccatiMatE w Δ A Γ C n 0` is strictly positive definite if and only if the time-varying pair
`(A, C)` is observable on $\{0, \dots, n\}$ (i.e., $C \Phi_i z = 0$ for all $i \le n$ implies
$z = 0$). -/
theorem posDef_riccatiMatE_zero_iff [DecidableEq ι] {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (n : ℕ) :
    (riccatiMatE w Δ A Γ C n 0).PosDef ↔
      ∀ z : ι → ℝ, (∀ i ≤ n, C *ᵥ (tvTransitionProd A i *ᵥ z) = 0) → z = 0 := by
  classical
  let B : ℕ → Matrix ι κ ℝ := fun k ↦ Real.sqrt Δ • Γ k
  let R : Matrix κ κ ℝ := controlPenaltyMat w
  have hR : R.PosDef := posDef_controlPenaltyMat hw
  have hCTC : (Cᵀ * C).PosSemidef := posSemidef_transpose_mul_self_real_local C
  have hstep_null : ∀ i < n, ∀ x : ι → ℝ,
      x ⬝ᵥ (riccatiMatE w Δ A Γ C n i *ᵥ x) = 0 ↔
        C *ᵥ x = 0 ∧ (A i *ᵥ x) ⬝ᵥ (riccatiMatE w Δ A Γ C n (i + 1) *ᵥ (A i *ᵥ x)) = 0 := by
    intro i hi x
    set E_next := riccatiMatE w Δ A Γ C n (i + 1)
    have hE_next : E_next.PosSemidef := posSemidef_riccatiMatE hw hΔ A Γ C n (i + 1)
    have hrec : riccatiMatE w Δ A Γ C n i =
        Matrix.riccatiStep (A i) (B i) (Cᵀ * C) R E_next := by
      rw [riccatiMatE_eq_lqrCostToGoTV w hΔ A Γ C n i,
        ProbabilityTheory.lqrCostToGoTV_of_lt _ _ _ _ _ hi,
        ← riccatiMatE_eq_lqrCostToGoTV w hΔ A Γ C n (i + 1)]
    have hjoseph := Matrix.riccatiStep_eq_joseph (A i) (B i) hCTC hR hE_next
    set K := Matrix.lqrGain (A i) (B i) R E_next
    set Acl := A i - B i * K
    have hquad : x ⬝ᵥ (riccatiMatE w Δ A Γ C n i *ᵥ x) =
        (C *ᵥ x) ⬝ᵥ (C *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) +
          (Acl *ᵥ x) ⬝ᵥ (E_next *ᵥ (Acl *ᵥ x)) := by
      rw [hrec, hjoseph, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
      have h1 : x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have h2 : x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) = (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have h3 : x ⬝ᵥ ((Aclᵀ * E_next * Acl) *ᵥ x) = (Acl *ᵥ x) ⬝ᵥ (E_next *ᵥ (Acl *ᵥ x)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [h1, h2, h3]
    refine ⟨fun h0 ↦ ?_, fun ⟨hCx, hAx⟩ ↦ ?_⟩
    · rw [hquad] at h0
      have hnn1 : 0 ≤ (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
        simpa only [Matrix.one_mulVec] using
          posSemidef_quad_nonneg_local (Matrix.PosDef.one.posSemidef) (C *ᵥ x)
      have hnn2 : 0 ≤ (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) :=
        posSemidef_quad_nonneg_local hR.posSemidef (K *ᵥ x)
      have hnn3 : 0 ≤ (Acl *ᵥ x) ⬝ᵥ (E_next *ᵥ (Acl *ᵥ x)) :=
        posSemidef_quad_nonneg_local hE_next (Acl *ᵥ x)
      have hc0 : (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = 0 := by linarith
      have hk0 : (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) = 0 := by linarith
      have hacl0 : (Acl *ᵥ x) ⬝ᵥ (E_next *ᵥ (Acl *ᵥ x)) = 0 := by linarith
      have hCx : C *ᵥ x = 0 :=
        (posDef_quad_eq_zero_iff_local (Matrix.PosDef.one : (1 : Matrix ο ο ℝ).PosDef)
          (C *ᵥ x)).mp (by simpa using hc0)
      have hKx : K *ᵥ x = 0 := (posDef_quad_eq_zero_iff_local hR (K *ᵥ x)).mp hk0
      have hAclx : Acl *ᵥ x = A i *ᵥ x := by
        dsimp only [Acl]; rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hKx, Matrix.mulVec_zero,
          sub_zero]
      rw [hAclx] at hacl0
      exact ⟨hCx, hacl0⟩
    · have hEAx : E_next *ᵥ (A i *ᵥ x) = 0 :=
        hE_next.dotProduct_mulVec_zero_iff.mp (by simpa using hAx)
      have hKx : K *ᵥ x = 0 := by
        dsimp only [K]
        rw [Matrix.lqrGain_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hEAx, Matrix.mulVec_zero, Matrix.mulVec_zero]
      have hAclx : Acl *ᵥ x = A i *ᵥ x := by
        dsimp only [Acl]; rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hKx, Matrix.mulVec_zero,
          sub_zero]
      rw [hquad, hCx, hKx, hAclx, zero_dotProduct, zero_dotProduct, hAx, add_zero, add_zero]
  have hchain : ∀ k ≤ n, ∀ z : ι → ℝ,
      z ⬝ᵥ (riccatiMatE w Δ A Γ C n 0 *ᵥ z) = 0 ↔
        (∀ j < k, C *ᵥ (tvTransitionProd A j *ᵥ z) = 0) ∧
          (tvTransitionProd A k *ᵥ z) ⬝ᵥ
            (riccatiMatE w Δ A Γ C n k *ᵥ (tvTransitionProd A k *ᵥ z)) = 0 := by
    intro k hk; induction k with
    | zero => intro z; simp [tvTransitionProd_zero]
    | succ k ih =>
      intro z
      rw [ih (Nat.le_of_succ_le hk) z, hstep_null k (Nat.lt_of_succ_le hk)
        (tvTransitionProd A k *ᵥ z), tvTransitionProd_succ, ← Matrix.mulVec_mulVec]
      refine ⟨fun ⟨hprev, hCk, hnext⟩ ↦ ⟨fun j hj ↦ ?_, hnext⟩,
        fun ⟨hall, hnext⟩ ↦ ⟨fun j hj ↦ hall j (Nat.lt_succ_of_lt hj),
          hall k (Nat.lt_succ_self k), hnext⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev j hlt
      · exact hCk
  have hzero_iff : ∀ z : ι → ℝ,
      z ⬝ᵥ (riccatiMatE w Δ A Γ C n 0 *ᵥ z) = 0 ↔
        ∀ i ≤ n, C *ᵥ (tvTransitionProd A i *ᵥ z) = 0 := by
    intro z
    rw [hchain n le_rfl z, riccatiMatE_self]
    have hterm : (tvTransitionProd A n *ᵥ z) ⬝ᵥ
        ((Cᵀ * C) *ᵥ (tvTransitionProd A n *ᵥ z)) = 0 ↔
        C *ᵥ (tvTransitionProd A n *ᵥ z) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simpa only [Matrix.one_mulVec] using
        posDef_quad_eq_zero_iff_local (Matrix.PosDef.one : (1 : Matrix ο ο ℝ).PosDef)
          (C *ᵥ (tvTransitionProd A n *ᵥ z))
    rw [hterm]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ h i (Nat.le_of_lt hi), h n le_rfl⟩⟩
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact h1 i hlt
    · exact h2
  have hE0_psd : (riccatiMatE w Δ A Γ C n 0).PosSemidef :=
    posSemidef_riccatiMatE hw hΔ A Γ C n 0
  refine ⟨fun hpd z hobs ↦ ?_, fun hobs ↦ ?_⟩
  · exact (posDef_quad_eq_zero_iff_local hpd z).mp ((hzero_iff z).mpr hobs)
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hE0_psd.isHermitian fun x hx ↦ ?_
    have hnn : 0 ≤ star x ⬝ᵥ (riccatiMatE w Δ A Γ C n 0 *ᵥ x) :=
      hE0_psd.dotProduct_mulVec_nonneg x
    refine lt_of_le_of_ne hnn fun h0 ↦ hx (hobs x ?_)
    exact (hzero_iff x).mp (by simpa only [star_trivial] using h0.symm)

/-- Profiled initial state estimator $\widehat{Z}_0 = -E_0^{-1} h_0$. -/
@[expose] noncomputable def initialStateEstimator [DecidableEq ι] (w Δ : ℝ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (-((riccatiMatE w Δ A Γ C n 0)⁻¹ *ᵥ (riccatiVecH w Δ A r Γ C Y n 0).ofLp))

/-- Definitional formula for `initialStateEstimator`. -/
theorem initialStateEstimator_def [DecidableEq ι] (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) :
    initialStateEstimator w Δ A r Γ C Y n =
      WithLp.toLp 2 (-((riccatiMatE w Δ A Γ C n 0)⁻¹ *ᵥ (riccatiVecH w Δ A r Γ C Y n 0).ofLp)) :=
  rfl

/-- Profiled optimal control sequence $\overline{u} := \overline{u}_{\widehat{Z}_0}$. -/
@[expose] noncomputable def optimalControlProfiled [DecidableEq ι] (w Δ : ℝ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) : ℕ → EuclideanSpace ℝ κ :=
  optimalControlFixedInit w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n)

/-- Definitional formula for `optimalControlProfiled`. -/
theorem optimalControlProfiled_def [DecidableEq ι] (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) :
    optimalControlProfiled w Δ A r Γ C Y n =
      optimalControlFixedInit w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n) := rfl

/-- Profiled state-space predictor $\overline{Z} := \overline{Z}_{\widehat{Z}_0}$. -/
@[expose] noncomputable def statePredictorProfiled [DecidableEq ι] (w Δ : ℝ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) : ℕ → EuclideanSpace ℝ ι :=
  statePredictorFixedInit w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n)

/-- Definitional formula for `statePredictorProfiled`. -/
theorem statePredictorProfiled_def [DecidableEq ι] (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) :
    statePredictorProfiled w Δ A r Γ C Y n =
      statePredictorFixedInit w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n) := rfl

section ProfiledOptimality

variable [DecidableEq ι]

/-- Profiled completion of squares in the initial state $z_0$ whenever $E_0$ is positive
definite. -/
theorem tikhonovControlCost_profiled_completion_of_squares {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ)
    (hE₀ : (riccatiMatE w Δ A Γ C n 0).PosDef) (z₀ : EuclideanSpace ℝ ι) :
    tikhonovControlCost w Δ A r Γ C Y n z₀ (optimalControlFixedInit w Δ A r Γ C Y n z₀) =
      tikhonovControlCost w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n)
          (optimalControlProfiled w Δ A r Γ C Y n) +
        (z₀ - initialStateEstimator w Δ A r Γ C Y n).ofLp ⬝ᵥ
          (riccatiMatE w Δ A Γ C n 0 *ᵥ (z₀ - initialStateEstimator w Δ A r Γ C Y n).ofLp) := by
  set E₀ := riccatiMatE w Δ A Γ C n 0
  set h₀ := (riccatiVecH w Δ A r Γ C Y n 0).ofLp
  set zhat := initialStateEstimator w Δ A r Γ C Y n
  have hEsymm : E₀.IsSymm := hE₀.isHermitian.isSymm
  have hdet : IsUnit E₀.det := (Matrix.isUnit_iff_isUnit_det E₀).mp hE₀.isUnit
  have hEzhat : E₀ *ᵥ zhat.ofLp = -h₀ := by
    dsimp only [zhat]
    rw [initialStateEstimator_def, WithLp.ofLp_toLp, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [optimalControlProfiled_def, tikhonovControlCost_optimalControlFixedInit hw hΔ,
    tikhonovControlCost_optimalControlFixedInit hw hΔ]
  have hexp : (z₀ - zhat).ofLp ⬝ᵥ (E₀ *ᵥ (z₀ - zhat).ofLp) =
      z₀.ofLp ⬝ᵥ (E₀ *ᵥ z₀.ofLp) - 2 * (z₀.ofLp ⬝ᵥ (E₀ *ᵥ zhat.ofLp)) +
        zhat.ofLp ⬝ᵥ (E₀ *ᵥ zhat.ofLp) := by
    have hcomm : zhat.ofLp ⬝ᵥ (E₀ *ᵥ z₀.ofLp) = z₀.ofLp ⬝ᵥ (E₀ *ᵥ zhat.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hEsymm.eq, dotProduct_comm]
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcomm]
    ring
  rw [hexp, hEzhat, dotProduct_neg, dotProduct_neg, dotProduct_comm z₀.ofLp h₀,
    dotProduct_comm zhat.ofLp h₀]
  ring

/-- **Global optimality of `initialStateEstimator`** for the profiled control cost when
$E_0 \succ 0$. -/
theorem tikhonovControlCost_profiled_le {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ)
    (hE₀ : (riccatiMatE w Δ A Γ C n 0).PosDef) (z₀ : EuclideanSpace ℝ ι) :
    tikhonovControlCost w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n)
        (optimalControlProfiled w Δ A r Γ C Y n) ≤
      tikhonovControlCost w Δ A r Γ C Y n z₀ (optimalControlFixedInit w Δ A r Γ C Y n z₀) := by
  rw [tikhonovControlCost_profiled_completion_of_squares hw hΔ A r Γ C Y n hE₀ z₀]
  exact le_add_of_nonneg_right (posSemidef_quad_nonneg_local hE₀.posSemidef _)

/-- **Uniqueness of `initialStateEstimator`** as the global minimizer of the profiled cost when
$E_0 \succ 0$. -/
theorem tikhonovControlCost_profiled_eq_iff {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ)
    (hE₀ : (riccatiMatE w Δ A Γ C n 0).PosDef) (z₀ : EuclideanSpace ℝ ι) :
    tikhonovControlCost w Δ A r Γ C Y n z₀ (optimalControlFixedInit w Δ A r Γ C Y n z₀) =
        tikhonovControlCost w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n)
          (optimalControlProfiled w Δ A r Γ C Y n) ↔
      z₀ = initialStateEstimator w Δ A r Γ C Y n := by
  rw [tikhonovControlCost_profiled_completion_of_squares hw hΔ A r Γ C Y n hE₀ z₀, add_eq_left,
    posDef_quad_eq_zero_iff_local hE₀, WithLp.ofLp_eq_zero, sub_eq_zero]

/-- **Joint global optimality** of `(initialStateEstimator, optimalControlProfiled)` over all pairs
`(z₀, u)` when $E_0 \succ 0$. -/
theorem tikhonovControlCost_joint_le {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ)
    (hE₀ : (riccatiMatE w Δ A Γ C n 0).PosDef) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) :
    tikhonovControlCost w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n)
        (optimalControlProfiled w Δ A r Γ C Y n) ≤
      tikhonovControlCost w Δ A r Γ C Y n z₀ u :=
  (tikhonovControlCost_profiled_le hw hΔ A r Γ C Y n hE₀ z₀).trans
    (tikhonovControlCost_optimalControlFixedInit_le hw hΔ A r Γ C Y n z₀ u)

/-- **Joint uniqueness** of `(initialStateEstimator, optimalControlProfiled)` over all pairs
`(z₀, u)` when $E_0 \succ 0$. -/
theorem tikhonovControlCost_joint_eq_iff {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ)
    (hE₀ : (riccatiMatE w Δ A Γ C n 0).PosDef) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) :
    tikhonovControlCost w Δ A r Γ C Y n z₀ u =
        tikhonovControlCost w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n)
          (optimalControlProfiled w Δ A r Γ C Y n) ↔
      z₀ = initialStateEstimator w Δ A r Γ C Y n ∧
        ∀ i < n, u i = optimalControlProfiled w Δ A r Γ C Y n i := by
  refine ⟨fun heq ↦ ?_, fun ⟨hz, hu⟩ ↦ ?_⟩
  · have hle1 := tikhonovControlCost_profiled_le hw hΔ A r Γ C Y n hE₀ z₀
    have hle2 := tikhonovControlCost_optimalControlFixedInit_le hw hΔ A r Γ C Y n z₀ u
    have hmid1 : tikhonovControlCost w Δ A r Γ C Y n z₀
        (optimalControlFixedInit w Δ A r Γ C Y n z₀) =
        tikhonovControlCost w Δ A r Γ C Y n (initialStateEstimator w Δ A r Γ C Y n)
          (optimalControlProfiled w Δ A r Γ C Y n) := by linarith
    have hz : z₀ = initialStateEstimator w Δ A r Γ C Y n :=
      (tikhonovControlCost_profiled_eq_iff hw hΔ A r Γ C Y n hE₀ z₀).mp hmid1
    subst hz
    exact ⟨rfl, (tikhonovControlCost_eq_optimal_iff hw hΔ A r Γ C Y n _ u).mp heq⟩
  · subst hz
    exact (tikhonovControlCost_eq_optimal_iff hw hΔ A r Γ C Y n _ u).mpr hu

end ProfiledOptimality

section Continuity

/-- Continuity of the Riccati gain inverse `riccatiGainInv` along any continuous family of
diffusion matrices and positive-semidefinite Riccati matrices when $w > 0$ and $\Delta \ge 0$. -/
theorem continuous_riccatiGainInv {Ψ : Type*} [TopologicalSpace Ψ] {w Δ : ℝ} (hw : 0 < w)
    (hΔ : 0 ≤ Δ) {Γ : Ψ → Matrix ι κ ℝ} {E : Ψ → Matrix ι ι ℝ}
    (hΓ : Continuous Γ) (hE : Continuous E) (hE_psd : ∀ ψ, (E ψ).PosSemidef) :
    Continuous fun ψ ↦ riccatiGainInv w Δ (Γ ψ) (E ψ) := by
  simp_rw [riccatiGainInv_def]
  refine continuous_matrix_inv_of_isUnit_local ?_ fun ψ ↦ ?_
  · exact (continuous_const : Continuous fun _ : Ψ ↦ (1 / w) • (1 : Matrix κ κ ℝ)).add
      (((hΓ.matrix_transpose.matrix_mul hE).matrix_mul hΓ).const_smul Δ)
  · have hH := Matrix.posDef_lqrControlHessian (Real.sqrt Δ • Γ ψ) (posDef_controlPenaltyMat hw)
      (hE_psd ψ)
    have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ
    have heq : Matrix.lqrControlHessian (Real.sqrt Δ • Γ ψ) (controlPenaltyMat w) (E ψ) =
        (1 / w) • (1 : Matrix κ κ ℝ) + Δ • ((Γ ψ)ᵀ * E ψ * Γ ψ) := by
      simp [Matrix.lqrControlHessian_def, controlPenaltyMat_def, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    rw [heq] at hH
    exact hH.isUnit

private lemma nat_backward_ind_local {N : ℕ} {P : ℕ → Prop} (hge : ∀ t, N ≤ t → P t)
    (hstep : ∀ t, t < N → P (t + 1) → P t) : ∀ t, P t := by
  suffices ∀ d t, N - t = d → P t from fun t ↦ this (N - t) t rfl
  intro d; induction d with
  | zero => intro t ht; exact hge t (Nat.sub_eq_zero_iff_le.mp ht)
  | succ d ih =>
    intro t ht
    have htlt : t < N := by omega
    exact hstep t htlt (ih (t + 1) (by omega))

/-- Continuity of `riccatiMatE` along any continuous parameter family when $w > 0$ and
$\Delta \ge 0$. -/
theorem continuous_riccatiMatE {Ψ : Type*} [TopologicalSpace Ψ] {w Δ : ℝ} (hw : 0 < w)
    (hΔ : 0 ≤ Δ) {A : Ψ → ℕ → Matrix ι ι ℝ} {Γ : Ψ → ℕ → Matrix ι κ ℝ} (C : Matrix ο ι ℝ)
    {n : ℕ} (hA : ∀ k < n, Continuous fun ψ ↦ A ψ k)
    (hΓ : ∀ k < n, Continuous fun ψ ↦ Γ ψ k) :
    ∀ i, Continuous fun ψ ↦ riccatiMatE w Δ (A ψ) (Γ ψ) C n i := by
  refine nat_backward_ind_local (N := n) (fun i hi ↦ ?_) (fun i hi ih ↦ ?_)
  · simp_rw [riccatiMatE_of_ge w Δ _ _ C hi]; exact continuous_const
  · simp_rw [riccatiMatE_of_lt w Δ _ _ C hi]
    have hAi := hA i hi
    have hΓi := hΓ i hi
    have hG := continuous_riccatiGainInv hw hΔ hΓi ih
      fun ψ ↦ posSemidef_riccatiMatE hw hΔ (A ψ) (Γ ψ) C n (i + 1)
    have h1 := ((hAi.matrix_transpose.matrix_mul ih).matrix_mul hAi).add
      (continuous_const : Continuous fun _ : Ψ ↦ Cᵀ * C)
    have h2 :=
      ((((((hAi.matrix_transpose.matrix_mul ih).matrix_mul hΓi).matrix_mul hG).matrix_mul
        hΓi.matrix_transpose).matrix_mul ih).matrix_mul hAi).const_smul Δ
    exact h1.sub h2

/-- Continuity of `riccatiVecH` along any continuous parameter and observation family when $w > 0$
and $\Delta \ge 0$. -/
theorem continuous_riccatiVecH {Ψ : Type*} [TopologicalSpace Ψ] {w Δ : ℝ} (hw : 0 < w)
    (hΔ : 0 ≤ Δ) {A : Ψ → ℕ → Matrix ι ι ℝ} {r : Ψ → ℕ → EuclideanSpace ℝ ι}
    {Γ : Ψ → ℕ → Matrix ι κ ℝ} (C : Matrix ο ι ℝ) {Y : Ψ → ℕ → EuclideanSpace ℝ ο} {n : ℕ}
    (hA : ∀ k < n, Continuous fun ψ ↦ A ψ k) (hr : ∀ k < n, Continuous fun ψ ↦ r ψ k)
    (hΓ : ∀ k < n, Continuous fun ψ ↦ Γ ψ k) (hY : ∀ k ≤ n, Continuous fun ψ ↦ Y ψ k) :
    ∀ i, Continuous fun ψ ↦ riccatiVecH w Δ (A ψ) (r ψ) (Γ ψ) C (Y ψ) n i := by
  refine nat_backward_ind_local (N := n) (fun i hi ↦ ?_) (fun i hi ih ↦ ?_)
  · simp_rw [riccatiVecH_of_ge w Δ _ _ _ C _ hi]
    exact continuous_toLp_local
      (((continuous_const : Continuous fun _ : Ψ ↦ Cᵀ).matrix_mulVec
        (continuous_ofLp_local (hY n le_rfl))).neg)
  · simp_rw [riccatiVecH_of_lt w Δ _ _ _ C _ hi]
    have hAi := hA i hi
    have hri := continuous_ofLp_local (hr i hi)
    have hΓi := hΓ i hi
    have hYi := continuous_ofLp_local (hY i (Nat.le_of_lt hi))
    have hE := continuous_riccatiMatE (n := n) hw hΔ C hA hΓ (i + 1)
    have hG := continuous_riccatiGainInv hw hΔ hΓi hE
      fun ψ ↦ posSemidef_riccatiMatE hw hΔ (A ψ) (Γ ψ) C n (i + 1)
    have hterm1 := (hAi.matrix_transpose.matrix_mulVec (hE.matrix_mulVec hri)).const_smul Δ
    have hterm2 := hAi.matrix_transpose.matrix_mulVec (continuous_ofLp_local ih)
    have hterm3 := (continuous_const : Continuous fun _ : Ψ ↦ Cᵀ).matrix_mulVec hYi
    have hM := (((((hAi.matrix_transpose.matrix_mul hE).matrix_mul hΓi).matrix_mul hG).matrix_mul
      hΓi.matrix_transpose))
    have hv := (continuous_ofLp_local ih).add ((hE.matrix_mulVec hri).const_smul Δ)
    have hterm4 := (hM.matrix_mulVec hv).const_smul Δ
    exact continuous_toLp_local (((hterm1.add hterm2).sub hterm3).sub hterm4)

/-- Continuity of `optimalControlFeedback` in all inputs. -/
private lemma continuous_optimalControlFeedback {Ψ : Type*} [TopologicalSpace Ψ] {w Δ : ℝ}
    {A : Ψ → Matrix ι ι ℝ} {r : Ψ → EuclideanSpace ℝ ι} {Γ : Ψ → Matrix ι κ ℝ}
    {E : Ψ → Matrix ι ι ℝ} {h : Ψ → EuclideanSpace ℝ ι} {z : Ψ → EuclideanSpace ℝ ι}
    (hA : Continuous A) (hr : Continuous r) (hΓ : Continuous Γ) (hE : Continuous E)
    (hh : Continuous h) (hz : Continuous z)
    (hG : Continuous fun ψ ↦ riccatiGainInv w Δ (Γ ψ) (E ψ)) :
    Continuous fun ψ ↦ optimalControlFeedback w Δ (A ψ) (r ψ) (Γ ψ) (E ψ) (h ψ) (z ψ) := by
  simp_rw [optimalControlFeedback_def]
  have h1 := (hA.matrix_mulVec (continuous_ofLp_local hz)).add
    ((continuous_ofLp_local hr).const_smul Δ)
  have h2 := (hE.matrix_mulVec h1).add (continuous_ofLp_local hh)
  exact continuous_toLp_local
    (((hG.matrix_mulVec (hΓ.matrix_transpose.matrix_mulVec h2)).const_smul (Real.sqrt Δ)).neg)

/-- Continuity of `affineControlStep` in `(A, r, Γ, z, u)`. -/
private lemma continuous_affineControlStep [DecidableEq ι] {Ψ : Type*} [TopologicalSpace Ψ]
    {Δ : ℝ} {A : Ψ → Matrix ι ι ℝ} {r : Ψ → EuclideanSpace ℝ ι} {Γ : Ψ → Matrix ι κ ℝ}
    {z : Ψ → EuclideanSpace ℝ ι} {u : Ψ → EuclideanSpace ℝ κ}
    (hA : Continuous A) (hr : Continuous r) (hΓ : Continuous Γ) (hz : Continuous z)
    (hu : Continuous u) :
    Continuous fun ψ ↦ affineControlStep Δ (A ψ) (r ψ) (Γ ψ) (z ψ) (u ψ) := by
  have heq : (fun ψ ↦ affineControlStep Δ (A ψ) (r ψ) (Γ ψ) (z ψ) (u ψ)) =
      fun ψ ↦ WithLp.toLp 2 (A ψ *ᵥ (z ψ).ofLp + Δ • (r ψ).ofLp +
        Real.sqrt Δ • (Γ ψ *ᵥ (u ψ).ofLp)) := by
    funext ψ
    apply PiLp.ext; intro i
    rw [WithLp.ofLp_toLp, ofLp_affineControlStep]
  rw [heq]
  exact continuous_toLp_local
    (((hA.matrix_mulVec (continuous_ofLp_local hz)).add
        ((continuous_ofLp_local hr).const_smul Δ)).add
      ((hΓ.matrix_mulVec (continuous_ofLp_local hu)).const_smul (Real.sqrt Δ)))

/-- Continuity of `statePredictorFixedInit` along any continuous parameter, observation, and
initial-condition family when $w > 0$ and $\Delta \ge 0$. -/
theorem continuous_statePredictorFixedInit [DecidableEq ι] {Ψ : Type*} [TopologicalSpace Ψ]
    {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ) {A : Ψ → ℕ → Matrix ι ι ℝ}
    {r : Ψ → ℕ → EuclideanSpace ℝ ι} {Γ : Ψ → ℕ → Matrix ι κ ℝ} (C : Matrix ο ι ℝ)
    {Y : Ψ → ℕ → EuclideanSpace ℝ ο} {n : ℕ} {z₀ : Ψ → EuclideanSpace ℝ ι}
    (hA : ∀ k, Continuous fun ψ ↦ A ψ k) (hr : ∀ k, Continuous fun ψ ↦ r ψ k)
    (hΓ : ∀ k, Continuous fun ψ ↦ Γ ψ k) (hY : ∀ k ≤ n, Continuous fun ψ ↦ Y ψ k)
    (hz₀ : Continuous z₀) :
    ∀ i, Continuous fun ψ ↦ statePredictorFixedInit w Δ (A ψ) (r ψ) (Γ ψ) C (Y ψ) n (z₀ ψ) i
  | 0 => hz₀
  | i + 1 => by
      have ih := continuous_statePredictorFixedInit hw hΔ C hA hr hΓ hY hz₀ i
      simp_rw [statePredictorFixedInit_succ]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte]
        have hE := continuous_riccatiMatE (n := n) hw hΔ C (fun k _ ↦ hA k)
          (fun k _ ↦ hΓ k) (i + 1)
        have hh := continuous_riccatiVecH (n := n) hw hΔ C (fun k _ ↦ hA k)
          (fun k _ ↦ hr k) (fun k _ ↦ hΓ k) hY (i + 1)
        have hG := continuous_riccatiGainInv hw hΔ (hΓ i) hE
          fun ψ ↦ posSemidef_riccatiMatE hw hΔ (A ψ) (Γ ψ) C n (i + 1)
        exact continuous_affineControlStep (hA i) (hr i) (hΓ i) ih
          (continuous_optimalControlFeedback (hA i) (hr i) (hΓ i) hE hh ih hG)
      · simp only [hi, ↓reduceIte]
        exact continuous_affineControlStep (hA i) (hr i) (hΓ i) ih continuous_const

/-- Continuity of `optimalControlFixedInit` along any continuous parameter, observation, and
initial-condition family when $w > 0$ and $\Delta \ge 0$. -/
theorem continuous_optimalControlFixedInit [DecidableEq ι] {Ψ : Type*} [TopologicalSpace Ψ]
    {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ) {A : Ψ → ℕ → Matrix ι ι ℝ}
    {r : Ψ → ℕ → EuclideanSpace ℝ ι} {Γ : Ψ → ℕ → Matrix ι κ ℝ} (C : Matrix ο ι ℝ)
    {Y : Ψ → ℕ → EuclideanSpace ℝ ο} {n : ℕ} {z₀ : Ψ → EuclideanSpace ℝ ι}
    (hA : ∀ k, Continuous fun ψ ↦ A ψ k) (hr : ∀ k, Continuous fun ψ ↦ r ψ k)
    (hΓ : ∀ k, Continuous fun ψ ↦ Γ ψ k) (hY : ∀ k ≤ n, Continuous fun ψ ↦ Y ψ k)
    (hz₀ : Continuous z₀) (i : ℕ) :
    Continuous fun ψ ↦ optimalControlFixedInit w Δ (A ψ) (r ψ) (Γ ψ) C (Y ψ) n (z₀ ψ) i := by
  simp_rw [optimalControlFixedInit_def]
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte]
    have hE := continuous_riccatiMatE (n := n) hw hΔ C (fun k _ ↦ hA k)
      (fun k _ ↦ hΓ k) (i + 1)
    have hh := continuous_riccatiVecH (n := n) hw hΔ C (fun k _ ↦ hA k)
      (fun k _ ↦ hr k) (fun k _ ↦ hΓ k) hY (i + 1)
    have hG := continuous_riccatiGainInv hw hΔ (hΓ i) hE
      fun ψ ↦ posSemidef_riccatiMatE hw hΔ (A ψ) (Γ ψ) C n (i + 1)
    have hz := continuous_statePredictorFixedInit hw hΔ C hA hr hΓ hY hz₀ i
    exact continuous_optimalControlFeedback (hA i) (hr i) (hΓ i) hE hh hz hG
  · simp only [hi, ↓reduceIte]
    exact continuous_const

/-- Continuity of `initialStateEstimator` along any continuous parameter and observation family
whenever $E_0(\psi)$ is positive definite. -/
theorem continuous_initialStateEstimator [DecidableEq ι] {Ψ : Type*} [TopologicalSpace Ψ]
    {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ) {A : Ψ → ℕ → Matrix ι ι ℝ}
    {r : Ψ → ℕ → EuclideanSpace ℝ ι} {Γ : Ψ → ℕ → Matrix ι κ ℝ} (C : Matrix ο ι ℝ)
    {Y : Ψ → ℕ → EuclideanSpace ℝ ο} {n : ℕ}
    (hA : ∀ k < n, Continuous fun ψ ↦ A ψ k) (hr : ∀ k < n, Continuous fun ψ ↦ r ψ k)
    (hΓ : ∀ k < n, Continuous fun ψ ↦ Γ ψ k) (hY : ∀ k ≤ n, Continuous fun ψ ↦ Y ψ k)
    (hE₀ : ∀ ψ, (riccatiMatE w Δ (A ψ) (Γ ψ) C n 0).PosDef) :
    Continuous fun ψ ↦ initialStateEstimator w Δ (A ψ) (r ψ) (Γ ψ) C (Y ψ) n := by
  simp_rw [initialStateEstimator_def]
  have hE := continuous_riccatiMatE (n := n) hw hΔ C hA hΓ 0
  have hEinv := continuous_matrix_inv_of_isUnit_local hE fun ψ ↦ (hE₀ ψ).isUnit
  have hh := continuous_ofLp_local (continuous_riccatiVecH (n := n) hw hΔ C hA hr hΓ hY 0)
  exact continuous_toLp_local (hEinv.matrix_mulVec hh).neg

/-- Continuity of `optimalControlProfiled` along any continuous parameter and observation family
whenever $E_0(\psi)$ is positive definite. -/
theorem continuous_optimalControlProfiled [DecidableEq ι] {Ψ : Type*} [TopologicalSpace Ψ]
    {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ) {A : Ψ → ℕ → Matrix ι ι ℝ}
    {r : Ψ → ℕ → EuclideanSpace ℝ ι} {Γ : Ψ → ℕ → Matrix ι κ ℝ} (C : Matrix ο ι ℝ)
    {Y : Ψ → ℕ → EuclideanSpace ℝ ο} {n : ℕ}
    (hA : ∀ k, Continuous fun ψ ↦ A ψ k) (hr : ∀ k, Continuous fun ψ ↦ r ψ k)
    (hΓ : ∀ k, Continuous fun ψ ↦ Γ ψ k) (hY : ∀ k ≤ n, Continuous fun ψ ↦ Y ψ k)
    (hE₀ : ∀ ψ, (riccatiMatE w Δ (A ψ) (Γ ψ) C n 0).PosDef) (i : ℕ) :
    Continuous fun ψ ↦ optimalControlProfiled w Δ (A ψ) (r ψ) (Γ ψ) C (Y ψ) n i :=
  continuous_optimalControlFixedInit hw hΔ C hA hr hΓ hY
    (continuous_initialStateEstimator hw hΔ C (fun k _ ↦ hA k) (fun k _ ↦ hr k)
      (fun k _ ↦ hΓ k) hY hE₀) i

/-- Continuity of `statePredictorProfiled` along any continuous parameter and observation family
whenever $E_0(\psi)$ is positive definite. -/
theorem continuous_statePredictorProfiled [DecidableEq ι] {Ψ : Type*} [TopologicalSpace Ψ]
    {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ) {A : Ψ → ℕ → Matrix ι ι ℝ}
    {r : Ψ → ℕ → EuclideanSpace ℝ ι} {Γ : Ψ → ℕ → Matrix ι κ ℝ} (C : Matrix ο ι ℝ)
    {Y : Ψ → ℕ → EuclideanSpace ℝ ο} {n : ℕ}
    (hA : ∀ k, Continuous fun ψ ↦ A ψ k) (hr : ∀ k, Continuous fun ψ ↦ r ψ k)
    (hΓ : ∀ k, Continuous fun ψ ↦ Γ ψ k) (hY : ∀ k ≤ n, Continuous fun ψ ↦ Y ψ k)
    (hE₀ : ∀ ψ, (riccatiMatE w Δ (A ψ) (Γ ψ) C n 0).PosDef) (i : ℕ) :
    Continuous fun ψ ↦ statePredictorProfiled w Δ (A ψ) (r ψ) (Γ ψ) C (Y ψ) n i :=
  continuous_statePredictorFixedInit hw hΔ C hA hr hΓ hY
    (continuous_initialStateEstimator hw hΔ C (fun k _ ↦ hA k) (fun k _ ↦ hr k)
      (fun k _ ↦ hΓ k) hY hE₀) i

end Continuity

/-- **Summation-index discrepancy witness (profiled initial state shift at $n = 1$)**: on the
1-dimensional observed system `Fin 1` ($A_i = I$, $C = I$, $\Gamma_i = I$, $w = \Delta = 1$,
$Y_0 = [1], Y_1 = [0]$), $E_0 = [3/2]$ is strictly positive definite, yet
`initialStateEstimator = -E_0⁻¹ h_0 = [2/3]` does NOT minimize the profiled
`truncatedTikhonovControlCost` (whose minimum is `0` at $z_0 = 0$, whereas `zhat = [2/3]` incurs
terminal cost `1/9 > 0`). -/
theorem truncatedTikhonovControlCost_profile_ne_initialStateEstimator :
    let A : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let r : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let Γ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Y : ℕ → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then WithLp.toLp 2 ![1] else 0
    let zhat := initialStateEstimator 1 1 A r Γ C Y 1
    (riccatiMatE 1 1 A Γ C 1 0).PosDef ∧
      truncatedTikhonovControlCost 1 1 A r Γ C Y 1 0
        (optimalControlFixedInit 1 1 A r Γ C Y 1 0) <
      truncatedTikhonovControlCost 1 1 A r Γ C Y 1 zhat
        (optimalControlFixedInit 1 1 A r Γ C Y 1 zhat) := by
  intro A r Γ C Y zhat
  have hE1 : riccatiMatE 1 1 A Γ C 1 1 = 1 := by
    rw [riccatiMatE_self]
    simp [C]
  have hG : riccatiGainInv 1 1 (Γ 0) 1 = (2⁻¹ : ℝ) • 1 := by
    rw [riccatiGainInv_def]
    have hinner : (1 / (1 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        (1 : ℝ) • ((Γ 0)ᵀ * 1 * Γ 0) = (2 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Γ]; norm_num
    rw [hinner]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  have hE0_eq : riccatiMatE 1 1 A Γ C 1 0 = ((3 / 2 : ℝ) • 1) := by
    rw [riccatiMatE_of_lt 1 1 A Γ C Nat.zero_lt_one]
    dsimp only
    rw [hE1, hG]
    ext i j; fin_cases i; fin_cases j; simp [A, Γ, C]; norm_num
  have hE0_pd : (riccatiMatE 1 1 A Γ C 1 0).PosDef := by
    rw [hE0_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hh1 : riccatiVecH 1 1 A r Γ C Y 1 1 = 0 := by
    rw [riccatiVecH_self]
    apply PiLp.ext; intro i; fin_cases i; simp [C, Y]
  have hh0 : (riccatiVecH 1 1 A r Γ C Y 1 0).ofLp = ![-1] := by
    rw [riccatiVecH_of_lt 1 1 A r Γ C Y Nat.zero_lt_one]
    dsimp only
    rw [hE1, hh1, hG]
    ext i; fin_cases i; simp [A, r, Γ, C, Y]
  have hzhat : zhat.ofLp = ![2 / 3] := by
    have hinv : ((3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (2 / 3 : ℝ) • 1 := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i; fin_cases j; simp
    dsimp only [zhat]
    rw [initialStateEstimator_def, hE0_eq, hh0, hinv, WithLp.ofLp_toLp]
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  have hu0 : (optimalControlFixedInit 1 1 A r Γ C Y 1 0 0).ofLp = ![0] := by
    rw [optimalControlFixedInit_of_lt 1 1 A r Γ C Y 1 0 Nat.zero_lt_one,
      optimalControlFeedback_def, statePredictorFixedInit_zero]
    dsimp only
    rw [hE1, hh1, hG]
    ext i; fin_cases i; simp [A, r, Γ]
  have huzhat : (optimalControlFixedInit 1 1 A r Γ C Y 1 zhat 0).ofLp = ![-1 / 3] := by
    rw [optimalControlFixedInit_of_lt 1 1 A r Γ C Y 1 zhat Nat.zero_lt_one,
      optimalControlFeedback_def, statePredictorFixedInit_zero]
    dsimp only
    rw [hE1, hh1, hG, hzhat]
    ext i; fin_cases i; simp [A, r, Γ, Matrix.mulVec, dotProduct]; norm_num
  have hz0_one : (affineControlRollout 1 A r Γ 0
      (optimalControlFixedInit 1 1 A r Γ C Y 1 0) 1).ofLp = ![0] := by
    rw [affineControlRollout_succ, affineControlRollout_zero, ofLp_affineControlStep, hu0]
    ext i; fin_cases i; simp [A, r, Γ]
  have hzhat_one : (affineControlRollout 1 A r Γ zhat
      (optimalControlFixedInit 1 1 A r Γ C Y 1 zhat) 1).ofLp = ![1 / 3] := by
    rw [affineControlRollout_succ, affineControlRollout_zero, ofLp_affineControlStep, hzhat,
      huzhat]
    ext i; fin_cases i; simp [A, r, Γ]; norm_num
  refine ⟨hE0_pd, ?_⟩
  have hval0 : truncatedTikhonovControlCost 1 1 A r Γ C Y 1 0
      (optimalControlFixedInit 1 1 A r Γ C Y 1 0) = 0 := by
    have hc1 : C.toEuclideanLin
        (affineControlRollout 1 A r Γ 0 (optimalControlFixedInit 1 1 A r Γ C Y 1 0) 1) = 0 := by
      apply PiLp.ext; intro i; fin_cases i
      rw [ofLp_toEuclideanLin_local, hz0_one]
      simp [C]
    rw [truncatedTikhonovControlCost_def, Finset.Ico_self, Finset.sum_empty, zero_add, hc1]
    simp [Y]
  have hval_zhat : truncatedTikhonovControlCost 1 1 A r Γ C Y 1 zhat
      (optimalControlFixedInit 1 1 A r Γ C Y 1 zhat) = 1 / 9 := by
    have hc1 : ‖C.toEuclideanLin
        (affineControlRollout 1 A r Γ zhat (optimalControlFixedInit 1 1 A r Γ C Y 1 zhat) 1) -
        Y 1‖ ^ 2 = 1 / 9 := by
      rw [euclidean_norm_sq_eq_dotProduct_local, WithLp.ofLp_sub, ofLp_toEuclideanLin_local,
        hzhat_one]
      simp [C, Y, dotProduct]; norm_num
    rw [truncatedTikhonovControlCost_def, Finset.Ico_self, Finset.sum_empty, zero_add, hc1]
  rw [hval0, hval_zhat]
  norm_num

end InitialStateEstimatorAndObservability

/-! ### Section 4: Nonlinear Iterative Pseudo-Linear Algorithm -/

section NonlinearPseudoLinear

/-- Frozen discrete pseudo-linear state transition matrix $\mathbf{A}_i^l =
I_d + \Delta\,A_{\mathrm{nl}}(\overline{Z}_i^{l-1}, t_i)$. -/
@[expose] def pseudoLinearTransMat {ι : Type*} [DecidableEq ι] (Δ : ℝ)
    (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (Z_prev : ℕ → EuclideanSpace ℝ ι) (i : ℕ) : Matrix ι ι ℝ :=
  1 + Δ • A_nl (Z_prev i) (t i)

/-- Definitional formula for `pseudoLinearTransMat`. -/
theorem pseudoLinearTransMat_def {ι : Type*} [DecidableEq ι] (Δ : ℝ)
    (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (Z_prev : ℕ → EuclideanSpace ℝ ι) (i : ℕ) :
    pseudoLinearTransMat Δ A_nl t Z_prev i = 1 + Δ • A_nl (Z_prev i) (t i) := rfl

/-- Frozen discrete pseudo-linear diffusion matrix
$\Gamma^l(t_i) = \Gamma_{\mathrm{nl}}(\overline{Z}_i^{l-1}, t_i)$. -/
@[expose] def pseudoLinearDiffMat {ι κ : Type*} (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ)
    (t : ℕ → ℝ) (Z_prev : ℕ → EuclideanSpace ℝ ι) (i : ℕ) : Matrix ι κ ℝ :=
  Γ_nl (Z_prev i) (t i)

/-- Definitional formula for `pseudoLinearDiffMat`. -/
theorem pseudoLinearDiffMat_def {ι κ : Type*}
    (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (t : ℕ → ℝ)
    (Z_prev : ℕ → EuclideanSpace ℝ ι) (i : ℕ) :
    pseudoLinearDiffMat Γ_nl t Z_prev i = Γ_nl (Z_prev i) (t i) := rfl

section Iterations

variable {ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο]

/-- Nonlinear iterative pseudo-linear (SDRE) state predictor sequence
`l ↦ Z̄^l` starting at the constant trajectory `fun _ ↦ zInit` and solving the frozen LQ
problem with fixed initial state `z₀` at each iteration `l + 1`. -/
@[expose] noncomputable def nonlinearPredictorIter (w Δ : ℝ)
    (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ) (z₀ zInit : EuclideanSpace ℝ ι) :
    ℕ → ℕ → EuclideanSpace ℝ ι
  | 0 => fun _ ↦ zInit
  | l + 1 =>
      let Z_prev := nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit l
      statePredictorFixedInit w Δ (pseudoLinearTransMat Δ A_nl t Z_prev) r
        (pseudoLinearDiffMat Γ_nl t Z_prev) C Y n z₀

/-- Base case `l = 0` of `nonlinearPredictorIter`. -/
@[simp, grind =]
lemma nonlinearPredictorIter_zero (w Δ : ℝ) (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ)
    (z₀ zInit : EuclideanSpace ℝ ι) :
    nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit 0 = fun _ ↦ zInit := rfl

/-- Iteration step `l + 1` of `nonlinearPredictorIter`. -/
@[simp, grind =]
lemma nonlinearPredictorIter_succ (w Δ : ℝ) (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ)
    (z₀ zInit : EuclideanSpace ℝ ι) (l : ℕ) :
    nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit (l + 1) =
      statePredictorFixedInit w Δ
        (pseudoLinearTransMat Δ A_nl t
          (nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit l))
        r (pseudoLinearDiffMat Γ_nl t
          (nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit l)) C Y n z₀ := rfl

/-- Nonlinear iterative pseudo-linear optimal control sequence $\overline{u}^{l}$ (with
$\overline{u}^0 = 0$ and $\overline{u}^{l+1}$ the LQ optimal control for the frozen coefficients
along $\overline{Z}^l$). -/
@[expose] noncomputable def nonlinearControlIter (w Δ : ℝ)
    (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ) (z₀ zInit : EuclideanSpace ℝ ι) :
    ℕ → ℕ → EuclideanSpace ℝ κ
  | 0 => 0
  | l + 1 =>
      let Z_prev := nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit l
      optimalControlFixedInit w Δ (pseudoLinearTransMat Δ A_nl t Z_prev) r
        (pseudoLinearDiffMat Γ_nl t Z_prev) C Y n z₀

/-- Base case `l = 0` of `nonlinearControlIter`. -/
@[simp, grind =]
lemma nonlinearControlIter_zero (w Δ : ℝ) (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ)
    (z₀ zInit : EuclideanSpace ℝ ι) :
    nonlinearControlIter w Δ A_nl r Γ_nl C Y t n z₀ zInit 0 = 0 := rfl

/-- Iteration step `l + 1` of `nonlinearControlIter`. -/
@[simp, grind =]
lemma nonlinearControlIter_succ (w Δ : ℝ) (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ)
    (z₀ zInit : EuclideanSpace ℝ ι) (l : ℕ) :
    nonlinearControlIter w Δ A_nl r Γ_nl C Y t n z₀ zInit (l + 1) =
      optimalControlFixedInit w Δ
        (pseudoLinearTransMat Δ A_nl t
          (nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit l))
        r (pseudoLinearDiffMat Γ_nl t
          (nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit l)) C Y n z₀ := rfl

/-- Profiled nonlinear iterative pseudo-linear state predictor sequence with free initial
condition estimated via `-E₀⁻¹ h₀` at each step. -/
noncomputable def nonlinearPredictorProfiledIter (w Δ : ℝ)
    (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ) (zInit : EuclideanSpace ℝ ι) :
    ℕ → ℕ → EuclideanSpace ℝ ι
  | 0 => fun _ ↦ zInit
  | l + 1 =>
      let Z_prev := nonlinearPredictorProfiledIter w Δ A_nl r Γ_nl C Y t n zInit l
      statePredictorProfiled w Δ (pseudoLinearTransMat Δ A_nl t Z_prev) r
        (pseudoLinearDiffMat Γ_nl t Z_prev) C Y n

/-- Profiled initial state estimate $\widehat{Z}_0^{l+1}$ at step $l + 1$ of the nonlinear
pseudo-linear algorithm. -/
noncomputable def nonlinearInitEstIter (w Δ : ℝ)
    (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ) (zInit : EuclideanSpace ℝ ι) (l : ℕ) :
    EuclideanSpace ℝ ι :=
  let Z_prev := nonlinearPredictorProfiledIter w Δ A_nl r Γ_nl C Y t n zInit l
  initialStateEstimator w Δ (pseudoLinearTransMat Δ A_nl t Z_prev) r
    (pseudoLinearDiffMat Γ_nl t Z_prev) C Y n

/-- Profiled nonlinear iterative pseudo-linear control sequence $\overline{u}^{l+1}$. -/
noncomputable def nonlinearControlProfiledIter (w Δ : ℝ)
    (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ) (zInit : EuclideanSpace ℝ ι) :
    ℕ → ℕ → EuclideanSpace ℝ κ
  | 0 => 0
  | l + 1 =>
      let Z_prev := nonlinearPredictorProfiledIter w Δ A_nl r Γ_nl C Y t n zInit l
      optimalControlProfiled w Δ (pseudoLinearTransMat Δ A_nl t Z_prev) r
        (pseudoLinearDiffMat Γ_nl t Z_prev) C Y n

/-- Stopping criterion residual $\sum_{i=0}^n \|Z^{\mathrm{curr}}_i - Z^{\mathrm{prev}}_i\|_2^2$
for the iterative pseudo-linear algorithm. -/
@[expose] noncomputable def nonlinearIterResidual {ι' : Type*} [Fintype ι']
    (Z_curr Z_prev : ℕ → EuclideanSpace ℝ ι') (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ‖Z_curr i - Z_prev i‖ ^ 2

/-- Definitional formula for `nonlinearIterResidual`. -/
theorem nonlinearIterResidual_def {ι' : Type*} [Fintype ι']
    (Z_curr Z_prev : ℕ → EuclideanSpace ℝ ι') (n : ℕ) :
    nonlinearIterResidual Z_curr Z_prev n =
      ∑ i ∈ Finset.range (n + 1), ‖Z_curr i - Z_prev i‖ ^ 2 := rfl

/-- **Stepwise global optimality in the nonlinear pseudo-linear algorithm**: at every iteration
$l + 1$, for $w > 0$ and $\Delta \ge 0$, `nonlinearControlIter ... (l + 1)` minimizes the
step-$(l+1)$ frozen LQ cost $C_w^{l+1}$. -/
theorem nonlinearControlIter_le {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ) (z₀ zInit : EuclideanSpace ℝ ι)
    (l : ℕ) (u : ℕ → EuclideanSpace ℝ κ) :
    let Z_prev := nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit l
    tikhonovControlCost w Δ (pseudoLinearTransMat Δ A_nl t Z_prev) r
        (pseudoLinearDiffMat Γ_nl t Z_prev) C Y n z₀
        (nonlinearControlIter w Δ A_nl r Γ_nl C Y t n z₀ zInit (l + 1)) ≤
      tikhonovControlCost w Δ (pseudoLinearTransMat Δ A_nl t Z_prev) r
        (pseudoLinearDiffMat Γ_nl t Z_prev) C Y n z₀ u :=
  tikhonovControlCost_optimalControlFixedInit_le hw hΔ _ r _ C Y n z₀ u

/-- **Stepwise uniqueness in the nonlinear pseudo-linear algorithm**: at every iteration $l + 1$,
for $w > 0$ and $\Delta \ge 0$, `nonlinearControlIter ... (l + 1)` is the unique minimizer on
$0 \le i < n$ of the frozen LQ cost $C_w^{l+1}$, computed via the Riccati equations. -/
theorem nonlinearControlIter_eq_iff {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ_nl : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ) (z₀ zInit : EuclideanSpace ℝ ι)
    (l : ℕ) (u : ℕ → EuclideanSpace ℝ κ) :
    let Z_prev := nonlinearPredictorIter w Δ A_nl r Γ_nl C Y t n z₀ zInit l
    tikhonovControlCost w Δ (pseudoLinearTransMat Δ A_nl t Z_prev) r
          (pseudoLinearDiffMat Γ_nl t Z_prev) C Y n z₀ u =
        tikhonovControlCost w Δ (pseudoLinearTransMat Δ A_nl t Z_prev) r
          (pseudoLinearDiffMat Γ_nl t Z_prev) C Y n z₀
          (nonlinearControlIter w Δ A_nl r Γ_nl C Y t n z₀ zInit (l + 1)) ↔
      ∀ i < n, u i = nonlinearControlIter w Δ A_nl r Γ_nl C Y t n z₀ zInit (l + 1) i :=
  tikhonovControlCost_eq_optimal_iff hw hΔ _ r _ C Y n z₀ u

/-- **Fixed-point convergence in one step on linear models**: when `A_nl` and `Γ_nl` are
state-independent, iteration `2` agrees identically with iteration `1`. -/
theorem nonlinearPredictorIter_const_two_eq_one (w Δ : ℝ)
    (A_lin : ℝ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ_lin : ℝ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ)
    (z₀ zInit : EuclideanSpace ℝ ι) :
    nonlinearPredictorIter w Δ (fun _ s ↦ A_lin s) r (fun _ s ↦ Γ_lin s) C Y t n z₀ zInit 2 =
      nonlinearPredictorIter w Δ (fun _ s ↦ A_lin s) r (fun _ s ↦ Γ_lin s) C Y t n z₀ zInit 1 :=
  rfl

/-- For any state-independent (linear) SDE and any $\varepsilon > 0$, the stopping residual
between iterations `2` and `1` vanishes (`= 0 < ε`). -/
theorem nonlinearIterResidual_const_two_one_lt (w Δ : ℝ)
    (A_lin : ℝ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ_lin : ℝ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (t : ℕ → ℝ) (n : ℕ)
    (z₀ zInit : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) :
    nonlinearIterResidual
      (nonlinearPredictorIter w Δ (fun _ s ↦ A_lin s) r (fun _ s ↦ Γ_lin s) C Y t n z₀ zInit 2)
      (nonlinearPredictorIter w Δ (fun _ s ↦ A_lin s) r (fun _ s ↦ Γ_lin s) C Y t n z₀ zInit 1)
      n < ε := by
  rw [nonlinearIterResidual_def, nonlinearPredictorIter_const_two_eq_one]
  simpa using hε

end Iterations

end NonlinearPseudoLinear

/-! ### Section 5: Weight Selection Criterion $K(w)$ and Nested Estimation Summary -/

section WeightSelectionAndSummary

/-- Likelihood-based hyperparameter selection criterion
$K(w) = \prod_{i=0}^{n-1} (\|\overline{u}_{w,i}\|_2^2)^{d_U / 2 - 1}
\exp(-\|\overline{u}_{w,i}\|_2^2 / 2)$. -/
@[expose] noncomputable def weightSelectionCriterion {κ : Type*} [Fintype κ] (n : ℕ)
    (u_w : ℕ → EuclideanSpace ℝ κ) : ℝ :=
  ∏ i ∈ Finset.range n,
    (‖u_w i‖ ^ 2) ^ ((Fintype.card κ : ℝ) / 2 - 1) * Real.exp (-‖u_w i‖ ^ 2 / 2)

/-- Definitional formula for `weightSelectionCriterion`. -/
theorem weightSelectionCriterion_def {κ : Type*} [Fintype κ] (n : ℕ)
    (u_w : ℕ → EuclideanSpace ℝ κ) :
    weightSelectionCriterion n u_w =
      ∏ i ∈ Finset.range n,
        (‖u_w i‖ ^ 2) ^ ((Fintype.card κ : ℝ) / 2 - 1) * Real.exp (-‖u_w i‖ ^ 2 / 2) := rfl

/-- **Chi-squared law of squared Euclidean norm of independent standard Gaussian coordinates**:
if $(U_j)_{j \in \kappa}$ are mutually independent standard normal random variables on `Ω`,
then $\|U\|_2^2 = \sum_{j \in \kappa} U_j^2$ has law `chiSquaredMeasure d_U`. -/
theorem hasLaw_norm_sq_chiSquaredMeasure {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {U : κ → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ ‖(WithLp.toLp 2 (fun j ↦ U j ω) : EuclideanSpace ℝ κ)‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card κ)) P := by
  have heq : (fun ω ↦ ‖(WithLp.toLp 2 (fun j ↦ U j ω) : EuclideanSpace ℝ κ)‖ ^ 2) =
      fun ω ↦ ∑ j : κ, U j ω ^ 2 := by
    funext ω
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw

/-- **Exact proportionality between `weightSelectionCriterion` and the $\chi^2(d_U)$ product
density**:
$\prod_{i=0}^{n-1} f_{\chi^2(d_U)}(\|u_i\|_2^2) =
(2^{d_U/2} \Gamma(d_U/2))^{-n} K(w)$. -/
theorem prod_chiSquaredPDFReal_eq_mul_weightSelectionCriterion {κ : Type*} [Fintype κ]
    (n : ℕ) (u_w : ℕ → EuclideanSpace ℝ κ) :
    ∏ i ∈ Finset.range n,
        TauCeti.Probability.chiSquaredPDFReal (Fintype.card κ) (‖u_w i‖ ^ 2) =
      ((2 : ℝ) ^ ((Fintype.card κ : ℝ) / 2) *
          Real.Gamma ((Fintype.card κ : ℝ) / 2))⁻¹ ^ n *
        weightSelectionCriterion n u_w := by
  have hterm : ∀ i,
      TauCeti.Probability.chiSquaredPDFReal (Fintype.card κ) (‖u_w i‖ ^ 2) =
        ((2 : ℝ) ^ ((Fintype.card κ : ℝ) / 2) * Real.Gamma ((Fintype.card κ : ℝ) / 2))⁻¹ *
          ((‖u_w i‖ ^ 2) ^ ((Fintype.card κ : ℝ) / 2 - 1) * Real.exp (-‖u_w i‖ ^ 2 / 2)) := by
    intro i
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg (sq_nonneg _), div_eq_inv_mul]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [weightSelectionCriterion_def, Finset.prod_mul_distrib]

/-- Strict positivity of `weightSelectionCriterion` whenever $u_{w, i} \ne 0$ for all $i < n$. -/
theorem weightSelectionCriterion_pos {κ : Type*} [Fintype κ] {n : ℕ}
    {u_w : ℕ → EuclideanSpace ℝ κ} (hu : ∀ i < n, u_w i ≠ 0) :
    0 < weightSelectionCriterion n u_w := by
  refine Finset.prod_pos fun i hi ↦ ?_
  have hsq : 0 < ‖u_w i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hu i (Finset.mem_range.mp hi)))
  exact mul_pos (Real.rpow_pos_of_pos hsq _) (Real.exp_pos _)

/-- **Equivalence of maximizing $K(w)$ and minimizing $-\log K(w)$** whenever all values on $W$
are strictly positive (in particular, when $u_{w,i} \ne 0$ for $w \in W, i < n$). -/
theorem isMaxOn_weightSelectionCriterion_iff_isMinOn_neg_log {κ : Type*} [Fintype κ]
    {n : ℕ} {u_w : ℝ → ℕ → EuclideanSpace ℝ κ} {W : Set ℝ} {w_hat : ℝ}
    (hpos : ∀ w ∈ W, 0 < weightSelectionCriterion n (u_w w)) (hw_mem : w_hat ∈ W) :
    IsMaxOn (fun w ↦ weightSelectionCriterion n (u_w w)) W w_hat ↔
      IsMinOn (fun w ↦ -Real.log (weightSelectionCriterion n (u_w w))) W w_hat := by
  have hhat := hpos w_hat hw_mem
  refine ⟨fun hmax w hw ↦ ?_, fun hmin w hw ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, neg_le_neg_iff]
    exact Real.log_le_log (hpos w hw) (hmax hw)
  · have hmin' : -Real.log (weightSelectionCriterion n (u_w w_hat)) ≤
        -Real.log (weightSelectionCriterion n (u_w w)) := hmin hw
    have hlog : Real.log (weightSelectionCriterion n (u_w w)) ≤
        Real.log (weightSelectionCriterion n (u_w w_hat)) := neg_le_neg_iff.mp hmin'
    exact (Real.log_le_log_iff (hpos w hw) hhat).mp hlog

/-- Single-step $\chi^2(d_U)$ density kernel $x \mapsto x^{d_U / 2 - 1} e^{-x / 2}$ attains its
strict unique maximum on $(0, \infty)$ at the $\chi^2(d_U)$ mode $x = d_U - 2$ when $d_U > 2$. -/
theorem chiSqKernel_lt_mode {dU : ℕ} (hdU : 2 < dU) {x : ℝ} (hx : 0 < x)
    (hne : x ≠ (dU : ℝ) - 2) :
    x ^ ((dU : ℝ) / 2 - 1) * Real.exp (-x / 2) <
      ((dU : ℝ) - 2) ^ ((dU : ℝ) / 2 - 1) * Real.exp (-((dU : ℝ) - 2) / 2) := by
  set α : ℝ := (dU : ℝ) / 2 - 1
  have hα : 0 < α := by
    have hd : (2 : ℝ) < (dU : ℝ) := by exact_mod_cast hdU
    dsimp only [α]; linarith
  have hm : (dU : ℝ) - 2 = 2 * α := by dsimp only [α]; ring
  have hm_pos : 0 < (dU : ℝ) - 2 := by rw [hm]; positivity
  have hratio : 0 < x / ((dU : ℝ) - 2) := div_pos hx hm_pos
  have hratio_ne_one : x / ((dU : ℝ) - 2) ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hm_pos.ne').mp h)
  have hlog : Real.log (x / ((dU : ℝ) - 2)) < x / ((dU : ℝ) - 2) - 1 :=
    Real.log_lt_sub_one_of_pos hratio hratio_ne_one
  have hexp_lt : x / ((dU : ℝ) - 2) < Real.exp (x / ((dU : ℝ) - 2) - 1) :=
    (Real.log_lt_iff_lt_exp hratio).mp hlog
  have hpow : (x / ((dU : ℝ) - 2)) ^ α * Real.exp (-α * (x / ((dU : ℝ) - 2) - 1)) < 1 := by
    have hbase : (x / ((dU : ℝ) - 2)) * Real.exp (-(x / ((dU : ℝ) - 2) - 1)) < 1 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
      simpa using hexp_lt
    have hrpow : ((x / ((dU : ℝ) - 2)) * Real.exp (-(x / ((dU : ℝ) - 2) - 1))) ^ α < 1 :=
      Real.rpow_lt_one (by positivity) hbase hα
    rw [Real.mul_rpow hratio.le (Real.exp_nonneg _), ← Real.exp_mul] at hrpow
    have hexp_eq : -(x / ((dU : ℝ) - 2) - 1) * α = -α * (x / ((dU : ℝ) - 2) - 1) := by ring
    rwa [hexp_eq] at hrpow
  have hid1 : Real.exp (-α * (x / ((dU : ℝ) - 2) - 1)) =
      Real.exp (-x / 2) / Real.exp (-((dU : ℝ) - 2) / 2) := by
    rw [← Real.exp_sub, hm]
    congr 1; field_simp; ring
  have hid2 : (x / ((dU : ℝ) - 2)) ^ α = x ^ α / ((dU : ℝ) - 2) ^ α :=
    Real.div_rpow hx.le hm_pos.le α
  rw [hid1, hid2, div_mul_div_comm, div_lt_one
    (mul_pos (Real.rpow_pos_of_pos hm_pos α) (Real.exp_pos _))] at hpow
  exact hpow

/-- **Maximization vs. minimization discrepancy witness for $K(w)$**: for $d_U > 2$ and $n \ge 1$,
`weightSelectionCriterion` vanishes at zero control ($u_0 = 0$) and is strictly positive at any
nonzero control (in particular at the $\chi^2(d_U)$ mode $\|u_i\|_2 = \sqrt{d_U - 2}$), so
$\arg\min_w K(w)$ selects the degenerate zero-density point $u = 0$ whenever it lies in the
search family, rather than the $\chi^2(d_U)$ maximum-likelihood weight. -/
theorem exists_optimalControl_argmin_weightSelectionCriterion_degenerate {κ : Type*} [Fintype κ]
    (hdU : 2 < Fintype.card κ) {n : ℕ} (hn : 0 < n) :
    let dU := Fintype.card κ
    let u₀ : ℕ → EuclideanSpace ℝ κ := 0
    let u_mode : ℕ → EuclideanSpace ℝ κ := fun _ ↦
      Real.sqrt (((dU : ℝ) - 2) / (dU : ℝ)) • WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    weightSelectionCriterion n u₀ = 0 ∧
      0 < weightSelectionCriterion n u_mode ∧
      weightSelectionCriterion n u₀ < weightSelectionCriterion n u_mode := by
  intro dU u₀ u_mode
  have hd_pos : (0 : ℝ) < (dU : ℝ) := by exact_mod_cast Nat.lt_trans (by omega) hdU
  have hd_sub_pos : (0 : ℝ) < (dU : ℝ) - 2 := by
    have : (2 : ℝ) < (dU : ℝ) := by exact_mod_cast hdU
    linarith
  have hzero : weightSelectionCriterion n u₀ = 0 := by
    rw [weightSelectionCriterion_def, Finset.prod_eq_zero_iff]
    refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
    have hexp_ne : ((Fintype.card κ : ℝ) / 2 - 1) ≠ 0 := by
      have : (2 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hdU
      linarith
    dsimp only [u₀]
    rw [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Real.zero_rpow hexp_ne, zero_mul]
  have hnorm_mode : ∀ i, ‖u_mode i‖ ^ 2 = (dU : ℝ) - 2 := by
    intro i
    dsimp only [u_mode]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg hd_sub_pos.le hd_pos.le), PiLp.norm_sq_eq_of_L2]
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_mul_cancel₀ _ hd_pos.ne'
  have hpos_mode : 0 < weightSelectionCriterion n u_mode := by
    refine weightSelectionCriterion_pos fun i _ h ↦ ?_
    have hsq := hnorm_mode i
    rw [h, norm_zero, zero_pow two_ne_zero] at hsq
    linarith
  exact ⟨hzero, hpos_mode, hzero.symm ▸ hpos_mode⟩

/-- **Three-level nested estimation optimality predicate**: `(w_hat, ψ_hat, Z_hat, u_hat)` is a
nested optimal-control estimator triple over hyperparameter set `W`, parameter space `Ψ_set`, and
middle contrast `H_mB` if:
1. (Inner) for every `w ∈ W` and `ψ ∈ Ψ_set`, `(u_inner w ψ, Z_inner w ψ)` solves the Tikhonov
   optimal control problem at `(w, ψ)`,
2. (Middle) for every `w ∈ W`, `ψ_est w ∈ Ψ_set` minimizes `ψ ↦ H_mB ψ (Z_inner w ψ)` on
   `Ψ_set`, and
3. (Outer) `w_hat ∈ W` maximizes `w ↦ weightSelectionCriterion n (u_inner w (ψ_est w))` on `W`
   with `ψ_hat = ψ_est w_hat`, `Z_hat = Z_inner w_hat ψ_hat`, and `u_hat = u_inner w_hat ψ_hat`. -/
@[expose] def IsNestedEstimatorTriple {Ψ ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ο] (Δ : ℝ) (A : Ψ → ℕ → Matrix ι ι ℝ)
    (r : Ψ → ℕ → EuclideanSpace ℝ ι) (Γ : Ψ → ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (H_mB : Ψ → (ℕ → EuclideanSpace ℝ ι) → ℝ)
    (W : Set ℝ) (Ψ_set : Set Ψ) (u_inner : ℝ → Ψ → ℕ → EuclideanSpace ℝ κ)
    (Z_inner : ℝ → Ψ → ℕ → EuclideanSpace ℝ ι) (ψ_est : ℝ → Ψ) (w_hat : ℝ) (ψ_hat : Ψ)
    (Z_hat : ℕ → EuclideanSpace ℝ ι) (u_hat : ℕ → EuclideanSpace ℝ κ) : Prop :=
  (∀ w ∈ W, ∀ ψ ∈ Ψ_set,
    Z_inner w ψ = statePredictorProfiled w Δ (A ψ) (r ψ) (Γ ψ) C Y n ∧
    (∀ i < n, u_inner w ψ i = optimalControlProfiled w Δ (A ψ) (r ψ) (Γ ψ) C Y n i) ∧
    (∀ z₀ u, tikhonovControlCost w Δ (A ψ) (r ψ) (Γ ψ) C Y n
        (initialStateEstimator w Δ (A ψ) (r ψ) (Γ ψ) C Y n) (u_inner w ψ) ≤
      tikhonovControlCost w Δ (A ψ) (r ψ) (Γ ψ) C Y n z₀ u)) ∧
  (∀ w ∈ W, ψ_est w ∈ Ψ_set ∧
    IsMinOn (fun ψ ↦ H_mB ψ (Z_inner w ψ)) Ψ_set (ψ_est w)) ∧
  w_hat ∈ W ∧
  IsMaxOn (fun w ↦ weightSelectionCriterion n (u_inner w (ψ_est w))) W w_hat ∧
  ψ_hat = ψ_est w_hat ∧
  Z_hat = Z_inner w_hat ψ_hat ∧
  u_hat = u_inner w_hat ψ_hat

/-- Definitional unfolding of `IsNestedEstimatorTriple`. -/
theorem isNestedEstimatorTriple_def {Ψ ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ο] (Δ : ℝ) (A : Ψ → ℕ → Matrix ι ι ℝ)
    (r : Ψ → ℕ → EuclideanSpace ℝ ι) (Γ : Ψ → ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (H_mB : Ψ → (ℕ → EuclideanSpace ℝ ι) → ℝ)
    (W : Set ℝ) (Ψ_set : Set Ψ) (u_inner : ℝ → Ψ → ℕ → EuclideanSpace ℝ κ)
    (Z_inner : ℝ → Ψ → ℕ → EuclideanSpace ℝ ι) (ψ_est : ℝ → Ψ) (w_hat : ℝ) (ψ_hat : Ψ)
    (Z_hat : ℕ → EuclideanSpace ℝ ι) (u_hat : ℕ → EuclideanSpace ℝ κ) :
    IsNestedEstimatorTriple Δ A r Γ C Y n H_mB W Ψ_set u_inner Z_inner ψ_est w_hat ψ_hat
        Z_hat u_hat =
      ((∀ w ∈ W, ∀ ψ ∈ Ψ_set,
        Z_inner w ψ = statePredictorProfiled w Δ (A ψ) (r ψ) (Γ ψ) C Y n ∧
        (∀ i < n, u_inner w ψ i = optimalControlProfiled w Δ (A ψ) (r ψ) (Γ ψ) C Y n i) ∧
        (∀ z₀ u, tikhonovControlCost w Δ (A ψ) (r ψ) (Γ ψ) C Y n
            (initialStateEstimator w Δ (A ψ) (r ψ) (Γ ψ) C Y n) (u_inner w ψ) ≤
          tikhonovControlCost w Δ (A ψ) (r ψ) (Γ ψ) C Y n z₀ u)) ∧
      (∀ w ∈ W, ψ_est w ∈ Ψ_set ∧
        IsMinOn (fun ψ ↦ H_mB ψ (Z_inner w ψ)) Ψ_set (ψ_est w)) ∧
      w_hat ∈ W ∧
      IsMaxOn (fun w ↦ weightSelectionCriterion n (u_inner w (ψ_est w))) W w_hat ∧
      ψ_hat = ψ_est w_hat ∧
      Z_hat = Z_inner w_hat ψ_hat ∧
      u_hat = u_inner w_hat ψ_hat) := rfl

/-- Characterization of `IsNestedEstimatorTriple`. -/
@[simp, grind =]
lemma isNestedEstimatorTriple_iff {Ψ ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ο] {Δ : ℝ} {A : Ψ → ℕ → Matrix ι ι ℝ}
    {r : Ψ → ℕ → EuclideanSpace ℝ ι} {Γ : Ψ → ℕ → Matrix ι κ ℝ} {C : Matrix ο ι ℝ}
    {Y : ℕ → EuclideanSpace ℝ ο} {n : ℕ} {H_mB : Ψ → (ℕ → EuclideanSpace ℝ ι) → ℝ}
    {W : Set ℝ} {Ψ_set : Set Ψ} {u_inner : ℝ → Ψ → ℕ → EuclideanSpace ℝ κ}
    {Z_inner : ℝ → Ψ → ℕ → EuclideanSpace ℝ ι} {ψ_est : ℝ → Ψ} {w_hat : ℝ} {ψ_hat : Ψ}
    {Z_hat : ℕ → EuclideanSpace ℝ ι} {u_hat : ℕ → EuclideanSpace ℝ κ} :
    IsNestedEstimatorTriple Δ A r Γ C Y n H_mB W Ψ_set u_inner Z_inner ψ_est w_hat ψ_hat
        Z_hat u_hat ↔
      (∀ w ∈ W, ∀ ψ ∈ Ψ_set,
        Z_inner w ψ = statePredictorProfiled w Δ (A ψ) (r ψ) (Γ ψ) C Y n ∧
        (∀ i < n, u_inner w ψ i = optimalControlProfiled w Δ (A ψ) (r ψ) (Γ ψ) C Y n i) ∧
        (∀ z₀ u, tikhonovControlCost w Δ (A ψ) (r ψ) (Γ ψ) C Y n
            (initialStateEstimator w Δ (A ψ) (r ψ) (Γ ψ) C Y n) (u_inner w ψ) ≤
          tikhonovControlCost w Δ (A ψ) (r ψ) (Γ ψ) C Y n z₀ u)) ∧
      (∀ w ∈ W, ψ_est w ∈ Ψ_set ∧
        IsMinOn (fun ψ ↦ H_mB ψ (Z_inner w ψ)) Ψ_set (ψ_est w)) ∧
      w_hat ∈ W ∧
      IsMaxOn (fun w ↦ weightSelectionCriterion n (u_inner w (ψ_est w))) W w_hat ∧
      ψ_hat = ψ_est w_hat ∧
      Z_hat = Z_inner w_hat ψ_hat ∧
      u_hat = u_inner w_hat ψ_hat := Iff.rfl

/-- Canonical instantiation of `IsNestedEstimatorTriple` on a concrete linear-Gaussian outer
problem: when $E_0(\psi) \succ 0$ for all $\psi \in \Psi_{\mathrm{set}}$, setting `u_inner` and
`Z_inner` to the profiled Riccati optimal control and state predictor automatically discharges the
inner level. -/
theorem isNestedEstimatorTriple_of_profiled {Ψ ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ο] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (A : Ψ → ℕ → Matrix ι ι ℝ) (r : Ψ → ℕ → EuclideanSpace ℝ ι) (Γ : Ψ → ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ)
    (H_mB : Ψ → (ℕ → EuclideanSpace ℝ ι) → ℝ) {W : Set ℝ} (hW : ∀ w ∈ W, 0 < w)
    (Ψ_set : Set Ψ)
    (hE₀ : ∀ w ∈ W, ∀ ψ ∈ Ψ_set, (riccatiMatE w Δ (A ψ) (Γ ψ) C n 0).PosDef)
    {ψ_est : ℝ → Ψ} {w_hat : ℝ}
    (hmid : ∀ w ∈ W, ψ_est w ∈ Ψ_set ∧
      IsMinOn (fun ψ ↦ H_mB ψ (statePredictorProfiled w Δ (A ψ) (r ψ) (Γ ψ) C Y n))
        Ψ_set (ψ_est w))
    (hw_mem : w_hat ∈ W)
    (hout : IsMaxOn
      (fun w ↦ weightSelectionCriterion n
        (optimalControlProfiled w Δ (A (ψ_est w)) (r (ψ_est w)) (Γ (ψ_est w)) C Y n))
      W w_hat) :
    IsNestedEstimatorTriple Δ A r Γ C Y n H_mB W Ψ_set
      (fun w ψ ↦ optimalControlProfiled w Δ (A ψ) (r ψ) (Γ ψ) C Y n)
      (fun w ψ ↦ statePredictorProfiled w Δ (A ψ) (r ψ) (Γ ψ) C Y n)
      ψ_est w_hat (ψ_est w_hat)
      (statePredictorProfiled w_hat Δ (A (ψ_est w_hat)) (r (ψ_est w_hat)) (Γ (ψ_est w_hat)) C Y n)
      (optimalControlProfiled w_hat Δ (A (ψ_est w_hat)) (r (ψ_est w_hat))
        (Γ (ψ_est w_hat)) C Y n) := by
  refine ⟨fun w hw ψ hψ ↦ ⟨rfl, fun _ _ ↦ rfl, fun z₀ u ↦ ?_⟩, hmid, hw_mem, hout, rfl, rfl, rfl⟩
  exact tikhonovControlCost_joint_le (hW w hw) hΔ (A ψ) (r ψ) (Γ ψ) C Y n
    (hE₀ w hw ψ hψ) z₀ u

end WeightSelectionAndSummary

end Papers.arxiv_2108_05775

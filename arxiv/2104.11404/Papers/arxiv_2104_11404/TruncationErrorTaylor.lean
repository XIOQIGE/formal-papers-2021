module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Matthew Copeland, Siu Wun Cheung,
   Kevin Huynh, Youngsoo Choi, "Reduced order models for Lagrangian hydrodynamics",
   arXiv:2104.11404, https://arxiv.org/abs/2104.11404, DOI:
   https://doi.org/10.1016/j.cma.2021.114259. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2104_11404.ReducedOrderModel

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Section 5.3 Truncation Error: Smoothness Bootstrap, Taylor Expansions, and RK2-Average Error Split

Part 1 of Section 5.3 (`\label{thm:fully-discrete-errbound}`) of Copeland, Cheung, Huynh, and Choi,
*Reduced order models for Lagrangian hydrodynamics* (`arXiv:2104.11404`, `pap_rev.tex`, lines
1479–1493, 1955–2315, 2386–2430, 2540–2549):

1. Discrete truncation error (`\eqref{eq:rom-derror}`, `\eqref{eq:derror-1}`): `discTruncError`.
2. Flattened-state isometry, smoothness, Jacobians (`forceOneJacMat`, `forceTvJacMat`), and
   interval-integral norm bounds (`qNorm_one_integral_le`, `fullNorm_integral_le`).
3. $C^2 \to C^3$ bootstrap, time derivatives (`\eqref{eq:rom-hr-rewrite}`–
   `\eqref{eq:rom-hr-2nd-diff}`), 3rd-order ROM Taylor expansion (`\eqref{eq:taylor-sol2}`), and
   the $\frac{1}{6}$ bound (`\eqref{eq:res-def-c2}`).
4. 2nd-order multivariate Taylor expansion (`secondPartial`, `taylorRem4`,
   `\eqref{eq:taylor-RHS-1}`–`\eqref{eq:res-def-f}`).
5. RK2-average stage rewritings (`\eqref{eq:RK2-avg-rom-hr-rewrite-1}`–
   `\eqref{eq:RK2-avg-rom-hr-rewrite-2b}`, `\eqref{eq:res-def-d}`, `\eqref{eq:res-def-e}`,
   `\eqref{eq:res-def-e2}`, `\eqref{eq:res-def-f2}`).
6. One-step error decomposition (`\eqref{eq:derror-2}`): `discTruncError_step_decomposition`.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_11404

local notation:max "FullState " N_V:arg N_E:arg => (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)
local notation:max "RedState " n_v:arg n_e:arg n_x:arg =>
  (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)

/-! ### 1. Discrete Truncation Error -/

section DiscreteTruncationError
variable {N_V N_E n_v n_e n_x : ℕ}
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
  (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ)

/-- Discrete truncation error $\delta^n = (\Phi_v(\hat{v}(t_n)-\hat{v}_n),
\Phi_e(\hat{e}(t_n)-\hat{e}_n), \Phi_x(\hat{x}(t_n)-\hat{x}_n))$ (`\eqref{eq:rom-derror}`). -/
def discTruncError (wHatDisc : RedState n_v n_e n_x) (t_n : ℝ) : FullState N_V N_E :=
  (Φ_v *ᵥ (vHat t_n - wHatDisc.1), Φ_e *ᵥ (eHat t_n - wHatDisc.2.1),
    Φ_x *ᵥ (xHat t_n - wHatDisc.2.2))
/-- Definitional unfolding of `discTruncError`. -/
theorem discTruncError_def (wHatDisc : RedState n_v n_e n_x) (t_n : ℝ) :
    discTruncError Φ_v Φ_e Φ_x vHat eHat xHat wHatDisc t_n =
      (Φ_v *ᵥ (vHat t_n - wHatDisc.1), Φ_e *ᵥ (eHat t_n - wHatDisc.2.1),
        Φ_x *ᵥ (xHat t_n - wHatDisc.2.2)) := by rfl

/-- The discrete truncation error equals $\tilde{w}(t_n) - \tilde{w}_n$. -/
theorem discTruncError_eq_sub_lifted (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (wHatDisc : RedState n_v n_e n_x) (t_n : ℝ) :
    discTruncError Φ_v Φ_e Φ_x vHat eHat xHat wHatDisc t_n =
      liftedState vOS eOS xOS Φ_v Φ_e Φ_x (vHat t_n, eHat t_n, xHat t_n) -
        liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHatDisc := by
  rw [liftedState_sub, discTruncError_def]

/-- Telescoping increment identity (`\eqref{eq:derror-1}`):
$\delta^{n+1} = \delta^n + \Phi(\hat{w}(t_{n+1}) - \hat{w}(t_n)) -
\Phi(\hat{w}_{n+1} - \hat{w}_n)$. -/
theorem discTruncError_succ_eq (wHat_n wHat_succ : RedState n_v n_e n_x) (t_n t_succ : ℝ) :
    discTruncError Φ_v Φ_e Φ_x vHat eHat xHat wHat_succ t_succ =
      discTruncError Φ_v Φ_e Φ_x vHat eHat xHat wHat_n t_n +
        (Φ_v *ᵥ (vHat t_succ - vHat t_n), Φ_e *ᵥ (eHat t_succ - eHat t_n),
          Φ_x *ᵥ (xHat t_succ - xHat t_n)) -
        (Φ_v *ᵥ (wHat_succ.1 - wHat_n.1), Φ_e *ᵥ (wHat_succ.2.1 - wHat_n.2.1),
          Φ_x *ᵥ (wHat_succ.2.2 - wHat_n.2.2)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [discTruncError_def, Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add,
      Matrix.mulVec_sub] <;> abel

end DiscreteTruncationError

/-! ### 2. Flattened State Isometry, Smoothness, Jacobians, and Integral Norm Bounds -/

section SmoothnessAndJacobians

private noncomputable def stateFlattenCLE (N_V N_E : ℕ) :
    FullState N_V N_E ≃L[ℝ] (Fin (2 * N_V + N_E) → ℝ) :=
  { stateFlattenEquiv N_V N_E with
    continuous_toFun := (stateFlattenEquiv N_V N_E).toLinearMap.continuous_of_finiteDimensional
    continuous_invFun :=
      (stateFlattenEquiv N_V N_E).symm.toLinearMap.continuous_of_finiteDimensional }
private noncomputable def mulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := A.mulVecLin.toContinuousLinearMap
private theorem mulVecCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    mulVecCLM A v = A *ᵥ v := rfl
private noncomputable def matrixEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private noncomputable def matrixOfEntriesCLM {m n : ℕ} :
    (Fin m → Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private noncomputable def toEuclideanCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.toContinuousLinearMap
private theorem toEuclideanCLM_apply {m : ℕ} (v : Fin m → ℝ) :
    toEuclideanCLM m v = WithLp.toLp 2 v := rfl

/-- Squared Euclidean norm preservation under `stateFlattenEquiv`. -/
theorem qNormSq_one_stateFlattenEquiv {N_V N_E : ℕ} (w : FullState N_V N_E) :
    Matrix.qNormSq (1 : Matrix (Fin (2 * N_V + N_E)) (Fin (2 * N_V + N_E)) ℝ)
        (stateFlattenEquiv N_V N_E w) = fullNormSq 1 1 w := by
  rw [Matrix.qNormSq_one, fullNormSq_eq_sum, Matrix.qNormSq_one, Matrix.qNormSq_one,
    Matrix.qNormSq_one]; simp only [dotProduct]
  let e : Fin (N_V + (N_E + N_V)) ≃ Fin (2 * N_V + N_E) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_add, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ by
      rw [show e (Fin.castAdd (N_E + N_V) i) = ⟨i.1, by omega⟩ from Fin.ext rfl,
        stateFlattenEquiv_apply_fst])
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [show e (Fin.natAdd N_V (Fin.castAdd N_V j)) = ⟨N_V + j.1, by omega⟩ from Fin.ext rfl,
        stateFlattenEquiv_apply_snd]))
    (Finset.sum_congr rfl fun k _ ↦ by
      rw [show e (Fin.natAdd N_V (Fin.natAdd N_E k)) = ⟨N_V + N_E + k.1, by omega⟩ from
        Fin.ext (by simp [e, add_assoc]), stateFlattenEquiv_apply_thd])

/-- Euclidean norm preservation `Matrix.qNorm 1 (stateFlattenEquiv N_V N_E w) = fullNorm 1 1 w`. -/
theorem qNorm_one_stateFlattenEquiv {N_V N_E : ℕ} (w : FullState N_V N_E) :
    Matrix.qNorm (1 : Matrix (Fin (2 * N_V + N_E)) (Fin (2 * N_V + N_E)) ℝ)
        (stateFlattenEquiv N_V N_E w) = fullNorm 1 1 w := by
  rw [Matrix.qNorm_def, fullNorm_def, qNormSq_one_stateFlattenEquiv]

/-- Smoothness of `forceOne F` inherited from `ContDiff ℝ n` of the force matrix `F`. -/
theorem contDiff_forceOne {N_V N_E : ℕ} {n : WithTop ℕ∞}
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    (hF : ContDiff ℝ n (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    ContDiff ℝ n (fun w : FullState N_V N_E ↦ forceOne F w.1 w.2.1 w.2.2) := by
  rw [contDiff_pi]; intro i
  simp only [forceOne_apply, Matrix.mulVec, dotProduct, allOnesVec_apply, mul_one]
  exact ContDiff.sum fun j _ ↦ (matrixEntryCLM i j).contDiff.comp hF

/-- Smoothness of `forceTv F` inherited from `ContDiff ℝ n` of the force matrix `F`. -/
theorem contDiff_forceTv {N_V N_E : ℕ} {n : WithTop ℕ∞}
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    (hF : ContDiff ℝ n (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    ContDiff ℝ n (fun w : FullState N_V N_E ↦ forceTv F w.1 w.2.1 w.2.2) := by
  rw [contDiff_pi]; intro j
  simp only [forceTv_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact ContDiff.sum fun i _ ↦ ((matrixEntryCLM i j).contDiff.comp hF).mul
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N_V) (φ := fun _ ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin N_V → ℝ) ((Fin N_E → ℝ) × (Fin N_V → ℝ)))).contDiff

private theorem contDiff_liftedField {N r : ℕ} {n : WithTop ℕ∞}
    (uOS : Fin N → ℝ) (Φ : Matrix (Fin N) (Fin r) ℝ) : ContDiff ℝ n (liftedField uOS Φ) := by
  rw [show liftedField uOS Φ = fun uHat ↦ uOS + mulVecCLM Φ uHat from
    funext fun uHat ↦ liftedField_def uOS Φ uHat]
  exact contDiff_const.add (mulVecCLM Φ).contDiff

section SmoothnessROMForces
variable {N_V N_E n_v n_e n_x : ℕ} {n : WithTop ℕ∞}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
  (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)

/-- Smoothness of the affine state lifting map `liftedState`. -/
theorem contDiff_liftedState : ContDiff ℝ n (liftedState vOS eOS xOS Φ_v Φ_e Φ_x) := by
  rw [show liftedState vOS eOS xOS Φ_v Φ_e Φ_x = fun wHat : RedState n_v n_e n_x ↦
    (liftedField vOS Φ_v wHat.1, liftedField eOS Φ_e wHat.2.1, liftedField xOS Φ_x wHat.2.2) from
      funext fun wHat ↦ liftedState_def ..]
  exact ((contDiff_liftedField vOS Φ_v).comp contDiff_fst).prodMk
    (((contDiff_liftedField eOS Φ_e).comp (contDiff_fst.comp contDiff_snd)).prodMk
      ((contDiff_liftedField xOS Φ_x).comp (contDiff_snd.comp contDiff_snd)))

/-- Smoothness of `combinedROMForce` inherited from `ContDiff ℝ n` of `F`. -/
theorem contDiff_combinedROMForce
    (hF : ContDiff ℝ n (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    ContDiff ℝ n (combinedROMForce M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂) := by
  let L := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
  have hL : ContDiff ℝ n L := contDiff_liftedState vOS eOS xOS Φ_v Φ_e Φ_x
  have h1 := ((mulVecCLM (galReducedMass M_V Φ_v)⁻¹).contDiff.comp ((mulVecCLM Φ_vᵀ).contDiff.comp
    ((mulVecCLM P₁).contDiff.comp ((contDiff_forceOne hF).comp hL)))).neg
  have h2 := (mulVecCLM (galReducedMass M_E Φ_e)⁻¹).contDiff.comp ((mulVecCLM Φ_eᵀ).contDiff.comp
    ((mulVecCLM P₂).contDiff.comp ((contDiff_forceTv hF).comp hL)))
  have h3 := (mulVecCLM Φ_xᵀ).contDiff.comp (contDiff_fst.comp hL)
  rw [show combinedROMForce M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ = fun wHat ↦
    (-(mulVecCLM (galReducedMass M_V Φ_v)⁻¹ (mulVecCLM Φ_vᵀ (mulVecCLM P₁
        (forceOne F (L wHat).1 (L wHat).2.1 (L wHat).2.2)))),
      mulVecCLM (galReducedMass M_E Φ_e)⁻¹ (mulVecCLM Φ_eᵀ (mulVecCLM P₂
        (forceTv F (L wHat).1 (L wHat).2.1 (L wHat).2.2))),
      mulVecCLM Φ_xᵀ (L wHat).1) from funext fun wHat ↦ by
        simp only [combinedROMForce_def, L, liftedState_def, mulVecCLM_apply]]
  exact h1.prodMk (h2.prodMk h3)

/-- Smoothness of `liftedROMForce` inherited from `ContDiff ℝ n` of `F`. -/
theorem contDiff_liftedROMForce
    (hF : ContDiff ℝ n (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    ContDiff ℝ n (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂) := by
  have h1 := ((mulVecCLM Φ_v).contDiff.comp ((mulVecCLM (galReducedMass M_V Φ_v)⁻¹).contDiff.comp
    ((mulVecCLM Φ_vᵀ).contDiff.comp ((mulVecCLM P₁).contDiff.comp (contDiff_forceOne hF))))).neg
  have h2 := (mulVecCLM Φ_e).contDiff.comp ((mulVecCLM (galReducedMass M_E Φ_e)⁻¹).contDiff.comp
    ((mulVecCLM Φ_eᵀ).contDiff.comp ((mulVecCLM P₂).contDiff.comp (contDiff_forceTv hF))))
  have h3 : ContDiff ℝ n (fun w : FullState N_V N_E ↦ mulVecCLM (Φ_x * Φ_xᵀ) w.1) :=
    (mulVecCLM (Φ_x * Φ_xᵀ)).contDiff.comp contDiff_fst
  rw [show liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ = fun w : FullState N_V N_E ↦
    (-(mulVecCLM Φ_v (mulVecCLM (galReducedMass M_V Φ_v)⁻¹ (mulVecCLM Φ_vᵀ
        (mulVecCLM P₁ (forceOne F w.1 w.2.1 w.2.2))))),
      mulVecCLM Φ_e (mulVecCLM (galReducedMass M_E Φ_e)⁻¹ (mulVecCLM Φ_eᵀ
        (mulVecCLM P₂ (forceTv F w.1 w.2.1 w.2.2)))),
      mulVecCLM (Φ_x * Φ_xᵀ) w.1) from funext fun w ↦ by
        simp only [liftedROMForce_def, mulVecCLM_apply]]
  exact h1.prodMk (h2.prodMk h3)
end SmoothnessROMForces

section ForceJacobians
variable {N_V N_E : ℕ}
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)

/-- Fréchet derivative (state Jacobian linear operator) of `forceOne F` at state `w`. -/
noncomputable def forceOneFDeriv (w : FullState N_V N_E) : FullState N_V N_E →L[ℝ] (Fin N_V → ℝ) :=
  fderiv ℝ (fun u : FullState N_V N_E ↦ forceOne F u.1 u.2.1 u.2.2) w
/-- Definitional unfolding of `forceOneFDeriv`. -/
theorem forceOneFDeriv_def (w : FullState N_V N_E) :
    forceOneFDeriv F w = fderiv ℝ (fun u : FullState N_V N_E ↦ forceOne F u.1 u.2.1 u.2.2) w :=
  by rfl
/-- Fréchet derivative (state Jacobian linear operator) of `forceTv F` at state `w`. -/
noncomputable def forceTvFDeriv (w : FullState N_V N_E) : FullState N_V N_E →L[ℝ] (Fin N_E → ℝ) :=
  fderiv ℝ (fun u : FullState N_V N_E ↦ forceTv F u.1 u.2.1 u.2.2) w
/-- Definitional unfolding of `forceTvFDeriv`. -/
theorem forceTvFDeriv_def (w : FullState N_V N_E) :
    forceTvFDeriv F w = fderiv ℝ (fun u : FullState N_V N_E ↦ forceTv F u.1 u.2.1 u.2.2) w :=
  by rfl

/-- Explicit Jacobian matrix $J_w \mathsf{F}^{\mathfrak{1}}(w) \in \mathbb{R}^{N_V \times N}$
in flattened coordinates `stateFlattenEquiv N_V N_E`. -/
noncomputable def forceOneJacMat (w : FullState N_V N_E) :
    Matrix (Fin N_V) (Fin (2 * N_V + N_E)) ℝ :=
  Matrix.of fun i j ↦ forceOneFDeriv F w ((stateFlattenEquiv N_V N_E).symm (Pi.single j 1)) i
/-- Definitional unfolding of `forceOneJacMat`. -/
theorem forceOneJacMat_def (w : FullState N_V N_E) :
    forceOneJacMat F w = Matrix.of fun i j ↦
      forceOneFDeriv F w ((stateFlattenEquiv N_V N_E).symm (Pi.single j 1)) i := by rfl
/-- Entrywise evaluation of `forceOneJacMat`. -/
@[simp, grind =]
theorem forceOneJacMat_apply (w : FullState N_V N_E) (i : Fin N_V) (j : Fin (2 * N_V + N_E)) :
    forceOneJacMat F w i j =
      forceOneFDeriv F w ((stateFlattenEquiv N_V N_E).symm (Pi.single j 1)) i := by rfl

/-- Explicit Jacobian matrix $J_w \mathsf{F}^{tv}(w) \in \mathbb{R}^{N_E \times N}$
in flattened coordinates `stateFlattenEquiv N_V N_E`. -/
noncomputable def forceTvJacMat (w : FullState N_V N_E) :
    Matrix (Fin N_E) (Fin (2 * N_V + N_E)) ℝ :=
  Matrix.of fun i j ↦ forceTvFDeriv F w ((stateFlattenEquiv N_V N_E).symm (Pi.single j 1)) i
/-- Definitional unfolding of `forceTvJacMat`. -/
theorem forceTvJacMat_def (w : FullState N_V N_E) :
    forceTvJacMat F w = Matrix.of fun i j ↦
      forceTvFDeriv F w ((stateFlattenEquiv N_V N_E).symm (Pi.single j 1)) i := by rfl
/-- Entrywise evaluation of `forceTvJacMat`. -/
@[simp, grind =]
theorem forceTvJacMat_apply (w : FullState N_V N_E) (i : Fin N_E) (j : Fin (2 * N_V + N_E)) :
    forceTvJacMat F w i j =
      forceTvFDeriv F w ((stateFlattenEquiv N_V N_E).symm (Pi.single j 1)) i := by rfl

private theorem clm_eq_jacMat_mulVec {m : ℕ} (L : FullState N_V N_E →L[ℝ] (Fin m → ℝ))
    (d : FullState N_V N_E) :
    (Matrix.of fun i j ↦ L ((stateFlattenEquiv N_V N_E).symm (Pi.single j 1)) i) *ᵥ
        stateFlattenEquiv N_V N_E d = L d := by
  have hd : d = ∑ j : Fin (2 * N_V + N_E),
      (stateFlattenEquiv N_V N_E d j) • (stateFlattenEquiv N_V N_E).symm (Pi.single j 1) := by
    have hu : stateFlattenEquiv N_V N_E d =
        ∑ j : Fin (2 * N_V + N_E), (stateFlattenEquiv N_V N_E d j) • Pi.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [← (stateFlattenEquiv N_V N_E).symm_apply_apply d, hu]
    simp [map_sum, map_smul]
  ext i; conv_rhs => rw [hd, map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Matrix-vector action of `forceOneJacMat F w` equals `forceOneFDeriv F w d`. -/
theorem forceOneJacMat_mulVec_stateFlattenEquiv (w d : FullState N_V N_E) :
    forceOneJacMat F w *ᵥ stateFlattenEquiv N_V N_E d = forceOneFDeriv F w d :=
  clm_eq_jacMat_mulVec (forceOneFDeriv F w) d
/-- Matrix-vector action of `forceTvJacMat F w` equals `forceTvFDeriv F w d`. -/
theorem forceTvJacMat_mulVec_stateFlattenEquiv (w d : FullState N_V N_E) :
    forceTvJacMat F w *ᵥ stateFlattenEquiv N_V N_E d = forceTvFDeriv F w d :=
  clm_eq_jacMat_mulVec (forceTvFDeriv F w) d

/-- Operator-norm bound `‖J_w F^1(w) d‖₂ ≤ ‖J_w F^1(w)‖₂ ‖d‖₂`. -/
theorem qNorm_one_forceOneFDeriv_le (w d : FullState N_V N_E) :
    Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ) (forceOneFDeriv F w d) ≤
      ‖forceOneJacMat F w‖ * fullNorm 1 1 d := by
  rw [← forceOneJacMat_mulVec_stateFlattenEquiv, ← qNorm_one_stateFlattenEquiv]
  exact qNorm_one_mulVec_le_l2OpNorm (forceOneJacMat F w) (stateFlattenEquiv N_V N_E d)
/-- Operator-norm bound `‖J_w F^{tv}(w) d‖₂ ≤ ‖J_w F^{tv}(w)‖₂ ‖d‖₂`. -/
theorem qNorm_one_forceTvFDeriv_le (w d : FullState N_V N_E) :
    Matrix.qNorm (1 : Matrix (Fin N_E) (Fin N_E) ℝ) (forceTvFDeriv F w d) ≤
      ‖forceTvJacMat F w‖ * fullNorm 1 1 d := by
  rw [← forceTvJacMat_mulVec_stateFlattenEquiv, ← qNorm_one_stateFlattenEquiv]
  exact qNorm_one_mulVec_le_l2OpNorm (forceTvJacMat F w) (stateFlattenEquiv N_V N_E d)

private theorem continuous_jacMat_of_continuous_fderiv {m : ℕ}
    {df : FullState N_V N_E → FullState N_V N_E →L[ℝ] (Fin m → ℝ)} (hdf : Continuous df) :
    Continuous (fun w ↦ Matrix.of fun i j ↦
      df w ((stateFlattenEquiv N_V N_E).symm (Pi.single j 1)) i) :=
  matrixOfEntriesCLM.continuous.comp (continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp ((ContinuousLinearMap.apply ℝ (Fin m → ℝ)
      ((stateFlattenEquiv N_V N_E).symm (Pi.single j 1))).continuous.comp hdf))

/-- Continuity of `w ↦ forceOneJacMat F w` for `C^1` force matrices `F`. -/
theorem continuous_forceOneJacMat {F}
    (hF : ContDiff ℝ 1 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    Continuous (forceOneJacMat F) :=
  continuous_jacMat_of_continuous_fderiv ((contDiff_forceOne hF).continuous_fderiv one_ne_zero)
/-- Continuity of `w ↦ forceTvJacMat F w` for `C^1` force matrices `F`. -/
theorem continuous_forceTvJacMat {F}
    (hF : ContDiff ℝ 1 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    Continuous (forceTvJacMat F) :=
  continuous_jacMat_of_continuous_fderiv ((contDiff_forceTv hF).continuous_fderiv one_ne_zero)
end ForceJacobians

/-- Bochner interval-integral triangle inequality in the Euclidean vector norm `Matrix.qNorm 1`. -/
theorem qNorm_one_integral_le {m : ℕ} {f : ℝ → Fin m → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) {B : ℝ → ℝ}
    (hB_int : IntervalIntegrable B MeasureTheory.volume a b)
    (hbound : ∀ s ∈ Set.Ioc a b, Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ) (f s) ≤ B s) :
    Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ) (∫ s in a..b, f s) ≤ ∫ s in a..b, B s := by
  rw [qNorm_one_eq_norm_toLp, ← toEuclideanCLM_apply,
    ← (toEuclideanCLM m).intervalIntegral_comp_comm hf]
  exact intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall fun s hs ↦ by
    simpa only [toEuclideanCLM_apply, ← qNorm_one_eq_norm_toLp] using hbound s hs) hB_int

/-- Bochner interval-integral triangle inequality in `fullNorm M_V M_E` for SPD `M_V, M_E`. -/
theorem fullNorm_integral_le {N_V N_E : ℕ}
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef) {f : ℝ → FullState N_V N_E} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) {B : ℝ → ℝ}
    (hB_int : IntervalIntegrable B MeasureTheory.volume a b)
    (hbound : ∀ s ∈ Set.Ioc a b, fullNorm M_V M_E (f s) ≤ B s) :
    fullNorm M_V M_E (∫ s in a..b, f s) ≤ ∫ s in a..b, B s := by
  let L : FullState N_V N_E →L[ℝ] EuclideanSpace ℝ (Fin (2 * N_V + N_E)) :=
    (toEuclideanCLM (2 * N_V + N_E)).comp ((stateFlattenCLE N_V N_E).toContinuousLinearMap.comp
      (((mulVecCLM (choleskyOuterLower hMV)ᵀ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (((mulVecCLM (choleskyOuterLower hME)ᵀ).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))
  have hqSq : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (v : Fin n → ℝ),
      Matrix.qNormSq 1 ((choleskyOuterLower hM)ᵀ *ᵥ v) = Matrix.qNormSq M v := fun hM v ↦ by
    rw [← Matrix.qNorm_sq (Matrix.PosDef.one (R := ℝ)).posSemidef,
      ← qNorm_eq_euclidean_transpose_choleskyOuterLower hM v, Matrix.qNorm_sq hM.posSemidef]
  have hnorm : ∀ w, ‖L w‖ = fullNorm M_V M_E w := fun w ↦ by
    change ‖WithLp.toLp 2 (stateFlattenEquiv N_V N_E
      ((choleskyOuterLower hMV)ᵀ *ᵥ w.1, (choleskyOuterLower hME)ᵀ *ᵥ w.2.1, w.2.2))‖ = _
    rw [← qNorm_one_eq_norm_toLp, qNorm_one_stateFlattenEquiv, fullNorm_def, fullNorm_def,
      fullNormSq_eq_sum, fullNormSq_eq_sum, hqSq hMV, hqSq hME]
  rw [← hnorm, ← L.intervalIntegral_comp_comm hf]
  exact intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun s hs ↦ by rw [hnorm]; exact hbound s hs) hB_int
end SmoothnessAndJacobians

/-! ### 3. $C^2 \to C^3$ Smoothness Bootstrap and 3rd-Order ROM Taylor Expansion -/

section SmoothnessBootstrapAndTaylor
variable {N_V N_E n_v n_e n_x : ℕ}
  {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
  {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
  {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
  {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
  {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
  {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
  {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {s : Set ℝ}

local notation:max "redOpV " y:arg => (galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ y))
local notation:max "redOpE " y:arg => (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ y))
local notation:max "liftSt " w:arg => liftedState vOS eOS xOS Φ_v Φ_e Φ_x w

/-- Smoothness bootstrap on any `UniqueDiffOn` set `s`: when `F` is `C^2`, any solution of
`IsSemidiscreteROMHRSol` on `s` is `C^3` on `s`. -/
theorem IsSemidiscreteROMHRSol.contDiffOn_three_combined_of_uniqueDiffOn
    (hsol : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s)
    (hs : UniqueDiffOn ℝ s)
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    ContDiffOn ℝ 3 (fun t ↦ (vHat t, eHat t, xHat t)) s := by
  let wHat : ℝ → RedState n_v n_e n_x := fun t ↦ (vHat t, eHat t, xHat t)
  have hG2 := contDiff_combinedROMForce M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ hF
  have hcomb := (isSemidiscreteROMHRSol_iff_combined ..).mp hsol
  have hdiff : DifferentiableOn ℝ wHat s :=
    fun t ht ↦ (hcomb t ht).differentiableAt.differentiableWithinAt
  have hdw : Set.EqOn (derivWithin wHat s)
      (combinedROMForce M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ ∘ wHat) s :=
    fun t ht ↦ (hcomb t ht).hasDerivWithinAt.derivWithin (hs t ht)
  have hstep : ∀ (k : ℕ), (k : WithTop ℕ∞) ≤ 2 → ContDiffOn ℝ k wHat s →
      ContDiffOn ℝ (k + 1 : ℕ) wHat s := fun k hk hck ↦ by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hs]
    exact ⟨hdiff, by simp, ((hG2.of_le hk).comp_contDiffOn hck).congr hdw⟩
  exact hstep 2 le_rfl (hstep 1 (by norm_num) (hstep 0 (by simp)
    (contDiffOn_zero.mpr hdiff.continuousOn)))

section TimeDerivatives
variable (hsol : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s)
include hsol

/-- Explicit first time derivative of `vHat` (`\eqref{eq:rom-hr-rewrite}`). -/
theorem IsSemidiscreteROMHRSol.deriv_vHat {t : ℝ} (ht : t ∈ s) :
    let wL := liftSt (vHat t, eHat t, xHat t)
    deriv vHat t = -(redOpV (forceOne F wL.1 wL.2.1 wL.2.2)) := by
  dsimp only; rw [liftedState_def]; exact ((isSemidiscreteROMHRSol_iff ..).mp hsol t ht).1.deriv
/-- Explicit first time derivative of `eHat` (`\eqref{eq:rom-hr-rewrite}`). -/
theorem IsSemidiscreteROMHRSol.deriv_eHat {t : ℝ} (ht : t ∈ s) :
    let wL := liftSt (vHat t, eHat t, xHat t)
    deriv eHat t = redOpE (forceTv F wL.1 wL.2.1 wL.2.2) := by
  dsimp only; rw [liftedState_def]; exact ((isSemidiscreteROMHRSol_iff ..).mp hsol t ht).2.1.deriv
/-- Explicit first time derivative of `xHat` (`\eqref{eq:rom-hr-rewrite}`). -/
theorem IsSemidiscreteROMHRSol.deriv_xHat {t : ℝ} (ht : t ∈ s) :
    deriv xHat t = Φ_xᵀ *ᵥ liftedField vOS Φ_v (vHat t) :=
  ((isSemidiscreteROMHRSol_iff ..).mp hsol t ht).2.2.deriv

/-- Explicit first within-set derivative of `vHat` on any `UniqueDiffOn` subset `u ⊆ s`. -/
theorem IsSemidiscreteROMHRSol.iteratedDerivWithin_one_vHat
    {u : Set ℝ} (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) {t : ℝ} (ht : t ∈ u) :
    let wL := liftSt (vHat t, eHat t, xHat t)
    iteratedDerivWithin 1 vHat u t = -(redOpV (forceOne F wL.1 wL.2.1 wL.2.2)) := by
  dsimp only; rw [iteratedDerivWithin_one, liftedState_def]
  exact ((isSemidiscreteROMHRSol_iff ..).mp hsol t (hus ht)).1.hasDerivWithinAt.derivWithin
    (hu t ht)
/-- Explicit first within-set derivative of `eHat` on any `UniqueDiffOn` subset `u ⊆ s`. -/
theorem IsSemidiscreteROMHRSol.iteratedDerivWithin_one_eHat
    {u : Set ℝ} (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) {t : ℝ} (ht : t ∈ u) :
    let wL := liftSt (vHat t, eHat t, xHat t)
    iteratedDerivWithin 1 eHat u t = redOpE (forceTv F wL.1 wL.2.1 wL.2.2) := by
  dsimp only; rw [iteratedDerivWithin_one, liftedState_def]
  exact ((isSemidiscreteROMHRSol_iff ..).mp hsol t (hus ht)).2.1.hasDerivWithinAt.derivWithin
    (hu t ht)
/-- Explicit first within-set derivative of `xHat` on any `UniqueDiffOn` subset `u ⊆ s`. -/
theorem IsSemidiscreteROMHRSol.iteratedDerivWithin_one_xHat
    {u : Set ℝ} (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) {t : ℝ} (ht : t ∈ u) :
    iteratedDerivWithin 1 xHat u t = Φ_xᵀ *ᵥ liftedField vOS Φ_v (vHat t) := by
  rw [iteratedDerivWithin_one]
  exact ((isSemidiscreteROMHRSol_iff ..).mp hsol t (hus ht)).2.2.hasDerivWithinAt.derivWithin
    (hu t ht)

private theorem rom_iteratedDerivWithin_two_comp {m r : ℕ}
    {g : FullState N_V N_E → Fin m → ℝ} (L : (Fin m → ℝ) →L[ℝ] (Fin r → ℝ))
    (hg : ContDiff ℝ 2 g) {f : ℝ → Fin r → ℝ} {u : Set ℝ} (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s)
    {t : ℝ} (ht : t ∈ u)
    (heq : Set.EqOn (iteratedDerivWithin 1 f u)
      (fun τ ↦ L (g (liftSt (vHat τ, eHat τ, xHat τ)))) u) :
    let wL := liftSt (vHat t, eHat t, xHat t)
    iteratedDerivWithin 2 f u t =
      L (fderiv ℝ g wL (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL)) := by
  have hchain := L.hasFDerivAt.comp_hasDerivAt t
    (((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
      (hsol.hasDerivAt_liftedState (hus ht)))
  rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq ht)]
  exact hchain.hasDerivWithinAt.derivWithin (hu t ht)

/-- Explicit second within-set time derivative of `vHat` (`\eqref{eq:rom-hr-2nd-diff}`). -/
theorem IsSemidiscreteROMHRSol.iteratedDerivWithin_two_vHat
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    {u : Set ℝ} (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) {t : ℝ} (ht : t ∈ u) :
    let wL := liftSt (vHat t, eHat t, xHat t)
    iteratedDerivWithin 2 vHat u t =
      -(redOpV (forceOneFDeriv F wL (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL))) :=
  rom_iteratedDerivWithin_two_comp hsol
    (-((mulVecCLM (galReducedMass M_V Φ_v)⁻¹).comp ((mulVecCLM Φ_vᵀ).comp (mulVecCLM P₁))))
    (contDiff_forceOne hF) hu hus ht fun _ hτ ↦ hsol.iteratedDerivWithin_one_vHat hu hus hτ

/-- Explicit second within-set time derivative of `eHat` (`\eqref{eq:rom-hr-2nd-diff}`). -/
theorem IsSemidiscreteROMHRSol.iteratedDerivWithin_two_eHat
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    {u : Set ℝ} (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) {t : ℝ} (ht : t ∈ u) :
    let wL := liftSt (vHat t, eHat t, xHat t)
    iteratedDerivWithin 2 eHat u t =
      redOpE (forceTvFDeriv F wL (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL)) :=
  rom_iteratedDerivWithin_two_comp hsol
    ((mulVecCLM (galReducedMass M_E Φ_e)⁻¹).comp ((mulVecCLM Φ_eᵀ).comp (mulVecCLM P₂)))
    (contDiff_forceTv hF) hu hus ht fun _ hτ ↦ hsol.iteratedDerivWithin_one_eHat hu hus hτ

/-- Explicit second within-set time derivative of `xHat` (`\eqref{eq:rom-hr-2nd-diff}`). -/
theorem IsSemidiscreteROMHRSol.iteratedDerivWithin_two_xHat
    {u : Set ℝ} (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) {t : ℝ} (ht : t ∈ u) :
    let wL := liftSt (vHat t, eHat t, xHat t)
    iteratedDerivWithin 2 xHat u t =
      -(Φ_xᵀ *ᵥ (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2))) := by
  have hchain := (mulVecCLM Φ_xᵀ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_liftedField vOS Φ_v ((isSemidiscreteROMHRSol_iff ..).mp hsol t (hus ht)).1)
  have heq : Set.EqOn (iteratedDerivWithin 1 xHat u)
      ((mulVecCLM Φ_xᵀ) ∘ fun τ ↦ liftedField vOS Φ_v (vHat τ)) u :=
    fun _ hτ ↦ hsol.iteratedDerivWithin_one_xHat hu hus hτ
  rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq ht)]
  simpa only [mulVecCLM_apply, liftedState_def, Matrix.mulVec_neg] using
    hchain.hasDerivWithinAt.derivWithin (hu t ht)
end TimeDerivatives

/-- Third-order integral Taylor remainder divided by $(\Delta t)^3$ for $u : \mathbb{R} \to
\mathbb{R}^r$ over $[t_n, t_n + \Delta t]$, with exact kernel $(t_n + \Delta t - s)^2 / 2$. -/
noncomputable def taylorRem1Field {r : ℕ} (u : ℝ → Fin r → ℝ) (t_n dt : ℝ) : Fin r → ℝ :=
  (dt ^ 3)⁻¹ • ∫ s in t_n..(t_n + dt),
    ((t_n + dt - s) ^ 2 / 2) • iteratedDerivWithin 3 u (Set.uIcc t_n (t_n + dt)) s
/-- Definitional unfolding of `taylorRem1Field`. -/
theorem taylorRem1Field_def {r : ℕ} (u : ℝ → Fin r → ℝ) (t_n dt : ℝ) :
    taylorRem1Field u t_n dt = (dt ^ 3)⁻¹ • ∫ s in t_n..(t_n + dt),
      ((t_n + dt - s) ^ 2 / 2) • iteratedDerivWithin 3 u (Set.uIcc t_n (t_n + dt)) s := by rfl
/-- At zero timestep `dt = 0`, `taylorRem1Field` vanishes. -/
@[simp, grind =]
theorem taylorRem1Field_zero {r : ℕ} (u : ℝ → Fin r → ℝ) (t_n : ℝ) :
    taylorRem1Field u t_n 0 = 0 := by simp [taylorRem1Field_def]

/-- Combined 3rd-order Taylor remainder triple $(R_v^{(1)}, R_e^{(1)}, R_x^{(1)})$ on
$[t_n, t_n + \Delta t]$. -/
noncomputable def taylorRem1 (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ)
    (xHat : ℝ → Fin n_x → ℝ) (t_n dt : ℝ) : RedState n_v n_e n_x :=
  (taylorRem1Field vHat t_n dt, taylorRem1Field eHat t_n dt, taylorRem1Field xHat t_n dt)
/-- Definitional unfolding of `taylorRem1`. -/
theorem taylorRem1_def (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ)
    (xHat : ℝ → Fin n_x → ℝ) (t_n dt : ℝ) :
    taylorRem1 vHat eHat xHat t_n dt =
      (taylorRem1Field vHat t_n dt, taylorRem1Field eHat t_n dt, taylorRem1Field xHat t_n dt) :=
  by rfl
/-- At zero timestep `dt = 0`, `taylorRem1` vanishes. -/
@[simp, grind =]
theorem taylorRem1_zero (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ)
    (xHat : ℝ → Fin n_x → ℝ) (t_n : ℝ) :
    taylorRem1 vHat eHat xHat t_n 0 = 0 := by simp [taylorRem1_def]

private theorem taylor_third_order_field {r : ℕ} {u : ℝ → Fin r → ℝ} {t_n dt : ℝ}
    (hdt : 0 ≤ dt) (hu : ContDiffOn ℝ 3 u (Set.uIcc t_n (t_n + dt))) :
    u (t_n + dt) =
      u t_n + dt • iteratedDerivWithin 1 u (Set.uIcc t_n (t_n + dt)) t_n +
        (dt ^ 2 / 2) • iteratedDerivWithin 2 u (Set.uIcc t_n (t_n + dt)) t_n +
        dt ^ 3 • taylorRem1Field u t_n dt := by
  rcases eq_or_lt_of_le hdt with rfl | hpos
  · simp
  have hrem := taylor_integral_remainder (n := 2) (x₀ := t_n) (x := t_n + dt) (by simpa using hu)
  rw [show taylorWithinEval u 2 (Set.uIcc t_n (t_n + dt)) t_n (t_n + dt) =
      u t_n + dt • iteratedDerivWithin 1 u (Set.uIcc t_n (t_n + dt)) t_n +
        (dt ^ 2 / 2) • iteratedDerivWithin 2 u (Set.uIcc t_n (t_n + dt)) t_n by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, add_sub_cancel_left, Nat.factorial,
        mul_one, Nat.cast_one, div_eq_inv_mul]; norm_num] at hrem
  rw [eq_add_of_sub_eq' hrem, taylorRem1Field_def, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 3 hpos.ne'), one_smul]; norm_num [Nat.factorial]

private theorem iteratedDerivWithin_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {u : ℝ → E} {t : Set ℝ}
    (ht : UniqueDiffOn ℝ t) : ∀ (k : ℕ), ContDiffOn ℝ k u t →
    ∀ x ∈ t, iteratedDerivWithin k (fun τ ↦ L (u τ)) t x = L (iteratedDerivWithin k u t x)
  | 0, _, _, _ => by simp
  | k + 1, hu, x, hx => by
    have hprev : Set.EqOn (iteratedDerivWithin k (fun τ ↦ L (u τ)) t)
        (fun τ ↦ L (iteratedDerivWithin k u t τ)) t :=
      fun τ hτ ↦ iteratedDerivWithin_clm_comp L ht k (hu.of_le (by norm_cast; omega)) τ hτ
    have hdiff := (((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin ht).mp hu).2
      |>.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    rw [iteratedDerivWithin_succ, derivWithin_congr hprev (hprev hx), iteratedDerivWithin_succ]
    exact (L.hasFDerivAt.comp_hasDerivWithinAt x hdiff).derivWithin (ht x hx)

private theorem iteratedDerivWithin_liftedField_succ {N r : ℕ}
    (uOS : Fin N → ℝ) (Φ : Matrix (Fin N) (Fin r) ℝ) {u : ℝ → Fin r → ℝ} {t : Set ℝ}
    (ht : UniqueDiffOn ℝ t) (k : ℕ) (hu : ContDiffOn ℝ (k + 1) u t) {x : ℝ} (hx : x ∈ t) :
    iteratedDerivWithin (k + 1) (fun τ ↦ liftedField uOS Φ (u τ)) t x =
      Φ *ᵥ iteratedDerivWithin (k + 1) u t x := by
  have h1 : Set.EqOn (derivWithin (fun τ ↦ liftedField uOS Φ (u τ)) t)
      (fun τ ↦ Φ *ᵥ derivWithin u t τ) t := fun τ hτ ↦ by
    have hder : HasDerivWithinAt (fun s ↦ uOS + mulVecCLM Φ (u s))
        (0 + mulVecCLM Φ (derivWithin u t τ)) t τ :=
      (hasDerivWithinAt_const τ t uOS).add ((mulVecCLM Φ).hasFDerivAt.comp_hasDerivWithinAt τ
        ((hu.differentiableOn (by simp) τ hτ).hasDerivWithinAt))
    rw [show (fun s ↦ liftedField uOS Φ (u s)) = fun s ↦ uOS + mulVecCLM Φ (u s) from
      funext fun s ↦ liftedField_def uOS Φ (u s)]
    simpa only [mulVecCLM_apply, zero_add] using hder.derivWithin (ht τ hτ)
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ', iteratedDerivWithin_congr h1 hx]
  exact iteratedDerivWithin_clm_comp (mulVecCLM Φ) ht k (hu.derivWithin ht (by norm_cast)) x hx

private theorem mulVec_taylorRem1Field_eq_proj_integral {N r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (uOS : Fin N → ℝ) (Φ : Matrix (Fin N) (Fin r) ℝ)
    (proj : E →L[ℝ] (Fin N → ℝ)) {u : ℝ → Fin r → ℝ} {w : ℝ → E} {t_n dt : ℝ}
    (huniq : UniqueDiffOn ℝ (Set.uIcc t_n (t_n + dt)))
    (hu : ContDiffOn ℝ 3 u (Set.uIcc t_n (t_n + dt)))
    (hw : ContDiffOn ℝ 3 w (Set.uIcc t_n (t_n + dt)))
    (hproj : ∀ τ, proj (w τ) = liftedField uOS Φ (u τ)) :
    Φ *ᵥ taylorRem1Field u t_n dt = (dt ^ 3)⁻¹ • proj (∫ s in t_n..(t_n + dt),
      ((t_n + dt - s) ^ 2 / 2) • iteratedDerivWithin 3 w (Set.uIcc t_n (t_n + dt)) s) := by
  have hker : ContinuousOn (fun s ↦ (t_n + dt - s) ^ 2 / 2) (Set.uIcc t_n (t_n + dt)) := by
    fun_prop
  have hint_u : IntervalIntegrable (fun s ↦ ((t_n + dt - s) ^ 2 / 2) •
      iteratedDerivWithin 3 u (Set.uIcc t_n (t_n + dt)) s) MeasureTheory.volume t_n (t_n + dt) :=
    (hker.smul (hu.continuousOn_iteratedDerivWithin (n := 3) le_rfl huniq)).intervalIntegrable
  have hint_w : IntervalIntegrable (fun s ↦ ((t_n + dt - s) ^ 2 / 2) •
      iteratedDerivWithin 3 w (Set.uIcc t_n (t_n + dt)) s) MeasureTheory.volume t_n (t_n + dt) :=
    (hker.smul (hw.continuousOn_iteratedDerivWithin (n := 3) le_rfl huniq)).intervalIntegrable
  rw [taylorRem1Field_def, Matrix.mulVec_smul, ← mulVecCLM_apply,
    ← (mulVecCLM Φ).intervalIntegral_comp_comm hint_u, ← proj.intervalIntegral_comp_comm hint_w]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [mulVecCLM_apply, Matrix.mulVec_smul, map_smul,
    ← iteratedDerivWithin_clm_comp proj huniq 3 hw s hs,
    show (fun τ ↦ proj (w τ)) = fun τ ↦ liftedField uOS Φ (u τ) from funext hproj,
    iteratedDerivWithin_liftedField_succ uOS Φ huniq 2 hu hs]

private theorem iteratedDerivWithin_congr_set_of_mem_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {u v : Set ℝ} {x : ℝ} (hu : u ∈ nhds x) (hv : v ∈ nhds x) :
    ∀ k : ℕ, iteratedDerivWithin k f u x = iteratedDerivWithin k f v x
  | 0 => by simp
  | k + 1 => by
    have hev : iteratedDerivWithin k f u =ᶠ[nhds x] iteratedDerivWithin k f v := by
      filter_upwards [Filter.inter_mem (interior_mem_nhds.mpr hu) (interior_mem_nhds.mpr hv)]
        with y hy
      exact iteratedDerivWithin_congr_set_of_mem_nhds
        (mem_nhds_iff.mpr ⟨interior u, interior_subset, isOpen_interior, hy.1⟩)
        (mem_nhds_iff.mpr ⟨interior v, interior_subset, isOpen_interior, hy.2⟩) k
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_of_mem_nhds hu, derivWithin_of_mem_nhds hv]; exact hev.deriv_eq

private theorem integral_sq_sub_div_two (t_n dt : ℝ) :
    ∫ s in t_n..(t_n + dt), (t_n + dt - s) ^ 2 / 2 = dt ^ 3 / 6 := by
  have hd : ∀ s ∈ Set.uIcc t_n (t_n + dt),
      HasDerivAt (fun τ ↦ -((t_n + dt - τ) ^ 3 / 6)) ((t_n + dt - s) ^ 2 / 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun τ ↦ t_n + dt - τ) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (t_n + dt)
    convert ((h1.pow 3).div_const 6).neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring

section SmoothnessOnIcc
variable {tf : ℝ}
  (hsol : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
    vHat eHat xHat (Set.Icc 0 tf))
  (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
include hsol hF

/-- Smoothness bootstrap on `[0, tf]` (`0 ≤ tf`): any `IsSemidiscreteROMHRSol` is `C^3`. -/
theorem IsSemidiscreteROMHRSol.contDiffOn_three_combined (htf : 0 ≤ tf) :
    ContDiffOn ℝ 3 (fun t ↦ (vHat t, eHat t, xHat t)) (Set.Icc 0 tf) := by
  rcases eq_or_lt_of_le htf with rfl | hpos
  · exact (contDiffOn_const (c := (vHat 0, eHat 0, xHat 0))).congr fun t ht ↦ by
      rw [le_antisymm ht.2 ht.1]
  · exact hsol.contDiffOn_three_combined_of_uniqueDiffOn (uniqueDiffOn_Icc hpos) hF
/-- The reduced velocity trajectory `vHat` is `C^3` on `Set.Icc 0 tf`. -/
theorem IsSemidiscreteROMHRSol.contDiffOn_three_vHat (htf : 0 ≤ tf) :
    ContDiffOn ℝ 3 vHat (Set.Icc 0 tf) :=
  contDiff_fst.comp_contDiffOn (hsol.contDiffOn_three_combined hF htf)
/-- The reduced energy trajectory `eHat` is `C^3` on `Set.Icc 0 tf`. -/
theorem IsSemidiscreteROMHRSol.contDiffOn_three_eHat (htf : 0 ≤ tf) :
    ContDiffOn ℝ 3 eHat (Set.Icc 0 tf) :=
  (contDiff_fst.comp contDiff_snd).comp_contDiffOn (hsol.contDiffOn_three_combined hF htf)
/-- The reduced position trajectory `xHat` is `C^3` on `Set.Icc 0 tf`. -/
theorem IsSemidiscreteROMHRSol.contDiffOn_three_xHat (htf : 0 ≤ tf) :
    ContDiffOn ℝ 3 xHat (Set.Icc 0 tf) :=
  (contDiff_snd.comp contDiff_snd).comp_contDiffOn (hsol.contDiffOn_three_combined hF htf)
/-- The lifted state trajectory $\tilde{w}(t)$ is `C^3` on `Set.Icc 0 tf`. -/
theorem IsSemidiscreteROMHRSol.contDiffOn_three_liftedState (htf : 0 ≤ tf) :
    ContDiffOn ℝ 3 (fun t ↦ liftSt (vHat t, eHat t, xHat t)) (Set.Icc 0 tf) :=
  (contDiff_liftedState vOS eOS xOS Φ_v Φ_e Φ_x).comp_contDiffOn
    (hsol.contDiffOn_three_combined hF htf)
/-- Continuity of the 3rd derivative $d^3\tilde{w}/dt^3$ on `Set.Icc 0 tf` for `0 < tf`. -/
theorem IsSemidiscreteROMHRSol.continuousOn_iteratedDerivWithin_three_liftedState (htf : 0 < tf) :
    ContinuousOn (iteratedDerivWithin 3 (fun t ↦ liftSt (vHat t, eHat t, xHat t)) (Set.Icc 0 tf))
      (Set.Icc 0 tf) :=
  (hsol.contDiffOn_three_liftedState hF htf.le).continuousOn_iteratedDerivWithin
    (by simp) (uniqueDiffOn_Icc htf)

/-- Third-order Taylor expansion of a continuous ROM-HR solution over $[t_n, t_n + \Delta t]$
(`\eqref{eq:taylor-sol2}`). -/
theorem rom_taylor_expansion {t_n dt : ℝ} (htf : 0 ≤ tf) (hdt : 0 ≤ dt)
    (hsub : Set.Icc t_n (t_n + dt) ⊆ Set.Icc 0 tf) :
    let wL := liftSt (vHat t_n, eHat t_n, xHat t_n)
    let Ftilde := liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL
    let R₁ := taylorRem1 vHat eHat xHat t_n dt
    vHat (t_n + dt) = vHat t_n - dt • redOpV
        (forceOne F wL.1 wL.2.1 wL.2.2 + (dt / 2) • forceOneFDeriv F wL Ftilde) + dt ^ 3 • R₁.1 ∧
    eHat (t_n + dt) = eHat t_n + dt • redOpE
        (forceTv F wL.1 wL.2.1 wL.2.2 + (dt / 2) • forceTvFDeriv F wL Ftilde) + dt ^ 3 • R₁.2.1 ∧
    xHat (t_n + dt) = xHat t_n + dt • (Φ_xᵀ *ᵥ (wL.1 - (dt / 2) •
        (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2)))) + dt ^ 3 • R₁.2.2 := by
  dsimp only; rcases eq_or_lt_of_le hdt with rfl | hpos
  · simp
  have huIcc : Set.uIcc t_n (t_n + dt) = Set.Icc t_n (t_n + dt) := Set.uIcc_of_le (by linarith)
  have huniq : UniqueDiffOn ℝ (Set.uIcc t_n (t_n + dt)) := huIcc ▸ uniqueDiffOn_Icc (by linarith)
  have hus : Set.uIcc t_n (t_n + dt) ⊆ Set.Icc 0 tf := huIcc ▸ hsub
  have hcoeff : dt * (dt / 2) = dt ^ 2 / 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [taylor_third_order_field hdt ((hsol.contDiffOn_three_vHat hF htf).mono hus),
      hsol.iteratedDerivWithin_one_vHat huniq hus Set.left_mem_uIcc,
      hsol.iteratedDerivWithin_two_vHat hF huniq hus Set.left_mem_uIcc]
    simp only [taylorRem1_def, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_neg,
      smul_smul, hcoeff]; abel
  · rw [taylor_third_order_field hdt ((hsol.contDiffOn_three_eHat hF htf).mono hus),
      hsol.iteratedDerivWithin_one_eHat huniq hus Set.left_mem_uIcc,
      hsol.iteratedDerivWithin_two_eHat hF huniq hus Set.left_mem_uIcc]
    simp only [taylorRem1_def, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul, hcoeff]
    abel
  · rw [taylor_third_order_field hdt ((hsol.contDiffOn_three_xHat hF htf).mono hus),
      hsol.iteratedDerivWithin_one_xHat huniq hus Set.left_mem_uIcc,
      hsol.iteratedDerivWithin_two_xHat huniq hus Set.left_mem_uIcc]
    simp only [taylorRem1_def, liftedState_def, Matrix.mulVec_sub, Matrix.mulVec_smul,
      smul_sub, smul_neg, smul_smul, hcoeff]; abel

/-- Weighted product-norm bound on the lifted 3rd-order Taylor remainder (`\eqref{eq:res-def-c2}`):
$\|(\Phi_v R_v^{(1)}, \Phi_e R_e^{(1)}, \Phi_x R_x^{(1)})\|_{M_V, M_E} \le \frac{1}{6} M_3$. -/
theorem fullNorm_lifted_taylorRem1_le {t_n dt M₃ : ℝ} (htf : 0 ≤ tf) (hdt : 0 ≤ dt) (hM₃ : 0 ≤ M₃)
    (hsub : Set.Icc t_n (t_n + dt) ⊆ Set.Icc 0 tf) (hMV : M_V.PosDef) (hME : M_E.PosDef)
    (hbound : ∀ s ∈ Set.Icc t_n (t_n + dt), fullNorm M_V M_E (iteratedDerivWithin 3
      (fun τ ↦ liftSt (vHat τ, eHat τ, xHat τ)) (Set.Icc 0 tf) s) ≤ M₃) :
    let R₁ := taylorRem1 vHat eHat xHat t_n dt
    fullNorm M_V M_E (Φ_v *ᵥ R₁.1, Φ_e *ᵥ R₁.2.1, Φ_x *ᵥ R₁.2.2) ≤ (1 / 6 : ℝ) * M₃ := by
  dsimp only; rcases eq_or_lt_of_le hdt with rfl | hpos
  · simp only [taylorRem1_zero, Prod.fst_zero, Prod.snd_zero, Matrix.mulVec_zero]
    rw [show (0, 0, 0) = (0 : FullState N_V N_E) from rfl, fullNorm_zero]; positivity
  have huIcc : Set.uIcc t_n (t_n + dt) = Set.Icc t_n (t_n + dt) := Set.uIcc_of_le (by linarith)
  have huniq : UniqueDiffOn ℝ (Set.uIcc t_n (t_n + dt)) := huIcc ▸ uniqueDiffOn_Icc (by linarith)
  have hus : Set.uIcc t_n (t_n + dt) ⊆ Set.Icc 0 tf := huIcc ▸ hsub
  let wLfun := fun τ ↦ liftSt (vHat τ, eHat τ, xHat τ)
  have hwL3 : ContDiffOn ℝ 3 wLfun (Set.uIcc t_n (t_n + dt)) :=
    (hsol.contDiffOn_three_liftedState hF htf).mono hus
  have hlift_eq : (Φ_v *ᵥ (taylorRem1 vHat eHat xHat t_n dt).1,
      Φ_e *ᵥ (taylorRem1 vHat eHat xHat t_n dt).2.1,
      Φ_x *ᵥ (taylorRem1 vHat eHat xHat t_n dt).2.2) =
      (dt ^ 3)⁻¹ • ∫ s in t_n..(t_n + dt), ((t_n + dt - s) ^ 2 / 2) •
        iteratedDerivWithin 3 wLfun (Set.uIcc t_n (t_n + dt)) s := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact mulVec_taylorRem1Field_eq_proj_integral vOS Φ_v (ContinuousLinearMap.fst ℝ _ _) huniq
        ((hsol.contDiffOn_three_vHat hF htf).mono hus) hwL3 fun _ ↦ by simp [wLfun, liftedState_def]
    · exact mulVec_taylorRem1Field_eq_proj_integral eOS Φ_e
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) huniq
        ((hsol.contDiffOn_three_eHat hF htf).mono hus) hwL3 fun _ ↦ by simp [wLfun, liftedState_def]
    · exact mulVec_taylorRem1Field_eq_proj_integral xOS Φ_x
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) huniq
        ((hsol.contDiffOn_three_xHat hF htf).mono hus) hwL3 fun _ ↦ by simp [wLfun, liftedState_def]
  have hint_eq : (∫ s in t_n..(t_n + dt), ((t_n + dt - s) ^ 2 / 2) •
      iteratedDerivWithin 3 wLfun (Set.uIcc t_n (t_n + dt)) s) =
      ∫ s in t_n..(t_n + dt), ((t_n + dt - s) ^ 2 / 2) •
        iteratedDerivWithin 3 wLfun (Set.Icc 0 tf) s := by
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_iff.mpr <|
      MeasureTheory.measure_mono_null (t := ({t_n, t_n + dt} : Set ℝ)) (fun s hs ↦ ?_)
        (Set.Finite.measure_zero (Set.toFinite _) _))
    by_contra hne; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    have ⟨h1, h2, hne_eq⟩ : t_n < s ∧ s ≤ t_n + dt ∧ ¬(((t_n + dt - s) ^ 2 / 2) •
        iteratedDerivWithin 3 wLfun (Set.uIcc t_n (t_n + dt)) s =
        ((t_n + dt - s) ^ 2 / 2) • iteratedDerivWithin 3 wLfun (Set.Icc 0 tf) s) := by
      simpa [Set.uIoc_of_le (by linarith : t_n ≤ t_n + dt)] using hs
    have hu_nhds : Set.uIcc t_n (t_n + dt) ∈ nhds s :=
      huIcc ▸ Icc_mem_nhds h1 (lt_of_le_of_ne h2 hne.2)
    exact hne_eq (by rw [iteratedDerivWithin_congr_set_of_mem_nhds hu_nhds
      (Filter.mem_of_superset hu_nhds hus) 3])
  have htf_pos : 0 < tf := by
    linarith [(hsub ⟨le_rfl, by linarith⟩).1, (hsub ⟨by linarith, le_rfl⟩).2]
  have hint_w_tf : IntervalIntegrable (fun s ↦ ((t_n + dt - s) ^ 2 / 2) •
      iteratedDerivWithin 3 wLfun (Set.Icc 0 tf) s) MeasureTheory.volume t_n (t_n + dt) :=
    ((by fun_prop : ContinuousOn (fun s ↦ (t_n + dt - s) ^ 2 / 2) _).smul
      ((hsol.continuousOn_iteratedDerivWithin_three_liftedState hF htf_pos).mono
        hus)).intervalIntegrable
  rw [hlift_eq, fullNorm_smul, abs_of_nonneg (by positivity), hint_eq]
  have hmul := mul_le_mul_of_nonneg_left
    (fullNorm_integral_le (B := fun s ↦ ((t_n + dt - s) ^ 2 / 2) * M₃) hMV hME
      (by linarith : t_n ≤ t_n + dt) hint_w_tf (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun s hs ↦ by
        rw [fullNorm_smul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hbound s ⟨hs.1.le, hs.2⟩) (by positivity))
    (by positivity : 0 ≤ (dt ^ 3)⁻¹)
  rw [intervalIntegral.integral_mul_const, integral_sq_sub_div_two] at hmul
  exact hmul.trans_eq (by have hdt3 : dt ^ 3 ≠ 0 := pow_ne_zero 3 hpos.ne'; field_simp [hdt3])
end SmoothnessOnIcc
end SmoothnessBootstrapAndTaylor

/-! ### 4. Second Partial Derivatives and 2nd-Order Multivariate Taylor Expansion -/

section MultivariateTaylor

/-- Second partial derivative $\partial_i \partial_j g(x)$ of
$g : \mathbb{R}^N \to \mathbb{R}^m$. -/
noncomputable def secondPartial {N m : ℕ} (g : (Fin N → ℝ) → (Fin m → ℝ))
    (x : Fin N → ℝ) (i j : Fin N) : Fin m → ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single i 1)
/-- Definitional unfolding of `secondPartial`. -/
theorem secondPartial_def {N m : ℕ} (g : (Fin N → ℝ) → (Fin m → ℝ)) (x : Fin N → ℝ) (i j : Fin N) :
    secondPartial g x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single i 1) := by rfl

/-- For `ContDiff ℝ 2 g`, `secondPartial g x i j` equals `iteratedFDeriv ℝ 2 g x ![e_i, e_j]`. -/
theorem secondPartial_eq_iteratedFDeriv_two {N m : ℕ} {g : (Fin N → ℝ) → (Fin m → ℝ)}
    (hg : ContDiff ℝ 2 g) (x : Fin N → ℝ) (i j : Fin N) :
    secondPartial g x i j = iteratedFDeriv ℝ 2 g x ![Pi.single i 1, Pi.single j 1] := by
  have hfd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  let ev : ((Fin N → ℝ) →L[ℝ] (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.apply ℝ (Fin m → ℝ) (Pi.single j 1)
  have heval : HasFDerivAt (fun y ↦ ev (fderiv ℝ g y)) (ev.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    ev.hasFDerivAt.comp x hfd
  rw [secondPartial_def, show (fun y ↦ fderiv ℝ g y (Pi.single j 1)) = fun y ↦ ev (fderiv ℝ g y)
    from rfl, heval.fderiv, iteratedFDeriv_two_apply]; rfl

/-- Schwarz symmetry of mixed second partial derivatives for `C^2` maps. -/
theorem secondPartial_symm {N m : ℕ} {g : (Fin N → ℝ) → (Fin m → ℝ)}
    (hg : ContDiff ℝ 2 g) (x : Fin N → ℝ) (i j : Fin N) :
    secondPartial g x i j = secondPartial g x j i := by
  rw [secondPartial_eq_iteratedFDeriv_two hg, secondPartial_eq_iteratedFDeriv_two hg,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) (Pi.single i 1) (Pi.single j 1)

/-- Continuity of `x ↦ secondPartial g x i j` for `C^2` maps. -/
theorem continuous_secondPartial {N m : ℕ} {g : (Fin N → ℝ) → (Fin m → ℝ)}
    (hg : ContDiff ℝ 2 g) (i j : Fin N) : Continuous (fun x ↦ secondPartial g x i j) := by
  rw [show (fun x ↦ secondPartial g x i j) =
    fun x ↦ iteratedFDeriv ℝ 2 g x ![Pi.single i 1, Pi.single j 1] from
      funext fun x ↦ secondPartial_eq_iteratedFDeriv_two hg x i j]
  exact (hg.continuous_iteratedFDeriv (m := 2) le_rfl).eval_const ![Pi.single i 1, Pi.single j 1]

/-- Second-order multivariate integral Taylor remainder divided by $(\Delta t)^2$ for
$g : \mathbb{R}^N \to \mathbb{R}^m$ between $u$ and $v$. -/
noncomputable def taylorRem4 {N m : ℕ} (g : (Fin N → ℝ) → (Fin m → ℝ))
    (dt : ℝ) (u v : Fin N → ℝ) : Fin m → ℝ :=
  (dt ^ 2)⁻¹ • ∑ i : Fin N, ∑ j : Fin N, ((v - u) i * (v - u) j) •
    ∫ s in (0 : ℝ)..1, (1 - s) • secondPartial g ((1 - s) • u + s • v) i j
/-- Definitional unfolding of `taylorRem4`. -/
theorem taylorRem4_def {N m : ℕ} (g : (Fin N → ℝ) → (Fin m → ℝ)) (dt : ℝ) (u v : Fin N → ℝ) :
    taylorRem4 g dt u v = (dt ^ 2)⁻¹ • ∑ i : Fin N, ∑ j : Fin N, ((v - u) i * (v - u) j) •
      ∫ s in (0 : ℝ)..1, (1 - s) • secondPartial g ((1 - s) • u + s • v) i j := by rfl
/-- At zero timestep `dt = 0`, `taylorRem4` vanishes. -/
@[simp, grind =]
theorem taylorRem4_zero_step {N m : ℕ} (g : (Fin N → ℝ) → (Fin m → ℝ)) (u v : Fin N → ℝ) :
    taylorRem4 g 0 u v = 0 := by simp [taylorRem4_def]

/-- Equivalence between `taylorRem4` and the multi-index form
$\frac{2}{(\Delta t)^2} \sum_{|I|=2} \frac{(v-u)^I}{I!} \int_0^1 (1-s) \partial^I g ds$
written over unordered index pairs $i \le j$ (`\eqref{eq:res-def-f}`). -/
theorem taylorRem4_eq_multiIndex_sum {N m : ℕ} {g : (Fin N → ℝ) → (Fin m → ℝ)}
    (hg : ContDiff ℝ 2 g) (dt : ℝ) (u v : Fin N → ℝ) :
    taylorRem4 g dt u v =
      (2 / dt ^ 2) • ∑ i : Fin N, ∑ j ∈ Finset.Ici i,
        ((v - u) i * (v - u) j / (if i = j then (2 : ℝ) else 1)) •
          ∫ s in (0 : ℝ)..1, (1 - s) • secondPartial g ((1 - s) • u + s • v) i j := by
  let term : Fin N → Fin N → Fin m → ℝ := fun i j ↦ ((v - u) i * (v - u) j) •
    ∫ s in (0 : ℝ)..1, (1 - s) • secondPartial g ((1 - s) • u + s • v) i j
  have hsymm : ∀ i j : Fin N, term i j = term j i := fun i j ↦ by
    simp only [term, mul_comm ((v - u) i)]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by rw [secondPartial_symm hg]
  have hdiag : ∀ i : Fin N, (2 : ℝ) • ∑ j ∈ Finset.Ici i,
      ((if i = j then (2 : ℝ) else 1)⁻¹) • term i j =
      term i i + (2 : ℝ) • ∑ j ∈ Finset.Ioi i, term i j := fun i ↦ by
    rw [show Finset.Ici i = insert i (Finset.Ioi i) by ext j; simp [le_iff_eq_or_lt],
      Finset.sum_insert Finset.notMem_Ioi_self, smul_add, smul_smul]
    simp only [↓reduceIte, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
    congr 1; rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [ne_of_lt (Finset.mem_Ioi.mp hj)]
  have hlt : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, term i j =
      ∑ i : Fin N, ∑ j ∈ Finset.Iio i, term i j := by
    calc _ = ∑ i, ∑ j ∈ Finset.Ioi i, term j i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsymm i j
      _ = ∑ j, ∑ i ∈ Finset.Iio j, term j i := by
          simp_rw [show ∀ i : Fin N, Finset.Ioi i = Finset.univ.filter (i < ·) from
            fun i ↦ by ext j; simp, show ∀ j : Fin N, Finset.Iio j = Finset.univ.filter (· < j) from
            fun j ↦ by ext i; simp, Finset.sum_filter]; exact Finset.sum_comm
  have hfull : ∀ i : Fin N, ∑ j : Fin N, term i j =
      term i i + (∑ j ∈ Finset.Ioi i, term i j) + ∑ j ∈ Finset.Iio i, term i j := fun i ↦ by
    rw [show (Finset.univ : Finset (Fin N)) = insert i (Finset.Ioi i ∪ Finset.Iio i) by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
          Finset.mem_Iio, true_iff]; rcases lt_trichotomy i j with h | h | h <;> simp [h],
      Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
        lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)), add_assoc]
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, term i j = (2 : ℝ) • ∑ i : Fin N, ∑ j ∈ Finset.Ici i,
      ((if i = j then (2 : ℝ) else 1)⁻¹) • term i j := by
    rw [Finset.smul_sum]; simp_rw [hdiag, Finset.sum_add_distrib, ← Finset.smul_sum, hfull,
      Finset.sum_add_distrib]
    rw [show (2 : ℝ) • ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, term i j =
      (∑ i, ∑ j ∈ Finset.Ioi i, term i j) + ∑ i, ∑ j ∈ Finset.Iio i, term i j by
        rw [← hlt, two_smul]]; abel
  change (dt ^ 2)⁻¹ • ∑ i, ∑ j, term i j = _
  rw [hsplit, smul_smul, div_eq_mul_inv, mul_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [term, smul_smul, div_eq_inv_mul]

/-- Exact 2nd-order multivariate Taylor formula with integral remainder for any `C^2` map
$g : \mathbb{R}^N \to \mathbb{R}^m$. -/
theorem taylor_second_order_expansion {N m : ℕ} {g : (Fin N → ℝ) → (Fin m → ℝ)}
    (hg : ContDiff ℝ 2 g) (u v : Fin N → ℝ) :
    g v = g u + fderiv ℝ g u (v - u) +
      ∑ i : Fin N, ∑ j : Fin N, ((v - u) i * (v - u) j) •
        ∫ s in (0 : ℝ)..1, (1 - s) • secondPartial g ((1 - s) • u + s • v) i j := by
  have hmap := map_add_eq_sum_add_integral_iteratedFDeriv (f := g) (x := u) (y := v - u) (n := 1)
    (fun t _ ↦ hg.contDiffAt)
  rw [add_sub_cancel] at hmap
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, pow_one] at hmap
  rw [hmap]; congr 1
  have hexpand : ∀ s : ℝ, iteratedFDeriv ℝ 2 g (u + s • (v - u)) (fun _ ↦ v - u) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((v - u) i * (v - u) j) • secondPartial g ((1 - s) • u + s • v) i j := fun s ↦ by
    rw [show u + s • (v - u) = (1 - s) • u + s • v by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring,
      iteratedFDeriv_two_apply]
    have hΔ : v - u = ∑ i : Fin N, (v - u) i • Pi.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    let B := fderiv ℝ (fderiv ℝ g) ((1 - s) • u + s • v)
    have hB1 : B (∑ i, (v - u) i • Pi.single i 1) = ∑ i, (v - u) i • B (Pi.single i 1) := by
      rw [map_sum]; simp [map_smul]
    calc B (v - u) (v - u)
        = (B (∑ i, (v - u) i • Pi.single i 1)) (∑ j, (v - u) j • Pi.single j 1) := by rw [← hΔ]
      _ = ∑ i, (v - u) i • (B (Pi.single i 1) (∑ j, (v - u) j • Pi.single j 1)) := by
            rw [hB1, FunLike.coe_sum, Finset.sum_apply]; rfl
      _ = ∑ i, ∑ j, ((v - u) i * (v - u) j) • B (Pi.single i 1) (Pi.single j 1) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [map_sum, map_smul, Finset.smul_sum, smul_smul]
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [secondPartial_eq_iteratedFDeriv_two hg, iteratedFDeriv_two_apply]; rfl
  simp_rw [hexpand, Finset.smul_sum]
  have hint : ∀ i j : Fin N, IntervalIntegrable (fun s : ℝ ↦ (1 - s) • (((v - u) i * (v - u) j) •
      secondPartial g ((1 - s) • u + s • v) i j)) MeasureTheory.volume 0 1 := fun i j ↦
    Continuous.intervalIntegrable (by
      have := (continuous_secondPartial hg i j).comp
        (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) • u + s • v); fun_prop) 0 1
  rw [intervalIntegral.integral_finsetSum (f := fun i s ↦ ∑ j : Fin N, (1 - s) •
      (((v - u) i * (v - u) j) • secondPartial g ((1 - s) • u + s • v) i j)) fun i _ ↦ by
      convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j; ext s; simp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (f := fun j s ↦ (1 - s) • (((v - u) i * (v - u) j) •
      secondPartial g ((1 - s) • u + s • v) i j)) fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show (fun s : ℝ ↦ (1 - s) • (((v - u) i * (v - u) j) •
        secondPartial g ((1 - s) • u + s • v) i j)) = fun s : ℝ ↦ ((v - u) i * (v - u) j) •
        ((1 - s) • secondPartial g ((1 - s) • u + s • v) i j) from funext fun s ↦ smul_comm ..,
      intervalIntegral.integral_smul]

/-- Euclidean norm bound on `taylorRem4` in terms of `M₂` and `‖v - u‖₂²`. -/
theorem qNorm_one_taylorRem4_le {N m : ℕ} {g : (Fin N → ℝ) → (Fin m → ℝ)}
    (hg : ContDiff ℝ 2 g) (dt : ℝ) (u v : Fin N → ℝ) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbound : ∀ i j : Fin N, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ)
        (secondPartial g ((1 - s) • u + s • v) i j) ≤ M₂) :
    Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ) (taylorRem4 g dt u v) ≤
      (1 / 2 : ℝ) * (N : ℝ) * M₂ * (dt ^ 2)⁻¹ *
        Matrix.qNorm (1 : Matrix (Fin N) (Fin N) ℝ) (v - u) ^ 2 := by
  rw [taylorRem4_def, Matrix.qNorm_smul, abs_of_nonneg (by positivity)]
  have hsum_tri : ∀ f : Fin N → Fin m → ℝ, Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ) (∑ i, f i) ≤
      ∑ i, Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ) (f i) := fun f ↦ by
    rw [qNorm_one_eq_norm_toLp, ← toEuclideanCLM_apply, map_sum]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
      rw [toEuclideanCLM_apply, ← qNorm_one_eq_norm_toLp])
  have hint1 : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1), intervalIntegral.integral_const,
      integral_id]; norm_num
  have hterm : ∀ i j : Fin N, Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ) (((v - u) i * (v - u) j) •
      ∫ s in (0 : ℝ)..1, (1 - s) • secondPartial g ((1 - s) • u + s • v) i j) ≤
      |(v - u) i| * |(v - u) j| * ((1 / 2 : ℝ) * M₂) := fun i j ↦ by
    rw [Matrix.qNorm_smul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s) •
        secondPartial g ((1 - s) • u + s • v) i j) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by
        have := (continuous_secondPartial hg i j).comp
          (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) • u + s • v); fun_prop) 0 1
    have hle := qNorm_one_integral_le (B := fun s : ℝ ↦ (1 - s) * M₂) zero_le_one hint
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ by
        rw [Matrix.qNorm_smul, abs_of_nonneg (by linarith [hs.2])]
        exact mul_le_mul_of_nonneg_left (hbound i j s ⟨hs.1.le, hs.2⟩) (by linarith [hs.2])
    rwa [intervalIntegral.integral_mul_const, hint1] at hle
  have h1 : Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ) (∑ i, ∑ j, ((v - u) i * (v - u) j) •
      ∫ s in (0 : ℝ)..1, (1 - s) • secondPartial g ((1 - s) • u + s • v) i j) ≤
      (1 / 2 : ℝ) * M₂ * (∑ i : Fin N, |(v - u) i|) ^ 2 :=
    (hsum_tri _).trans <| (Finset.sum_le_sum fun i _ ↦ (hsum_tri _).trans
      (Finset.sum_le_sum fun j _ ↦ hterm i j)).trans_eq <| by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs : (∑ i : Fin N, |(v - u) i|) ^ 2 ≤
      (N : ℝ) * Matrix.qNorm (1 : Matrix (Fin N) (Fin N) ℝ) (v - u) ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun i ↦ |(v - u) i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsq
    rw [Matrix.qNorm_sq (Matrix.PosDef.one (n := Fin N) (R := ℝ)).posSemidef,
      Matrix.qNormSq_one, dotProduct]; simpa only [sq] using hsq
  exact (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left hcs (by positivity))) (by positivity)).trans_eq (by ring)

/-- Half-step Euclidean norm bound on `taylorRem4` with exact factor `1 / 8` when
$v - u = (\Delta t / 2) d$. -/
theorem qNorm_one_taylorRem4_le_of_sub_eq {N m : ℕ} {g : (Fin N → ℝ) → (Fin m → ℝ)}
    (hg : ContDiff ℝ 2 g) (dt : ℝ) {u v d : Fin N → ℝ} (hsub : v - u = (dt / 2) • d)
    {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbound : ∀ i j : Fin N, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ)
        (secondPartial g ((1 - s) • u + s • v) i j) ≤ M₂) :
    Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ) (taylorRem4 g dt u v) ≤
      (1 / 8 : ℝ) * (N : ℝ) * M₂ * Matrix.qNorm (1 : Matrix (Fin N) (Fin N) ℝ) d ^ 2 := by
  by_cases hdt : dt = 0
  · subst hdt; rw [taylorRem4_zero_step, Matrix.qNorm_zero]; positivity
  have hle := qNorm_one_taylorRem4_le hg dt u v hM₂ hbound
  rw [hsub, Matrix.qNorm_smul, mul_pow, sq_abs] at hle
  exact hle.trans_eq (by have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt; field_simp [hdt2]; ring)

section ForceFlatTaylor
variable {N_V N_E : ℕ}
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)

/-- Flattened momentum force vector $\mathsf{F}^{\mathfrak{1}}$ on $\mathbb{R}^{2 N_V + N_E}$. -/
noncomputable def forceOneFlat (u : Fin (2 * N_V + N_E) → ℝ) : Fin N_V → ℝ :=
  let w := (stateFlattenEquiv N_V N_E).symm u; forceOne F w.1 w.2.1 w.2.2
/-- Definitional unfolding of `forceOneFlat`. -/
theorem forceOneFlat_def (u : Fin (2 * N_V + N_E) → ℝ) : forceOneFlat F u =
    let w := (stateFlattenEquiv N_V N_E).symm u; forceOne F w.1 w.2.1 w.2.2 := by rfl
/-- Flattened energy force vector $\mathsf{F}^{tv}$ on $\mathbb{R}^{2 N_V + N_E}$. -/
noncomputable def forceTvFlat (u : Fin (2 * N_V + N_E) → ℝ) : Fin N_E → ℝ :=
  let w := (stateFlattenEquiv N_V N_E).symm u; forceTv F w.1 w.2.1 w.2.2
/-- Definitional unfolding of `forceTvFlat`. -/
theorem forceTvFlat_def (u : Fin (2 * N_V + N_E) → ℝ) : forceTvFlat F u =
    let w := (stateFlattenEquiv N_V N_E).symm u; forceTv F w.1 w.2.1 w.2.2 := by rfl

/-- Smoothness of `forceOneFlat F` inherited from `ContDiff ℝ n` of `F`. -/
theorem contDiff_forceOneFlat {n : WithTop ℕ∞} {F}
    (hF : ContDiff ℝ n (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    ContDiff ℝ n (forceOneFlat F) :=
  (contDiff_forceOne hF).comp (stateFlattenCLE N_V N_E).symm.contDiff
/-- Smoothness of `forceTvFlat F` inherited from `ContDiff ℝ n` of `F`. -/
theorem contDiff_forceTvFlat {n : WithTop ℕ∞} {F}
    (hF : ContDiff ℝ n (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    ContDiff ℝ n (forceTvFlat F) :=
  (contDiff_forceTv hF).comp (stateFlattenCLE N_V N_E).symm.contDiff

/-- Second-order Taylor remainder $R_{\mathsf{F}^{\mathfrak{1}}}^{(4)}$ (`\eqref{eq:res-def-f}`). -/
noncomputable def taylorRem4ForceOne (dt : ℝ) (w₀ w₁ : FullState N_V N_E) : Fin N_V → ℝ :=
  taylorRem4 (forceOneFlat F) dt (stateFlattenEquiv N_V N_E w₀) (stateFlattenEquiv N_V N_E w₁)
/-- Definitional unfolding of `taylorRem4ForceOne`. -/
theorem taylorRem4ForceOne_def (dt : ℝ) (w₀ w₁ : FullState N_V N_E) :
    taylorRem4ForceOne F dt w₀ w₁ = taylorRem4 (forceOneFlat F) dt
      (stateFlattenEquiv N_V N_E w₀) (stateFlattenEquiv N_V N_E w₁) := by rfl
/-- Second-order Taylor remainder $R_{\mathsf{F}^{tv}}^{(4)}$ (`\eqref{eq:res-def-f}`). -/
noncomputable def taylorRem4ForceTv (dt : ℝ) (w₀ w₁ : FullState N_V N_E) : Fin N_E → ℝ :=
  taylorRem4 (forceTvFlat F) dt (stateFlattenEquiv N_V N_E w₀) (stateFlattenEquiv N_V N_E w₁)
/-- Definitional unfolding of `taylorRem4ForceTv`. -/
theorem taylorRem4ForceTv_def (dt : ℝ) (w₀ w₁ : FullState N_V N_E) :
    taylorRem4ForceTv F dt w₀ w₁ = taylorRem4 (forceTvFlat F) dt
      (stateFlattenEquiv N_V N_E w₀) (stateFlattenEquiv N_V N_E w₁) := by rfl

private theorem state_taylor_expansion {m : ℕ} {g : FullState N_V N_E → Fin m → ℝ}
    (hg : ContDiff ℝ 2 g) {dt : ℝ} (hdt : dt ≠ 0) (w₀ w₁ : FullState N_V N_E) :
    g w₁ = g w₀ + fderiv ℝ g w₀ (w₁ - w₀) +
      dt ^ 2 • taylorRem4 (fun u ↦ g ((stateFlattenEquiv N_V N_E).symm u)) dt
        (stateFlattenEquiv N_V N_E w₀) (stateFlattenEquiv N_V N_E w₁) := by
  let gf : (Fin (2 * N_V + N_E) → ℝ) → Fin m → ℝ := fun u ↦ g ((stateFlattenEquiv N_V N_E).symm u)
  have hgf : ContDiff ℝ 2 gf := hg.comp (stateFlattenCLE N_V N_E).symm.contDiff
  have hexp := taylor_second_order_expansion hgf
    (stateFlattenEquiv N_V N_E w₀) (stateFlattenEquiv N_V N_E w₁)
  have hf' : HasFDerivAt g (fderiv ℝ g w₀)
      ((stateFlattenCLE N_V N_E).symm (stateFlattenEquiv N_V N_E w₀)) := by
    rw [show (stateFlattenCLE N_V N_E).symm (stateFlattenEquiv N_V N_E w₀) = w₀ from
      (stateFlattenEquiv N_V N_E).symm_apply_apply w₀]
    exact (hg.differentiable (by simp) w₀).hasFDerivAt
  have hcomp : HasFDerivAt gf
      ((fderiv ℝ g w₀).comp (stateFlattenCLE N_V N_E).symm.toContinuousLinearMap)
      (stateFlattenEquiv N_V N_E w₀) :=
    hf'.comp (stateFlattenEquiv N_V N_E w₀) (stateFlattenCLE N_V N_E).symm.hasFDerivAt
  have hfd : fderiv ℝ gf (stateFlattenEquiv N_V N_E w₀)
      (stateFlattenEquiv N_V N_E w₁ - stateFlattenEquiv N_V N_E w₀) = fderiv ℝ g w₀ (w₁ - w₀) := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ← map_sub]
    exact congrArg (fderiv ℝ g w₀) ((stateFlattenEquiv N_V N_E).symm_apply_apply (w₁ - w₀))
  rw [show gf (stateFlattenEquiv N_V N_E w₁) = g w₁ from
      congrArg g ((stateFlattenEquiv N_V N_E).symm_apply_apply w₁),
    show gf (stateFlattenEquiv N_V N_E w₀) = g w₀ from
      congrArg g ((stateFlattenEquiv N_V N_E).symm_apply_apply w₀)] at hexp
  rw [hexp, hfd, taylorRem4_def, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hdt), one_smul]

/-- Second-order Taylor expansion of `forceOne F` (`\eqref{eq:taylor-RHS-1}`). -/
theorem forceOne_taylor_expansion {F}
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    {dt : ℝ} (hdt : dt ≠ 0) (w₀ w₁ : FullState N_V N_E) :
    forceOne F w₁.1 w₁.2.1 w₁.2.2 = forceOne F w₀.1 w₀.2.1 w₀.2.2 + forceOneFDeriv F w₀ (w₁ - w₀) +
      dt ^ 2 • taylorRem4ForceOne F dt w₀ w₁ :=
  state_taylor_expansion (contDiff_forceOne hF) hdt w₀ w₁
/-- Second-order Taylor expansion of `forceTv F` (`\eqref{eq:taylor-RHS-1}`). -/
theorem forceTv_taylor_expansion {F}
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    {dt : ℝ} (hdt : dt ≠ 0) (w₀ w₁ : FullState N_V N_E) :
    forceTv F w₁.1 w₁.2.1 w₁.2.2 = forceTv F w₀.1 w₀.2.1 w₀.2.2 + forceTvFDeriv F w₀ (w₁ - w₀) +
      dt ^ 2 • taylorRem4ForceTv F dt w₀ w₁ :=
  state_taylor_expansion (contDiff_forceTv hF) hdt w₀ w₁
end ForceFlatTaylor
end MultivariateTaylor

/-! ### 5. RK2-Average Stage Rewritings, Remainder Bounds, and Error Decomposition -/

section RK2StageAndErrorDecomposition
variable {N_V N_E n_v n_e n_x : ℕ}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
  (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)

local notation:max "redOpV " y:arg => (galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ y))
local notation:max "redOpE " y:arg => (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ y))
local notation:max "liftSt " w:arg => liftedState vOS eOS xOS Φ_v Φ_e Φ_x w
local notation:max "rkStage1 " F:arg dt:arg w:arg =>
  romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt w
local notation:max "liftForce " F:arg w:arg => liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w

/-- First RK2 stage energy corrector $R_e^{(2)}$ (`\eqref{eq:res-def-d}`). -/
noncomputable def rk2Stage1CorrE (wL : FullState N_V N_E) : Fin n_e → ℝ :=
  -(1 / 4 : ℝ) • redOpE
    ((F wL.1 wL.2.1 wL.2.2)ᵀ *ᵥ (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2)))
/-- Definitional unfolding of `rk2Stage1CorrE`. -/
theorem rk2Stage1CorrE_def (wL : FullState N_V N_E) : rk2Stage1CorrE M_V M_E F Φ_v Φ_e P₁ P₂ wL =
    -(1 / 4 : ℝ) • redOpE
      ((F wL.1 wL.2.1 wL.2.2)ᵀ *ᵥ (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2))) := by rfl

/-- First RK2 stage position corrector $R_x^{(2)}$ (`\eqref{eq:res-def-d}`). -/
noncomputable def rk2Stage1CorrX (wL : FullState N_V N_E) : Fin n_x → ℝ :=
  -(1 / 4 : ℝ) • (Φ_xᵀ *ᵥ (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2)))
/-- Definitional unfolding of `rk2Stage1CorrX`. -/
theorem rk2Stage1CorrX_def (wL : FullState N_V N_E) : rk2Stage1CorrX M_V F Φ_v Φ_x P₁ wL =
    -(1 / 4 : ℝ) • (Φ_xᵀ *ᵥ (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2))) := by rfl

/-- Lifted first RK2 stage corrector $R_w^{(2)} = (0, \Phi_e R_e^{(2)}, \Phi_x R_x^{(2)})$. -/
noncomputable def rk2Stage1CorrLifted (wL : FullState N_V N_E) : FullState N_V N_E :=
  (0, Φ_e *ᵥ rk2Stage1CorrE M_V M_E F Φ_v Φ_e P₁ P₂ wL,
    Φ_x *ᵥ rk2Stage1CorrX M_V F Φ_v Φ_x P₁ wL)
/-- Definitional unfolding of `rk2Stage1CorrLifted`. -/
theorem rk2Stage1CorrLifted_def (wL : FullState N_V N_E) :
    rk2Stage1CorrLifted M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL =
      (0, Φ_e *ᵥ rk2Stage1CorrE M_V M_E F Φ_v Φ_e P₁ P₂ wL,
        Φ_x *ᵥ rk2Stage1CorrX M_V F Φ_v Φ_x P₁ wL) := by rfl

local notation:max "corr1L " F:arg w:arg => rk2Stage1CorrLifted M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w

/-- First RK2-average stage rewriting (`\eqref{eq:RK2-avg-rom-hr-rewrite-1}`). -/
theorem romRK2AvgStage1_rewrite (dt : ℝ) (wHat : RedState n_v n_e n_x) :
    let wL := liftSt wHat
    let wHatH := rkStage1 F dt wHat
    wHatH.1 = wHat.1 - (dt / 2) • redOpV (forceOne F wL.1 wL.2.1 wL.2.2) ∧
    wHatH.2.1 = wHat.2.1 + (dt / 2) • redOpE (forceTv F wL.1 wL.2.1 wL.2.2) +
        dt ^ 2 • rk2Stage1CorrE M_V M_E F Φ_v Φ_e P₁ P₂ wL ∧
    wHatH.2.2 = wHat.2.2 + (dt / 2) • (Φ_xᵀ *ᵥ wL.1) +
        dt ^ 2 • rk2Stage1CorrX M_V F Φ_v Φ_x P₁ wL := by
  dsimp only
  have hv1 := lifted_romRK2AvgStage1_velocity M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat
  rw [romRK2AvgStage1_def, liftedState_def] at hv1; dsimp only at hv1
  have hcoeff : dt / 2 * (dt / 2) = dt ^ 2 * (1 / 4) := by ring
  refine ⟨by rw [romRK2AvgStage1_def, liftedState_def], ?_, ?_⟩
  · conv_lhs => rw [romRK2AvgStage1_def]
    dsimp only; rw [hv1]; simp only [rk2Stage1CorrE_def, liftedState_def, forceTv_def,
      Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_neg, neg_smul, smul_smul, hcoeff]; abel
  · conv_lhs => rw [romRK2AvgStage1_def]
    dsimp only; rw [hv1]; simp only [rk2Stage1CorrX_def, liftedState_def, Matrix.mulVec_sub,
      Matrix.mulVec_smul, smul_sub, smul_neg, neg_smul, smul_smul, hcoeff]; abel

/-- Lifted first RK2-average stage rewriting (`\eqref{eq:RK2-avg-rom-hr-rewrite-1b}`):
$\tilde{w}_{n+1/2} = \tilde{w}_n + \frac{\Delta t}{2} \tilde{\mathsf{F}}(\tilde{w}_n) +
(\Delta t)^2 R_w^{(2)}$. -/
theorem lifted_romRK2AvgStage1_rewrite (dt : ℝ) (wHat : RedState n_v n_e n_x) :
    let wL := liftSt wHat
    liftSt (rkStage1 F dt wHat) = wL + (dt / 2) • liftForce F wL + dt ^ 2 • corr1L F wL := by
  dsimp only
  obtain ⟨hv, he, hx⟩ :=
    romRK2AvgStage1_rewrite M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [liftedState_def, liftedField_def, liftedROMForce_def, rk2Stage1CorrLifted_def,
      Prod.fst_add, Prod.smul_fst, hv, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_neg, smul_zero,
      add_zero]; abel
  · simp only [liftedState_def, liftedField_def, liftedROMForce_def, rk2Stage1CorrLifted_def,
      Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, he, Matrix.mulVec_add,
      Matrix.mulVec_smul]; abel
  · simp only [liftedState_def, liftedField_def, liftedROMForce_def, rk2Stage1CorrLifted_def,
      Prod.snd_add, Prod.smul_snd, hx, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel

/-- Factored increment form of the lifted first RK2 stage:
$\tilde{w}_{n+1/2} - \tilde{w}_n = \frac{\Delta t}{2}(\tilde{\mathsf{F}}(\tilde{w}_n) +
2 \Delta t R_w^{(2)})$. -/
theorem lifted_romRK2AvgStage1_sub_eq (dt : ℝ) (wHat : RedState n_v n_e n_x) :
    let wL := liftSt wHat
    liftSt (rkStage1 F dt wHat) - wL = (dt / 2) • (liftForce F wL + (2 * dt) • corr1L F wL) := by
  dsimp only
  rw [lifted_romRK2AvgStage1_rewrite, add_assoc, add_sub_cancel_left, smul_add, smul_smul,
    show dt / 2 * (2 * dt) = dt ^ 2 by ring]

private theorem qNorm_one_taylorRem4_rk2 {m : ℕ} {g : (Fin (2 * N_V + N_E) → ℝ) → Fin m → ℝ}
    {F} (hg : ContDiff ℝ 2 g) (dt : ℝ) (wHat : RedState n_v n_e n_x) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbound : let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
      ∀ i j : Fin (2 * N_V + N_E), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ) (secondPartial g
          ((1 - s) • stateFlattenEquiv N_V N_E wL + s • stateFlattenEquiv N_V N_E wLH) i j) ≤ M₂) :
    let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
    Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ)
        (taylorRem4 g dt (stateFlattenEquiv N_V N_E wL) (stateFlattenEquiv N_V N_E wLH)) ≤
      (1 / 8 : ℝ) * ((2 * N_V + N_E : ℕ) : ℝ) * M₂ *
        fullNorm 1 1 (liftForce F wL + (2 * dt) • corr1L F wL) ^ 2 := by
  dsimp only; set wL := liftSt wHat; set wLH := liftSt (rkStage1 F dt wHat)
  set d := liftForce F wL + (2 * dt) • corr1L F wL
  have hsub : stateFlattenEquiv N_V N_E wLH - stateFlattenEquiv N_V N_E wL =
      (dt / 2) • stateFlattenEquiv N_V N_E d := by
    rw [← map_sub, ← map_smul,
      lifted_romRK2AvgStage1_sub_eq M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat]
  rw [← qNorm_one_stateFlattenEquiv d]
  exact qNorm_one_taylorRem4_le_of_sub_eq hg dt hsub hM₂ hbound

/-- Exact $\frac{1}{8} N M^{(2)}_{\mathsf{F}^{\mathfrak{1}}}$ bound on
$R_{\mathsf{F}^{\mathfrak{1}}}^{(4)}$ along the RK2-average half-step (`\eqref{eq:res-def-f2}`). -/
theorem qNorm_one_taylorRem4ForceOne_le {F} (dt : ℝ) (wHat : RedState n_v n_e n_x)
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbound : let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
      ∀ i j : Fin (2 * N_V + N_E), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ) (secondPartial (forceOneFlat F)
          ((1 - s) • stateFlattenEquiv N_V N_E wL + s • stateFlattenEquiv N_V N_E wLH) i j) ≤ M₂) :
    let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
    Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ) (taylorRem4ForceOne F dt wL wLH) ≤
      (1 / 8 : ℝ) * ((2 * N_V + N_E : ℕ) : ℝ) * M₂ *
        fullNorm 1 1 (liftForce F wL + (2 * dt) • corr1L F wL) ^ 2 :=
  qNorm_one_taylorRem4_rk2 M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
    (contDiff_forceOneFlat hF) dt wHat hM₂ hbound

/-- Exact $\frac{1}{8} N M^{(2)}_{\mathsf{F}^{tv}}$ bound on
$R_{\mathsf{F}^{tv}}^{(4)}$ along the RK2-average half-step (`\eqref{eq:res-def-f2}`). -/
theorem qNorm_one_taylorRem4ForceTv_le {F} (dt : ℝ) (wHat : RedState n_v n_e n_x)
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbound : let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
      ∀ i j : Fin (2 * N_V + N_E), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Matrix.qNorm (1 : Matrix (Fin N_E) (Fin N_E) ℝ) (secondPartial (forceTvFlat F)
          ((1 - s) • stateFlattenEquiv N_V N_E wL + s • stateFlattenEquiv N_V N_E wLH) i j) ≤ M₂) :
    let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
    Matrix.qNorm (1 : Matrix (Fin N_E) (Fin N_E) ℝ) (taylorRem4ForceTv F dt wL wLH) ≤
      (1 / 8 : ℝ) * ((2 * N_V + N_E : ℕ) : ℝ) * M₂ *
        fullNorm 1 1 (liftForce F wL + (2 * dt) • corr1L F wL) ^ 2 :=
  qNorm_one_taylorRem4_rk2 M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
    (contDiff_forceTvFlat hF) dt wHat hM₂ hbound

/-- Second RK2 stage energy corrector $R_e^{(3)}$ (`\eqref{eq:res-def-e}`). -/
noncomputable def rk2Stage2CorrE (dt : ℝ) (wHat : RedState n_v n_e n_x) : Fin n_e → ℝ :=
  let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
  (1 / (2 * dt)) • redOpE ((F wLH.1 wLH.2.1 wLH.2.2)ᵀ *ᵥ
    (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2 - forceOne F wLH.1 wLH.2.1 wLH.2.2)))
/-- Definitional unfolding of `rk2Stage2CorrE`. -/
theorem rk2Stage2CorrE_def (dt : ℝ) (wHat : RedState n_v n_e n_x) :
    rk2Stage2CorrE M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat =
      let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
      (1 / (2 * dt)) • redOpE ((F wLH.1 wLH.2.1 wLH.2.2)ᵀ *ᵥ
        (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2 - forceOne F wLH.1 wLH.2.1 wLH.2.2))) :=
  by rfl

/-- Second RK2 stage position corrector $R_x^{(3)}$ (`\eqref{eq:res-def-e}`). -/
noncomputable def rk2Stage2CorrX (dt : ℝ) (wHat : RedState n_v n_e n_x) : Fin n_x → ℝ :=
  let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
  (1 / (2 * dt)) •
    (Φ_xᵀ *ᵥ (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2 - forceOne F wLH.1 wLH.2.1 wLH.2.2)))
/-- Definitional unfolding of `rk2Stage2CorrX`. -/
theorem rk2Stage2CorrX_def (dt : ℝ) (wHat : RedState n_v n_e n_x) :
    rk2Stage2CorrX M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat =
      let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
      (1 / (2 * dt)) • (Φ_xᵀ *ᵥ (Φ_v *ᵥ redOpV
        (forceOne F wL.1 wL.2.1 wL.2.2 - forceOne F wLH.1 wLH.2.1 wLH.2.2))) := by rfl

/-- Second RK2-average stage rewriting (`\eqref{eq:RK2-avg-rom-hr-rewrite-2}`). -/
theorem romRK2AvgStep_rewrite (dt : ℝ) (wHat : RedState n_v n_e n_x) :
    let wLH := liftSt (rkStage1 F dt wHat)
    let wHatN := romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat
    wHatN.1 = wHat.1 - dt • redOpV (forceOne F wLH.1 wLH.2.1 wLH.2.2) ∧
    wHatN.2.1 = wHat.2.1 + dt • redOpE (forceTv F wLH.1 wLH.2.1 wLH.2.2) +
        dt ^ 3 • rk2Stage2CorrE M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat ∧
    wHatN.2.2 = wHat.2.2 + dt • (Φ_xᵀ *ᵥ wLH.1) +
        dt ^ 3 • rk2Stage2CorrX M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat := by
  dsimp only; by_cases hdt : dt = 0
  · subst hdt; simp
  have havg :=
    lifted_romRK2Avg_avgVelocity_eq_half_add M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat
  rw [romRK2AvgStep_def, liftedState_def] at havg; dsimp only at havg
  have hcoeff : dt * (dt / 2) = dt ^ 3 * (1 / (2 * dt)) := by field_simp [hdt]
  refine ⟨by rw [romRK2AvgStep_def, liftedState_def], ?_, ?_⟩
  · conv_lhs => rw [romRK2AvgStep_def]
    dsimp only; rw [havg]; simp only [rk2Stage2CorrE_def, liftedState_def, forceTv_def,
      Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul, hcoeff]; abel
  · conv_lhs => rw [romRK2AvgStep_def]
    dsimp only; rw [havg]; simp only [rk2Stage2CorrX_def, liftedState_def, Matrix.mulVec_add,
      Matrix.mulVec_smul, smul_add, smul_smul, hcoeff]; abel

/-- Taylor-expanded second RK2-average stage rewriting (`\eqref{eq:RK2-avg-rom-hr-rewrite-2b}`). -/
theorem romRK2AvgStep_taylor_rewrite {F} (dt : ℝ) (wHat : RedState n_v n_e n_x)
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
    let wHatN := romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat
    wHatN.1 = wHat.1 - dt • redOpV (forceOne F wL.1 wL.2.1 wL.2.2 +
        forceOneFDeriv F wL ((dt / 2) • liftForce F wL + dt ^ 2 • corr1L F wL) +
        dt ^ 2 • taylorRem4ForceOne F dt wL wLH) ∧
    wHatN.2.1 = wHat.2.1 + dt • redOpE (forceTv F wL.1 wL.2.1 wL.2.2 +
        forceTvFDeriv F wL ((dt / 2) • liftForce F wL + dt ^ 2 • corr1L F wL) +
        dt ^ 2 • taylorRem4ForceTv F dt wL wLH) +
        dt ^ 3 • rk2Stage2CorrE M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat ∧
    wHatN.2.2 = wHat.2.2 + dt • (Φ_xᵀ *ᵥ (wL.1 - (dt / 2) •
        (Φ_v *ᵥ redOpV (forceOne F wL.1 wL.2.1 wL.2.2)))) +
        dt ^ 3 • rk2Stage2CorrX M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat := by
  dsimp only; by_cases hdt : dt = 0
  · subst hdt; simp
  set wL := liftSt wHat; set wLH := liftSt (rkStage1 F dt wHat)
  obtain ⟨hv, he, hx⟩ :=
    romRK2AvgStep_rewrite M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat
  have hsub : wLH - wL = (dt / 2) • liftForce F wL + dt ^ 2 • corr1L F wL := by
    dsimp only [wLH, wL]; rw [lifted_romRK2AvgStage1_rewrite, add_assoc, add_sub_cancel_left]
  refine ⟨by rw [hv, forceOne_taylor_expansion hF hdt wL wLH, hsub],
    by rw [he, forceTv_taylor_expansion hF hdt wL wLH, hsub], ?_⟩
  rw [hx, liftedState_def]
  simpa only [wL, liftedState_def] using congrArg
    (fun u ↦ wHat.2.2 + dt • (Φ_xᵀ *ᵥ u) +
      dt ^ 3 • rk2Stage2CorrX M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat)
    (lifted_romRK2AvgStage1_velocity M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat)

/-- Taylor-expanded expressions for the second RK2 correctors $R_e^{(3)}, R_x^{(3)}$
(`\eqref{eq:res-def-e2}`). -/
theorem rk2Stage2Corr_taylor_rewrite {F} {dt : ℝ} (hdt : dt ≠ 0) (wHat : RedState n_v n_e n_x)
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2)) :
    let wL := liftSt wHat; let wLH := liftSt (rkStage1 F dt wHat)
    let rhs := forceOneFDeriv F wL (liftForce F wL) +
      (2 * dt) • (forceOneFDeriv F wL (corr1L F wL) + taylorRem4ForceOne F dt wL wLH)
    rk2Stage2CorrE M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat =
      -(1 / 4 : ℝ) • redOpE ((F wLH.1 wLH.2.1 wLH.2.2)ᵀ *ᵥ (Φ_v *ᵥ redOpV rhs)) ∧
    rk2Stage2CorrX M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat =
      -(1 / 4 : ℝ) • (Φ_xᵀ *ᵥ (Φ_v *ᵥ redOpV rhs)) := by
  dsimp only; set wL := liftSt wHat; set wLH := liftSt (rkStage1 F dt wHat)
  have hdiff : forceOne F wL.1 wL.2.1 wL.2.2 - forceOne F wLH.1 wLH.2.1 wLH.2.2 =
      -((dt / 2) • (forceOneFDeriv F wL (liftForce F wL) +
        (2 * dt) • (forceOneFDeriv F wL (corr1L F wL) + taylorRem4ForceOne F dt wL wLH))) := by
    rw [forceOne_taylor_expansion hF hdt wL wLH,
      lifted_romRK2AvgStage1_sub_eq M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat]
    simp only [map_smul, map_add, smul_add, smul_smul, show dt / 2 * (2 * dt) = dt ^ 2 by ring]
    abel
  have hsc : (1 / (2 * dt)) * (dt / 2) = 1 / 4 := by field_simp [hdt]; ring
  refine ⟨?_, ?_⟩
  · rw [rk2Stage2CorrE_def]; dsimp only; rw [hdiff]
    simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg, neg_smul, smul_smul, hsc]; rfl
  · rw [rk2Stage2CorrX_def]; dsimp only; rw [hdiff]
    simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg, neg_smul, smul_smul, hsc]

/-! ### 6. One-Step Error Decomposition Identity -/

/-- First-order RK2-average error coefficient $a^{(1)}$ in `\eqref{eq:derror-2}`. -/
noncomputable def rkErrorCoeff1 (wCont wDisc : FullState N_V N_E) : FullState N_V N_E :=
  (-(Φ_v *ᵥ redOpV
      (forceOne F wCont.1 wCont.2.1 wCont.2.2 - forceOne F wDisc.1 wDisc.2.1 wDisc.2.2)),
    Φ_e *ᵥ redOpE (forceTv F wCont.1 wCont.2.1 wCont.2.2 - forceTv F wDisc.1 wDisc.2.1 wDisc.2.2),
    (Φ_x * Φ_xᵀ) *ᵥ (wCont.1 - wDisc.1))
/-- Definitional unfolding of `rkErrorCoeff1`. -/
theorem rkErrorCoeff1_def (wCont wDisc : FullState N_V N_E) :
    rkErrorCoeff1 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc =
      (-(Φ_v *ᵥ redOpV (forceOne F wCont.1 wCont.2.1 wCont.2.2 -
          forceOne F wDisc.1 wDisc.2.1 wDisc.2.2)),
        Φ_e *ᵥ redOpE (forceTv F wCont.1 wCont.2.1 wCont.2.2 -
          forceTv F wDisc.1 wDisc.2.1 wDisc.2.2),
        (Φ_x * Φ_xᵀ) *ᵥ (wCont.1 - wDisc.1)) := by rfl
/-- Second-order RK2-average error coefficient $a^{(2)}$ in `\eqref{eq:derror-2}`. -/
noncomputable def rkErrorCoeff2 (wCont wDisc : FullState N_V N_E) : FullState N_V N_E :=
  (-(1 / 2 : ℝ) • (Φ_v *ᵥ redOpV
      (forceOneFDeriv F wCont (liftForce F wCont) - forceOneFDeriv F wDisc (liftForce F wDisc))),
    (1 / 2 : ℝ) • (Φ_e *ᵥ redOpE
      (forceTvFDeriv F wCont (liftForce F wCont) - forceTvFDeriv F wDisc (liftForce F wDisc))),
    -(1 / 2 : ℝ) • ((Φ_x * Φ_xᵀ) *ᵥ (Φ_v *ᵥ redOpV
      (forceOne F wCont.1 wCont.2.1 wCont.2.2 - forceOne F wDisc.1 wDisc.2.1 wDisc.2.2))))
/-- Definitional unfolding of `rkErrorCoeff2`. -/
theorem rkErrorCoeff2_def (wCont wDisc : FullState N_V N_E) :
    rkErrorCoeff2 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc =
      (-(1 / 2 : ℝ) • (Φ_v *ᵥ redOpV (forceOneFDeriv F wCont (liftForce F wCont) -
          forceOneFDeriv F wDisc (liftForce F wDisc))),
        (1 / 2 : ℝ) • (Φ_e *ᵥ redOpE (forceTvFDeriv F wCont (liftForce F wCont) -
          forceTvFDeriv F wDisc (liftForce F wDisc))),
        -(1 / 2 : ℝ) • ((Φ_x * Φ_xᵀ) *ᵥ (Φ_v *ᵥ redOpV (forceOne F wCont.1 wCont.2.1 wCont.2.2 -
          forceOne F wDisc.1 wDisc.2.1 wDisc.2.2)))) := by rfl

/-- Third-order RK2-average error coefficient $a^{(3)}$ in `\eqref{eq:derror-2}`. -/
noncomputable def rkErrorCoeff3
    (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ)
    (wHatDisc : RedState n_v n_e n_x) (t_n dt : ℝ) : FullState N_V N_E :=
  let wDisc := liftSt wHatDisc; let wDiscH := liftSt (rkStage1 F dt wHatDisc)
  let R₁ := taylorRem1 vHat eHat xHat t_n dt
  (Φ_v *ᵥ (R₁.1 + redOpV (forceOneFDeriv F wDisc (corr1L F wDisc) +
      taylorRem4ForceOne F dt wDisc wDiscH)),
    Φ_e *ᵥ (R₁.2.1 - rk2Stage2CorrE M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc -
      redOpE (forceTvFDeriv F wDisc (corr1L F wDisc) + taylorRem4ForceTv F dt wDisc wDiscH)),
    Φ_x *ᵥ (R₁.2.2 - rk2Stage2CorrX M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc))
/-- Definitional unfolding of `rkErrorCoeff3`. -/
theorem rkErrorCoeff3_def
    (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ)
    (wHatDisc : RedState n_v n_e n_x) (t_n dt : ℝ) :
    rkErrorCoeff3 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat wHatDisc t_n dt =
      let wDisc := liftSt wHatDisc; let wDiscH := liftSt (rkStage1 F dt wHatDisc)
      let R₁ := taylorRem1 vHat eHat xHat t_n dt
      (Φ_v *ᵥ (R₁.1 + redOpV (forceOneFDeriv F wDisc (corr1L F wDisc) +
          taylorRem4ForceOne F dt wDisc wDiscH)),
        Φ_e *ᵥ (R₁.2.1 - rk2Stage2CorrE M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc -
          redOpE (forceTvFDeriv F wDisc (corr1L F wDisc) + taylorRem4ForceTv F dt wDisc wDiscH)),
        Φ_x *ᵥ (R₁.2.2 - rk2Stage2CorrX M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc)) :=
  by rfl

/-- Exact one-step discrete truncation error decomposition identity (`\eqref{eq:derror-2}`):
$\delta^{n+1} = \delta^n + \Delta t_n a^{(1)} + (\Delta t_n)^2 a^{(2)} +
(\Delta t_n)^3 a^{(3)}$. -/
theorem discTruncError_step_decomposition {F}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {tf t_n dt : ℝ} (htf : 0 ≤ tf) (hdt : 0 ≤ dt)
    (hsub : Set.Icc t_n (t_n + dt) ⊆ Set.Icc 0 tf)
    (hsol : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf))
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    (wHatDisc : RedState n_v n_e n_x) :
    let wCont := liftSt (vHat t_n, eHat t_n, xHat t_n); let wDisc := liftSt wHatDisc
    let wHatNext := romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc
    discTruncError Φ_v Φ_e Φ_x vHat eHat xHat wHatNext (t_n + dt) =
      discTruncError Φ_v Φ_e Φ_x vHat eHat xHat wHatDisc t_n +
        dt • rkErrorCoeff1 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc +
        dt ^ 2 • rkErrorCoeff2 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc +
        dt ^ 3 • rkErrorCoeff3 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
          vHat eHat xHat wHatDisc t_n dt := by
  dsimp only
  rw [discTruncError_succ_eq Φ_v Φ_e Φ_x vHat eHat xHat wHatDisc _ t_n (t_n + dt)]
  obtain ⟨hvC, heC, hxC⟩ := rom_taylor_expansion hsol hF htf hdt hsub
  obtain ⟨hvD, heD, hxD⟩ :=
    romRK2AvgStep_taylor_rewrite M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc hF
  have hdt2 : dt * (dt / 2) = dt ^ 2 * (1 / 2) := by ring
  have hdt3 : dt * dt ^ 2 = dt ^ 3 := by ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, rkErrorCoeff1_def, rkErrorCoeff2_def,
      rkErrorCoeff3_def, hvC, hvD, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, hdt2, hdt3]; abel
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      rkErrorCoeff1_def, rkErrorCoeff2_def, rkErrorCoeff3_def, heC, heD, map_add, map_smul,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_add, smul_sub, smul_smul,
      hdt2, hdt3]; abel
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, rkErrorCoeff1_def, rkErrorCoeff2_def,
      rkErrorCoeff3_def, hxC, hxD, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, smul_sub, smul_neg, neg_smul, smul_smul, hdt2]; abel

end RK2StageAndErrorDecomposition
end Papers.arxiv_2104_11404

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Zeifang, Jochen Schuetz,
   "Two-derivative deferred correction time discretization for the discontinuous Galerkin
   method", arXiv:2109.04804 (v1), https://arxiv.org/abs/2109.04804, DOI:
   https://doi.org/10.1016/j.jcp.2022.111353. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04804.ExtendedSystemAndPreconditioners

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Statement Discrepancies and Repaired Counterparts

Formal counterexamples and repaired equivalences for the four verified statement/formula
discrepancies in the compiled TeX of `arXiv:2109.04804v1`:

1. `HBPC_Method.tex:71` (`eq:nonlinear_corrector`): omits the quadrature integral `+\mathcal{I}_l`
   from the corrector right-hand side `b`; repaired in `correctorRhs` and
   `isHbpcCorrectorStep_iff_newtonStageResidual`.
2. `MD-DGSEM.tex:42` (`\hat{D}_{ij}`): prints `-(\omega_i / \omega_j) \ell'_i(\xi_j)` instead of
   `-(\omega_j / \omega_i) \ell'_i(\xi_j)`; the inverted weight ratio breaks 2D Gauss–Legendre
   constant free-stream preservation at `N = 2`; repaired by `collocDiffMatrix`.
3. `MD-DGSEM.tex:51,87` (`eq:Riemann` and linearized `\widetilde{\vec{f}}^*`): places
   `\cdot \vec{n}` outside `+\lambda(w^L - w^R)`, breaking normal-flip flux conservation and
   outward dissipation on `-ξ` faces; repaired in `dgsemLaxFriedrichs` and `dgsemLinearizedFlux`.
4. `MD-DGSEM.tex:96` (`\mathbfcal{G}_1(\boldsymbol{X})`): writes `W - b - g(W)` instead of
   `g(W) - b`, cancelling `W` identically and producing zero `W`-derivative at `dt = 0`; repaired
   in `extendedResidual`.

## Main declarations

* `Papers.arxiv_2109_04804.literalCorrectorRhs`,
  `Papers.arxiv_2109_04804.erratum_literal_corrector_eq_fails`.
* `Papers.arxiv_2109_04804.literalCollocDiffMatrix`,
  `Papers.arxiv_2109_04804.literalCollocDgsemR1`,
  `Papers.arxiv_2109_04804.erratum_literal_colloc_breaks_freestream`.
* `Papers.arxiv_2109_04804.literalLaxFriedrichs`,
  `Papers.arxiv_2109_04804.erratum_literal_laxFriedrichs_not_conservative`.
* `Papers.arxiv_2109_04804.literalExtendedG1`,
  `Papers.arxiv_2109_04804.erratum_literal_extendedG1_cancels_w`.

## Source correspondence

* `HBPC_Method.tex:71` (`\label{eq:nonlinear_corrector}`, `arXiv:2109.04804v1`):
  `literalCorrectorRhs`, `erratum_literal_corrector_eq_fails`.
* `MD-DGSEM.tex:42` (`arXiv:2109.04804v1`): `literalCollocDiffMatrix`, `literalCollocDgsemR1`,
  `erratum_literal_colloc_breaks_freestream`.
* `MD-DGSEM.tex:51,87` (`\label{eq:Riemann}`, `arXiv:2109.04804v1`): `literalLaxFriedrichs`,
  `erratum_literal_laxFriedrichs_not_conservative`.
* `MD-DGSEM.tex:96` (`arXiv:2109.04804v1`): `literalExtendedG1`,
  `erratum_literal_extendedG1_cancels_w`.

All four compiled-source discrepancies of `arXiv:2109.04804v1` listed above are formally
witnessed in this module and paired with their repaired counterparts proved in
`HbpcTimeDiscretization.lean`, `DgsemOperators.lean`, and
`ExtendedSystemAndPreconditioners.lean`; see `Papers/arxiv_2109_04804/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2109_04804

open scoped BigOperators
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. `HBPC_Method.tex:71` (`eq:nonlinear_corrector` missing `+\mathcal{I}_l`) -/

/-- Literal formula for `b` in `HBPC_Method.tex:71` (`eq:nonlinear_corrector`), omitting the
quadrature integral `+\mathcal{I}_l`. -/
noncomputable def literalCorrectorRhs {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : ℕ} (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E) (wCurr : Fin s → E) (l : Fin s) : E :=
  w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l)

/-- Counterexample to `HBPC_Method.tex:71`: on `y' = 1`, `y(0) = 0`, `dt = 1` with `butcher4`, the
exact corrector pair `wCurr = wNext = ![0, 1]` solves `IsHbpcCorrectorStep`, yet the literal
residual with `literalCorrectorRhs` (omitting `+\mathcal{I}_l`) evaluates to `1 ≠ 0`. -/
theorem erratum_literal_corrector_eq_fails :
    let R₁ : ℝ → ℝ := fun _ ↦ 1
    let R₂ : ℝ → ℝ := fun _ ↦ 0
    let w : Fin 2 → ℝ := ![0, 1]
    HermiteBirkhoff.IsHbpcCorrectorStep butcher4 1 R₁ R₂ 0 w w ∧
      newtonStageResidual 1 1 1 R₁ R₂ (literalCorrectorRhs 1 R₁ R₂ 0 w 1) (w 1) ≠ 0 := by
  intro R₁ R₂ w
  refine ⟨⟨rfl, fun l hl ↦ ?_⟩, ?_⟩
  · fin_cases l
    · exact absurd hl (Nat.lt_irrefl 0)
    · rw [HermiteBirkhoff.quadEval_def]
      simp [butcher4_def, R₁, R₂, w]
      norm_num
  · simp only [newtonStageResidual_apply, literalCorrectorRhs, R₁, R₂, w, smul_eq_mul,
      Matrix.cons_val_one]
    norm_num

/-! ### 2. `MD-DGSEM.tex:42` (`\hat{D}_{ij}` weight-ratio inversion) -/

/-- Literal collocation differentiation matrix from `MD-DGSEM.tex:42` with inverted weight ratio
`-(ω_i / ω_j) ℓ'_i(ξ_j)`. -/
noncomputable def literalCollocDiffMatrix {N : ℕ} (ξ w : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ -(w i / w j) * (Lagrange.basis Finset.univ ξ i).derivative.eval (ξ j)

/-- 2D DGSEM operator `R^(1)_h` built using the literal inverted-ratio matrix
`literalCollocDiffMatrix` (`MD-DGSEM.tex:42`). -/
noncomputable def literalCollocDgsemR1 {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) (dof : GlobalDof nE N m) : ℝ :=
  let e := dof.1
  let i := dof.2.1
  let j := dof.2.2.1
  let c := dof.2.2.2
  let ξ := glRefNodes N
  let ω := glRefWeights N
  let Dhat := literalCollocDiffMatrix ξ ω
  let vol1 := ∑ l : Fin (N + 1), Dhat i l * contraFlux mesh F w e 0 l j c
  let surfPos1 := dgsemLaxFriedrichs F lam
    (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
    (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j * scaledLagrange ξ ω i 1
  let surfNeg1 := dgsemLaxFriedrichs F lam
    (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
    (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j * scaledLagrange ξ ω i (-1)
  let vol2 := ∑ μ : Fin (N + 1), Dhat j μ * contraFlux mesh F w e 1 i μ c
  let surfPos2 := dgsemLaxFriedrichs F lam
    (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
    (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i * scaledLagrange ξ ω j 1
  let surfNeg2 := dgsemLaxFriedrichs F lam
    (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
    (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i * scaledLagrange ξ ω j (-1)
  (-(mesh.jGeo e i j)⁻¹) * (vol1 + (surfPos1 + surfNeg1) + vol2 + (surfPos2 + surfNeg2))

/-- Counterexample to `MD-DGSEM.tex:42`: on the 1-element `N = 2` periodic Gauss–Legendre Cartesian
mesh with constant flux `F(w) = (1, 0)` and constant state `w = 1`, `literalCollocDgsemR1` does
not vanish at DOF `(0, 0, 0, 0)`, breaking constant free-stream preservation. -/
theorem erratum_literal_colloc_breaks_freestream :
    let hh : (0 : ℝ) < 2 := by norm_num
    let mesh := cartesianQuadMesh2D 1 1 2 hh hh
    let F : (Fin 1 → ℝ) → Fin 2 → (Fin 1 → ℝ) := fun _ dir _ ↦ if dir = 0 then 1 else 0
    let lam : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    literalCollocDgsemR1 mesh F lam (fun _ ↦ 1) (0, 0, 0, 0) ≠ 0 ∧
      ∀ dof, dgsemR1 mesh F lam (fun _ ↦ 1) dof = 0 := by
  intro hh mesh F lam
  refine ⟨?_, fun dof ↦ dgsemR1_cartesian_const_eq_zero (nx := 1) (ny := 1) (N := 2)
    hh hh F lam 1 dof⟩
  have hw_node : ∀ e i j,
      nodeState (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) e i j = (1 : Fin 1 → ℝ) :=
    fun _ _ _ ↦ rfl
  have hL : ∀ e dir isPos q,
      faceLeftState (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) e dir isPos q = 1 :=
    fun e dir isPos q ↦ (faceLeftState_const (1 : Fin 1 → ℝ) e dir isPos q).2
  have hR : ∀ e dir isPos q,
      faceRightState mesh (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) e dir isPos q = 1 :=
    fun e dir isPos q ↦
      let p := mesh.partner e dir isPos q
      hL p.1 p.2.1 p.2.2.1 p.2.2.2
  have hc0 : ∀ l : Fin 3, contraFlux mesh F (fun _ ↦ 1) 0 0 l 0 0 = 1 := fun l ↦ by
    simp [contraFlux_apply, mesh, F]
  have hc1 : ∀ μ : Fin 3, contraFlux mesh F (fun _ ↦ 1) 0 1 0 μ 0 = 0 := fun μ ↦ by
    simp [contraFlux_apply, mesh, F]
  have hfP0 : dgsemLaxFriedrichs F lam
      (faceLeftState (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) 0 0 true 0)
      (faceRightState mesh (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) 0 0 true 0)
      (mesh.normal 0 0 true 0) 0 * mesh.surfElem 0 0 true 0 = 1 := by
    rw [hL, hR, dgsemLaxFriedrichs_consistent]
    simp [mesh, F]
  have hfN0 : dgsemLaxFriedrichs F lam
      (faceLeftState (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) 0 0 false 0)
      (faceRightState mesh (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) 0 0 false 0)
      (mesh.normal 0 0 false 0) 0 * mesh.surfElem 0 0 false 0 = -1 := by
    rw [hL, hR, dgsemLaxFriedrichs_consistent]
    simp [mesh, F]
  have hfP1 : dgsemLaxFriedrichs F lam
      (faceLeftState (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) 0 1 true 0)
      (faceRightState mesh (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) 0 1 true 0)
      (mesh.normal 0 1 true 0) 0 * mesh.surfElem 0 1 true 0 = 0 := by
    rw [hL, hR, dgsemLaxFriedrichs_consistent]
    simp [mesh, F]
  have hfN1 : dgsemLaxFriedrichs F lam
      (faceLeftState (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) 0 1 false 0)
      (faceRightState mesh (fun _ : GlobalDof (1 * 1) 2 1 ↦ (1 : ℝ)) 0 1 false 0)
      (mesh.normal 0 1 false 0) 0 * mesh.surfElem 0 1 false 0 = 0 := by
    rw [hL, hR, dgsemLaxFriedrichs_consistent]
    simp [mesh, F]
  have hj : mesh.jGeo 0 0 0 = 1 := by simp [mesh]
  dsimp only [literalCollocDgsemR1]
  simp_rw [hc0, hc1, hfP0, hfN0, hfP1, hfN1, hj]
  have hwitness := witness_not_freeStream_transposedRatio_gl_two
  intro heq
  apply hwitness
  have hclean :
      (∑ k : Fin 3, literalCollocDiffMatrix (glRefNodes 2) (glRefWeights 2) 0 k * 1 +
          (1 * scaledLagrange (glRefNodes 2) (glRefWeights 2) 0 1 +
            -1 * scaledLagrange (glRefNodes 2) (glRefWeights 2) 0 (-1)) +
          ∑ μ : Fin 3, literalCollocDiffMatrix (glRefNodes 2) (glRefWeights 2) 0 μ * 0 +
          (0 * scaledLagrange (glRefNodes 2) (glRefWeights 2) 0 1 +
            0 * scaledLagrange (glRefNodes 2) (glRefWeights 2) 0 (-1))) =
      ∑ k : Fin 3,
        (-(glRefWeights 2 0 / glRefWeights 2 k) *
          (Lagrange.basis Finset.univ (glRefNodes 2) 0).derivative.eval (glRefNodes 2 k)) +
        scaledLagrange (glRefNodes 2) (glRefWeights 2) 0 1 -
        scaledLagrange (glRefNodes 2) (glRefWeights 2) 0 (-1) := by
    simp only [literalCollocDiffMatrix, Matrix.of_apply, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero, one_mul, neg_one_mul]
    ring
  rw [← hclean]
  linear_combination -heq

/-! ### 3. `MD-DGSEM.tex:51,87` (`. n` placed outside Lax–Friedrichs dissipation) -/

/-- Literal parenthesization of `eq:Riemann` (`MD-DGSEM.tex:51`), dotting the combined average +
dissipation expression with the outward normal `n` (`∑ d, (1/2 (F_L + F_R)_d + λ (w_L - w_R)) n_d`).
-/
noncomputable def literalLaxFriedrichs {m : ℕ} (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (wL wR : Fin m → ℝ) (n : Fin 2 → ℝ) : Fin m → ℝ :=
  fun c ↦ ∑ d : Fin 2,
    ((1 / 2 : ℝ) * (F wL d c + F wR d c) + Matrix.mulVec (lam n) (wL - wR) c) * n d

/-- Counterexample to `MD-DGSEM.tex:51,87`: placing `· n` outside `+\lambda(w^L - w^R)` breaks
normal-flip interface conservation (`f*(wL, wR, n) + f*(wR, wL, -n) ≠ 0`, yielding `![2] ≠ 0`) and
produces negative (anti-dissipative) jump sign on the `-ξ₁` face (`n = (-1, 0)`), whereas
`dgsemLaxFriedrichs_conservative` holds identically for the repaired formula. -/
theorem erratum_literal_laxFriedrichs_not_conservative :
    let F : (Fin 1 → ℝ) → Fin 2 → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    let lam : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let wL : Fin 1 → ℝ := ![1]
    let wR : Fin 1 → ℝ := ![0]
    let nPos : Fin 2 → ℝ := ![1, 0]
    let nNeg : Fin 2 → ℝ := ![-1, 0]
    literalLaxFriedrichs F lam wL wR nPos + literalLaxFriedrichs F lam wR wL (-nPos) ≠ 0 ∧
      literalLaxFriedrichs F lam wL wR nNeg 0 < 0 ∧
      dgsemLaxFriedrichs F lam wL wR nPos + dgsemLaxFriedrichs F lam wR wL (-nPos) = 0 := by
  intro F lam wL wR nPos nNeg
  refine ⟨fun h ↦ ?_, ?_, dgsemLaxFriedrichs_conservative F lam (fun _ ↦ rfl) wL wR nPos⟩
  · have h0 := congrFun h 0
    simp only [literalLaxFriedrichs, F, lam, wL, wR, nPos, Pi.add_apply, Pi.zero_apply,
      Pi.neg_apply, add_zero, mul_zero, zero_add, Matrix.one_mulVec, Pi.sub_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0
    norm_num at h0
  · simp only [literalLaxFriedrichs, F, lam, wL, wR, nNeg, add_zero, mul_zero, zero_add,
      Matrix.one_mulVec, Pi.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    norm_num

/-! ### 4. `MD-DGSEM.tex:96` (`\mathbfcal{G}_1(\boldsymbol{X}) := W - b - g(W)`) -/

/-- Literal extended residual first block from `MD-DGSEM.tex:96`:
`\mathbfcal{G}_1(W, \sigma) = W - b - g(W, \sigma)`, where
`g(W, \sigma) = W - \alpha_1 \Delta t R_1(W) + (\alpha_2 \Delta t^2 / 2) R_2(W, \sigma)`. -/
noncomputable def literalExtendedG1 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α₁ α₂ dt : ℝ) (R₁ : E → E) (R₂ : E → E → E) (b w σ : E) : E :=
  w - b - newtonStageG α₁ α₂ dt R₁ (fun u ↦ R₂ u σ) w

/-- Counterexample to `MD-DGSEM.tex:96`: in `literalExtendedG1`, the `w` term cancels identically
(`literalExtendedG1 ... = (α₁ * dt) • R₁ w - (α₂ * dt^2 / 2) • R₂ w σ - b`). At `dt = 0`, it is
independent of `w`, fails to vanish at the exact solution `(w, σ) = (b, R₁ b)`, and has zero
`w`-derivative instead of `Id` in `eq:nonlinear_eqsys`. -/
theorem erratum_literal_extendedG1_cancels_w (α₁ α₂ dt : ℝ) :
    (∀ {E : Type*} [AddCommGroup E] [Module ℝ E] (R₁ : E → E) (R₂ : E → E → E) (b w σ : E),
      literalExtendedG1 α₁ α₂ dt R₁ R₂ b w σ =
        (α₁ * dt) • R₁ w - (α₂ * dt ^ 2 / 2) • R₂ w σ - b) ∧
    (literalExtendedG1 α₁ α₂ 0 (id : ℝ → ℝ) (fun _ _ ↦ 0) 1 1 1 ≠ 0 ∧
      fderiv ℝ (fun u : ℝ ↦ literalExtendedG1 α₁ α₂ 0 id (fun _ _ ↦ 0) 1 u 1) 1 = 0 ∧
      extendedResidual α₁ α₂ 0 (id : ℝ → ℝ) (fun _ _ ↦ 0) 1 1 1 = 0) := by
  refine ⟨fun {E} _ _ R₁ R₂ b w σ ↦ ?_, ?_, ?_, ?_⟩
  · simp only [literalExtendedG1, newtonStageG_apply]
    abel
  · simp only [literalExtendedG1, newtonStageG_apply, mul_zero, zero_smul, sub_zero, ne_eq]
    norm_num
  · have hconst : (fun u : ℝ ↦ literalExtendedG1 α₁ α₂ 0 id (fun _ _ ↦ 0) 1 u 1) =
        fun _ ↦ (-1 : ℝ) := by
      ext u
      simp [literalExtendedG1, newtonStageG_apply]
    rw [hconst]
    exact (hasFDerivAt_const (-1 : ℝ) (1 : ℝ)).fderiv
  · simp [extendedResidual_apply]

end Papers.arxiv_2109_04804

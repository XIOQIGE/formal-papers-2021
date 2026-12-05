module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Behzadinasab, Mert Alaydin,
   Nathaniel Trask, Yuri Bazilevs, "A General-Purpose, Inelastic, Rotation-Free Kirchhoff-Love
   Shell Formulation for Peridynamics", arXiv:2107.13062, https://arxiv.org/abs/2107.13062, DOI:
   https://doi.org/10.1016/j.cma.2021.114422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13062.CorotationalUpdate
public import Papers.arxiv_2107_13062.ForceState
public import Papers.arxiv_2107_13062.PlasticityPlaneStress

/-!
# End-to-End Implementation Algorithm and Time-Step Invariants

Formalization of Appendix A (*Implementation Algorithm*) of Masoud Behzadinasab, Mert Alaydin,
Nathaniel Trask, and Yuri Bazilevs,
*A General-Purpose, Inelastic, Rotation-Free Kirchhoff--Love Shell Formulation for Peridynamics*
(`arXiv:2107.13062`, `main.tex`, lines 1705--1750).

## Main declarations

* **Initialization phase (Appendix A, Phase 1, Steps 1--3)**:
  `Papers.arxiv_2107_13062.initGaussQuadrature3`,
  `Papers.arxiv_2107_13062.initLocalParamCoords`,
  `Papers.arxiv_2107_13062.initKernelFunctions`,
  `Papers.arxiv_2107_13062.initGaussQuadrature3_exact`,
  `Papers.arxiv_2107_13062.initLocalParamCoords_orthonormal`,
  `Papers.arxiv_2107_13062.initKernelFunctions_reproduce_poly`.
* **Per-time-step kinematic, constitutive, damage & force pipeline (Appendix A, Phase 2,
  Steps 1--13)**:
  `Papers.arxiv_2107_13062.stepMidSurfaceGradients`,
  `Papers.arxiv_2107_13062.stepNodeGeometry`,
  `Papers.arxiv_2107_13062.stepNodeJacobian3D`,
  `Papers.arxiv_2107_13062.stepNodeVelGrad3D`,
  `Papers.arxiv_2107_13062.stepBondStates3D`,
  `Papers.arxiv_2107_13062.stepBondVelGrad3D`,
  `Papers.arxiv_2107_13062.stepCorotationalElastoPlasticStress`,
  `Papers.arxiv_2107_13062.stepBondJacobianAndThickness`,
  `Papers.arxiv_2107_13062.stepBondKirchhoffStress`,
  `Papers.arxiv_2107_13062.stepTotalForceAndAccel`,
  `Papers.arxiv_2107_13062.stepDamageAndInfluence`.
* **End-to-end structural invariant theorems**:
  `Papers.arxiv_2107_13062.stepCorotationalElastoPlasticStress_invariants`,
  `Papers.arxiv_2107_13062.stepBondJacobianAndThickness_pos`,
  `Papers.arxiv_2107_13062.stepTotalForceAndAccel_momentum_conservation`,
  `Papers.arxiv_2107_13062.stepDamageAndInfluence_monotone_and_bounds`.

## Source correspondence

* `main.tex`, Appendix A (`\label{sec:implementation}`,
  lines 1705--1750):
  Initialization Steps 1--3 (`initGaussQuadrature3`, `initLocalParamCoords`,
  `initKernelFunctions`) and Time-Step Steps 1--13 (`stepMidSurfaceGradients` through
  `stepDamageAndInfluence`).

## Formalization Notes

None. (Note: in Phase 2 Step 9, line 1740 writes "Kirchhoff stress tensor
$\boldsymbol{\sigma}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$ using
`\cref{eqn:tau-sigma}`", whereas `\label{eqn:tau-sigma}` on line 727 defines the Kirchhoff stress
as $\boldsymbol{\tau}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle} =
J^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}
\boldsymbol{\sigma}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$;
`stepBondKirchhoffStress` implements Eq. `\label{eqn:tau-sigma}`.)
-/

@[expose] public section

open Matrix WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2107_13062

/-! ### 1. Initialization phase (Appendix A, Phase 1, Steps 1--3) -/

/-- Phase 1, Step 1 (line 1713): three-point Gauss--Legendre through-thickness nodes and weights
$(\xi_3^I, w^I)_{I=0}^2$ on $[-1, 1]$. -/
noncomputable def initGaussQuadrature3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (gaussLegendre3Node, gaussLegendre3Weight)

theorem initGaussQuadrature3_def :
    initGaussQuadrature3 = (gaussLegendre3Node, gaussLegendre3Weight) := rfl

/-- Phase 1, Step 2 (line 1715): construct local parametric coordinates
$(\xi_{1\langle\mathrm{P}-\mathrm{Q}\rangle}, \xi_{2\langle\mathrm{P}-\mathrm{Q}\rangle})$
at node `p` for neighbor `q` via PCA tangent vectors `pcaBasisVec` (Section 2.1). -/
noncomputable def initLocalParamCoords {P : Type*} (nbr : P → Finset P) (X0 : P → Vec3)
    (p q : P) : Vec2 :=
  localParamCoord (X0 p) (X0 q) (pcaBasisVec (nbr p) X0 0) (pcaBasisVec (nbr p) X0 1)

theorem initLocalParamCoords_def {P : Type*} (nbr : P → Finset P) (X0 : P → Vec3) (p q : P) :
    initLocalParamCoords nbr X0 p q =
      localParamCoord (X0 p) (X0 q) (pcaBasisVec (nbr p) X0 0) (pcaBasisVec (nbr p) X0 1) := rfl

@[simp] theorem initLocalParamCoords_self {P : Type*} (nbr : P → Finset P) (X0 : P → Vec3)
    (p : P) : initLocalParamCoords nbr X0 p p = 0 := by
  ext d; fin_cases d <;>
    simp only [initLocalParamCoords_def, localParamCoord_def, sub_self, inner_zero_left] <;> rfl

/-- Phase 1, Step 3 (line 1717): evaluate the five-component order-`n` RK gradient kernel vector
$[\Phi_{\xi_1}, \Phi_{\xi_2}, \Phi_{\xi_1\xi_1}, \Phi_{\xi_1\xi_2},
\Phi_{\xi_2\xi_2}]_{\langle\mathrm{P}-\mathrm{Q}\rangle}$ (Section 3.2). -/
noncomputable def initKernelFunctions {P : Type*} (n : ℕ) (s : Finset P) (area : P → ℝ)
    (ω : P → P → ℝ) (nbr : P → Finset P) (X0 : P → Vec3) (p q : P) : Fin 5 → ℝ :=
  rkKernelVec n s area ω (initLocalParamCoords nbr X0) p q

theorem initKernelFunctions_def {P : Type*} (n : ℕ) (s : Finset P) (area : P → ℝ)
    (ω : P → P → ℝ) (nbr : P → Finset P) (X0 : P → Vec3) (p q : P) :
    initKernelFunctions n s area ω nbr X0 p q =
      rkKernelVec n s area ω (initLocalParamCoords nbr X0) p q := rfl

/-- Initialization invariant 1: the three-point Gauss--Legendre rule integrates all polynomials
of degree at most 5 exactly over $[-1, 1]$. -/
theorem initGaussQuadrature3_exact (P : Polynomial ℝ) (hP : P.natDegree ≤ 5) :
    gaussLegendre3Quad (fun x ↦ P.eval x) = ∫ x in (-1 : ℝ)..1, P.eval x :=
  gaussLegendre3Quad_eval_eq_integral hP

/-- Initialization invariant 2: the PCA tangent vectors at every node form an orthonormal pair. -/
theorem initLocalParamCoords_orthonormal {P : Type*} (nbr : P → Finset P) (X0 : P → Vec3) (p : P) :
    IsOrthonormalTangentPair (pcaBasisVec (nbr p) X0 0) (pcaBasisVec (nbr p) X0 1) :=
  isOrthonormalTangentPair_pcaBasisVec (nbr p) X0

/-- Initialization invariant 3: for $n \ge 2$ and nonsingular moment matrix, the initialized
RK kernels reproduce first- and second-order parametric derivatives of polynomials of total degree
at most $n$. -/
theorem initKernelFunctions_reproduce_poly {P : Type*} {n : ℕ} (hn : 2 ≤ n) (s : Finset P)
    (area : P → ℝ) (ω : P → P → ℝ) (nbr : P → Finset P) (X0 : P → Vec3) (p : P)
    (hDet : IsUnit (rkMomentMatrix n s area ω (initLocalParamCoords nbr X0) p).det)
    (Q : MvPolynomial (Fin 2) ℝ) (hdeg : Q.totalDegree ≤ n) :
    (∀ j : Fin 2,
      discParamDeriv1 s area (initKernelFunctions n s area ω nbr X0)
        (fun q ↦ MvPolynomial.eval (fun d ↦ initLocalParamCoords nbr X0 p q d) Q) j p =
      MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv j Q)) ∧
    (∀ j k : Fin 2,
      discParamDeriv2 s area (initKernelFunctions n s area ω nbr X0)
        (fun q ↦ MvPolynomial.eval (fun d ↦ initLocalParamCoords nbr X0 p q d) Q) j k p =
      MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv j (MvPolynomial.pderiv k Q))) := by
  have h1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  let ξ₀ : Vec2 := WithLp.toLp 2 ![0, 0]
  refine ⟨fun j ↦ ?_, fun j k ↦ ?_⟩
  · exact discParamDeriv1_rkKernelVec_mvPolynomial h1 s area ω
      (initLocalParamCoords nbr X0) p (initLocalParamCoords_self nbr X0 p) hDet Q hdeg ξ₀
      (f := fun q ↦ MvPolynomial.eval (fun d ↦ initLocalParamCoords nbr X0 p q d) Q)
      (fun q ↦ congrArg (fun f ↦ MvPolynomial.eval f Q)
        (funext fun d ↦ by fin_cases d <;> exact (zero_add _).symm)) j
  · rw [MvPolynomial.pderiv_comm]
    exact discParamDeriv2_rkKernelVec_mvPolynomial hn s area ω
      (initLocalParamCoords nbr X0) p (initLocalParamCoords_self nbr X0 p) hDet Q hdeg ξ₀
      (f := fun q ↦ MvPolynomial.eval (fun d ↦ initLocalParamCoords nbr X0 p q d) Q)
      (fun q ↦ congrArg (fun f ↦ MvPolynomial.eval f Q)
        (funext fun d ↦ by fin_cases d <;> exact (zero_add _).symm)) j k

/-! ### 2. Per-time-step evaluation pipeline (Appendix A, Phase 2, Steps 1--13) -/

/-- Phase 2, Step 1 (line 1724): first- and second-order parametric gradients of a midsurface
field `f` (`x2D` or `v2D`) at node `p` (Eqs. `\label{eqn:dx2Ddxi}`). -/
def stepMidSurfaceGradients {P : Type*} (s : Finset P) (area : P → ℝ)
    (Φ : P → P → Fin 5 → ℝ) (f : P → Vec3) (p : P) :
    (Fin 2 → Vec3) × (Fin 2 → Fin 2 → Vec3) :=
  (fun j ↦ discParamDeriv1 s area Φ f j p, fun j k ↦ discParamDeriv2 s area Φ f j k p)

/-- Phase 2, Step 2 (line 1726): nodal geometric entities
$(\mathbf{n}_{(\mathrm{P})}, \mathbf{A}_{(\mathrm{P})}, \mathbf{B}^1_{(\mathrm{P})},
\mathbf{B}^2_{(\mathrm{P})})$ from first parametric derivatives `(dx1, dx2)` of `x2D`
(Eqs. `\label{eqn:normal}`). -/
noncomputable def stepNodeGeometry (dx1 dx2 : Vec3) : Vec3 × Mat3 × Mat3 × Mat3 :=
  (shellNormalVec dx1 dx2, shellAuxA dx1 dx2, shellAuxB1 dx1 dx2, shellAuxB2 dx1 dx2)

/-- Phase 2, Step 3 (line 1728): nodal Jacobian matrix $\mathbf{F}^{\mathrm{3D}}_{(\mathrm{P})}$
at through-thickness coordinate `xi3` (Eqs. `\label{eqn:x3dd}`). -/
noncomputable def stepNodeJacobian3D (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (hP xi3 : ℝ) : Mat3 :=
  shellJacobian3D dx1 dx2 d2x hP xi3

/-- Phase 2, Step 4 (line 1730): coupling tensor $\boldsymbol{\beta}^{\mathrm{3D}}$ and nodal
spatial velocity gradient $v^{\mathrm{3D}}_{i,j(\mathrm{P})}$ at through-thickness coordinate `xi3`
(Eqs. `\label{eqn:beta}`). -/
noncomputable def stepNodeVelGrad3D {P : Type*} (s : Finset P) (area h : P → ℝ) (xi3 : ℝ)
    (dx1 dx2 : P → Vec3) (d2x : P → Fin 2 → Fin 2 → Vec3) (Φ : P → P → Fin 5 → ℝ)
    (v2D : P → Vec3) (p q : P) : (Fin 3 → Fin 3 → Fin 3 → ℝ) × Mat3 :=
  (shellBeta3D (h p) xi3 (shellAuxB1 (dx1 p) (dx2 p)) (shellAuxB2 (dx1 p) (dx2 p))
      (shellAuxB1Deriv (dx1 p) (dx2 p) (d2x p)) (shellAuxB2Deriv (dx1 p) (dx2 p) (d2x p)) (Φ p q),
    shellNodeVelGradDisc s area h xi3 dx1 dx2 d2x Φ v2D p)

/-- Phase 2, Step 5 (line 1732): bond-level $\boldsymbol{\gamma}^{\mathrm{3D}}$, 3D relative
position $\mathbf{x}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$, and 3D relative
velocity $\mathbf{v}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$
(Eqs. `\label{eqn:gamma}`). -/
noncomputable def stepBondStates3D {P : Type*} (s : Finset P) (area h : P → ℝ) (xi3 : ℝ)
    (x2D v2D dx1 dx2 : P → Vec3) (Φ : P → P → Fin 5 → ℝ) (p q : P) :
    Mat3 × Vec3 × Vec3 :=
  (shellGamma3D (h p) xi3 (shellAuxB1 (dx1 p) (dx2 p)) (shellAuxB2 (dx1 p) (dx2 p)) (Φ p q),
    bondPos3D x2D h xi3 (fun r ↦ shellNormalVec (dx1 r) (dx2 r)) p q,
    bondVel3DDisc s area h xi3 dx1 dx2 v2D Φ p q)

/-- Phase 2, Step 6 (line 1734): bond-associated velocity gradient
$\mathbf{v}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$ (Eq. `\label{eqn:bondL}`). -/
noncomputable def stepBondVelGrad3D (gradVP gradVQ : Mat3) (x3DPQ v3DPQ : Vec3) : Mat3 :=
  bondStabilizedVelGrad gradVP gradVQ x3DPQ v3DPQ

/-- Phase 2, Step 7 (line 1736): co-rotational $J_2$ elasto-plastic stress update with
plane-stress adjusted through-thickness rate `D33Adj` and Flanagan--Taylor update
$(\mathbf{R}^{(n+1)}, \mathbf{V}^{(n+1)})$ (Sections 3.4--3.6). -/
noncomputable def stepCorotationalElastoPlasticStress (lam mu dt : ℝ) (sigmaY : ℝ → ℝ)
    (LOld ROld VOld sigmaHatOld : Mat3) (epsPOld dgamma D33Adj : ℝ) :
    Mat3 × Mat3 × Mat3 × ℝ :=
  let RNew := cayleyRotationUpdate (polarSpinTensor LOld VOld) dt ROld
  let VNew := leftStretchUpdate LOld VOld dt
  let DHat := unrotatedRateOfDef ROld (rateOfDeformation LOld)
  let DHatPlane : Mat3 := Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then D33Adj else DHat i j
  let sigmaTr := trialCauchyStress lam mu dt sigmaHatOld DHatPlane
  let (sigmaHatNew, epsPNew) := j2StressUpdate mu sigmaY sigmaTr epsPOld dgamma
  (RNew, VNew, rotatedCauchyStress RNew sigmaHatNew, epsPNew)

/-- Phase 2, Step 8 (line 1738): midpoint updates of bond Jacobian
$J_{\langle\mathrm{P}-\mathrm{Q}\rangle}$ and nodal thickness $h_{(\mathrm{P})}$
(Eqs. `\label{eqn:J_update}`). -/
noncomputable def stepBondJacobianAndThickness (dt JOld hOld : ℝ)
    (DHatBond DHatNode : Mat3) : ℝ × ℝ :=
  (jacobianMidpointUpdate dt DHatBond JOld, thicknessMidpointUpdate dt DHatNode hOld)

/-- Phase 2, Step 9 (line 1740): bond-associated Kirchhoff stress tensor
$\boldsymbol{\tau}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle} =
J^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}
\boldsymbol{\sigma}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$
(Eq. `\label{eqn:tau-sigma}`). -/
def stepBondKirchhoffStress (JPQ : ℝ) (sigmaPQ : Mat3) : Mat3 :=
  kirchhoffStress JPQ sigmaPQ

/-- Phase 2, Steps 10--11 (lines 1742--1744): assemble total discrete force state
$\mathbf{T}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$ and evaluate the strong PD equation of motion
residual at node `p` (Eqs. `\label{eqn:ab}`). -/
noncomputable def stepTotalForceAndAccel {P : Type*} {NG : ℕ} (s : Finset P)
    (w xi3Node : Fin NG → ℝ) (area rho2D h : P → ℝ) (alpha : P → P → ℝ)
    (dx1 dx2 nDDot : P → Vec3) (d2x : P → Fin 2 → Fin 2 → Vec3)
    (Φ : P → P → Fin 5 → ℝ) (tau : Fin NG → P → P → Mat3)
    (x3D : Fin NG → P → P → Vec3) (p q : P) : Vec3 :=
  shellTotalForceDisc s w xi3Node area rho2D h alpha dx1 dx2 nDDot d2x Φ tau x3D p q

/-- Phase 2, Steps 12--13 (lines 1746--1748): irreversible damage evolution
$D^{(n+1)}_{\langle\mathrm{P}-\mathrm{Q}\rangle} =
\max(D^{(n)}_{\langle\mathrm{P}-\mathrm{Q}\rangle}, D_{\mathrm{trial}})$, damaged influence
update $\omega_{\langle\mathrm{P}-\mathrm{Q}\rangle} =
\omega_\eta \omega_D(D^{(n+1)}_{\langle\mathrm{P}-\mathrm{Q}\rangle})$, and updated RK gradient
kernels (Eq. `\label{eqn:damagedOmega}`). -/
noncomputable def stepDamageAndInfluence {P : Type*} (n : ℕ) (s : Finset P) (area : P → ℝ)
    (omegaEta omegaD : ℝ → ℝ) (etaNorm dOld dTrial : P → P → ℝ)
    (xi : P → P → Vec2) (p q : P) : ℝ × ℝ × (Fin 5 → ℝ) :=
  let dNew := fun p' q' ↦ max (dOld p' q') (dTrial p' q')
  let omegaNew := fun p' q' ↦ damagedInfluence omegaEta omegaD (etaNorm p' q') (dNew p' q')
  (dNew p q, omegaNew p q, rkKernelVec n s area omegaNew xi p q)

/-! ### 3. End-to-end structural invariant theorems -/

private lemma vonMisesStress_rotatedCauchyStress_of_so {R : Mat3}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (S : Mat3) :
    vonMisesStress (rotatedCauchyStress R S) = vonMisesStress S := by
  have hRtR : Rᵀ * R = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp ((Matrix.mem_specialOrthogonalGroup_iff).mp hR).1
  have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hRtR
  have hTr : (R * S * Rᵀ).trace = S.trace := by
    rw [Matrix.trace_mul_cycle, hRtR, one_mul]
  have hDev : Elasticity.deviatoric (R * S * Rᵀ) = R * Elasticity.deviatoric S * Rᵀ := by
    ext i j
    simp only [Elasticity.deviatoric_def, Fintype.card_fin, Nat.cast_ofNat, hTr,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRRt]
  have hSq : ∀ D : Mat3, ∑ i : Fin 3, ∑ j : Fin 3, (D i j) ^ 2 = (Dᵀ * D).trace := by
    intro D
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sq _
  have hProd :
      (Elasticity.deviatoric (R * S * Rᵀ))ᵀ * Elasticity.deviatoric (R * S * Rᵀ) =
        R * ((Elasticity.deviatoric S)ᵀ * Elasticity.deviatoric S) * Rᵀ := by
    rw [hDev]
    calc (R * Elasticity.deviatoric S * Rᵀ)ᵀ * (R * Elasticity.deviatoric S * Rᵀ)
      _ = R * (Elasticity.deviatoric S)ᵀ * (Rᵀ * R) * Elasticity.deviatoric S * Rᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose]; noncomm_ring
      _ = R * ((Elasticity.deviatoric S)ᵀ * Elasticity.deviatoric S) * Rᵀ := by
          rw [hRtR, mul_one]; noncomm_ring
  rw [vonMisesStress_def, vonMisesStress_def, rotatedCauchyStress_def, hSq, hProd,
    Matrix.trace_mul_cycle, hRtR, one_mul, ← hSq]

/-- Step 7 invariant: under valid $J_2$ plastic consistency, a single step of
`stepCorotationalElastoPlasticStress` preserves $R^{(n+1)} \in SO(3)$, symmetry of $V^{(n+1)}$
and $\boldsymbol{\sigma}^{(n+1)}$, and plastic yield-surface admissibility. -/
theorem stepCorotationalElastoPlasticStress_invariants (lam mu dt : ℝ) (sigmaY : ℝ → ℝ)
    {LOld ROld VOld sigmaHatOld : Mat3} {epsPOld dgamma D33Adj : ℝ}
    (hR : ROld ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hV : VOld.PosDef)
    (hSig : sigmaHatOld.IsSymm)
    (hPlastic : 0 < yieldFunction sigmaY (vonMisesStress
      (trialCauchyStress lam mu dt sigmaHatOld
        (Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then D33Adj else
          unrotatedRateOfDef ROld (rateOfDeformation LOld) i j))) epsPOld →
      0 < mu ∧ 0 < dgamma ∧ 0 ≤ sigmaY (epsPOld + dgamma) ∧
        consistencyResidual mu (vonMisesStress
          (trialCauchyStress lam mu dt sigmaHatOld
            (Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then D33Adj else
              unrotatedRateOfDef ROld (rateOfDeformation LOld) i j))) epsPOld sigmaY dgamma = 0) :
    let out := stepCorotationalElastoPlasticStress lam mu dt sigmaY LOld ROld VOld sigmaHatOld
      epsPOld dgamma D33Adj
    out.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      out.2.1.IsSymm ∧ out.2.2.1.IsSymm ∧
      yieldFunction sigmaY (vonMisesStress out.2.2.1) out.2.2.2 ≤ 0 := by
  dsimp only [stepCorotationalElastoPlasticStress]
  set DHat := unrotatedRateOfDef ROld (rateOfDeformation LOld)
  set DHatPlane : Mat3 := Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then D33Adj else DHat i j
  have hTrSymm : (trialCauchyStress lam mu dt sigmaHatOld DHatPlane).IsSymm :=
    isSymm_trialCauchyStress lam mu dt hSig DHatPlane
  have hRNew := cayleyRotationUpdate_polarSpinTensor_mem_specialOrthogonalGroup LOld VOld dt hR
  have hVNew := isSymm_leftStretchUpdate_of_posDef LOld dt hV
  have hAdm := j2StressUpdate_admissible (mu := mu) (dgamma := dgamma) (epsPOld := epsPOld)
    (sigmaY := sigmaY) (sigmaTr := trialCauchyStress lam mu dt sigmaHatOld DHatPlane) hPlastic
  obtain ⟨_, hImp, hYield⟩ := hAdm
  have hSigHatSymm := hImp hTrSymm
  refine ⟨hRNew, hVNew, isSymm_rotatedCauchyStress _ hSigHatSymm, ?_⟩
  rw [vonMisesStress_rotatedCauchyStress_of_so hRNew]
  exact hYield

/-- Step 8 invariant: under the midpoint Courant condition, `stepBondJacobianAndThickness`
preserves strict positivity $J^{(n+1)} > 0$ and $h^{(n+1)} > 0$. -/
theorem stepBondJacobianAndThickness_pos {dt JOld hOld : ℝ} {DHatBond DHatNode : Mat3}
    (hJ : 0 < JOld) (hh : 0 < hOld)
    (hCflJ : |dt / 2 * DHatBond.trace| < 1) (hCflH : |dt / 2 * DHatNode 2 2| < 1) :
    0 < (stepBondJacobianAndThickness dt JOld hOld DHatBond DHatNode).1 ∧
      0 < (stepBondJacobianAndThickness dt JOld hOld DHatBond DHatNode).2 :=
  ⟨jacobianMidpointUpdate_pos hCflJ hJ, thicknessMidpointUpdate_pos hCflH hh⟩

/-- Step 11 invariant: if the midsurface satisfies the discrete PD equation of motion
`pdStrongEOMDisc` driven by `stepTotalForceAndAccel`, then total linear momentum rate equals
the total external body force. -/
theorem stepTotalForceAndAccel_momentum_conservation {P : Type*} {NG : ℕ} {s : Finset P}
    {w xi3Node : Fin NG → ℝ} {area rho2D h : P → ℝ} {alpha : P → P → ℝ}
    {dx1 dx2 nDDot vDot2D b : P → Vec3} {d2x : P → Fin 2 → Fin 2 → Vec3}
    {Φ : P → P → Fin 5 → ℝ} {tau : Fin NG → P → P → Mat3}
    {x3D : Fin NG → P → P → Vec3}
    (hEom : ∀ p ∈ s, pdStrongEOMDisc s area rho2D vDot2D
      (stepTotalForceAndAccel s w xi3Node area rho2D h alpha dx1 dx2 nDDot d2x Φ tau x3D) b p) :
    ∑ p ∈ s, (area p * rho2D p) • vDot2D p = ∑ p ∈ s, area p • (rho2D p • b p) := by
  simpa only [mul_smul] using sum_area_rho2D_smul_vDot2D_eq_bodyForce hEom

/-- Steps 12--13 invariant: `stepDamageAndInfluence` produces irreversible damage
$D^{(n)}_{\langle\mathrm{P}-\mathrm{Q}\rangle} \le D^{(n+1)}_{\langle\mathrm{P}-\mathrm{Q}\rangle}
\in [0, 1]$ and non-increasing influence weight
$\omega^{(n+1)}_{\langle\mathrm{P}-\mathrm{Q}\rangle} \le
\omega^{(n)}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$. -/
theorem stepDamageAndInfluence_monotone_and_bounds {P : Type*} (n : ℕ) (s : Finset P)
    (area : P → ℝ) {omegaEta omegaD : ℝ → ℝ} (hDeg : IsDamageDegradation omegaD)
    {etaNorm dOld dTrial : P → P → ℝ} {p q : P}
    (hOmega : 0 ≤ omegaEta (etaNorm p q))
    (hdOld : dOld p q ∈ Set.Icc (0 : ℝ) 1) (hdTrial : dTrial p q ∈ Set.Icc (0 : ℝ) 1)
    (xi : P → P → Vec2) :
    let out := stepDamageAndInfluence n s area omegaEta omegaD etaNorm dOld dTrial xi p q
    dOld p q ≤ out.1 ∧ out.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      out.2.1 ≤ damagedInfluence omegaEta omegaD (etaNorm p q) (dOld p q) := by
  dsimp only [stepDamageAndInfluence]
  have hdNew : max (dOld p q) (dTrial p q) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hdOld.1 (le_max_left _ _), max_le hdOld.2 hdTrial.2⟩
  exact ⟨le_max_left _ _, hdNew,
    hDeg.damagedInfluence_antitone hdOld.1 (le_max_left _ _) hdNew.2 hOmega⟩

end Papers.arxiv_2107_13062

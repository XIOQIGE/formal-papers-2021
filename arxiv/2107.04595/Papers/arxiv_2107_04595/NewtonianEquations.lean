module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Energy balance for
   nonholonomic nonlinear systems", arXiv:2107.04595 (v1), https://arxiv.org/abs/2107.04595.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2107_04595.HolonomicSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Newtonian Equations of Motion, Positive Definiteness, and Cartesian Reduction

Explicit second-order Newtonian equations of motion (`coeffC`, `coeffD`, `coeffE`, `coeffG`),
positive definiteness of `coeffC` at regular points, scleronomic vanishing, spatial acceleration
decomposition, equivalence with projected Newton–d'Alembert equations, and Cartesian reductions
(`arXiv:2107.04595v1`, Section 2.1, verified under standard Lean axioms).

## Main declarations

* Coefficients: `coeffC`, `coeffD`, `coeffE`, `coeffG`, `coeffC_apply`.
* Positive definiteness: `coeffC_eq_euclidDot`, `coeffC_eq_sqrtDot`, `coeffC_symm`,
  `coeffC_isHermitian`, `linearIndependent_virtualBasis`, `coeffC_posDef`, `coeffC_det_pos`,
  `coeffC_det_ne_zero`.
* Scleronomic vanishing: `partialT_config_eq_zero_of_scleronomic` and vanishing of `rheonomicEta`,
  `rheonomicZeta`, `linearB`, `scalarC`.
* Spatial acceleration & second-order equations: `contDiffAt_phasePoint_of_contDiffAt`,
  `spatialAccel`, `trajAccel_eq_spatialAccel`, `trajMomentumRate_eq_massWeight_trajAccel`,
  `massWeight_spatialAccel_dot_virtualBasis_eq`, `trajMomentumRate_dot_virtualBasis_eq`,
  `euclidDot_virtualBasis_eq_genForce`, `projected_newton_iff_vnl2`.
* Cartesian reductions: `metricG_cartesian3DSystem`, `christoffelXi_cartesian3DSystem`,
  `rheonomicEta_cartesian3DSystem`, `rheonomicZeta_cartesian3DSystem`, `coeffC_cartesian_diag`,
  `coeffC_cartesian_offDiag`, `coeffD_cartesian_eq_zero`, `coeffE_cartesian`, `coeffG_cartesian`.

## Source correspondence & errata

* Sec. 2.1 Eqs. (6)–(9) & Prop. 1 (`\label{ne}`, `main.tex:238-341`).
* Errata: In Eq. (`\label{coeffcdef}`, `main.tex:258-259`), $\sum_{\nu,\mu=1}^k$ wraps the linear
  $\alpha_\nu$ terms (multiplying by $k$ for $k \ge 2$ against Prop. 1); `coeffC` separates
  $\sum_\nu$. In Remark 1 Eq. (`\label{coeffcart}`, `main.tex:336-339`), $E_i^r$ prints unbound
  $\mu$ in $\frac{\partial\alpha_\mu}{\partial\dot q_i}$ (repaired to $\nu$ in `coeffE_cartesian`),
  and $G_i$ omits $\frac{\partial\alpha_\nu}{\partial t}$ and outer
  $\frac{\partial\alpha_\nu}{\partial\dot q_i}$ (restored in `coeffG_cartesian`).
-/

namespace Papers.arxiv_2107_04595
public section
open scoped Topology ContDiff RealInnerProductSpace

/-! ### Coefficients of the explicit second-order equations of motion -/

/-- Inertia matrix `C_i^r` of the explicit second-order nonholonomic equations of motion. -/
noncomputable def coeffC {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i r ↦ metricG sys (Fin.castAdd k i) (Fin.castAdd k r) (p.1.1, p.2) +
    ∑ ν : Fin k, (metricG sys (Fin.castAdd k i) (Fin.natAdd m ν) (p.1.1, p.2) *
      phasePartialV (α ν) r p + metricG sys (Fin.natAdd m ν) (Fin.castAdd k r) (p.1.1, p.2) *
      phasePartialV (α ν) i p) +
    ∑ ν : Fin k, ∑ μ : Fin k, metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
      phasePartialV (α μ) i p * phasePartialV (α ν) r p
/-- Quadratic-velocity Christoffel coefficient `D_i^{r,s}` of the second-order equations. -/
noncomputable def coeffD {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (i r s : Fin m) (p : PhaseTime (m + k) m) : ℝ :=
  christoffelXi sys (Fin.castAdd k r) (Fin.castAdd k s) (Fin.castAdd k i) (p.1.1, p.2) +
    ∑ ν : Fin k, christoffelXi sys (Fin.castAdd k r) (Fin.castAdd k s) (Fin.natAdd m ν)
      (p.1.1, p.2) * phasePartialV (α ν) i p
/-- Linear-velocity coefficient `E_i^r` of the explicit second-order equations of motion. -/
noncomputable def coeffE {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (i r : Fin m) (p : PhaseTime (m + k) m) : ℝ :=
  (∑ ν : Fin k, (2 * christoffelXi sys (Fin.castAdd k r) (Fin.natAdd m ν) (Fin.castAdd k i)
      (p.1.1, p.2) * α ν p + metricG sys (Fin.natAdd m ν) (Fin.castAdd k i) (p.1.1, p.2) *
      phasePartialQ (α ν) (Fin.castAdd k r) p)) +
    2 * rheonomicEta sys (Fin.castAdd k r) (Fin.castAdd k i) (p.1.1, p.2) +
    ∑ μ : Fin k, ((∑ ν : Fin k, (2 * christoffelXi sys (Fin.castAdd k r) (Fin.natAdd m ν)
        (Fin.natAdd m μ) (p.1.1, p.2) * α ν p + metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ)
        (p.1.1, p.2) * phasePartialQ (α ν) (Fin.castAdd k r) p)) +
      2 * rheonomicEta sys (Fin.castAdd k r) (Fin.natAdd m μ) (p.1.1, p.2)) *
      phasePartialV (α μ) i p
/-- Zero-order coefficient `G_i` of the explicit second-order equations of motion. -/
noncomputable def coeffG {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (i : Fin m) (p : PhaseTime (m + k) m) : ℝ :=
  (∑ ν : Fin k, ∑ μ : Fin k, (christoffelXi sys (Fin.natAdd m ν) (Fin.natAdd m μ)
      (Fin.castAdd k i) (p.1.1, p.2) * α ν p * α μ p + metricG sys (Fin.natAdd m ν)
      (Fin.castAdd k i) (p.1.1, p.2) * α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p)) +
    (∑ ν : Fin k, (2 * rheonomicEta sys (Fin.natAdd m ν) (Fin.castAdd k i) (p.1.1, p.2) * α ν p +
      metricG sys (Fin.natAdd m ν) (Fin.castAdd k i) (p.1.1, p.2) * phasePartialT (α ν) p)) +
    rheonomicZeta sys (Fin.castAdd k i) (p.1.1, p.2) +
    ∑ q' : Fin k, ((∑ ν : Fin k, ∑ μ : Fin k, (christoffelXi sys (Fin.natAdd m ν) (Fin.natAdd m μ)
        (Fin.natAdd m q') (p.1.1, p.2) * α ν p * α μ p + metricG sys (Fin.natAdd m ν)
        (Fin.natAdd m q') (p.1.1, p.2) * α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p)) +
      (∑ ν : Fin k, (2 * rheonomicEta sys (Fin.natAdd m ν) (Fin.natAdd m q') (p.1.1, p.2) * α ν p +
        metricG sys (Fin.natAdd m ν) (Fin.natAdd m q') (p.1.1, p.2) * phasePartialT (α ν) p)) +
      rheonomicZeta sys (Fin.natAdd m q') (p.1.1, p.2)) * phasePartialV (α q') i p

section CoeffAPI
variable {N m k : ℕ} (sys : HolonomicSystem N (m + k)) (α : Fin k → PhaseTime (m + k) m → ℝ)
  (p : PhaseTime (m + k) m)
/-- Definitional formula for `coeffC`. -/
theorem coeffC_def : coeffC sys α p = Matrix.of fun i r ↦
    metricG sys (Fin.castAdd k i) (Fin.castAdd k r) (p.1.1, p.2) +
      ∑ ν : Fin k, (metricG sys (Fin.castAdd k i) (Fin.natAdd m ν) (p.1.1, p.2) *
        phasePartialV (α ν) r p + metricG sys (Fin.natAdd m ν) (Fin.castAdd k r) (p.1.1, p.2) *
        phasePartialV (α ν) i p) +
      ∑ ν : Fin k, ∑ μ : Fin k, metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
        phasePartialV (α μ) i p * phasePartialV (α ν) r p := by rfl
/-- Entrywise formula for `coeffC`. -/
@[simp, grind =] theorem coeffC_apply (i r : Fin m) : coeffC sys α p i r =
    metricG sys (Fin.castAdd k i) (Fin.castAdd k r) (p.1.1, p.2) +
      ∑ ν : Fin k, (metricG sys (Fin.castAdd k i) (Fin.natAdd m ν) (p.1.1, p.2) *
        phasePartialV (α ν) r p + metricG sys (Fin.natAdd m ν) (Fin.castAdd k r) (p.1.1, p.2) *
        phasePartialV (α ν) i p) +
      ∑ ν : Fin k, ∑ μ : Fin k, metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
        phasePartialV (α μ) i p * phasePartialV (α ν) r p := by rfl
/-- Definitional formula for `coeffD`. -/
theorem coeffD_def (i r s : Fin m) : coeffD sys α i r s p =
    christoffelXi sys (Fin.castAdd k r) (Fin.castAdd k s) (Fin.castAdd k i) (p.1.1, p.2) +
      ∑ ν : Fin k, christoffelXi sys (Fin.castAdd k r) (Fin.castAdd k s) (Fin.natAdd m ν)
        (p.1.1, p.2) * phasePartialV (α ν) i p := by rfl
/-- Definitional formula for `coeffE`. -/
theorem coeffE_def (i r : Fin m) : coeffE sys α i r p =
    (∑ ν : Fin k, (2 * christoffelXi sys (Fin.castAdd k r) (Fin.natAdd m ν) (Fin.castAdd k i)
        (p.1.1, p.2) * α ν p + metricG sys (Fin.natAdd m ν) (Fin.castAdd k i) (p.1.1, p.2) *
        phasePartialQ (α ν) (Fin.castAdd k r) p)) +
      2 * rheonomicEta sys (Fin.castAdd k r) (Fin.castAdd k i) (p.1.1, p.2) +
      ∑ μ : Fin k, ((∑ ν : Fin k, (2 * christoffelXi sys (Fin.castAdd k r) (Fin.natAdd m ν)
          (Fin.natAdd m μ) (p.1.1, p.2) * α ν p + metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ)
          (p.1.1, p.2) * phasePartialQ (α ν) (Fin.castAdd k r) p)) +
        2 * rheonomicEta sys (Fin.castAdd k r) (Fin.natAdd m μ) (p.1.1, p.2)) *
        phasePartialV (α μ) i p := by rfl
/-- Definitional formula for `coeffG`. -/
theorem coeffG_def (i : Fin m) : coeffG sys α i p =
    (∑ ν : Fin k, ∑ μ : Fin k, (christoffelXi sys (Fin.natAdd m ν) (Fin.natAdd m μ)
        (Fin.castAdd k i) (p.1.1, p.2) * α ν p * α μ p + metricG sys (Fin.natAdd m ν)
        (Fin.castAdd k i) (p.1.1, p.2) * α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p)) +
      (∑ ν : Fin k, (2 * rheonomicEta sys (Fin.natAdd m ν) (Fin.castAdd k i) (p.1.1, p.2) * α ν p +
        metricG sys (Fin.natAdd m ν) (Fin.castAdd k i) (p.1.1, p.2) * phasePartialT (α ν) p)) +
      rheonomicZeta sys (Fin.castAdd k i) (p.1.1, p.2) +
      ∑ q' : Fin k, ((∑ ν : Fin k, ∑ μ : Fin k, (christoffelXi sys (Fin.natAdd m ν)
          (Fin.natAdd m μ) (Fin.natAdd m q') (p.1.1, p.2) * α ν p * α μ p +
          metricG sys (Fin.natAdd m ν) (Fin.natAdd m q') (p.1.1, p.2) * α μ p *
          phasePartialQ (α ν) (Fin.natAdd m μ) p)) +
        (∑ ν : Fin k, (2 * rheonomicEta sys (Fin.natAdd m ν) (Fin.natAdd m q') (p.1.1, p.2) *
          α ν p + metricG sys (Fin.natAdd m ν) (Fin.natAdd m q') (p.1.1, p.2) *
          phasePartialT (α ν) p)) +
        rheonomicZeta sys (Fin.natAdd m q') (p.1.1, p.2)) * phasePartialV (α q') i p := by rfl
end CoeffAPI

/-! ### Positive definiteness of `coeffC` and scleronomic vanishing -/

private noncomputable def localMassWeightCLE {N : ℕ} {M : Fin N → ℝ} (hM : ∀ a, M a ≠ 0) :
    ParticleSpace N ≃L[ℝ] ParticleSpace N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := massWeight M, invFun := massWeight (fun a ↦ (M a)⁻¹)
      left_inv := fun U ↦ by ext a i; simp [massWeight_apply, ← mul_assoc, inv_mul_cancel₀ (hM a)]
      right_inv := fun U ↦ by ext a i; simp [massWeight_apply, ← mul_assoc, mul_inv_cancel₀ (hM a)]
      map_add' := fun U V ↦ by ext a i; simp [massWeight_apply, smul_add]
      map_smul' := fun c U ↦ by ext a i; simp [massWeight_apply, smul_comm c] }
private lemma euclidDot_massWeight_partialQ {N n : ℕ} (sys : HolonomicSystem N n)
    (a b : Fin n) (pc : ConfigTime n) :
    euclidDot (massWeight sys.mass (partialQ sys.config a pc)) (partialQ sys.config b pc) =
      metricG sys a b pc := by rw [metricG_def, partialQ_massWeight_fn]

/-- Gram representation of `coeffC` as mass-weighted pairing of virtual basis vectors. -/
theorem coeffC_eq_euclidDot {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) (i r : Fin m) :
    coeffC sys α p i r =
      euclidDot (massWeight sys.mass (virtualBasis sys α r p)) (virtualBasis sys α i p) := by
  let e := localMassWeightCLE (fun a ↦ (sys.mass_pos a).ne')
  have hm : massWeight sys.mass (virtualBasis sys α r p) =
      massWeight sys.mass (partialQ sys.config (Fin.castAdd k r) (p.1.1, p.2)) +
        ∑ ν : Fin k, phasePartialV (α ν) r p •
          massWeight sys.mass (partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2)) := by
    change e (virtualBasis sys α r p) = _; rw [virtualBasis_def, map_add, map_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ map_smul e _ _
  rw [hm, virtualBasis_def]
  simp only [euclidDot_add_left, euclidDot_add_right, euclidDot_sum_left, euclidDot_sum_right,
    euclidDot_smul_left, euclidDot_smul_right, euclidDot_massWeight_partialQ, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib]
  rw [metricG_symm sys (p.1.1, p.2) (Fin.castAdd k r) (Fin.castAdd k i)]
  have hlin1 : ∑ μ : Fin k, phasePartialV (α μ) i p *
      metricG sys (Fin.castAdd k r) (Fin.natAdd m μ) (p.1.1, p.2) =
      ∑ ν : Fin k, metricG sys (Fin.natAdd m ν) (Fin.castAdd k r) (p.1.1, p.2) *
        phasePartialV (α ν) i p := Finset.sum_congr rfl fun _ _ ↦ by rw [metricG_symm, mul_comm]
  have hlin2 : ∑ ν : Fin k, phasePartialV (α ν) r p *
      metricG sys (Fin.natAdd m ν) (Fin.castAdd k i) (p.1.1, p.2) =
      ∑ ν : Fin k, metricG sys (Fin.castAdd k i) (Fin.natAdd m ν) (p.1.1, p.2) *
        phasePartialV (α ν) r p := Finset.sum_congr rfl fun _ _ ↦ by rw [metricG_symm, mul_comm]
  have hquad : (∑ μ : Fin k, ∑ ν : Fin k, phasePartialV (α μ) i p * (phasePartialV (α ν) r p *
        metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2))) =
      ∑ ν : Fin k, ∑ μ : Fin k, metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
        phasePartialV (α μ) i p * phasePartialV (α ν) r p :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [coeffC_apply, hlin1, hlin2, hquad, Finset.sum_add_distrib]; ring
/-- Square-root mass-weighted Gram representation of `coeffC`. -/
theorem coeffC_eq_sqrtDot {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) (i r : Fin m) :
    coeffC sys α p i r = euclidDot (sqrtMassWeight sys.mass (virtualBasis sys α i p))
      (sqrtMassWeight sys.mass (virtualBasis sys α r p)) := by
  rw [coeffC_eq_euclidDot, euclidDot_massWeight_eq_sqrt, euclidDot_comm]
/-- Symmetry `C_i^r = C_r^i` of the inertia matrix `coeffC`. -/
theorem coeffC_symm {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) (i r : Fin m) :
    coeffC sys α p i r = coeffC sys α p r i := by
  rw [coeffC_eq_sqrtDot, euclidDot_comm, ← coeffC_eq_sqrtDot]
/-- The inertia matrix `coeffC sys α p` is Hermitian (symmetric over `ℝ`). -/
theorem coeffC_isHermitian {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) :
    (coeffC sys α p).IsHermitian := by
  ext i r; simp only [Matrix.conjTranspose_apply, star_trivial]; exact coeffC_symm sys α p r i
/-- At a regular configuration-time point, the virtual basis vectors `X_r` are linearly
independent over `ℝ`. -/
theorem linearIndependent_virtualBasis {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) {p : PhaseTime (m + k) m}
    (hreg : sys.IsRegularAt (p.1.1, p.2)) :
    LinearIndependent ℝ (fun r : Fin m ↦ virtualBasis sys α r p) := by
  rw [HolonomicSystem.isRegularAt_iff] at hreg; rw [Fintype.linearIndependent_iff]; intro c hc r
  let d : Fin (m + k) → ℝ := liftVel c (fun ν ↦ ∑ i : Fin m, c i * phasePartialV (α ν) i p)
  have hd : ∑ j : Fin (m + k), d j • partialQ sys.config j (p.1.1, p.2) = 0 := by
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin m, d (Fin.castAdd k i) • partialQ sys.config (Fin.castAdd k i)
        (p.1.1, p.2)) = ∑ i : Fin m, c i • partialQ sys.config (Fin.castAdd k i) (p.1.1, p.2) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [d]
    have h2 : (∑ ν : Fin k, d (Fin.natAdd m ν) • partialQ sys.config (Fin.natAdd m ν)
        (p.1.1, p.2)) = ∑ i : Fin m, c i • ∑ ν : Fin k, phasePartialV (α ν) i p •
          partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2) := by
      simp only [d, liftVel_natAdd, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    rw [h1, h2, ← Finset.sum_add_distrib]; simpa [virtualBasis_def, smul_add] using hc
  simpa [d] using Fintype.linearIndependent_iff.mp hreg d hd (Fin.castAdd k r)
/-- At every regular configuration-time point, `coeffC sys α p` is positive definite. -/
theorem coeffC_posDef {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) {p : PhaseTime (m + k) m}
    (hreg : sys.IsRegularAt (p.1.1, p.2)) : (coeffC sys α p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (coeffC_isHermitian sys α p) fun x hx ↦ ?_
  let W : ParticleSpace N := ∑ i : Fin m, x i • sqrtMassWeight sys.mass (virtualBasis sys α i p)
  have hquad : star x ⬝ᵥ (coeffC sys α p).mulVec x = euclidDot W W := by
    simp only [W, euclidDot_sum_left, euclidDot_sum_right, euclidDot_smul_left,
      euclidDot_smul_right, ← coeffC_eq_sqrtDot, star_trivial, dotProduct, Matrix.mulVec,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [coeffC_symm]; ring
  rw [hquad]; refine lt_of_le_of_ne (euclidDot_self_nonneg W) (Ne.symm fun h0 ↦ ?_)
  let es := localMassWeightCLE (fun a ↦ (Real.sqrt_pos.mpr (sys.mass_pos a)).ne')
  have hli : LinearIndependent ℝ
      (fun i : Fin m ↦ sqrtMassWeight sys.mass (virtualBasis sys α i p)) := by
    have heq : (fun i : Fin m ↦ sqrtMassWeight sys.mass (virtualBasis sys α i p)) =
        fun i ↦ es (virtualBasis sys α i p) := by ext i a c; simp [es, localMassWeightCLE]
    rw [heq]; exact (linearIndependent_virtualBasis sys α hreg).map' es.toLinearMap
      (LinearEquiv.ker es.toLinearEquiv)
  exact hx (funext fun i ↦ Fintype.linearIndependent_iff.mp hli x
    ((euclidDot_self_eq_zero_iff W).mp h0) i)
/-- Strict positivity of `det (coeffC sys α p)` at a regular point. -/
theorem coeffC_det_pos {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) {p : PhaseTime (m + k) m}
    (hreg : sys.IsRegularAt (p.1.1, p.2)) : 0 < (coeffC sys α p).det :=
  (coeffC_posDef sys α hreg).det_pos
/-- Nonvanishing of `det (coeffC sys α p)` at a regular point. -/
theorem coeffC_det_ne_zero {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) {p : PhaseTime (m + k) m}
    (hreg : sys.IsRegularAt (p.1.1, p.2)) : (coeffC sys α p).det ≠ 0 :=
  (coeffC_det_pos sys α hreg).ne'

/-- Vanishing of `partialT sys.config` for a scleronomic configuration map. -/
theorem partialT_config_eq_zero_of_scleronomic {N n : ℕ} (sys : HolonomicSystem N n)
    {X₀ : (Fin n → ℝ) → ParticleSpace N} (h : sys.config = fun pc ↦ X₀ pc.1)
    (pc : ConfigTime n) : partialT sys.config pc = 0 := by
  rw [partialT_apply, h]
  by_cases hX : DifferentiableAt ℝ X₀ pc.1
  · have hc : HasFDerivAt (fun x : ConfigTime n ↦ X₀ x.1)
        ((fderiv ℝ X₀ pc.1).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)) pc :=
      hX.hasFDerivAt.comp pc (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).hasFDerivAt
    simp [hc.fderiv]
  · have hι : DifferentiableAt ℝ (fun q : Fin n → ℝ ↦ (q, pc.2)) pc.1 :=
      differentiableAt_id.prodMk (differentiableAt_const pc.2)
    have hnot : ¬ DifferentiableAt ℝ (fun x : ConfigTime n ↦ X₀ x.1) pc := fun hd ↦
      hX (by simpa [Function.comp_def] using hd.comp pc.1 hι)
    simp [fderiv_zero_of_not_differentiableAt hnot]
/-- Vanishing of `rheonomicEta` when `partialT sys.config` vanishes identically. -/
theorem rheonomicEta_eq_zero_of_partialT_eq_zero {N n : ℕ} (sys : HolonomicSystem N n)
    (h : ∀ pc : ConfigTime n, partialT sys.config pc = 0) (i j : Fin n) (pc : ConfigTime n) :
    rheonomicEta sys i j pc = 0 := by
  have hz : partialT (fun x ↦ massWeight sys.mass (sys.config x)) = 0 := by
    ext x a c; simp [partialT_massWeight_fn, h x]
  simp [rheonomicEta_def, hz, partialQ_apply]
/-- Vanishing of `rheonomicEta` for a scleronomic system. -/
theorem rheonomicEta_eq_zero_of_scleronomic {N n : ℕ} (sys : HolonomicSystem N n)
    {X₀ : (Fin n → ℝ) → ParticleSpace N} (h : sys.config = fun pc ↦ X₀ pc.1)
    (i j : Fin n) (pc : ConfigTime n) : rheonomicEta sys i j pc = 0 :=
  rheonomicEta_eq_zero_of_partialT_eq_zero sys (partialT_config_eq_zero_of_scleronomic sys h) i j pc
/-- Vanishing of `rheonomicZeta` when `partialT sys.config` vanishes identically. -/
theorem rheonomicZeta_eq_zero_of_partialT_eq_zero {N n : ℕ} (sys : HolonomicSystem N n)
    (h : ∀ pc : ConfigTime n, partialT sys.config pc = 0) (i : Fin n) (pc : ConfigTime n) :
    rheonomicZeta sys i pc = 0 := by
  have hz : partialT (fun x ↦ massWeight sys.mass (sys.config x)) = 0 := by
    ext x a c; simp [partialT_massWeight_fn, h x]
  simp [rheonomicZeta_def, hz, partialT_apply]
/-- Vanishing of `rheonomicZeta` for a scleronomic system. -/
theorem rheonomicZeta_eq_zero_of_scleronomic {N n : ℕ} (sys : HolonomicSystem N n)
    {X₀ : (Fin n → ℝ) → ParticleSpace N} (h : sys.config = fun pc ↦ X₀ pc.1)
    (i : Fin n) (pc : ConfigTime n) : rheonomicZeta sys i pc = 0 :=
  rheonomicZeta_eq_zero_of_partialT_eq_zero sys (partialT_config_eq_zero_of_scleronomic sys h) i pc
/-- Vanishing of `linearB` when `partialT sys.config` vanishes at `pc`. -/
theorem linearB_eq_zero_of_partialT_eq_zero {N n : ℕ} (sys : HolonomicSystem N n)
    {pc : ConfigTime n} (h : partialT sys.config pc = 0) (i : Fin n) : linearB sys i pc = 0 := by
  simp [linearB_def, h]
/-- Vanishing of `linearB` for a scleronomic system. -/
theorem linearB_eq_zero_of_scleronomic {N n : ℕ} (sys : HolonomicSystem N n)
    {X₀ : (Fin n → ℝ) → ParticleSpace N} (h : sys.config = fun pc ↦ X₀ pc.1)
    (i : Fin n) (pc : ConfigTime n) : linearB sys i pc = 0 :=
  linearB_eq_zero_of_partialT_eq_zero sys (partialT_config_eq_zero_of_scleronomic sys h pc) i
/-- Vanishing of `scalarC` when `partialT sys.config` vanishes at `pc`. -/
theorem scalarC_eq_zero_of_partialT_eq_zero {N n : ℕ} (sys : HolonomicSystem N n)
    {pc : ConfigTime n} (h : partialT sys.config pc = 0) : scalarC sys pc = 0 := by
  simp [scalarC_def, h]
/-- Vanishing of `scalarC` for a scleronomic system. -/
theorem scalarC_eq_zero_of_scleronomic {N n : ℕ} (sys : HolonomicSystem N n)
    {X₀ : (Fin n → ℝ) → ParticleSpace N} (h : sys.config = fun pc ↦ X₀ pc.1)
    (pc : ConfigTime n) : scalarC sys pc = 0 :=
  scalarC_eq_zero_of_partialT_eq_zero sys (partialT_config_eq_zero_of_scleronomic sys h pc)

/-! ### Spatial acceleration decomposition and second-order equations of motion -/

private lemma coord_deriv_contDiffAt {n : ℕ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (j : Fin n) : ContDiffAt ℝ 1 (fun s ↦ deriv (fun u ↦ q u j) s) t := by
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hqj : ContDiffAt ℝ (1 + 1) (π ∘ q) t := π.contDiff.contDiffAt.comp t hq
  have hf : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ (fun u ↦ q u j) s 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t (hqj.fderiv_right le_rfl)
  simpa only [fderiv_apply_one_eq_deriv] using hf
private lemma indepVel_differentiableAt {m k : ℕ} {q : ℝ → Fin (m + k) → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) : DifferentiableAt ℝ (indepVel q) t := by
  rw [show indepVel q = fun s r ↦ deriv (fun u ↦ q u (Fin.castAdd k r)) s from
    funext fun s ↦ indepVel_def q s]
  exact differentiableAt_pi.mpr fun r ↦
    (coord_deriv_contDiffAt hq (Fin.castAdd k r)).differentiableAt one_ne_zero
/-- Local `C^1` smoothness of the reduced phase-time curve `phasePoint q` for `C^2` `q`. -/
theorem contDiffAt_phasePoint_of_contDiffAt {m k : ℕ} {q : ℝ → Fin (m + k) → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) : ContDiffAt ℝ 1 (phasePoint q) t := by
  rw [show phasePoint q = fun s ↦ ((q s, indepVel q s), s) from funext (phasePoint_def q)]
  have hv : ContDiffAt ℝ 1 (indepVel q) t := by
    rw [show indepVel q = fun s r ↦ deriv (fun u ↦ q u (Fin.castAdd k r)) s from
      funext fun s ↦ indepVel_def q s]
    exact contDiffAt_pi.mpr fun r ↦ coord_deriv_contDiffAt hq (Fin.castAdd k r)
  exact ((hq.of_le (by simp)).prodMk hv).prodMk contDiffAt_id

/-- Explicit spatial acceleration `Ẍ(q, q̇, q̈, t)` under constraints `α`. -/
noncomputable def spatialAccel {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) (accel : Fin m → ℝ) :
    ParticleSpace N :=
  virtualDisp sys α p accel +
    (∑ r : Fin m, ∑ s : Fin m, (p.1.2 r * p.1.2 s) •
      partialQ (partialQ sys.config (Fin.castAdd k s)) (Fin.castAdd k r) (p.1.1, p.2)) +
    (∑ r : Fin m, p.1.2 r • ((∑ ν : Fin k, ((2 * α ν p) •
        partialQ (partialQ sys.config (Fin.natAdd m ν)) (Fin.castAdd k r) (p.1.1, p.2) +
        phasePartialQ (α ν) (Fin.castAdd k r) p • partialQ sys.config (Fin.natAdd m ν)
          (p.1.1, p.2))) +
      (2 : ℝ) • partialQ (partialT sys.config) (Fin.castAdd k r) (p.1.1, p.2))) +
    (∑ ν : Fin k, ∑ μ : Fin k, ((α ν p * α μ p) •
      partialQ (partialQ sys.config (Fin.natAdd m μ)) (Fin.natAdd m ν) (p.1.1, p.2) +
      (α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p) •
        partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2))) +
    (∑ ν : Fin k, ((2 * α ν p) • partialQ (partialT sys.config) (Fin.natAdd m ν) (p.1.1, p.2) +
      phasePartialT (α ν) p • partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2))) +
    partialT (partialT sys.config) (p.1.1, p.2)
/-- Definitional formula for `spatialAccel`. -/
theorem spatialAccel_def {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) (accel : Fin m → ℝ) :
    spatialAccel sys α p accel =
      virtualDisp sys α p accel +
        (∑ r : Fin m, ∑ s : Fin m, (p.1.2 r * p.1.2 s) •
          partialQ (partialQ sys.config (Fin.castAdd k s)) (Fin.castAdd k r) (p.1.1, p.2)) +
        (∑ r : Fin m, p.1.2 r • ((∑ ν : Fin k, ((2 * α ν p) •
            partialQ (partialQ sys.config (Fin.natAdd m ν)) (Fin.castAdd k r) (p.1.1, p.2) +
            phasePartialQ (α ν) (Fin.castAdd k r) p • partialQ sys.config (Fin.natAdd m ν)
              (p.1.1, p.2))) +
          (2 : ℝ) • partialQ (partialT sys.config) (Fin.castAdd k r) (p.1.1, p.2))) +
        (∑ ν : Fin k, ∑ μ : Fin k, ((α ν p * α μ p) •
          partialQ (partialQ sys.config (Fin.natAdd m μ)) (Fin.natAdd m ν) (p.1.1, p.2) +
          (α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p) •
            partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2))) +
        (∑ ν : Fin k, ((2 * α ν p) • partialQ (partialT sys.config) (Fin.natAdd m ν) (p.1.1, p.2) +
          phasePartialT (α ν) p • partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2))) +
        partialT (partialT sys.config) (p.1.1, p.2) := by rfl

/-- Trajectory acceleration equals `spatialAccel` along a `C^2` constrained trajectory. -/
theorem trajAccel_eq_spatialAccel {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (hIt : I ∈ 𝓝 t) (hq : ContDiffAt ℝ 2 q t)
    (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 1 (α ν) (phasePoint q t)) :
    trajAccel sys q t = spatialAccel sys α (phasePoint q t) (indepAccel q t) := by
  have ht : t ∈ I := mem_of_mem_nhds hIt
  have hqd : DifferentiableAt ℝ q t := hq.differentiableAt (by simp)
  have hvd : DifferentiableAt ℝ (indepVel q) t := indepVel_differentiableAt hq
  have hev : (fun s ↦ configVel sys (fullPhasePoint q s)) =ᶠ[𝓝 t] fun s ↦
      (∑ r : Fin m, indepVel q s r • partialQ sys.config (Fin.castAdd k r) (q s, s)) +
        (∑ ν : Fin k, α ν (phasePoint q s) • partialQ sys.config (Fin.natAdd m ν) (q s, s)) +
        partialT sys.config (q s, s) := by
    filter_upwards [hIt] with s hs
    rw [configVel_def, fullPhasePoint_eq_of_satisfiesConstraints hcon hs]
    simp only [Fin.sum_univ_add, liftVel_castAdd, liftVel_natAdd]
  have hdQ := fun j ↦ hasDerivAt_comp_configTime (differentiableAt_partialQ j hsys) hqd hcon ht
  have hdT := hasDerivAt_comp_configTime (differentiableAt_partialT hsys) hqd hcon ht
  have hdv : ∀ r : Fin m, HasDerivAt (fun s ↦ indepVel q s r) (indepAccel q t r) t := fun r ↦ by
    rw [indepAccel_apply]
    simpa only [indepVel_apply] using (differentiableAt_pi.mp hvd r).hasDerivAt
  have hdα := fun ν ↦
    hasDerivAt_comp_phaseTime_real ((hα ν).differentiableAt one_ne_zero) hqd hvd hcon ht
  have hs1 : HasDerivAt
      (fun s ↦ ∑ r : Fin m, indepVel q s r • partialQ sys.config (Fin.castAdd k r) (q s, s)) _ t :=
    (show (fun s ↦ ∑ r : Fin m, indepVel q s r • partialQ sys.config (Fin.castAdd k r) (q s, s)) =
      ∑ r : Fin m, fun s ↦ indepVel q s r • partialQ sys.config (Fin.castAdd k r) (q s, s) by
      ext s; simp) ▸ HasDerivAt.sum fun r _ ↦ (hdv r).smul (hdQ (Fin.castAdd k r))
  have hs2 : HasDerivAt
      (fun s ↦ ∑ ν : Fin k, α ν (phasePoint q s) • partialQ sys.config (Fin.natAdd m ν) (q s, s))
      _ t :=
    (show (fun s ↦ ∑ ν : Fin k, α ν (phasePoint q s) •
        partialQ sys.config (Fin.natAdd m ν) (q s, s)) =
      ∑ ν : Fin k, fun s ↦ α ν (phasePoint q s) •
        partialQ sys.config (Fin.natAdd m ν) (q s, s) by ext s; simp) ▸
      HasDerivAt.sum fun ν _ ↦ (hdα ν).smul (hdQ (Fin.natAdd m ν))
  rw [trajAccel_def, hev.deriv_eq]
  refine (((hs1.add hs2).add hdT).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv.trans ?_
  have hcl_rs := fun r s : Fin m ↦ partialQ_comm hsys (Fin.castAdd k s) (Fin.castAdd k r)
  have hcl_rν := fun (r : Fin m) (ν : Fin k) ↦ partialQ_comm hsys (Fin.natAdd m ν) (Fin.castAdd k r)
  have hcl_νμ := fun ν μ : Fin k ↦ partialQ_comm hsys (Fin.natAdd m μ) (Fin.natAdd m ν)
  have hclT := fun a : Fin (m + k) ↦ (partialQ_partialT_comm hsys a).symm
  simp only [hcl_rs, hcl_rν, hcl_νμ, hclT, spatialAccel_def, virtualDisp_def, virtualBasis_def,
    phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd]
  ext a c
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    WithLp.ofLp_sum, smul_eq_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib]
  have hsw1 : (∑ ν : Fin k, ∑ r : Fin m, indepAccel q t r * phasePartialV (α ν) r (phasePoint q t) *
        (partialQ sys.config (Fin.natAdd m ν) (q t, t) a).ofLp c) =
      ∑ r : Fin m, ∑ ν : Fin k, indepAccel q t r * (phasePartialV (α ν) r (phasePoint q t) *
        (partialQ sys.config (Fin.natAdd m ν) (q t, t) a).ofLp c) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hsw2 : (∑ ν : Fin k, ∑ r : Fin m, α ν (phasePoint q t) * (indepVel q t r *
        (partialQ (partialQ sys.config (Fin.natAdd m ν)) (Fin.castAdd k r) (q t, t) a).ofLp c)) =
      ∑ r : Fin m, ∑ ν : Fin k, indepVel q t r * (α ν (phasePoint q t) *
        (partialQ (partialQ sys.config (Fin.natAdd m ν)) (Fin.castAdd k r) (q t, t) a).ofLp c) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hsw3 : (∑ ν : Fin k, ∑ r : Fin m, indepVel q t r *
        phasePartialQ (α ν) (Fin.castAdd k r) (phasePoint q t) *
        (partialQ sys.config (Fin.natAdd m ν) (q t, t) a).ofLp c) =
      ∑ r : Fin m, ∑ ν : Fin k, indepVel q t r *
        (phasePartialQ (α ν) (Fin.castAdd k r) (phasePoint q t) *
        (partialQ sys.config (Fin.natAdd m ν) (q t, t) a).ofLp c) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hdbl1 : (∑ r : Fin m, ∑ ν : Fin k, indepVel q t r * (2 * α ν (phasePoint q t) *
        (partialQ (partialQ sys.config (Fin.natAdd m ν)) (Fin.castAdd k r) (q t, t) a).ofLp c)) =
      2 * ∑ r : Fin m, ∑ ν : Fin k, indepVel q t r * (α ν (phasePoint q t) *
        (partialQ (partialQ sys.config (Fin.natAdd m ν)) (Fin.castAdd k r) (q t, t) a).ofLp c) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  have hdbl2 : (∑ r : Fin m, indepVel q t r *
        (2 * (partialQ (partialT sys.config) (Fin.castAdd k r) (q t, t) a).ofLp c)) =
      2 * ∑ r : Fin m, indepVel q t r *
        (partialQ (partialT sys.config) (Fin.castAdd k r) (q t, t) a).ofLp c := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdbl3 : (∑ ν : Fin k, 2 * α ν (phasePoint q t) *
        (partialQ (partialT sys.config) (Fin.natAdd m ν) (q t, t) a).ofLp c) =
      2 * ∑ ν : Fin k, α ν (phasePoint q t) *
        (partialQ (partialT sys.config) (Fin.natAdd m ν) (q t, t) a).ofLp c := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [← mul_assoc] at *; linarith [hsw1, hsw2, hsw3, hdbl1, hdbl2, hdbl3]
/-- Rate of change of linear momentum equals mass-weighted acceleration: `Q̇ = Ẍ^{(M)}`. -/
theorem trajMomentumRate_eq_massWeight_trajAccel {N n : ℕ} (sys : HolonomicSystem N n)
    (q : ℝ → Fin n → ℝ) (t : ℝ) :
    trajMomentumRate sys q t = massWeight sys.mass (trajAccel sys q t) := by
  let e := localMassWeightCLE (fun a ↦ (sys.mass_pos a).ne')
  rw [trajMomentumRate_def, trajAccel_def,
    show trajMomentum sys q = fun s ↦ e (configVel sys (fullPhasePoint q s)) from
      funext fun s ↦ (trajMomentum_def sys q s).trans (linearMomentum_def sys _)]
  change deriv (fun s ↦ e (configVel sys (fullPhasePoint q s))) t =
    e (deriv (fun s ↦ configVel sys (fullPhasePoint q s)) t)
  by_cases hd : DifferentiableAt ℝ (fun s ↦ configVel sys (fullPhasePoint q s)) t
  · exact (e.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun s ↦ e (configVel sys (fullPhasePoint q s))) t :=
      fun hm ↦ hd (((e.symm.toContinuousLinearMap.differentiableAt
        (x := e (configVel sys (fullPhasePoint q t)))).comp t hm).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦
          (e.symm_apply_apply (configVel sys (fullPhasePoint q s))).symm))
    simp [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnot]
/-- Projection of `massWeight sys.mass (spatialAccel sys α p accel)` onto `virtualBasis sys α i p`
gives the explicit second-order polynomial in `accel` and `p.1.2`. -/
theorem massWeight_spatialAccel_dot_virtualBasis_eq {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m)
    (accel : Fin m → ℝ) (i : Fin m) :
    euclidDot (massWeight sys.mass (spatialAccel sys α p accel)) (virtualBasis sys α i p) =
      ∑ r : Fin m, (coeffC sys α p i r * accel r +
        (∑ s : Fin m, coeffD sys α i r s p * p.1.2 r * p.1.2 s) +
        coeffE sys α i r p * p.1.2 r) + coeffG sys α i p := by
  let e := localMassWeightCLE (fun a ↦ (sys.mass_pos a).ne')
  have hpair : ∀ U : ParticleSpace N, euclidDot (massWeight sys.mass U) (virtualBasis sys α i p) =
      euclidDot (massWeight sys.mass U) (partialQ sys.config (Fin.castAdd k i) (p.1.1, p.2)) +
        ∑ q' : Fin k, euclidDot (massWeight sys.mass U)
          (partialQ sys.config (Fin.natAdd m q') (p.1.1, p.2)) * phasePartialV (α q') i p := by
    intro U; rw [virtualBasis_def, euclidDot_add_right, euclidDot_sum_right]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [euclidDot_smul_right, mul_comm]
  have hm_add : ∀ U V : ParticleSpace N,
      massWeight sys.mass (U + V) = massWeight sys.mass U + massWeight sys.mass V := map_add e
  have hm_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ParticleSpace N),
      massWeight sys.mass (∑ x ∈ s, f x) = ∑ x ∈ s, massWeight sys.mass (f x) :=
    fun s f ↦ map_sum e f s
  have hm_smul : ∀ (c : ℝ) U, massWeight sys.mass (c • U) = c • massWeight sys.mass U := map_smul e
  have hdot_C : euclidDot (massWeight sys.mass (virtualDisp sys α p accel))
      (virtualBasis sys α i p) = ∑ r : Fin m, coeffC sys α p i r * accel r := by
    rw [virtualDisp_def, hm_sum, euclidDot_sum_left]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [hm_smul, euclidDot_smul_left, coeffC_eq_euclidDot, mul_comm]
  have hxi : ∀ a b c : Fin (m + k),
      euclidDot (massWeight sys.mass (partialQ (partialQ sys.config b) a (p.1.1, p.2)))
        (partialQ sys.config c (p.1.1, p.2)) = christoffelXi sys a b c (p.1.1, p.2) :=
    fun a b c ↦ by
      rw [christoffelXi_def, show partialQ (fun x ↦ massWeight sys.mass (sys.config x)) b =
        fun x ↦ massWeight sys.mass (partialQ sys.config b x) from
          funext (partialQ_massWeight_fn sys sys.config b), partialQ_massWeight_fn]
  have heta : ∀ a c : Fin (m + k),
      euclidDot (massWeight sys.mass (partialQ (partialT sys.config) a (p.1.1, p.2)))
        (partialQ sys.config c (p.1.1, p.2)) = rheonomicEta sys a c (p.1.1, p.2) := fun a c ↦ by
    rw [rheonomicEta_def, show partialT (fun x ↦ massWeight sys.mass (sys.config x)) =
      fun x ↦ massWeight sys.mass (partialT sys.config x) from
        funext (partialT_massWeight_fn sys sys.config), partialQ_massWeight_fn]
  have hzeta : ∀ c : Fin (m + k),
      euclidDot (massWeight sys.mass (partialT (partialT sys.config) (p.1.1, p.2)))
        (partialQ sys.config c (p.1.1, p.2)) = rheonomicZeta sys c (p.1.1, p.2) := fun c ↦ by
    rw [rheonomicZeta_def, show partialT (fun x ↦ massWeight sys.mass (sys.config x)) =
      fun x ↦ massWeight sys.mass (partialT sys.config x) from
        funext (partialT_massWeight_fn sys sys.config), partialT_massWeight_fn]
  rw [spatialAccel_def, hm_add, hm_add, hm_add, hm_add, hm_add]
  simp only [euclidDot_add_left, hdot_C]
  have h_D : euclidDot (massWeight sys.mass (∑ r : Fin m, ∑ s : Fin m, (p.1.2 r * p.1.2 s) •
        partialQ (partialQ sys.config (Fin.castAdd k s)) (Fin.castAdd k r) (p.1.1, p.2)))
      (virtualBasis sys α i p) =
      ∑ r : Fin m, ∑ s : Fin m, coeffD sys α i r s p * p.1.2 r * p.1.2 s := by
    simp only [hm_sum, hm_smul, euclidDot_sum_left, euclidDot_smul_left, hpair, hxi]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [coeffD_def]; ring
  have h_E : euclidDot (massWeight sys.mass (∑ r : Fin m, p.1.2 r •
      ((∑ ν : Fin k, ((2 * α ν p) •
            partialQ (partialQ sys.config (Fin.natAdd m ν)) (Fin.castAdd k r) (p.1.1, p.2) +
          phasePartialQ (α ν) (Fin.castAdd k r) p •
            partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2))) +
        (2 : ℝ) • partialQ (partialT sys.config) (Fin.castAdd k r) (p.1.1, p.2))))
      (virtualBasis sys α i p) = ∑ r : Fin m, coeffE sys α i r p * p.1.2 r := by
    rw [hm_sum, euclidDot_sum_left]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hm_smul, euclidDot_smul_left, hpair, coeffE_def]
    simp only [hm_add, hm_sum, hm_smul, euclidDot_add_left, euclidDot_sum_left,
      euclidDot_smul_left, hxi, heta, euclidDot_massWeight_partialQ, Finset.sum_add_distrib,
      mul_assoc, mul_comm]
  have h_G : euclidDot (massWeight sys.mass (∑ ν : Fin k, ∑ μ : Fin k,
        ((α ν p * α μ p) •
            partialQ (partialQ sys.config (Fin.natAdd m μ)) (Fin.natAdd m ν) (p.1.1, p.2) +
          (α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p) •
            partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2))))
      (virtualBasis sys α i p) +
      euclidDot (massWeight sys.mass (∑ ν : Fin k,
        ((2 * α ν p) • partialQ (partialT sys.config) (Fin.natAdd m ν) (p.1.1, p.2) +
          phasePartialT (α ν) p • partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2))))
        (virtualBasis sys α i p) +
      euclidDot (massWeight sys.mass (partialT (partialT sys.config) (p.1.1, p.2)))
        (virtualBasis sys α i p) = coeffG sys α i p := by
    rw [hpair, hpair, hpair, coeffG_def]
    simp only [hm_sum, hm_add, hm_smul, euclidDot_sum_left, euclidDot_add_left,
      euclidDot_smul_left, hxi, heta, hzeta, euclidDot_massWeight_partialQ, mul_add,
      Finset.sum_add_distrib, mul_assoc, mul_comm, mul_left_comm]
    abel
  rw [h_D, h_E, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; linarith [h_G]
/-- Explicit second-order expansion of `Q̇ · X_i` along a `C^2` constrained trajectory. -/
theorem trajMomentumRate_dot_virtualBasis_eq {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (hIt : I ∈ 𝓝 t) (hq : ContDiffAt ℝ 2 q t)
    (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 1 (α ν) (phasePoint q t)) (i : Fin m) :
    euclidDot (trajMomentumRate sys q t) (virtualBasis sys α i (phasePoint q t)) =
      ∑ r : Fin m, (coeffC sys α (phasePoint q t) i r * indepAccel q t r +
        (∑ s : Fin m, coeffD sys α i r s (phasePoint q t) * indepVel q t r * indepVel q t s) +
        coeffE sys α i r (phasePoint q t) * indepVel q t r) + coeffG sys α i (phasePoint q t) := by
  rw [trajMomentumRate_eq_massWeight_trajAccel, trajAccel_eq_spatialAccel sys hcon hIt hq hsys hα]
  simpa only [phasePoint_fst_snd] using
    massWeight_spatialAccel_dot_virtualBasis_eq sys α (phasePoint q t) (indepAccel q t) i
/-- Generalized active force pairing `F_act · X_i` along `virtualBasis sys α i p`. -/
theorem euclidDot_virtualBasis_eq_genForce {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (F_act : ParticleSpace N)
    (p : PhaseTime (m + k) m) (i : Fin m) :
    euclidDot F_act (virtualBasis sys α i p) =
      genForce sys F_act (Fin.castAdd k i) (p.1.1, p.2) +
        ∑ ν : Fin k, phasePartialV (α ν) i p *
          genForce sys F_act (Fin.natAdd m ν) (p.1.1, p.2) := by
  rw [virtualBasis_def, euclidDot_add_right, euclidDot_sum_right, genForce_def]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [euclidDot_smul_right, genForce_def]
/-- Equivalence between projected Newtonian equations `(Q̇ - F_act) · X_i = 0` and explicit
second-order equations of motion in terms of `coeffC`, `coeffD`, `coeffE`, and `coeffG`. -/
theorem projected_newton_iff_vnl2 {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ}
    (F_act : ℝ → ParticleSpace N) {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (hIt : I ∈ 𝓝 t) (hq : ContDiffAt ℝ 2 q t)
    (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 1 (α ν) (phasePoint q t)) :
    (∀ i : Fin m, euclidDot (trajMomentumRate sys q t - F_act t)
        (virtualBasis sys α i (phasePoint q t)) = 0) ↔
      ∀ i : Fin m, (∑ r : Fin m, (coeffC sys α (phasePoint q t) i r * indepAccel q t r +
          (∑ s : Fin m, coeffD sys α i r s (phasePoint q t) * indepVel q t r * indepVel q t s) +
          coeffE sys α i r (phasePoint q t) * indepVel q t r)) + coeffG sys α i (phasePoint q t) =
        genForce sys (F_act t) (Fin.castAdd k i) (q t, t) +
          ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
            genForce sys (F_act t) (Fin.natAdd m ν) (q t, t) := by
  refine forall_congr' fun i ↦ ?_
  rw [euclidDot_sub_left, sub_eq_zero, trajMomentumRate_dot_virtualBasis_eq sys hcon hIt hq hsys hα,
    euclidDot_virtualBasis_eq_genForce]
  simp only [phasePoint_fst_fst, phasePoint_snd]

/-! ### Cartesian coordinate simplifications (`3 * N = m + k`) -/

private noncomputable def localCartesian3DCLM (N : ℕ) : ConfigTime (3 * N) →L[ℝ] ParticleSpace N :=
  ContinuousLinearMap.pi fun a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun c ↦ (ContinuousLinearMap.proj (finProdFinEquiv (c, a))).comp
      (ContinuousLinearMap.fst ℝ (Fin (3 * N) → ℝ) ℝ))
/-- Exact diagonal mass-metric entries for `cartesian3DSystem M hM`. -/
theorem metricG_cartesian3DSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (i j : Fin (3 * N)) (pc : ConfigTime (3 * N)) :
    metricG (cartesian3DSystem M hM) i j pc =
      if i = j then M (finProdFinEquiv.symm i).2 else 0 := by
  have hcfg : (cartesian3DSystem M hM).config = localCartesian3DCLM N := by
    ext x a c; simp [localCartesian3DCLM]
  have hpQ : ∀ k : Fin (3 * N), partialQ (cartesian3DSystem M hM).config k pc =
      localCartesian3DCLM N (Pi.single k 1, 0) := fun k ↦ by
    rw [partialQ_apply, hcfg, (localCartesian3DCLM N).hasFDerivAt.fderiv]
  rw [metricG_def, partialQ_massWeight_fn, hpQ, hpQ, euclidDot_def]
  simp only [cartesian3DSystem_mass, massWeight_apply, inner_smul_left, RCLike.conj_to_real]
  obtain ⟨⟨ci, ai⟩, hi⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨cj, aj⟩, hj⟩ := finProdFinEquiv.surjective j
  have hcomp : ∀ (k : Fin (3 * N)) (a : Fin N) (c : Fin 3),
      (localCartesian3DCLM N ((Pi.single k (1 : ℝ) : Fin (3 * N) → ℝ), 0) a).ofLp c =
        if finProdFinEquiv (c, a) = k then 1 else 0 := fun k a c ↦ by
    change (Pi.single k (1 : ℝ) : Fin (3 * N) → ℝ) (finProdFinEquiv (c, a)) = _
    simp [Pi.single_apply, eq_comm]
  have hin : ∀ a : Fin N, inner ℝ
      (localCartesian3DCLM N ((Pi.single i (1 : ℝ) : Fin (3 * N) → ℝ), 0) a)
      (localCartesian3DCLM N ((Pi.single j (1 : ℝ) : Fin (3 * N) → ℝ), 0) a) =
      ∑ c : Fin 3, (if finProdFinEquiv (c, a) = i then (1 : ℝ) else 0) *
        (if finProdFinEquiv (c, a) = j then (1 : ℝ) else 0) := fun a ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ ↦ by simp [hcomp, mul_comm]
  simp_rw [hin, ← hi, ← hj, finProdFinEquiv.apply_eq_iff_eq, Prod.ext_iff, Equiv.symm_apply_apply]
  split_ifs with hij
  · obtain ⟨rfl, rfl⟩ := hij
    rw [Finset.sum_eq_single ai (fun a _ hne ↦ by simp [hne]) (by simp),
      Finset.sum_eq_single ci (fun c _ hne ↦ by simp [hne]) (by simp)]; simp
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hs : ∑ c : Fin 3, (if c = ci ∧ a = ai then (1 : ℝ) else 0) *
        (if c = cj ∧ a = aj then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with h1 h2
      · exfalso; exact hij ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
      all_goals simp
    rw [hs, mul_zero]
/-- Vanishing of `christoffelXi` for `cartesian3DSystem M hM`. -/
theorem christoffelXi_cartesian3DSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (i j l : Fin (3 * N)) (pc : ConfigTime (3 * N)) :
    christoffelXi (cartesian3DSystem M hM) i j l pc = 0 := by
  have hcfg : (cartesian3DSystem M hM).config = localCartesian3DCLM N := by
    ext x a c; simp [localCartesian3DCLM]
  have hpQ : partialQ (cartesian3DSystem M hM).config j =
      fun _ ↦ localCartesian3DCLM N (Pi.single j 1, 0) := by
    ext x a c; rw [partialQ_apply, hcfg, (localCartesian3DCLM N).hasFDerivAt.fderiv]
  have hmw : (fun x ↦ massWeight (cartesian3DSystem M hM).mass
      (partialQ (cartesian3DSystem M hM).config j x)) =
      fun _ ↦ massWeight M (localCartesian3DCLM N (Pi.single j 1, 0)) := by ext x a c; simp [hpQ]
  rw [christoffelXi_def, show partialQ (fun x ↦ massWeight (cartesian3DSystem M hM).mass
      ((cartesian3DSystem M hM).config x)) j =
      fun x ↦ massWeight (cartesian3DSystem M hM).mass
        (partialQ (cartesian3DSystem M hM).config j x) from
    funext (partialQ_massWeight_fn (cartesian3DSystem M hM) _ j), hmw, partialQ_const,
    euclidDot_zero_left]
/-- Vanishing of `rheonomicEta` for `cartesian3DSystem M hM`. -/
theorem rheonomicEta_cartesian3DSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (i j : Fin (3 * N)) (pc : ConfigTime (3 * N)) :
    rheonomicEta (cartesian3DSystem M hM) i j pc = 0 :=
  rheonomicEta_eq_zero_of_scleronomic (cartesian3DSystem M hM) (X₀ := fun q a ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm fun c ↦ q (finProdFinEquiv (c, a)))
    (funext fun p ↦ funext fun a ↦ cartesian3DSystem_config M hM p a) i j pc
/-- Vanishing of `rheonomicZeta` for `cartesian3DSystem M hM`. -/
theorem rheonomicZeta_cartesian3DSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (i : Fin (3 * N)) (pc : ConfigTime (3 * N)) :
    rheonomicZeta (cartesian3DSystem M hM) i pc = 0 :=
  rheonomicZeta_eq_zero_of_scleronomic (cartesian3DSystem M hM) (X₀ := fun q a ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm fun c ↦ q (finProdFinEquiv (c, a)))
    (funext fun p ↦ funext fun a ↦ cartesian3DSystem_config M hM p a) i pc
private lemma cartesian3D_cast_flat0 {N n : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (hdim : 3 * N = n) :
    (∀ i j pc, i ≠ j → metricG (hdim ▸ cartesian3DSystem M hM) i j pc = 0) ∧
    (∀ i j l pc, christoffelXi (hdim ▸ cartesian3DSystem M hM) i j l pc = 0) ∧
    (∀ i j pc, rheonomicEta (hdim ▸ cartesian3DSystem M hM) i j pc = 0) ∧
    (∀ i pc, rheonomicZeta (hdim ▸ cartesian3DSystem M hM) i pc = 0) := by
  subst hdim
  exact ⟨fun i j pc hij ↦ by simp [metricG_cartesian3DSystem M hM i j pc, hij],
    christoffelXi_cartesian3DSystem M hM, rheonomicEta_cartesian3DSystem M hM,
    rheonomicZeta_cartesian3DSystem M hM⟩
private lemma cartesian3D_cast_flat {N m k : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (hdim : 3 * N = m + k) :
    (∀ i j pc, i ≠ j → metricG (hdim ▸ cartesian3DSystem M hM) i j pc = 0) ∧
    (∀ (i : Fin m) (ν : Fin k) pc,
      metricG (hdim ▸ cartesian3DSystem M hM) (Fin.castAdd k i) (Fin.natAdd m ν) pc = 0) ∧
    (∀ (ν : Fin k) (i : Fin m) pc,
      metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m ν) (Fin.castAdd k i) pc = 0) ∧
    (∀ (ν μ : Fin k) pc, ν ≠ μ →
      metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m ν) (Fin.natAdd m μ) pc = 0) ∧
    (∀ i j l pc, christoffelXi (hdim ▸ cartesian3DSystem M hM) i j l pc = 0) ∧
    (∀ i j pc, rheonomicEta (hdim ▸ cartesian3DSystem M hM) i j pc = 0) ∧
    (∀ i pc, rheonomicZeta (hdim ▸ cartesian3DSystem M hM) i pc = 0) := by
  obtain ⟨hg, hxi, heta, hzeta⟩ := cartesian3D_cast_flat0 M hM hdim
  exact ⟨hg, fun i ν pc ↦ hg _ _ pc (Fin.ne_of_val_ne (by simp; omega)),
    fun ν i pc ↦ hg _ _ pc (Fin.ne_of_val_ne (by simp; omega)),
    fun ν μ pc hne ↦ hg _ _ pc (Fin.ne_of_val_ne (by simp [Fin.val_ne_of_ne hne])),
    hxi, heta, hzeta⟩
/-- Diagonal entry `C_i^i` of `coeffC` in unconstrained Cartesian coordinates (`3 * N = m + k`). -/
theorem coeffC_cartesian_diag {N m k : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (hdim : 3 * N = m + k) (α : Fin k → PhaseTime (m + k) m → ℝ)
    (p : PhaseTime (m + k) m) (i : Fin m) :
    coeffC (hdim ▸ cartesian3DSystem M hM) α p i i =
      metricG (hdim ▸ cartesian3DSystem M hM) (Fin.castAdd k i) (Fin.castAdd k i) (p.1.1, p.2) +
        ∑ ν : Fin k, metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m ν) (Fin.natAdd m ν)
          (p.1.1, p.2) * phasePartialV (α ν) i p ^ 2 := by
  obtain ⟨_, h1, h2, h3, _⟩ := cartesian3D_cast_flat M hM hdim
  rw [coeffC_apply]; simp only [h1, h2, zero_mul, add_zero, Finset.sum_const_zero]
  congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.sum_eq_single ν (fun μ _ hne ↦ by simp [h3 ν μ _ hne.symm]) (by simp)]; ring
/-- Off-diagonal entry `C_i^r` (`i ≠ r`) of `coeffC` in unconstrained Cartesian coordinates. -/
theorem coeffC_cartesian_offDiag {N m k : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (hdim : 3 * N = m + k) (α : Fin k → PhaseTime (m + k) m → ℝ)
    (p : PhaseTime (m + k) m) {i r : Fin m} (hir : i ≠ r) :
    coeffC (hdim ▸ cartesian3DSystem M hM) α p i r =
      ∑ ν : Fin k, metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m ν) (Fin.natAdd m ν)
        (p.1.1, p.2) * phasePartialV (α ν) i p * phasePartialV (α ν) r p := by
  obtain ⟨hg, h1, h2, h3, _⟩ := cartesian3D_cast_flat M hM hdim
  have h0 := hg (Fin.castAdd k i) (Fin.castAdd k r) (p.1.1, p.2)
    (Fin.ne_of_val_ne (by simp [Fin.val_ne_of_ne hir]))
  rw [coeffC_apply]; simp only [h0, h1, h2, zero_mul, add_zero, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun ν _ ↦
    Finset.sum_eq_single ν (fun μ _ hne ↦ by simp [h3 ν μ _ hne.symm]) (by simp)
/-- Vanishing of `coeffD` in unconstrained Cartesian coordinates (`3 * N = m + k`). -/
theorem coeffD_cartesian_eq_zero {N m k : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (hdim : 3 * N = m + k) (α : Fin k → PhaseTime (m + k) m → ℝ)
    (i r s : Fin m) (p : PhaseTime (m + k) m) :
    coeffD (hdim ▸ cartesian3DSystem M hM) α i r s p = 0 := by
  obtain ⟨_, _, _, _, hxi, _⟩ := cartesian3D_cast_flat M hM hdim; simp [coeffD_def, hxi]
/-- Simplified expression for `coeffE` in unconstrained Cartesian coordinates (`3 * N = m + k`). -/
theorem coeffE_cartesian {N m k : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (hdim : 3 * N = m + k) (α : Fin k → PhaseTime (m + k) m → ℝ)
    (i r : Fin m) (p : PhaseTime (m + k) m) :
    coeffE (hdim ▸ cartesian3DSystem M hM) α i r p =
      ∑ ν : Fin k, metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m ν) (Fin.natAdd m ν)
        (p.1.1, p.2) * phasePartialQ (α ν) (Fin.castAdd k r) p * phasePartialV (α ν) i p := by
  obtain ⟨_, _, h2, h3, hxi, heta, _⟩ := cartesian3D_cast_flat M hM hdim
  rw [coeffE_def]; simp only [hxi, heta, h2, zero_mul, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_eq_single μ (fun ν _ hne ↦ by simp [h3 ν μ _ hne]) (by simp)]
/-- Simplified expression for `coeffG` in unconstrained Cartesian coordinates (`3 * N = m + k`). -/
theorem coeffG_cartesian {N m k : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (hdim : 3 * N = m + k) (α : Fin k → PhaseTime (m + k) m → ℝ)
    (i : Fin m) (p : PhaseTime (m + k) m) :
    coeffG (hdim ▸ cartesian3DSystem M hM) α i p =
      ∑ ν : Fin k, metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m ν) (Fin.natAdd m ν)
        (p.1.1, p.2) * ((∑ μ : Fin k, α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p) +
          phasePartialT (α ν) p) * phasePartialV (α ν) i p := by
  obtain ⟨_, _, h2, h3, hxi, heta, hzeta⟩ := cartesian3D_cast_flat M hM hdim
  rw [coeffG_def]; simp only [hxi, heta, hzeta, h2, zero_mul, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  have hs1 : (∑ ν : Fin k, ∑ μ : Fin k,
      metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m ν) (Fin.natAdd m q') (p.1.1, p.2) *
        α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p) =
      ∑ μ : Fin k, metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m q') (Fin.natAdd m q')
        (p.1.1, p.2) * α μ p * phasePartialQ (α q') (Fin.natAdd m μ) p :=
    Finset.sum_eq_single q' (fun ν _ hne ↦ by simp [h3 ν q' _ hne]) (by simp)
  have hs2 : (∑ ν : Fin k,
      metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m ν) (Fin.natAdd m q') (p.1.1, p.2) *
        phasePartialT (α ν) p) =
      metricG (hdim ▸ cartesian3DSystem M hM) (Fin.natAdd m q') (Fin.natAdd m q') (p.1.1, p.2) *
        phasePartialT (α q') p :=
    Finset.sum_eq_single q' (fun ν _ hne ↦ by simp [h3 ν q' _ hne]) (by simp)
  rw [hs1, hs2]; simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]

end
end Papers.arxiv_2107_04595

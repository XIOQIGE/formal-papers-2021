module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Nikitin, Carlos Canudas-de-Wit, Paolo
   Frasca, "A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
   Round Trip", arXiv:2101.10060 (v1), https://arxiv.org/abs/2101.10060. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_10060.EulerDerivation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Nearest-Neighbor Grid Euler Continuation and 2D/3D Non-Vacuity Witnesses

This module formalizes Remark 2 of Section V-C of Denis Nikitin, Carlos Canudas-de-Wit, and Paolo
Frasca, *"A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a Round
Trip"* (`arXiv:2101.10060v1`, `ODE_to_PDE_paper.tex`,
lines 1167–1180), together with genuine 2D conformal-compression and 3D inverse-fifth-power
non-vacuity witnesses for the compressible Euler continuation under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.10060».gridBasisStencil`, `Papers.«arxiv-2101.10060».gridPressure`,
  `Papers.«arxiv-2101.10060».gridForceSum`, `Papers.«arxiv-2101.10060».gridForceSum_eq`,
  `Papers.«arxiv-2101.10060».grid_minus_sign_uniform_lattice_nonzero`,
  `Papers.«arxiv-2101.10060».grid_isotropic_force_eq_grad`,
  `Papers.«arxiv-2101.10060».remark2_grid_euler`: nearest-neighbor grid topology (Remark 2) and
  pressure law $P = f(l) / l^{n-1}$.
* `Papers.«arxiv-2101.10060».euler_nonvacuity_2d_conformal`,
  `Papers.«arxiv-2101.10060».euler_nonvacuity_3d`: genuine 2D non-constant conformal-compression
  witness and 3D inverse-fifth-power non-vacuity witness.

## Formalization notes

* In Remark 2 (`\label{Euler_ODE_grid}`, lines 1175–1179), specializing `\label{Euler_ODE}` and
  `\label{Euler_v_ODE}` to unit-vector neighbors $\pm e_k$ gives
  $\sum_{k=1}^n (F(x_i - x_{i-e_k}) + F(x_i - x_{i+e_k}))$ (`gridForceSum_eq`), whereas a minus
  sign yields nonzero net force on a uniform equilibrium lattice with $f(s) = s^{-3}$
  (`grid_minus_sign_uniform_lattice_nonzero`).
-/

public section

namespace Papers.arxiv_2101_10060

open scoped Matrix ContDiff

variable {n : ℕ}

/-! ### Nearest-Neighbor Grid Topology (Remark 2) -/

/-- Standard unit-vector stencil `e_k` (`k : Fin n`) in `ℤ^n` for the grid topology. -/
def gridBasisStencil (n : ℕ) : Fin n → Fin n → ℤ := fun k ↦ Pi.single k 1

theorem gridBasisStencil_def (n : ℕ) :
    gridBasisStencil n = fun k : Fin n ↦ Pi.single k 1 := by rfl
@[simp] theorem gridBasisStencil_apply (n : ℕ) (k j : Fin n) :
    gridBasisStencil n k j = if j = k then 1 else 0 := Pi.single_apply k 1 j

/-- Pressure state law `P(l) = f(l) / l^{n - 1}` for the nearest-neighbor grid topology. -/
noncomputable def gridPressure (n : ℕ) (f : ℝ → ℝ) (l : ℝ) : ℝ := f l / l ^ ((n : ℤ) - 1)

theorem gridPressure_def (n : ℕ) (f : ℝ → ℝ) :
    gridPressure n f = fun l ↦ f l / l ^ ((n : ℤ) - 1) := by rfl
@[simp] theorem gridPressure_apply (n : ℕ) (f : ℝ → ℝ) (l : ℝ) :
    gridPressure n f l = f l / l ^ ((n : ℤ) - 1) := by rfl

theorem gridPressure_of_one_le {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (l : ℝ) :
    gridPressure n f l = f l / l ^ (n - 1) := by
  rw [gridPressure_apply, ← show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, zpow_natCast]

/-- Discrete nearest-neighbor grid force sum
`-∑_{k=1}^n (F(x_{i + e_k} - x_i) - F(x_i - x_{i - e_k}))` on particle `i`. -/
noncomputable def gridForceSum (f : ℝ → ℝ)
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  -∑ k : Fin n, (interactionForce f (x (i + gridBasisStencil n k) - x i) -
    interactionForce f (x i - x (i - gridBasisStencil n k)))

theorem gridForceSum_def (f : ℝ → ℝ) : gridForceSum (n := n) f = fun x i ↦
    -∑ k : Fin n, (interactionForce f (x (i + gridBasisStencil n k) - x i) -
      interactionForce f (x i - x (i - gridBasisStencil n k))) := by rfl
@[simp] theorem gridForceSum_apply (f : ℝ → ℝ) (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n))
    (i : Fin n → ℤ) : gridForceSum f x i =
      -∑ k : Fin n, (interactionForce f (x (i + gridBasisStencil n k) - x i) -
        interactionForce f (x i - x (i - gridBasisStencil n k))) := by rfl

/-- Antisymmetric sign rewriting `gridForceSum = ∑_{k=1}^n (F(x_i - x_{i - e_k}) +
F(x_i - x_{i + e_k}))`. -/
theorem gridForceSum_eq (f : ℝ → ℝ) (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n))
    (i : Fin n → ℤ) :
    gridForceSum f x i = ∑ k : Fin n,
      (interactionForce f (x i - x (i - gridBasisStencil n k)) +
        interactionForce f (x i - x (i + gridBasisStencil n k))) := by
  rw [gridForceSum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show x (i + gridBasisStencil n k) - x i = -(x i - x (i + gridBasisStencil n k)) by abel,
    interactionForce_neg]
  ext j; simp [PiLp.sub_apply]

/-- On the uniform 1D lattice `x_i = i` with inverse-cube repulsion `f(s) = s⁻³` (which satisfies
`SatisfiesForceDecay 1 f` and is positive and antitone on `(0, ∞)`), `gridForceSum` vanishes in
equilibrium, whereas subtracting `F(x_i - x_{i + e_k})` from `F(x_i - x_{i - e_k})` yields a
nonzero net force. -/
theorem grid_minus_sign_uniform_lattice_nonzero :
    let f : ℝ → ℝ := fun s ↦ s ^ (-3 : ℤ)
    let x : (Fin 1 → ℤ) → EuclideanSpace ℝ (Fin 1) := intVecToEuclid
    SatisfiesForceDecay 1 f ∧ gridForceSum f x 0 = 0 ∧
      (∑ k : Fin 1, (interactionForce f (x 0 - x (0 - gridBasisStencil 1 k)) -
        interactionForce f (x 0 - x (0 + gridBasisStencil 1 k)))) ≠ 0 := by
  intro f x
  have he0 : x 0 - x (0 - gridBasisStencil 1 0) = euclidBasis 0 := by
    ext j; fin_cases j; simp [x]
  have he1 : x 0 - x (0 + gridBasisStencil 1 0) = -euclidBasis 0 := by
    ext j; fin_cases j; simp [x]
  refine ⟨satisfiesForceDecay_iff.mpr fun ε hε ↦ ?_, ?_, fun h ↦ ?_⟩
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hε).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioi
    have hs_pos : 0 < s := hε.trans hs
    dsimp only [f]
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, ← zpow_add₀ hs_pos.ne']
    norm_num
  · rw [gridForceSum_eq, Fin.sum_univ_one, he0, he1, interactionForce_neg, add_neg_cancel]
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    rw [Fin.sum_univ_one, he0, he1, interactionForce_neg, sub_neg_eq_add] at h0
    simp [f, norm_euclidBasis] at h0

/-- Geometric properties of `gridBasisStencil`: lexicographic positivity, unit norm, and
outer-product resolution of the identity `∑_k e_k e_kᵀ = I`. -/
theorem gridBasisStencil_properties (n : ℕ) :
    (∀ k : Fin n, 0 < toLex (gridBasisStencil n k)) ∧
      (∀ k : Fin n, intVecToEuclid (gridBasisStencil n k) = euclidBasis k) ∧
      (∀ k : Fin n, ‖intVecToEuclid (gridBasisStencil n k)‖ = 1) ∧
      (∑ k : Fin n, outerProd (intVecToEuclid (gridBasisStencil n k))
          (intVecToEuclid (gridBasisStencil n k))) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have heuc : ∀ k : Fin n, intVecToEuclid (gridBasisStencil n k) = euclidBasis k := fun k ↦ by
    ext j; simp
  refine ⟨fun k ↦ (toLex_pos_iff _).mpr ⟨k, fun j hjk ↦ by simp [hjk.ne], by simp⟩,
    heuc, fun k ↦ by rw [heuc k, norm_euclidBasis], ?_⟩
  ext i j; simp only [Matrix.sum_apply, outerProd_apply, heuc, euclidBasis_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Under local isotropy, summing `modeForceTerm` over the `n` coordinate unit shifts
`gridBasisStencil n k` yields `(ρ(x))⁻¹ ∇_x (gridPressure n f (l(x)))`. -/
theorem grid_isotropic_force_eq_grad (f : ℝ → ℝ)
    {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hM : ContDiff ℝ 2 M) (hlam_pos : ∀ y, 0 < lam y)
    (hiso : ∀ y, jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f ((lam x)⁻¹)) :
    let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (jacobianX M y).det
    let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun y ↦ (jacobianX M y)⁻¹
    let l : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (lam y)⁻¹
    (∑ k : Fin n, modeForceTerm (scaledForceMag f) A (gridBasisStencil n k) x) =
      (ρ x)⁻¹ • gradX (fun y ↦ gridPressure n f (l y)) x := by
  intro ρ A l
  cases n with
  | zero => ext j; exact Fin.elim0 j
  | succ d =>
    obtain ⟨_, _, hnorm, hsum⟩ := gridBasisStencil_properties (d + 1)
    have hlam_diff := differentiable_lam_of_isotropic_jacobian (Nat.succ_pos d) hM hlam_pos hiso
    have hφ : DifferentiableAt ℝ (fun y ↦ scaledForceMag f ((lam y)⁻¹ * 1)) x := by
      rw [show (fun y ↦ scaledForceMag f ((lam y)⁻¹ * 1)) = fun y ↦ f ((lam y)⁻¹) * lam y from
        funext fun y ↦ by rw [mul_one, scaledForceMag_apply, div_eq_mul_inv, inv_inv]]
      exact (hf.comp x ((hlam_diff x).inv (hlam_pos x).ne')).mul (hlam_diff x)
    have hgen := isotropic_stencil_force_eq_grad Finset.univ (gridBasisStencil (d + 1))
      (fun k _ ↦ hnorm k) (by rwa [one_smul]) hM hlam_pos hiso hφ
    rw [hgen]; congr 2; ext y
    dsimp only
    have hl_pos : 0 < (lam y)⁻¹ := inv_pos.mpr (hlam_pos y)
    have hpow : ((lam y)⁻¹) ^ (-((d + 1 : ℕ) : ℤ)) * ((lam y)⁻¹)⁻¹ * ((lam y)⁻¹) ^ 2 =
        ((lam y)⁻¹) ^ (1 - ((d + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one ((lam y)⁻¹), sq ((lam y)⁻¹), ← zpow_two ((lam y)⁻¹),
        ← zpow_add₀ hl_pos.ne', ← zpow_add₀ hl_pos.ne']
      congr 1; omega
    rw [isotropic_det_eq_specificDist_zpow (hiso y), mul_one, one_mul, scaledForceMag_apply,
      gridPressure_apply, div_eq_mul_inv (f ((lam y)⁻¹)) ((lam y)⁻¹),
      div_eq_mul_inv (f ((lam y)⁻¹)), ← zpow_neg,
      show -(((d + 1 : ℕ) : ℤ) - 1) = 1 - ((d + 1 : ℕ) : ℤ) by omega, ← hpow]
    ring

/-- Continuation of the nearest-neighbor grid particle system under local isotropy yields the
compressible Euler equations unconditionally with pressure `P = f(l) / l^{n - 1}` (Remark 2). -/
theorem remark2_grid_euler (f : ℝ → ℝ)
    {M u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hM : ContDiff ℝ 2 (Function.uncurry M))
    (hu_x : ∀ x t, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_t : ∀ x t, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hlam_pos : ∀ x t, 0 < lam x t)
    (hiso : ∀ x t, jacobianX (fun y ↦ M y t) x = lam x t • (R x t : Matrix (Fin n) (Fin n) ℝ))
    (hM_pde : ∀ x t, deriv (fun s ↦ M x s) t =
      -matVecApply (jacobianX (fun y ↦ M y t) x) (u x t))
    (hu_pde : ∀ x t, deriv (fun s ↦ u x s) t =
      -matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) -
        ∑ k : Fin n, modeForceTerm (scaledForceMag f)
          (fun y ↦ (jacobianX (fun z ↦ M z t) y)⁻¹) (gridBasisStencil n k) x)
    (hf_diff : ∀ x t, DifferentiableAt ℝ f ((lam x t)⁻¹)) :
    IsCompressibleEulerSolution (fun x t ↦ (jacobianX (fun y ↦ M y t) x).det) u
      (fun x t ↦ gridPressure n f ((lam x t)⁻¹)) := by
  refine isCompressibleEulerSolution_iff.mpr ⟨fun x t ↦ ?_, fun x t i ↦ ?_⟩
  · have hM_xt : ContDiff ℝ 2 (fun y ↦ M y t) := hM.comp (contDiff_id.prodMk contDiff_const)
    exact lemma1_det_jacobian_transport x t hM_xt (hu_x x t)
      (fun j k ↦ by
        simp only [jacobianX_apply]
        exact (deriv_time_partialDerivX_comm
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hM) x t k).1)
      (fun j k ↦ compressionTensor_transport_pde x t hM (fun y ↦ hM_pde y t) j k)
  · have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hu_t x t).hasDerivAt).deriv
    change deriv (fun s ↦ (u x s).ofLp i) t = (deriv (fun s ↦ u x s) t).ofLp i at hproj
    have hM_xt : ContDiff ℝ 2 (fun y ↦ M y t) := hM.comp (contDiff_id.prodMk contDiff_const)
    have hgrid := grid_isotropic_force_eq_grad f hM_xt (fun y ↦ hlam_pos y t)
      (fun y ↦ hiso y t) (hf_diff x t)
    dsimp only at hgrid
    rw [hproj, hu_pde x t, hgrid, PiLp.sub_apply, PiLp.neg_apply]

/-! ### Non-Vacuity Witnesses in 2D and 3D -/

/-- Genuine 2D (`n = 2`) non-constant conformal witness with `M(x₁, x₂, t) = (e^{x₁} cos x₂,
e^{x₁} sin x₂)`, strictly positive varying density `ρ(x, t) = e^{2 x₁}`, non-identity rotation
`R(x, t) ∈ SO(2)`, and nonzero pressure gradient `∇_x P ≠ 0` satisfying
`grid_isotropic_force_eq_grad`. -/
theorem euler_nonvacuity_2d_conformal :
    ∃ (f : ℝ → ℝ) (M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (lam : EuclideanSpace ℝ (Fin 2) → ℝ)
      (R : EuclideanSpace ℝ (Fin 2) → Matrix.specialOrthogonalGroup (Fin 2) ℝ),
      SatisfiesForceDecay 2 f ∧ ContDiff ℝ 2 M ∧
      (∀ x, 0 < lam x ∧ jacobianX M x = lam x • (R x : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (R (WithLp.toLp 2 ![0, 1]) : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 ∧
      gradX (fun y ↦ gridPressure 2 f ((lam y)⁻¹)) 0 ≠ 0 ∧
      (∑ k : Fin 2, modeForceTerm (scaledForceMag f) (fun y ↦ (jacobianX M y)⁻¹)
        (gridBasisStencil 2 k) 0) =
        ((jacobianX M 0).det)⁻¹ • gradX (fun y ↦ gridPressure 2 f ((lam y)⁻¹)) 0 := by
  let f : ℝ → ℝ := fun s ↦ s ^ (-4 : ℤ)
  let M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![Real.exp (x.ofLp 0) * Real.cos (x.ofLp 1),
      Real.exp (x.ofLp 0) * Real.sin (x.ofLp 1)]
  let lam : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x.ofLp 0)
  let Rmat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    Matrix.of ![![Real.cos (x.ofLp 1), -Real.sin (x.ofLp 1)],
      ![Real.sin (x.ofLp 1), Real.cos (x.ofLp 1)]]
  have hR_orth : ∀ x, Rmat x ∈ Matrix.orthogonalGroup (Fin 2) ℝ := fun x ↦ by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp only [Rmat, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply]
    · simpa [sq] using Real.cos_sq_add_sin_sq (x.ofLp 1)
    · simp; ring
    · simp; ring
    · simpa [sq, add_comm] using Real.sin_sq_add_cos_sq (x.ofLp 1)
  have hR_det : ∀ x, (Rmat x).det = 1 := fun x ↦ by
    rw [Matrix.det_fin_two]
    simp only [Rmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa [sq, sub_neg_eq_add] using Real.cos_sq_add_sin_sq (x.ofLp 1)
  let R : EuclideanSpace ℝ (Fin 2) → Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun x ↦
    ⟨Rmat x, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hR_orth x, hR_det x⟩⟩
  have hM_c2 : ContDiff ℝ 2 M := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    have hp0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have h0 : (fun x ↦ (M x).ofLp 0) = fun x ↦ Real.exp (x.ofLp 0) * Real.cos (x.ofLp 1) := rfl
    have h1 : (fun x ↦ (M x).ofLp 1) = fun x ↦ Real.exp (x.ofLp 0) * Real.sin (x.ofLp 1) := rfl
    fin_cases i
    · change ContDiff ℝ 2 (fun x ↦ (M x).ofLp 0)
      rw [h0]; exact (Real.contDiff_exp.comp hp0).mul (Real.contDiff_cos.comp hp1)
    · change ContDiff ℝ 2 (fun x ↦ (M x).ofLp 1)
      rw [h1]; exact (Real.contDiff_exp.comp hp0).mul (Real.contDiff_sin.comp hp1)
  have hiso : ∀ x, jacobianX M x = lam x • (R x : Matrix (Fin 2) (Fin 2) ℝ) := fun x ↦ by
    have hp0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hp1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    have hexp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y.ofLp 0)) x :=
      Real.differentiableAt_exp.comp x hp0
    have hcos : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y.ofLp 1)) x :=
      Real.differentiableAt_cos.comp x hp1
    have hsin : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y.ofLp 1)) x :=
      Real.differentiableAt_sin.comp x hp1
    have h0 : (fun y ↦ (M y).ofLp 0) = fun y ↦ Real.exp (y.ofLp 0) * Real.cos (y.ofLp 1) := rfl
    have h1 : (fun y ↦ (M y).ofLp 1) = fun y ↦ Real.exp (y.ofLp 0) * Real.sin (y.ofLp 1) := rfl
    ext i j; rw [jacobianX_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [h0, partialDerivX_mul 0 hexp hcos,
        partialDerivX_comp_real 0 (Real.hasDerivAt_exp _).differentiableAt hp0,
        partialDerivX_comp_real 0 (Real.hasDerivAt_cos _).differentiableAt hp1,
        partialDerivX_coord, partialDerivX_coord]
      simp [lam, R, Rmat, Real.deriv_exp]
    · rw [h0, partialDerivX_mul 1 hexp hcos,
        partialDerivX_comp_real 1 (Real.hasDerivAt_exp _).differentiableAt hp0,
        partialDerivX_comp_real 1 (Real.hasDerivAt_cos _).differentiableAt hp1,
        partialDerivX_coord, partialDerivX_coord]
      simp [lam, R, Rmat, Real.deriv_cos]
    · rw [h1, partialDerivX_mul 0 hexp hsin,
        partialDerivX_comp_real 0 (Real.hasDerivAt_exp _).differentiableAt hp0,
        partialDerivX_comp_real 0 (Real.hasDerivAt_sin _).differentiableAt hp1,
        partialDerivX_coord, partialDerivX_coord]
      simp [lam, R, Rmat, Real.deriv_exp]
    · rw [h1, partialDerivX_mul 1 hexp hsin,
        partialDerivX_comp_real 1 (Real.hasDerivAt_exp _).differentiableAt hp0,
        partialDerivX_comp_real 1 (Real.hasDerivAt_sin _).differentiableAt hp1,
        partialDerivX_coord, partialDerivX_coord]
      simp [lam, R, Rmat, Real.deriv_sin]
  have hf_decay : SatisfiesForceDecay 2 f := satisfiesForceDecay_iff.mpr fun ε hε ↦
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hε).congr_fun (fun s hs ↦ by
      dsimp only [f]
      rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        ← zpow_add₀ (hε.trans hs).ne']; norm_num) measurableSet_Ioi
  have hP_grad : gradX (fun y ↦ gridPressure 2 f ((lam y)⁻¹)) 0 ≠ 0 := by
    intro hzero
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hzero
    rw [PiLp.zero_apply, gradX_apply] at hc
    have hP_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ gridPressure 2 f ((lam y)⁻¹)) =
        fun y ↦ Real.exp (5 * y.ofLp 0) := funext fun y ↦ by
      rw [gridPressure_of_one_le (by decide : 1 ≤ 2)]
      dsimp only [f, lam]
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, zpow_neg, zpow_ofNat, inv_pow, inv_inv,
        div_inv_eq_mul, ← pow_succ, ← Real.exp_nat_mul]
      norm_num
    have hp0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 5 * y.ofLp 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.const_mul 5
    have hp0_proj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    rw [hP_eq, partialDerivX_comp_real 0 Real.differentiableAt_exp hp0,
      partialDerivX_const_mul 0 5 hp0_proj, partialDerivX_coord] at hc
    simp only [PiLp.zero_apply, mul_zero, Real.deriv_exp, Real.exp_zero, ite_true, mul_one,
      smul_eq_mul] at hc
    norm_num at hc
  have hR_ne : (R (WithLp.toLp 2 ![0, 1]) : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 := by
    intro h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [R, Rmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
    have hcos1 : Real.cos 1 = 1 := by simpa using h00
    have hlt := Real.strictAntiOn_cos (a := (0 : ℝ)) (b := (1 : ℝ))
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨zero_le_one, one_le_two.trans Real.two_le_pi⟩ one_pos
    rw [Real.cos_zero] at hlt; linarith
  refine ⟨f, M, lam, R, hf_decay, hM_c2, fun x ↦ ⟨Real.exp_pos _, hiso x⟩, hR_ne, hP_grad, ?_⟩
  exact grid_isotropic_force_eq_grad f hM_c2 (fun y ↦ Real.exp_pos _) hiso
    (differentiableAt_zpow.mpr (Or.inl (inv_pos.mpr (Real.exp_pos _)).ne'))

/-- Genuine 3D (`n = 3`) witness with inverse-fifth-power repulsive force `f(s) = s⁻⁵` and
translating compressed continuum `M(x, t) = 2 (x - t e₀)` jointly satisfying `SatisfiesForceDecay`,
$C^1$ virial envelope decay, positive convergent `isotropicPressure`, local isotropy, and
`IsCompressibleEulerSolution` for both all-to-all and grid topologies. -/
theorem euler_nonvacuity_3d :
    ∃ (f f' B : ℝ → ℝ) (M u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (lam : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (R : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      SatisfiesForceDecay 3 f ∧
      (∀ s : ℝ, 0 < s → HasDerivAt f (f' s) s) ∧
      (∀ s : ℝ, 0 < s → 0 ≤ B s) ∧ AntitoneOn B (Set.Ioi 0) ∧
      (∀ s : ℝ, 0 < s → |f s| + s * |f' s| ≤ B s) ∧
      (∀ ε : ℝ, 0 < ε →
        MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ 3 * B s) (Set.Ioi ε) MeasureTheory.volume) ∧
      0 < isotropicPressure 3 f ((lam 0 0)⁻¹) ∧
      (∀ x t, 0 < lam x t ∧
        jacobianX (fun y ↦ M y t) x = lam x t • (R x t : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      IsCompressibleEulerSolution (fun x t ↦ (jacobianX (fun y ↦ M y t) x).det) u
        (fun x t ↦ isotropicPressure 3 f ((lam x t)⁻¹)) ∧
      IsCompressibleEulerSolution (fun x t ↦ (jacobianX (fun y ↦ M y t) x).det) u
        (fun x t ↦ gridPressure 3 f ((lam x t)⁻¹)) := by
  let f : ℝ → ℝ := fun s ↦ s ^ (-5 : ℤ)
  let f' : ℝ → ℝ := fun s ↦ (-5 : ℝ) * s ^ (-6 : ℤ)
  let B : ℝ → ℝ := fun s ↦ 6 * s ^ (-5 : ℤ)
  let v₀ : EuclideanSpace ℝ (Fin 3) := euclidBasis 0
  let M : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x t ↦ (2 : ℝ) • (x - t • v₀)
  let u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ v₀
  let lam : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 2
  let R : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun _ _ ↦ 1
  have hf_decay : SatisfiesForceDecay 3 f := satisfiesForceDecay_iff.mpr fun ε hε ↦
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hε).congr_fun (fun s hs ↦ by
      dsimp only [f]
      rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        ← zpow_add₀ (hε.trans hs).ne']; norm_num) measurableSet_Ioi
  have hf_deriv : ∀ s : ℝ, 0 < s → HasDerivAt f (f' s) s := fun s hs ↦ by
    dsimp only [f, f']
    simpa [show (-5 : ℤ) - 1 = -6 by rfl] using hasDerivAt_zpow (-5 : ℤ) s (Or.inl hs.ne')
  have hB_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ B s := fun s hs ↦ by
    dsimp only [B]; exact mul_nonneg (by norm_num) (zpow_nonneg hs.le (-5))
  have hB_anti : AntitoneOn B (Set.Ioi 0) := fun a ha _ _ hab ↦ by
    have ha_pos : 0 < a := ha
    dsimp only [B]; rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos ha_pos 5)
      (pow_le_pow_left₀ ha_pos.le hab 5)) (by norm_num)
  have hf_dom : ∀ s : ℝ, 0 < s → |f s| + s * |f' s| ≤ B s := fun s hs ↦ by
    dsimp only [f, f', B]
    rw [abs_of_nonneg (zpow_nonneg hs.le (-5)), abs_mul,
      show |(-5 : ℝ)| = 5 by norm_num, abs_of_nonneg (zpow_nonneg hs.le (-6)),
      show s * (5 * s ^ (-6 : ℤ)) = 5 * s ^ (-5 : ℤ) by
        rw [mul_left_comm, ← zpow_one_add₀ hs.ne']; norm_num]
    linarith
  have hvirial : ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ 3 * B s) (Set.Ioi ε) MeasureTheory.volume :=
    fun ε hε ↦ MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε).const_mul 6) (fun s hs ↦ by
        dsimp only [B]
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, ← zpow_natCast s 3,
          mul_left_comm, ← zpow_add₀ (hε.trans hs).ne']; norm_num) measurableSet_Ioi
  have hf_nonneg : ∀ s, 0 < s → 0 ≤ f s := fun s hs ↦ zpow_nonneg hs.le (-5)
  have hf_anti : AntitoneOn f (Set.Ioi 0) := fun a ha _ _ hab ↦ by
    have ha_pos : 0 < a := ha
    dsimp only [f]; rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    exact inv_anti₀ (pow_pos ha_pos 5) (pow_le_pow_left₀ ha_pos.le hab 5)
  have hvirial_f : ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ 3 * f s) (Set.Ioi ε) MeasureTheory.volume :=
    fun ε hε ↦ (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε).congr_fun
      (fun s hs ↦ by
        dsimp only [f]
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, ← zpow_natCast s 3,
          ← zpow_add₀ (hε.trans hs).ne']; norm_num) measurableSet_Ioi
  have hP_pos : 0 < isotropicPressure 3 f ((lam 0 0)⁻¹) := by
    have hl : (0 : ℝ) < 2⁻¹ := by norm_num
    have hsum := summable_isotropicPressure_of_virial_decay (by decide : 1 ≤ 3) hl
      hf_nonneg hf_anti hvirial_f
    dsimp only [lam]; rw [isotropicPressure_apply]
    refine hsum.tsum_pos (fun m ↦ ?_) 1 ?_
    · by_cases hm : m = 0
      · subst hm; simp [shellBeta_eq_zero_of_nonpos le_rfl]
      · have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
        exact mul_nonneg (mul_nonneg (div_nonneg (shellBeta_nonneg _ _) hsqrt.le)
          (zpow_pos hl _).le) (hf_nonneg _ (mul_pos hl hsqrt))
    · obtain ⟨hlex, _, hnorm, -⟩ := gridBasisStencil_properties 3
      have hcard : 0 < (lexSphereFinset 3 1).card :=
        Finset.card_pos.mpr ⟨gridBasisStencil 3 0, mem_lexSphereFinset.mpr ⟨hlex 0, hnorm 0⟩⟩
      have hcard_r : (0 : ℝ) < ((lexSphereFinset 3 1).card : ℝ) := Nat.cast_pos.mpr hcard
      have hf_pos : 0 < f (2⁻¹ * 1) := zpow_pos (by norm_num) (-5)
      rw [Nat.cast_one, Real.sqrt_one, shellBeta_of_pos (by decide : 0 < 3)]; positivity
  have hM_c2 : ContDiff ℝ 2 (Function.uncurry M) :=
    (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).const_smul (2 : ℝ)
  have hiso : ∀ x t, jacobianX (fun y ↦ M y t) x =
      lam x t • (R x t : Matrix (Fin 3) (Fin 3) ℝ) := fun x t ↦ by
    ext i k; rw [jacobianX_apply]
    have hy_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (M y t).ofLp i) =
      fun y ↦ 2 * y.ofLp i + (-(2 * t * v₀.ofLp i)) from funext fun y ↦ by simp [M]; ring,
      partialDerivX_add k (hy_diff.const_mul 2) (differentiableAt_const _),
      partialDerivX_const_mul k 2 hy_diff, partialDerivX_coord, partialDerivX_const, add_zero]
    simp [lam, R, Matrix.one_apply]
  have hM_pde : ∀ x t, deriv (fun s ↦ M x s) t =
      -matVecApply (jacobianX (fun y ↦ M y t) x) (u x t) := fun x t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) • (x - s • v₀))
        ((2 : ℝ) • (0 - (1 : ℝ) • v₀)) t :=
      ((hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const v₀)).const_smul (2 : ℝ)
    change deriv (fun s : ℝ ↦ (2 : ℝ) • (x - s • v₀)) t = _
    rw [hd.deriv, hiso x t]; simp [lam, R, u]
  have hmode_zero : ∀ x t q, modeForceTerm (scaledForceMag f)
      (fun y ↦ (jacobianX (fun z ↦ M z t) y)⁻¹) q x = 0 := fun x t q ↦ by
    rw [show (fun y ↦ (jacobianX (fun z ↦ M z t) y)⁻¹) =
      fun _ ↦ ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ from
      funext fun y ↦ by rw [hiso y t]; rfl, modeForceTerm_def]
    dsimp only; rw [matDivX_const, matDivX_const, matVecApply_zero_right, smul_zero, sub_zero]
  refine ⟨f, f', B, M, u, lam, R, hf_decay, hf_deriv, hB_nonneg, hB_anti, hf_dom, hvirial,
    hP_pos, fun x t ↦ ⟨by norm_num [lam], hiso x t⟩,
    theorem3_euler_from_isotropic_continuation (by decide : 1 ≤ 3) hf_deriv hB_nonneg hB_anti
      hf_dom hvirial hM_c2 (fun _ _ ↦ differentiableAt_const v₀)
      (fun _ _ ↦ differentiableAt_const v₀) (fun _ _ ↦ by norm_num [lam]) hiso hM_pde
      (fun _ _ ↦ by simp [u, hmode_zero]),
    remark2_grid_euler f hM_c2 (fun _ _ ↦ differentiableAt_const v₀)
      (fun _ _ ↦ differentiableAt_const v₀) (fun _ _ ↦ by norm_num [lam]) hiso hM_pde
      (fun _ _ ↦ by simp [u, hmode_zero])
      (fun _ _ ↦ differentiableAt_zpow.mpr (Or.inl (by norm_num [lam])))⟩

end Papers.arxiv_2101_10060

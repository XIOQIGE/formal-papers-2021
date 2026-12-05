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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2107_04595.PhaseCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# N-Particle Holonomic Systems, Virtual Displacements, and Kinetic Energy

Euclidean `N`-particle mechanical carriers, mass-weighted pairings, concrete Cartesian and
planar instantiations, Newton–d'Alembert virtual displacements, mass-metric pairings, and the
quadratic-affine kinetic energy decomposition (`arXiv:2107.04595v1`, Section 2).

## Main declarations

* Carriers & weights: `ParticleSpace`, `HolonomicSystem`, `HolonomicSystem.IsRegularAt`,
  `massWeight`, `sqrtMassWeight`, `euclidDot`.
* Concrete systems: `cartesian3DSystem`, `singleParticle3DSystem`, `twoParticle3DSystem`,
  `planarNParticleSystem`, `planarTwoParticleSystem`.
* Kinematics & forces: `configVel`, `linearMomentum`, `trajMomentum`, `trajMomentumRate`,
  `trajAccel`, `virtualBasis`, `virtualDisp`, `genForce`, `IsIdealConstraintForce`,
  `newton_dalembert_iff_projected`.
* Kinetic geometry: `metricG`, `christoffelXi`, `rheonomicEta`, `rheonomicZeta`, `linearB`,
  `scalarC`, `kineticEnergy`, `kineticEnergy_eq_quad_affine`,
  `restrictedKineticEnergy_eq_tmobile`.

## Formalization Notes

* In Eq. (8) (`\label{gxi}`, `main.tex:292-293`), $\zeta_i$ prints an unbound index $j$ in
  $\frac{\partial \mathbf{X}}{\partial q_j}$; `rheonomicZeta` pairs
  $\frac{\partial^2 \mathbf{X}^{(\mathsf{M})}}{\partial t^2}$ with
  $\frac{\partial \mathbf{X}}{\partial q_i}$ per Eq. (6).
-/

namespace Papers.arxiv_2107_04595

section SystemTypes

@[expose] public section

/-- Configuration space of `N` particles in Euclidean 3-space `ℝ³`. -/
abbrev ParticleSpace (N : ℕ) : Type := Fin N → EuclideanSpace ℝ (Fin 3)

/-- A holonomic system of `N` particles with strictly positive masses and position map. -/
@[ext] structure HolonomicSystem (N n : ℕ) where
  /-- Mass `M_a` of the `a`-th material point. -/
  mass : Fin N → ℝ
  /-- Strict positivity `0 < M_a` of each particle mass. -/
  mass_pos : ∀ a : Fin N, 0 < mass a
  /-- Holonomic configuration map `(q, t) ↦ X(q, t)` into `N`-particle Euclidean space. -/
  config : ConfigTime n → ParticleSpace N

end

end SystemTypes

public section

open scoped Topology ContDiff RealInnerProductSpace

/-! ### Regularity, mass weights, and Euclidean particle inner product -/

/-- Regularity at `p`: the coordinate partial derivatives `∂X / ∂q_j` are linearly independent. -/
def HolonomicSystem.IsRegularAt {N n : ℕ} (sys : HolonomicSystem N n) (p : ConfigTime n) : Prop :=
  LinearIndependent ℝ (fun j : Fin n ↦ partialQ sys.config j p)

/-- Definitional formula for `HolonomicSystem.IsRegularAt`. -/
theorem HolonomicSystem.isRegularAt_def {N n : ℕ} (sys : HolonomicSystem N n) (p : ConfigTime n) :
    sys.IsRegularAt p = LinearIndependent ℝ (fun j : Fin n ↦ partialQ sys.config j p) := by
  rfl

@[simp, grind =] theorem HolonomicSystem.isRegularAt_iff {N n : ℕ} (sys : HolonomicSystem N n)
    (p : ConfigTime n) :
    sys.IsRegularAt p ↔ LinearIndependent ℝ (fun j : Fin n ↦ partialQ sys.config j p) := by
  exact Iff.rfl

/-- Mass-weighted vector `X^{(M)} := (M₁ X₁, …, M_N X_N)` in `ParticleSpace N`. -/
def massWeight {N : ℕ} (M : Fin N → ℝ) (U : ParticleSpace N) : ParticleSpace N := fun a ↦ M a • U a

/-- Square-root mass-weighted vector `X^{(√M)} := (√M₁ X₁, …, √M_N X_N)`. -/
noncomputable def sqrtMassWeight {N : ℕ} (M : Fin N → ℝ) (U : ParticleSpace N) : ParticleSpace N :=
  fun a ↦ Real.sqrt (M a) • U a

/-- Total Euclidean inner product `∑ a, ⟪U a, V a⟫_ℝ` on `ParticleSpace N`. -/
noncomputable def euclidDot {N : ℕ} (U V : ParticleSpace N) : ℝ :=
  ∑ a : Fin N, inner ℝ (U a) (V a)

section DotWeightAPI
variable {N : ℕ} (M : Fin N → ℝ)

/-- Definitional formula for `massWeight`. -/
theorem massWeight_def (U : ParticleSpace N) : massWeight M U = fun a ↦ M a • U a := by rfl

@[simp, grind =] theorem massWeight_apply (U : ParticleSpace N) (a : Fin N) :
    massWeight M U a = M a • U a := by rfl

/-- Definitional formula for `sqrtMassWeight`. -/
theorem sqrtMassWeight_def (U : ParticleSpace N) :
    sqrtMassWeight M U = fun a ↦ Real.sqrt (M a) • U a := by rfl

@[simp, grind =] theorem sqrtMassWeight_apply (U : ParticleSpace N) (a : Fin N) :
    sqrtMassWeight M U a = Real.sqrt (M a) • U a := by rfl

/-- Definitional formula for `euclidDot`. -/
theorem euclidDot_def (U V : ParticleSpace N) : euclidDot U V = ∑ a : Fin N, inner ℝ (U a) (V a) :=
  by rfl

@[simp, grind =] theorem euclidDot_zero_left (V : ParticleSpace N) :
    euclidDot 0 V = 0 := by simp [euclidDot_def]

@[simp, grind =] theorem euclidDot_zero_right (U : ParticleSpace N) :
    euclidDot U 0 = 0 := by simp [euclidDot_def]

/-- Symmetry of `euclidDot`. -/
theorem euclidDot_comm (U V : ParticleSpace N) :
    euclidDot U V = euclidDot V U := by simp [euclidDot_def, real_inner_comm]

/-- Left additivity of `euclidDot`. -/
theorem euclidDot_add_left (U₁ U₂ V : ParticleSpace N) :
    euclidDot (U₁ + U₂) V = euclidDot U₁ V + euclidDot U₂ V := by
  simp [euclidDot_def, inner_add_left, Finset.sum_add_distrib]

/-- Right additivity of `euclidDot`. -/
theorem euclidDot_add_right (U V₁ V₂ : ParticleSpace N) :
    euclidDot U (V₁ + V₂) = euclidDot U V₁ + euclidDot U V₂ := by
  simp [euclidDot_def, inner_add_right, Finset.sum_add_distrib]

/-- Left subtraction linearity of `euclidDot`. -/
theorem euclidDot_sub_left (U₁ U₂ V : ParticleSpace N) :
    euclidDot (U₁ - U₂) V = euclidDot U₁ V - euclidDot U₂ V := by
  simp [euclidDot_def, inner_sub_left, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `euclidDot`. -/
theorem euclidDot_sub_right (U V₁ V₂ : ParticleSpace N) :
    euclidDot U (V₁ - V₂) = euclidDot U V₁ - euclidDot U V₂ := by
  simp [euclidDot_def, inner_sub_right, Finset.sum_sub_distrib]

/-- Left scalar linearity of `euclidDot`. -/
theorem euclidDot_smul_left (c : ℝ) (U V : ParticleSpace N) :
    euclidDot (c • U) V = c * euclidDot U V := by
  simp [euclidDot_def, inner_smul_left, Finset.mul_sum]

/-- Right scalar linearity of `euclidDot`. -/
theorem euclidDot_smul_right (c : ℝ) (U V : ParticleSpace N) :
    euclidDot U (c • V) = c * euclidDot U V := by
  simp [euclidDot_def, inner_smul_right, Finset.mul_sum]

/-- Left finite-sum linearity of `euclidDot`. -/
theorem euclidDot_sum_left {ι : Type*} (s : Finset ι) (U : ι → ParticleSpace N)
    (V : ParticleSpace N) : euclidDot (∑ i ∈ s, U i) V = ∑ i ∈ s, euclidDot (U i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, euclidDot_add_left, ih]

/-- Right finite-sum linearity of `euclidDot`. -/
theorem euclidDot_sum_right {ι : Type*} (s : Finset ι) (U : ParticleSpace N)
    (V : ι → ParticleSpace N) : euclidDot U (∑ i ∈ s, V i) = ∑ i ∈ s, euclidDot U (V i) := by
  rw [euclidDot_comm, euclidDot_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ euclidDot_comm _ _

/-- Nonnegativity of `euclidDot U U`. -/
theorem euclidDot_self_nonneg (U : ParticleSpace N) : 0 ≤ euclidDot U U :=
  Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg

/-- Definiteness of `euclidDot U U`. -/
theorem euclidDot_self_eq_zero_iff (U : ParticleSpace N) : euclidDot U U = 0 ↔ U = 0 := by
  rw [euclidDot_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ real_inner_self_nonneg]
  simp [funext_iff]

/-- Self-adjointness of `massWeight` for `euclidDot`. -/
theorem euclidDot_massWeight_comm (U V : ParticleSpace N) :
    euclidDot (massWeight M U) V = euclidDot U (massWeight M V) := by
  simp [euclidDot_def, massWeight_apply, inner_smul_left, inner_smul_right]

end DotWeightAPI

/-- Mass-weighted pairing expressed via square-root mass weights. -/
theorem euclidDot_massWeight_eq_sqrt {N n : ℕ} (sys : HolonomicSystem N n)
    (U V : ParticleSpace N) : euclidDot (massWeight sys.mass U) V =
      euclidDot (sqrtMassWeight sys.mass U) (sqrtMassWeight sys.mass V) := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [massWeight_apply, sqrtMassWeight_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [← mul_assoc, Real.mul_self_sqrt (sys.mass_pos a).le]

/-- Continuous linear equivalence on `ParticleSpace N` scaling each particle by `M a`. -/
noncomputable def massWeightCLE {N : ℕ} {M : Fin N → ℝ} (hM : ∀ a, M a ≠ 0) :
    ParticleSpace N ≃L[ℝ] ParticleSpace N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := massWeight M, invFun := massWeight (fun a ↦ (M a)⁻¹)
      left_inv := fun U ↦ by ext a i; simp [massWeight_apply, ← mul_assoc, inv_mul_cancel₀ (hM a)]
      right_inv := fun U ↦ by ext a i; simp [massWeight_apply, ← mul_assoc, mul_inv_cancel₀ (hM a)]
      map_add' := fun U V ↦ by ext a i; simp [massWeight_apply, smul_add]
      map_smul' := fun c U ↦ by ext a i; simp [massWeight_apply, smul_comm c] }

/-- Square-root mass weighting preserves linear independence of vector families. -/
theorem linearIndependent_sqrtMassWeight {N n : ℕ} (sys : HolonomicSystem N n)
    {v : Fin n → ParticleSpace N} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fun j ↦ sqrtMassWeight sys.mass (v j)) := by
  let e := massWeightCLE (fun a ↦ (Real.sqrt_pos.mpr (sys.mass_pos a)).ne')
  exact hv.map' e.toLinearMap (LinearEquiv.ker e.toLinearEquiv)

private lemma fderiv_dir_massWeight {P : Type*} {N : ℕ} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {M : Fin N → ℝ} (hM : ∀ a, M a ≠ 0) (U : P → ParticleSpace N) (p w : P) :
    fderiv ℝ (fun x ↦ massWeight M (U x)) p w = massWeight M (fderiv ℝ U p w) := by
  let e := massWeightCLE hM
  by_cases hU : DifferentiableAt ℝ U p
  · exact congrFun (congrArg DFunLike.coe
      ((e : ParticleSpace N →L[ℝ] ParticleSpace N).hasFDerivAt.comp p hU.hasFDerivAt).fderiv) w
  · have hnot : ¬ DifferentiableAt ℝ (fun x ↦ massWeight M (U x)) p := by
      intro hm
      have hc := (e.symm.toContinuousLinearMap.differentiableAt (x := e (U p))).comp p hm
      exact hU (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
        (e.symm_apply_apply (U x)).symm))
    have h0 : massWeight M (0 : ParticleSpace N) = 0 := by ext a i; simp [massWeight_apply]
    simp [fderiv_zero_of_not_differentiableAt hU, fderiv_zero_of_not_differentiableAt hnot, h0]

/-- Commutativity of `partialQ` with `massWeight sys.mass`. -/
theorem partialQ_massWeight_fn {N n : ℕ} (sys : HolonomicSystem N n)
    (U : ConfigTime n → ParticleSpace N) (j : Fin n) (p : ConfigTime n) :
    partialQ (fun x ↦ massWeight sys.mass (U x)) j p = massWeight sys.mass (partialQ U j p) := by
  simp only [partialQ_apply]
  exact fderiv_dir_massWeight (fun a ↦ (sys.mass_pos a).ne') U p (Pi.single j 1, 0)

/-- Commutativity of `partialT` with `massWeight sys.mass`. -/
theorem partialT_massWeight_fn {N n : ℕ} (sys : HolonomicSystem N n)
    (U : ConfigTime n → ParticleSpace N) (p : ConfigTime n) :
    partialT (fun x ↦ massWeight sys.mass (U x)) p = massWeight sys.mass (partialT U p) := by
  simp only [partialT_apply]
  exact fderiv_dir_massWeight (fun a ↦ (sys.mass_pos a).ne') U p (0, 1)

/-- Local `C^r` smoothness of `fun x ↦ massWeight sys.mass (sys.config x)`. -/
theorem contDiffAt_massWeight_config {N n : ℕ} (sys : HolonomicSystem N n) {r : ℕ∞ω}
    {p : ConfigTime n} (hc : ContDiffAt ℝ r sys.config p) :
    ContDiffAt ℝ r (fun x ↦ massWeight sys.mass (sys.config x)) p :=
  (massWeightCLE (fun a ↦ (sys.mass_pos a).ne')).toContinuousLinearMap.contDiff.contDiffAt.comp p hc

private lemma fderiv_dir_euclidDot {P : Type*} {N : ℕ} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U V : P → ParticleSpace N} {p w : P}
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) :
    fderiv ℝ (fun x ↦ euclidDot (U x) (V x)) p w =
      euclidDot (fderiv ℝ U p w) (V p) + euclidDot (U p) (fderiv ℝ V p w) := by
  have hterm : ∀ a : Fin N, DifferentiableAt ℝ (fun x ↦ inner ℝ (U x a) (V x a)) p := fun a ↦
    (differentiableAt_pi.mp hU a).inner ℝ (differentiableAt_pi.mp hV a)
  have hsum : HasFDerivAt (fun x ↦ ∑ a : Fin N, inner ℝ (U x a) (V x a))
      (∑ a : Fin N, fderiv ℝ (fun x ↦ inner ℝ (U x a) (V x a)) p) p := by
    convert HasFDerivAt.sum fun a _ ↦ (hterm a).hasFDerivAt using 1; ext x; simp
  rw [show (fun x ↦ euclidDot (U x) (V x)) = fun x ↦ ∑ a : Fin N, inner ℝ (U x a) (V x a) from
    funext fun x ↦ euclidDot_def _ _, hsum.fderiv]
  simp only [sum_apply, euclidDot_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hd := fderiv_inner_apply (𝕜 := ℝ) (differentiableAt_pi.mp hU a)
    (differentiableAt_pi.mp hV a) w
  have hf : ∀ (W : P → ParticleSpace N) (hW : DifferentiableAt ℝ W p),
      fderiv ℝ (fun x ↦ W x a) p w = fderiv ℝ W p w a := fun W hW ↦ by
    have ha := (ContinuousLinearMap.proj a :
      ParticleSpace N →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp p hW.hasFDerivAt
    exact congrFun (congrArg DFunLike.coe ha.fderiv) w
  rw [hd, hf U hU, hf V hV, add_comm]

/-- Product rule for `partialQ` of `euclidDot`. -/
theorem partialQ_euclidDot {N n : ℕ} {U V : ConfigTime n → ParticleSpace N} {p : ConfigTime n}
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) (j : Fin n) :
    partialQ (fun x ↦ euclidDot (U x) (V x)) j p =
      euclidDot (partialQ U j p) (V p) + euclidDot (U p) (partialQ V j p) := by
  simp only [partialQ_apply]; exact fderiv_dir_euclidDot hU hV

/-- Product rule for `partialT` of `euclidDot`. -/
theorem partialT_euclidDot {N n : ℕ} {U V : ConfigTime n → ParticleSpace N} {p : ConfigTime n}
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) :
    partialT (fun x ↦ euclidDot (U x) (V x)) p =
      euclidDot (partialT U p) (V p) + euclidDot (U p) (partialT V p) := by
  simp only [partialT_apply]; exact fderiv_dir_euclidDot hU hV

/-! ### Concrete `N`-particle instantiations -/

/-- Unconstrained Cartesian `N`-particle system in `ℝ³` with `3 * N` coordinates. -/
noncomputable def cartesian3DSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a) :
    HolonomicSystem N (3 * N) where
  mass := M; mass_pos := hM
  config := fun p a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun c ↦ p.1 (finProdFinEquiv (c, a))

/-- Unconstrained Cartesian `1`-particle system in `ℝ³` with `3` coordinates. -/
noncomputable def singleParticle3DSystem (M : ℝ) (hM : 0 < M) : HolonomicSystem 1 3 where
  mass := fun _ ↦ M; mass_pos := fun _ ↦ hM
  config := fun p _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm p.1

/-- Unconstrained Cartesian `2`-particle system in `ℝ³` with `6` coordinates. -/
noncomputable def twoParticle3DSystem (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    HolonomicSystem 2 6 := cartesian3DSystem ![M₁, M₂] (fun a ↦ by fin_cases a <;> simpa using ‹_›)

/-- Unconstrained planar `N`-particle system in `(x, y)` (`z = 0`) with `2 * N` coordinates. -/
noncomputable def planarNParticleSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a) :
    HolonomicSystem N (2 * N) where
  mass := M; mass_pos := hM
  config := fun p a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (Fin.cases (p.1 (finProdFinEquiv (0, a)))
      (Fin.cases (p.1 (finProdFinEquiv (1, a))) (fun _ ↦ 0)))

/-- Unconstrained planar `2`-particle system with coordinates `(x₁, y₁, x₂, y₂)`. -/
noncomputable def planarTwoParticleSystem (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    HolonomicSystem 2 4 :=
  planarNParticleSystem ![M₁, M₂] (fun a ↦ by fin_cases a <;> simpa using ‹_›)

@[simp] theorem cartesian3DSystem_mass {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a) :
    (cartesian3DSystem M hM).mass = M := by rfl

@[simp] theorem cartesian3DSystem_config {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (p : ConfigTime (3 * N)) (a : Fin N) :
    (cartesian3DSystem M hM).config p a =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm fun c ↦ p.1 (finProdFinEquiv (c, a)) := by rfl

@[simp] theorem singleParticle3DSystem_mass (M : ℝ) (hM : 0 < M) :
    (singleParticle3DSystem M hM).mass = fun _ ↦ M := by rfl

@[simp] theorem singleParticle3DSystem_config (M : ℝ) (hM : 0 < M) (p : ConfigTime 3)
    (a : Fin 1) :
    (singleParticle3DSystem M hM).config p a = (EuclideanSpace.equiv (Fin 3) ℝ).symm p.1 := by rfl

@[simp] theorem planarNParticleSystem_mass {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a) :
    (planarNParticleSystem M hM).mass = M := by rfl

@[simp] theorem planarNParticleSystem_config {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a : Fin N, 0 < M a)
    (p : ConfigTime (2 * N)) (a : Fin N) :
    (planarNParticleSystem M hM).config p a = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (Fin.cases (p.1 (finProdFinEquiv (0, a)))
        (Fin.cases (p.1 (finProdFinEquiv (1, a))) (fun _ ↦ 0))) := by rfl

private lemma linearIndependent_clm_coord {N n : ℕ} (L : ConfigTime n →L[ℝ] ParticleSpace N)
    (hcoord : ∀ j : Fin n, ∃ (a : Fin N) (c : Fin 3),
      ∀ k : Fin n, (L (Pi.single k 1, 0) a).ofLp c = (Pi.single k (1 : ℝ) : Fin n → ℝ) j)
    (p : ConfigTime n) : LinearIndependent ℝ (fun k : Fin n ↦ partialQ L k p) := by
  rw [Fintype.linearIndependent_iff]; intro coef hc j; obtain ⟨a, c, hac⟩ := hcoord j
  have hpart : ∀ k : Fin n, partialQ L k p = L (Pi.single k 1, 0) := fun k ↦ by
    rw [partialQ_apply, L.hasFDerivAt.fderiv]
  let proj : ParticleSpace N →ₗ[ℝ] ℝ :=
    { toFun := fun U ↦ (U a).ofLp c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev := congr_arg proj hc
  simp only [map_sum, map_smul, smul_eq_mul, hpart] at hev
  change ∑ k : Fin n, coef k * (L (Pi.single k 1, 0) a).ofLp c = 0 at hev
  simp only [hac, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hev
  exact hev

private noncomputable def singleParticleCLM : ConfigTime 3 →L[ℝ] ParticleSpace 1 :=
  ContinuousLinearMap.pi fun _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)

/-- Smoothness of `singleParticle3DSystem`. -/
theorem contDiff_singleParticle3DSystem (M : ℝ) (hM : 0 < M) :
    ContDiff ℝ ⊤ (singleParticle3DSystem M hM).config := singleParticleCLM.contDiff

/-- Regularity of `singleParticle3DSystem` at every configuration-time point. -/
theorem isRegularAt_singleParticle3DSystem (M : ℝ) (hM : 0 < M) (p : ConfigTime 3) :
    (singleParticle3DSystem M hM).IsRegularAt p :=
  linearIndependent_clm_coord singleParticleCLM (fun j ↦ ⟨0, j, fun _ ↦ rfl⟩) p

private noncomputable def cartesian3DCLM (N : ℕ) : ConfigTime (3 * N) →L[ℝ] ParticleSpace N :=
  ContinuousLinearMap.pi fun a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun c ↦ (ContinuousLinearMap.proj (finProdFinEquiv (c, a))).comp
      (ContinuousLinearMap.fst ℝ (Fin (3 * N) → ℝ) ℝ))

/-- Smoothness of `cartesian3DSystem`. -/
theorem contDiff_cartesian3DSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a, 0 < M a) :
    ContDiff ℝ ⊤ (cartesian3DSystem M hM).config := (cartesian3DCLM N).contDiff

/-- Regularity of `cartesian3DSystem` at every configuration-time point. -/
theorem isRegularAt_cartesian3DSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a, 0 < M a)
    (p : ConfigTime (3 * N)) : (cartesian3DSystem M hM).IsRegularAt p := by
  refine linearIndependent_clm_coord (cartesian3DCLM N) (fun j ↦ ?_) p
  obtain ⟨⟨c₀, a₀⟩, hca⟩ := finProdFinEquiv.surjective j
  exact ⟨a₀, c₀, fun k ↦ by dsimp [cartesian3DCLM]; simp [hca]⟩

private noncomputable def planarNCLM (N : ℕ) : ConfigTime (2 * N) →L[ℝ] ParticleSpace N :=
  ContinuousLinearMap.pi fun a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun c : Fin 3 ↦
      Fin.cases ((ContinuousLinearMap.proj (finProdFinEquiv (0, a))).comp
        (ContinuousLinearMap.fst ℝ _ _))
        (Fin.cases ((ContinuousLinearMap.proj (finProdFinEquiv (1, a))).comp
          (ContinuousLinearMap.fst ℝ _ _)) (fun _ ↦ 0)) c)

/-- Smoothness of `planarNParticleSystem`. -/
theorem contDiff_planarNParticleSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a, 0 < M a) :
    ContDiff ℝ ⊤ (planarNParticleSystem M hM).config := by
  have hcfg : (planarNParticleSystem M hM).config = planarNCLM N := by
    ext p a c; refine Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) c
  rw [hcfg]; exact (planarNCLM N).contDiff

/-- Regularity of `planarNParticleSystem` at every configuration-time point. -/
theorem isRegularAt_planarNParticleSystem {N : ℕ} (M : Fin N → ℝ) (hM : ∀ a, 0 < M a)
    (p : ConfigTime (2 * N)) : (planarNParticleSystem M hM).IsRegularAt p := by
  have hcfg : (planarNParticleSystem M hM).config = planarNCLM N := by
    ext p a c; refine Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) c
  rw [HolonomicSystem.isRegularAt_iff, hcfg]
  refine linearIndependent_clm_coord (planarNCLM N) (fun j ↦ ?_) p
  obtain ⟨⟨c₀, a₀⟩, hca⟩ := finProdFinEquiv.surjective j
  refine ⟨a₀, Fin.castAdd 1 c₀, fun k ↦ ?_⟩
  fin_cases c₀
  · have h0 : finProdFinEquiv (0, a₀) = j := by simpa using hca
    change ((planarNCLM N (Pi.single k 1, 0) a₀ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) 0 = _
    rw [← h0]; rfl
  · have h1 : finProdFinEquiv (1, a₀) = j := by simpa using hca
    change ((planarNCLM N (Pi.single k 1, 0) a₀ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) 1 = _
    rw [← h1]; rfl

/-! ### Velocities, momenta, virtual displacements, and ideal-constraint projection -/

/-- Configuration velocity `Ẋ = ∑ j, q̇_j ∂X/∂q_j + ∂X/∂t` on `PhaseTime n n`. -/
noncomputable def configVel {N n : ℕ} (sys : HolonomicSystem N n) (p : PhaseTime n n) :
    ParticleSpace N :=
  (∑ j : Fin n, p.1.2 j • partialQ sys.config j (p.1.1, p.2)) + partialT sys.config (p.1.1, p.2)

/-- Linear momentum `Q = Ẋ^{(M)}` on `PhaseTime n n`. -/
noncomputable def linearMomentum {N n : ℕ} (sys : HolonomicSystem N n) (p : PhaseTime n n) :
    ParticleSpace N := massWeight sys.mass (configVel sys p)

/-- Linear momentum along a trajectory `q : ℝ → Fin n → ℝ`. -/
noncomputable def trajMomentum {N n : ℕ} (sys : HolonomicSystem N n) (q : ℝ → Fin n → ℝ)
    (t : ℝ) : ParticleSpace N := linearMomentum sys (fullPhasePoint q t)

/-- Time rate of change `Q̇ = d/dt Q(q(t), q̇(t), t)` along `q`. -/
noncomputable def trajMomentumRate {N n : ℕ} (sys : HolonomicSystem N n) (q : ℝ → Fin n → ℝ)
    (t : ℝ) : ParticleSpace N := deriv (trajMomentum sys q) t

/-- Acceleration `Ẍ = d/dt Ẋ(q(t), q̇(t), t)` along `q`. -/
noncomputable def trajAccel {N n : ℕ} (sys : HolonomicSystem N n) (q : ℝ → Fin n → ℝ) (t : ℝ) :
    ParticleSpace N := deriv (fun s ↦ configVel sys (fullPhasePoint q s)) t

/-- Virtual basis vector `X_r = ∂X/∂q_r + ∑ ν, (∂α_ν/∂q̇_r) ∂X/∂q_{m+ν}` for `r : Fin m`. -/
noncomputable def virtualBasis {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (r : Fin m) (p : PhaseTime (m + k) m) :
    ParticleSpace N :=
  partialQ sys.config (Fin.castAdd k r) (p.1.1, p.2) +
    ∑ ν : Fin k, phasePartialV (α ν) r p • partialQ sys.config (Fin.natAdd m ν) (p.1.1, p.2)

/-- Virtual displacement `X̂̇(w) = ∑ r, w_r X_r` consistent with constraints `α`. -/
noncomputable def virtualDisp {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) (w : Fin m → ℝ) :
    ParticleSpace N := ∑ r : Fin m, w r • virtualBasis sys α r p

/-- Generalized force `F^{(q_j)} = F_act · (∂X / ∂q_j)`. -/
noncomputable def genForce {N n : ℕ} (sys : HolonomicSystem N n) (F_act : ParticleSpace N)
    (j : Fin n) (p : ConfigTime n) : ℝ := euclidDot F_act (partialQ sys.config j p)

/-- Ideal constraint force assumption: `R · X̂̇(w) = 0` for all virtual velocities `w`. -/
def IsIdealConstraintForce {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) (R : ParticleSpace N) : Prop :=
  ∀ w : Fin m → ℝ, euclidDot R (virtualDisp sys α p w) = 0

section VelMomAPI
variable {N n m k : ℕ} (sys : HolonomicSystem N n) (p : PhaseTime n n) (q : ℝ → Fin n → ℝ) (t : ℝ)

/-- Definitional formula for `configVel`. -/
theorem configVel_def : configVel sys p = (∑ j : Fin n, p.1.2 j • partialQ sys.config j
    (p.1.1, p.2)) + partialT sys.config (p.1.1, p.2) := by rfl

/-- Definitional formula for `linearMomentum`. -/
theorem linearMomentum_def : linearMomentum sys p = massWeight sys.mass (configVel sys p) := by rfl

/-- Definitional formula for `trajMomentum`. -/
theorem trajMomentum_def :
    trajMomentum sys q t = linearMomentum sys (fullPhasePoint q t) := by rfl

/-- Definitional formula for `trajMomentumRate`. -/
theorem trajMomentumRate_def : trajMomentumRate sys q t = deriv (trajMomentum sys q) t := by rfl

/-- Definitional formula for `trajAccel`. -/
theorem trajAccel_def :
    trajAccel sys q t = deriv (fun s ↦ configVel sys (fullPhasePoint q s)) t := by rfl

/-- Definitional formula for `virtualBasis`. -/
theorem virtualBasis_def (sys' : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (r : Fin m) (p' : PhaseTime (m + k) m) :
    virtualBasis sys' α r p' = partialQ sys'.config (Fin.castAdd k r) (p'.1.1, p'.2) + ∑ ν : Fin k,
      phasePartialV (α ν) r p' • partialQ sys'.config (Fin.natAdd m ν) (p'.1.1, p'.2) := by rfl

/-- Definitional formula for `virtualDisp`. -/
theorem virtualDisp_def (sys' : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p' : PhaseTime (m + k) m) (w : Fin m → ℝ) :
    virtualDisp sys' α p' w = ∑ r : Fin m, w r • virtualBasis sys' α r p' := by rfl

/-- Definitional formula for `genForce`. -/
theorem genForce_def (F_act : ParticleSpace N) (j : Fin n) (pc : ConfigTime n) :
    genForce sys F_act j pc = euclidDot F_act (partialQ sys.config j pc) := by rfl

/-- Definitional formula for `IsIdealConstraintForce`. -/
theorem isIdealConstraintForce_def (sys' : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p' : PhaseTime (m + k) m) (R : ParticleSpace N) :
    IsIdealConstraintForce sys' α p' R =
      (∀ w : Fin m → ℝ, euclidDot R (virtualDisp sys' α p' w) = 0) := by rfl

end VelMomAPI

/-- Equivalence between the Newton–d'Alembert principle `(Q̇ - F_act - R) · X̂̇(w) = 0` for all `w`
and the `m` projected Newtonian equations `(Q̇ - F_act) · X_r = 0` for an ideal constraint force. -/
theorem newton_dalembert_iff_projected {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (q : ℝ → Fin (m + k) → ℝ)
    (F_act R : ℝ → ParticleSpace N) (t : ℝ)
    (hIdeal : IsIdealConstraintForce sys α (phasePoint q t) (R t)) :
    (∀ w : Fin m → ℝ, euclidDot (trajMomentumRate sys q t - F_act t - R t)
        (virtualDisp sys α (phasePoint q t) w) = 0) ↔
      ∀ r : Fin m, euclidDot (trajMomentumRate sys q t - F_act t)
        (virtualBasis sys α r (phasePoint q t)) = 0 := by
  have hsub : ∀ w : Fin m → ℝ,
      euclidDot (trajMomentumRate sys q t - F_act t - R t) (virtualDisp sys α (phasePoint q t) w) =
      euclidDot (trajMomentumRate sys q t - F_act t) (virtualDisp sys α (phasePoint q t) w) :=
    fun w ↦ by rw [euclidDot_sub_left, hIdeal w, sub_zero]
  simp_rw [hsub, virtualDisp_def, euclidDot_sum_right, euclidDot_smul_right]
  refine ⟨fun h r ↦ ?_, fun h w ↦ Finset.sum_eq_zero fun r _ ↦ by simp [h r]⟩
  simpa [Pi.single_apply] using h (Pi.single r 1)

/-! ### Geometric-mass pairings and kinetic energy -/

/-- Mass-metric tensor entry `g_{i,j} = (∂X^{(M)}/∂q_i) · (∂X/∂q_j)`. -/
noncomputable def metricG {N n : ℕ} (sys : HolonomicSystem N n) (i j : Fin n)
    (p : ConfigTime n) : ℝ :=
  euclidDot (partialQ (fun x ↦ massWeight sys.mass (sys.config x)) i p) (partialQ sys.config j p)

/-- Christoffel-type three-index pairing `ξ_{i,j,l} = (∂²X^{(M)}/∂q_i∂q_j) · (∂X/∂q_l)`. -/
noncomputable def christoffelXi {N n : ℕ} (sys : HolonomicSystem N n) (i j l : Fin n)
    (p : ConfigTime n) : ℝ :=
  euclidDot (partialQ (partialQ (fun x ↦ massWeight sys.mass (sys.config x)) j) i p)
    (partialQ sys.config l p)

/-- Mixed configuration-time pairing `η_{i,j} = (∂²X^{(M)}/∂q_i∂t) · (∂X/∂q_j)`. -/
noncomputable def rheonomicEta {N n : ℕ} (sys : HolonomicSystem N n) (i j : Fin n)
    (p : ConfigTime n) : ℝ :=
  euclidDot (partialQ (partialT (fun x ↦ massWeight sys.mass (sys.config x))) i p)
    (partialQ sys.config j p)

/-- Second-time pairing `ζ_i = (∂²X^{(M)}/∂t²) · (∂X/∂q_i)` (with repaired index `q_i`). -/
noncomputable def rheonomicZeta {N n : ℕ} (sys : HolonomicSystem N n) (i : Fin n)
    (p : ConfigTime n) : ℝ :=
  euclidDot (partialT (partialT (fun x ↦ massWeight sys.mass (sys.config x))) p)
    (partialQ sys.config i p)

/-- Linear kinetic-energy coefficient `b_i = (∂X^{(M)}/∂q_i) · (∂X/∂t)`. -/
noncomputable def linearB {N n : ℕ} (sys : HolonomicSystem N n) (i : Fin n) (p : ConfigTime n) :
    ℝ :=
  euclidDot (partialQ (fun x ↦ massWeight sys.mass (sys.config x)) i p) (partialT sys.config p)

/-- Zeroth-order kinetic-energy term `c = (1/2) (∂X^{(M)}/∂t) · (∂X/∂t)`. -/
noncomputable def scalarC {N n : ℕ} (sys : HolonomicSystem N n) (p : ConfigTime n) : ℝ :=
  (1 / 2 : ℝ) *
    euclidDot (partialT (fun x ↦ massWeight sys.mass (sys.config x)) p) (partialT sys.config p)

section PairingsAPI
variable {N n : ℕ} (sys : HolonomicSystem N n) (p : ConfigTime n)

/-- Definitional formula for `metricG`. -/
theorem metricG_def (i j : Fin n) : metricG sys i j p =
    euclidDot (partialQ (fun x ↦ massWeight sys.mass (sys.config x)) i p)
      (partialQ sys.config j p) := by rfl

/-- Symmetry of the mass metric `g_{i,j} = g_{j,i}`. -/
theorem metricG_symm (i j : Fin n) : metricG sys i j p = metricG sys j i p := by
  simp [metricG_def, partialQ_massWeight_fn, euclidDot_massWeight_comm, euclidDot_comm]

/-- Definitional formula for `christoffelXi`. -/
theorem christoffelXi_def (i j l : Fin n) : christoffelXi sys i j l p =
    euclidDot (partialQ (partialQ (fun x ↦ massWeight sys.mass (sys.config x)) j) i p)
      (partialQ sys.config l p) := by rfl

/-- Symmetry of `christoffelXi` in its first two indices for `C^2` systems. -/
theorem christoffelXi_symm {p : ConfigTime n} (hc : ContDiffAt ℝ 2 sys.config p) (i j l : Fin n) :
    christoffelXi sys i j l p = christoffelXi sys j i l p := by
  rw [christoffelXi_def, christoffelXi_def, partialQ_comm (contDiffAt_massWeight_config sys hc)]

/-- Definitional formula for `rheonomicEta`. -/
theorem rheonomicEta_def (i j : Fin n) : rheonomicEta sys i j p =
    euclidDot (partialQ (partialT (fun x ↦ massWeight sys.mass (sys.config x))) i p)
      (partialQ sys.config j p) := by rfl

/-- Definitional formula for `rheonomicZeta`. -/
theorem rheonomicZeta_def (i : Fin n) : rheonomicZeta sys i p =
    euclidDot (partialT (partialT (fun x ↦ massWeight sys.mass (sys.config x))) p)
      (partialQ sys.config i p) := by rfl

/-- Definitional formula for `linearB`. -/
theorem linearB_def (i : Fin n) : linearB sys i p = euclidDot
    (partialQ (fun x ↦ massWeight sys.mass (sys.config x)) i p) (partialT sys.config p) := by rfl

/-- Definitional formula for `scalarC`. -/
theorem scalarC_def : scalarC sys p = (1 / 2 : ℝ) * euclidDot
    (partialT (fun x ↦ massWeight sys.mass (sys.config x)) p) (partialT sys.config p) := by rfl

end PairingsAPI

/-- Configuration partial derivative `∂g_{i,j}/∂q_l = ξ_{l,i,j} + ξ_{l,j,i}`. -/
theorem partialQ_metricG {N n : ℕ} (sys : HolonomicSystem N n) {p : ConfigTime n}
    (hc : ContDiffAt ℝ 2 sys.config p) (i j l : Fin n) :
    partialQ (metricG sys i j) l p = christoffelXi sys l i j p + christoffelXi sys l j i p := by
  have hm := contDiffAt_massWeight_config sys hc
  rw [show metricG sys i j = fun x ↦ euclidDot (partialQ (fun y ↦ massWeight sys.mass
      (sys.config y)) i x) (partialQ sys.config j x) from funext fun x ↦ metricG_def sys x i j,
    partialQ_euclidDot (differentiableAt_partialQ i hm) (differentiableAt_partialQ j hc) l]
  congr 1; rw [partialQ_massWeight_fn, euclidDot_massWeight_comm]
  have heq : partialQ (fun y ↦ massWeight sys.mass (sys.config y)) j =
      fun x ↦ massWeight sys.mass (partialQ sys.config j x) :=
    funext fun x ↦ partialQ_massWeight_fn sys sys.config j x
  rw [← partialQ_massWeight_fn sys (partialQ sys.config j) l p, ← heq, euclidDot_comm,
    christoffelXi_def]

/-- Time partial derivative `∂g_{i,j}/∂t = η_{i,j} + η_{j,i}`. -/
theorem partialT_metricG {N n : ℕ} (sys : HolonomicSystem N n) {p : ConfigTime n}
    (hc : ContDiffAt ℝ 2 sys.config p) (i j : Fin n) :
    partialT (metricG sys i j) p = rheonomicEta sys i j p + rheonomicEta sys j i p := by
  have hm := contDiffAt_massWeight_config sys hc
  rw [show metricG sys i j = fun x ↦ euclidDot (partialQ (fun y ↦ massWeight sys.mass
      (sys.config y)) i x) (partialQ sys.config j x) from funext fun x ↦ metricG_def sys x i j,
    partialT_euclidDot (differentiableAt_partialQ i hm) (differentiableAt_partialQ j hc)]
  congr 1
  · rw [← partialQ_partialT_comm hm, rheonomicEta_def]
  · rw [partialQ_massWeight_fn, euclidDot_massWeight_comm]
    have heq : partialQ (fun y ↦ massWeight sys.mass (sys.config y)) j =
        fun x ↦ massWeight sys.mass (partialQ sys.config j x) :=
      funext fun x ↦ partialQ_massWeight_fn sys sys.config j x
    rw [← partialT_massWeight_fn sys (partialQ sys.config j) p, ← heq, euclidDot_comm,
      ← partialQ_partialT_comm hm, rheonomicEta_def]

/-- Total kinetic energy `T = (1/2) Q · Ẋ` on `PhaseTime n n`. -/
noncomputable def kineticEnergy {N n : ℕ} (sys : HolonomicSystem N n) (p : PhaseTime n n) : ℝ :=
  (1 / 2 : ℝ) * euclidDot (linearMomentum sys p) (configVel sys p)

/-- Definitional formula for `kineticEnergy`. -/
theorem kineticEnergy_def {N n : ℕ} (sys : HolonomicSystem N n) (p : PhaseTime n n) :
    kineticEnergy sys p =
      (1 / 2 : ℝ) * euclidDot (linearMomentum sys p) (configVel sys p) := by rfl

/-- Expansion of kinetic energy as a quadratic-affine polynomial in velocities `q̇`. -/
theorem kineticEnergy_eq_quad_affine {N n : ℕ} (sys : HolonomicSystem N n) (p : PhaseTime n n) :
    kineticEnergy sys p =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, metricG sys i j (p.1.1, p.2) * p.1.2 i * p.1.2 j +
        ∑ i : Fin n, linearB sys i (p.1.1, p.2) * p.1.2 i + scalarC sys (p.1.1, p.2) := by
  let e := massWeightCLE (fun a ↦ (sys.mass_pos a).ne')
  have hQ : linearMomentum sys p =
      (∑ i : Fin n, p.1.2 i •
        partialQ (fun x ↦ massWeight sys.mass (sys.config x)) i (p.1.1, p.2)) +
      partialT (fun x ↦ massWeight sys.mass (sys.config x)) (p.1.1, p.2) := by
    rw [linearMomentum_def]; change e (configVel sys p) = _; rw [configVel_def, map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]; congr 1
      exact (partialQ_massWeight_fn sys sys.config i (p.1.1, p.2)).symm
    · exact (partialT_massWeight_fn sys sys.config (p.1.1, p.2)).symm
  rw [kineticEnergy_def, hQ, configVel_def]
  simp only [euclidDot_add_left, euclidDot_add_right, euclidDot_sum_left, euclidDot_sum_right,
    euclidDot_smul_left, euclidDot_smul_right]
  have hcross : ∑ j : Fin n, p.1.2 j *
      euclidDot (partialT (fun x ↦ massWeight sys.mass (sys.config x)) (p.1.1, p.2))
        (partialQ sys.config j (p.1.1, p.2)) =
      ∑ i : Fin n, p.1.2 i *
        euclidDot (partialQ (fun x ↦ massWeight sys.mass (sys.config x)) i (p.1.1, p.2))
          (partialT sys.config (p.1.1, p.2)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialQ_massWeight_fn, partialT_massWeight_fn, euclidDot_massWeight_comm, euclidDot_comm]
  have hsc : euclidDot (partialT (fun x ↦ massWeight sys.mass (sys.config x)) (p.1.1, p.2))
      (partialT sys.config (p.1.1, p.2)) = 2 * scalarC sys (p.1.1, p.2) := by
    rw [scalarC_def]; ring
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, hsc, ← metricG_def, ← linearB_def]
  have hqsum : (∑ x : Fin n, ∑ i : Fin n, (1 / 2 : ℝ) * (p.1.2 x * (p.1.2 i *
      metricG sys i x (p.1.1, p.2)))) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, metricG sys i j (p.1.1, p.2) * p.1.2 i * p.1.2 j := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hbsum : (∑ x : Fin n, (1 / 2 : ℝ) * (p.1.2 x *
        euclidDot (partialT (fun y ↦ massWeight sys.mass (sys.config y)) (p.1.1, p.2))
          (partialQ sys.config x (p.1.1, p.2)))) +
      (∑ i : Fin n, (1 / 2 : ℝ) * (p.1.2 i * linearB sys i (p.1.1, p.2))) =
      ∑ i : Fin n, linearB sys i (p.1.1, p.2) * p.1.2 i := by
    rw [← Finset.mul_sum, hcross, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← linearB_def]; ring
  simp_rw [Finset.mul_sum] at hqsum; rw [hqsum]; linarith [hbsum]

/-- Expansion of the restricted kinetic energy `T*` in terms of `metricG`, `linearB`, `scalarC`,
and the explicit constraint functions `α`. -/
theorem restrictedKineticEnergy_eq_tmobile {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) :
    restrictToConstraints (kineticEnergy sys) α p =
      (1 / 2 : ℝ) *
          (∑ r : Fin m, ∑ s : Fin m,
            metricG sys (Fin.castAdd k r) (Fin.castAdd k s) (p.1.1, p.2) * p.1.2 r * p.1.2 s +
            ∑ ν : Fin k, ∑ μ : Fin k,
              metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) * α ν p * α μ p) +
        ∑ r : Fin m, ∑ ν : Fin k,
          metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * p.1.2 r * α ν p +
        ∑ r : Fin m, linearB sys (Fin.castAdd k r) (p.1.1, p.2) * p.1.2 r +
        ∑ ν : Fin k, linearB sys (Fin.natAdd m ν) (p.1.1, p.2) * α ν p +
        scalarC sys (p.1.1, p.2) := by
  rw [restrictToConstraints_apply, kineticEnergy_eq_quad_affine]
  simp only [Fin.sum_univ_add, liftVel_castAdd, liftVel_natAdd, Finset.sum_add_distrib]
  have hsym : ∑ x : Fin k, ∑ y : Fin m, metricG sys (Fin.natAdd m x) (Fin.castAdd k y)
      (p.1.1, p.2) * α x p * p.1.2 y = ∑ r : Fin m, ∑ ν : Fin k,
      metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * p.1.2 r * α ν p := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [metricG_symm]; ring
  rw [hsym]; ring

end

end Papers.arxiv_2107_04595

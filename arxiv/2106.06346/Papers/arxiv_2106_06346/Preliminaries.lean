module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihong Xia, Tingjie Zhou, "Symmetry in
   n-body problem via group representations", arXiv:2106.06346,
   https://arxiv.org/abs/2106.06346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.CentralConfiguration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Planar Central Configurations, Hamiltonian Dynamics, and Rotating Coordinates

This module formalizes the celestial mechanics preliminaries of Xia and Zhou (arXiv:2106.06346)
in Lean under standard Lean axioms, modeling planar $n$-body configurations on
`Fin n → EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.«arxiv-2106.06346».momentOfInertia`: planar moment of inertia
  $I(q) = \frac{1}{2} \sum_i m_i \|q_i\|^2$, positivity, and `hasFDerivAt_momentOfInertia`.
- `Papers.«arxiv-2106.06346».newtonianPotential_eq_coord_sum`: coordinate formula expressing
  `Dynamics.newtonianPotential` in terms of planar coordinates $(x_i, y_i)$.
- `Papers.«arxiv-2106.06346».scaledPotential`,
  `Papers.«arxiv-2106.06346».sqrtTwoInertiaPotential`,
  `Papers.«arxiv-2106.06346».inertiaEllipsoid`: scaled potentials $\sqrt{I}\, U$, $\sqrt{2 I}\, U$,
  and the unit inertia ellipsoid $S = \{q \mid I(q) = 1\}$.
- `Papers.«arxiv-2106.06346».IsPlanarCentralConfigWith`,
  `Papers.«arxiv-2106.06346».IsPlanarCentralConfig`: planar central configurations, multiplier
  formula $\lambda = -U(q)/(2 I(q)) < 0$, and center-of-mass vanishing $\sum_i m_i q_i = 0$.
- `Papers.«arxiv-2106.06346».planarRot`,
  `Papers.«arxiv-2106.06346».planarCentralConfigSetoid`,
  `Papers.«arxiv-2106.06346».isPlanarCentralConfig_smul_planarRot_iff`: planar rotations,
  rotation/scaling equivalence relation, and invariance of central configurations.
- `Papers.«arxiv-2106.06346».fderiv_scaledPotential_eq_zero_iff`,
  `Papers.«arxiv-2106.06346».fderiv_sqrtTwoInertiaPotential_eq_zero_iff`,
  `Papers.«arxiv-2106.06346».exists_fderiv_newtonianPotential_eq_smul_iff`,
  `Papers.«arxiv-2106.06346».ker_fderiv_momentOfInertia_le_ker_newtonianPotential_iff`:
  critical-point characterizations of planar central configurations for $\sqrt{I}\, U$,
  $\sqrt{2 I}\, U$, and $U|_S$.
- `Papers.«arxiv-2106.06346».not_exists_upperTriangularCentralConfig_square`: equal-mass square
  counterexample showing that restricting the central-configuration sum to $1 \le i < j \le n$
  fails for every $\lambda \in \mathbb{R}$.
- `Papers.«arxiv-2106.06346».nBodyKinetic`,
  `Papers.«arxiv-2106.06346».nBodyHamiltonian`,
  `Papers.«arxiv-2106.06346».IsInertialHamiltonSolution`: inertial planar $n$-body Hamiltonian,
  partial Fréchet derivatives, and Hamilton's equations of motion.
- `Papers.«arxiv-2106.06346».planarJ`, `Papers.«arxiv-2106.06346».planarJLin`,
  `Papers.«arxiv-2106.06346».expNegOmegaJt`, `Papers.«arxiv-2106.06346».relEquilibriumPos`,
  `Papers.«arxiv-2106.06346».relEquilibriumMom`, `Papers.«arxiv-2106.06346».IsOmegaCentralConfig`:
  symplectic generator $J$, rotation matrix $\exp(-\omega J t)$, circular relative-equilibrium
  ansatz, and equivalence with the angular-velocity equation and central configurations.
- `Papers.«arxiv-2106.06346».rotatingHamiltonian`,
  `Papers.«arxiv-2106.06346».IsRotatingHamiltonSolution`,
  `Papers.«arxiv-2106.06346».IsRotatingSecondOrderSolution`: rotating-frame Hamiltonian, partial
  Fréchet derivatives, equivalence with inertial trajectories and relative-equilibrium fixed points,
  and equivalence with the second-order rotating ODE.

## Source correspondence

From `main_rev.tex` (arXiv:2106.06346, §2.1–§2.2):
- Planar central configurations, rotation/scaling equivalence, $\sqrt{I}\,U$ and ellipsoid $S$:
  `momentOfInertia`, `scaledPotential`, `sqrtTwoInertiaPotential`, `inertiaEllipsoid`,
  `IsPlanarCentralConfigWith`, `IsPlanarCentralConfig`, `planarRot`, `planarCentralConfigSetoid`,
  `fderiv_scaledPotential_eq_zero_iff`, `ker_fderiv_momentOfInertia_le_ker_newtonianPotential_iff`.
- `\label{omega}`: `IsOmegaCentralConfig`,
  `isInertialHamiltonSolution_relEquilibrium_iff`, `exists_pos_isOmegaCentralConfig_iff`.
- `\label{con:inventoryflow}`: `rotatingHamiltonian`, `IsRotatingHamiltonSolution`,
  `isInertialHamiltonSolution_rot_iff`, `isRotatingHamiltonSolution_const_iff`,
  `IsRotatingSecondOrderSolution`, `exists_isRotatingHamiltonSolution_iff_secondOrder`.

## Formalization notes

In §2.1, the displayed central-configuration equation writes the sum index as
$\sum_{1 \le i < j \le n}$ for fixed $i$, whereas the Newtonian force sum ranges over all $j \ne i$
(matching `\label{omega}` and `\label{con:inventoryflow}` in §2.2). The theorem
`not_exists_upperTriangularCentralConfig_square` verifies on the paper's equal-mass square central
configuration $z_0 = ((2,0), (0,2), (-2,0), (0,-2))$ that the upper-triangular sum admits no real
multiplier $\lambda$.
-/

public section

namespace Papers.arxiv_2106_06346

open scoped InnerProductSpace Matrix

/-! ### Planar Euclidean helpers -/

private lemma euclid2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i; exacts [h0, h1]

private lemma euclid2_norm (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma euclid2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma hasDerivAt_euclid2 {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    HasDerivAt f f' t ↔
      HasDerivAt (fun s ↦ f s 0) (f' 0) t ∧ HasDerivAt (fun s ↦ f s 1) (f' 1) t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2,
    Fin.forall_fin_two]
  simp only [hasFDerivWithinAt_univ, hasFDerivAt_iff_hasDerivAt, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, PiLp.proj_apply]

/-! ### §2.1 Planar Central Configurations -/

section PlanarCentralConfig

variable {n : ℕ}

/-- Planar moment of inertia $I(q) = \frac{1}{2} \sum_{i=1}^n m_i \|q_i\|^2$. -/
noncomputable def momentOfInertia (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, m i * ‖q i‖ ^ 2

lemma momentOfInertia_def (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    momentOfInertia m q = (1 / 2 : ℝ) * ∑ i : Fin n, m i * ‖q i‖ ^ 2 := by rfl

/-- The planar moment of inertia equals half of `Dynamics.massNormSq`. -/
theorem momentOfInertia_eq_half_massNormSq (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    momentOfInertia m q = (1 / 2 : ℝ) * Dynamics.massNormSq m q := by
  rw [momentOfInertia_def, Dynamics.massNormSq_eq_sum]

lemma two_mul_momentOfInertia (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    2 * momentOfInertia m q = Dynamics.massNormSq m q := by
  rw [momentOfInertia_eq_half_massNormSq]; ring

lemma momentOfInertia_nonneg {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ momentOfInertia m q := by
  rw [momentOfInertia_eq_half_massNormSq]
  exact mul_nonneg (by norm_num) (Dynamics.massNormSq_nonneg hm q)

/-- Strict positivity of `momentOfInertia` for $n \ge 2$ positive masses on any collision-free
configuration. -/
theorem momentOfInertia_pos (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : Dynamics.IsCollisionFree q) :
    0 < momentOfInertia m q := by
  have hq_ne : q ≠ 0 := fun h0 ↦
    hq.ne (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp) (by simp [h0])
  rw [momentOfInertia_eq_half_massNormSq]
  exact mul_pos (by norm_num) ((Dynamics.massNormSq_pos_iff hm).mpr hq_ne)

/-- Fréchet derivative of `momentOfInertia`: $DI(q) = \langle q, \cdot \rangle_M$. -/
theorem hasFDerivAt_momentOfInertia (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (momentOfInertia m) (Dynamics.massInnerSL m q) q := by
  let projE := fun i : Fin n ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) i
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun y : Fin n → EuclideanSpace ℝ (Fin 2) ↦ m i * ‖y i‖ ^ 2)
        ((2 * m i) • (innerSL ℝ (q i)).comp (projE i)) q := fun i _ ↦
    (((projE i).hasFDerivAt.norm_sq.const_mul (m i)).congr_fderiv <| by
      ext v
      simp only [projE, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
        smul_eq_mul]
      ring)
  refine ((HasFDerivAt.sum hterm).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [momentOfInertia_def]) |>.congr_fderiv ?_
  ext v
  simp only [projE, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, Dynamics.massInnerSL_apply,
    Dynamics.massInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The Fréchet derivative of `momentOfInertia m` at `q` equals `Dynamics.massInnerSL m q`. -/
@[simp]
theorem fderiv_momentOfInertia (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (momentOfInertia m) q = Dynamics.massInnerSL m q :=
  (hasFDerivAt_momentOfInertia m q).fderiv

/-- Coordinate bridge expressing `Dynamics.newtonianPotential` on planar configurations as
$\sum_{i} \sum_{j > i} m_i m_j / \sqrt{(x_i - x_j)^2 + (y_i - y_j)^2}$. -/
theorem newtonianPotential_eq_coord_sum (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Dynamics.newtonianPotential m q =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        m i * m j / Real.sqrt ((q i 0 - q j 0) ^ 2 + (q i 1 - q j 1) ^ 2) := by
  rw [Dynamics.newtonianPotential_def, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · congr 1; rw [euclid2_norm]; simp
  · rfl

/-- Scaled potential $\sqrt{I(q)}\, U(q)$ whose critical points are planar central
configurations. -/
noncomputable def scaledPotential (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (momentOfInertia m q) * Dynamics.newtonianPotential m q

lemma scaledPotential_def (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    scaledPotential m q = Real.sqrt (momentOfInertia m q) * Dynamics.newtonianPotential m q := by
  rfl

/-- Scaled potential $\sqrt{2 I(q)}\, U(q)$ used in Hessian stability calculations. -/
noncomputable def sqrtTwoInertiaPotential (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (2 * momentOfInertia m q) * Dynamics.newtonianPotential m q

lemma sqrtTwoInertiaPotential_def (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    sqrtTwoInertiaPotential m q =
      Real.sqrt (2 * momentOfInertia m q) * Dynamics.newtonianPotential m q := by rfl

lemma sqrtTwoInertiaPotential_eq_sqrt_two_mul (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    sqrtTwoInertiaPotential m q = Real.sqrt 2 * scaledPotential m q := by
  rw [sqrtTwoInertiaPotential_def, scaledPotential_def, Real.sqrt_mul (by norm_num), mul_assoc]

/-- The unit moment-of-inertia ellipsoid $S = \{q \mid I(q) = 1\}$. -/
def inertiaEllipsoid (m : Fin n → ℝ) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  {q | momentOfInertia m q = 1}

lemma inertiaEllipsoid_def (m : Fin n → ℝ) :
    inertiaEllipsoid m = {q | momentOfInertia m q = 1} := by rfl

@[simp, grind =]
lemma mem_inertiaEllipsoid_iff {m : Fin n → ℝ} {q : Fin n → EuclideanSpace ℝ (Fin 2)} :
    q ∈ inertiaEllipsoid m ↔ momentOfInertia m q = 1 := by rfl

/-- A planar configuration $q$ is a central configuration with multiplier $\lambda$ if it is
collision-free and satisfies
$\lambda m_i q_i = \sum_{j \ne i} \frac{m_i m_j}{\|q_i - q_j\|^3} (q_j - q_i)$ for every $i$. -/
def IsPlanarCentralConfigWith (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) (lam : ℝ) : Prop :=
  Dynamics.IsCollisionFree q ∧
    ∀ i : Fin n,
      lam • (m i • q i) =
        ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q i - q j‖ ^ 3) • (q j - q i)

lemma isPlanarCentralConfigWith_def (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) (lam : ℝ) :
    IsPlanarCentralConfigWith m q lam =
      (Dynamics.IsCollisionFree q ∧
        ∀ i : Fin n,
          lam • (m i • q i) =
            ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q i - q j‖ ^ 3) • (q j - q i)) := by rfl

@[simp, grind =]
lemma isPlanarCentralConfigWith_iff {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} {lam : ℝ} :
    IsPlanarCentralConfigWith m q lam ↔
      Dynamics.IsCollisionFree q ∧
        ∀ i : Fin n,
          lam • (m i • q i) =
            ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q i - q j‖ ^ 3) • (q j - q i) := by rfl

/-- A planar configuration $q$ is a central configuration if it satisfies
`IsPlanarCentralConfigWith m q lam` for some real multiplier $\lambda$. -/
def IsPlanarCentralConfig (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ lam : ℝ, IsPlanarCentralConfigWith m q lam

lemma isPlanarCentralConfig_def (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsPlanarCentralConfig m q = ∃ lam : ℝ, IsPlanarCentralConfigWith m q lam := by rfl

@[simp, grind =]
lemma isPlanarCentralConfig_iff {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsPlanarCentralConfig m q ↔ ∃ lam : ℝ, IsPlanarCentralConfigWith m q lam := by rfl

lemma IsPlanarCentralConfig.isCollisionFree {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsPlanarCentralConfig m q) :
    Dynamics.IsCollisionFree q := by rcases hq with ⟨_, hcf, _⟩; exact hcf

private lemma sum_force_eq_smul_newtonianGrad (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q i - q j‖ ^ 3) • (q j - q i)) =
      m i • Dynamics.newtonianGrad m q i := by
  rw [Dynamics.newtonianGrad_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_assoc]

/-- For positive masses, `IsPlanarCentralConfigWith m q lam` is equivalent to
$\nabla_M U(q) = \lambda q$ together with collision-freeness. -/
theorem isPlanarCentralConfigWith_iff_newtonianGrad {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} {lam : ℝ} :
    IsPlanarCentralConfigWith m q lam ↔
      Dynamics.IsCollisionFree q ∧ Dynamics.newtonianGrad m q = lam • q := by
  rw [isPlanarCentralConfigWith_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [sum_force_eq_smul_newtonianGrad, smul_comm lam (m i) (q i), Pi.smul_apply]
  exact ⟨fun h ↦ (smul_right_injective _ (hm i).ne' h).symm, fun h ↦ by rw [h]⟩

/-- For $n \ge 2$ positive masses, the central-configuration multiplier $\lambda$ equals
$-U(q) / (2 I(q))$. -/
theorem IsPlanarCentralConfigWith.lam_eq (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hc : IsPlanarCentralConfigWith m q lam) :
    lam = -Dynamics.newtonianPotential m q / (2 * momentOfInertia m q) := by
  obtain ⟨hq, hgrad⟩ := (isPlanarCentralConfigWith_iff_newtonianGrad hm).mp hc
  have hI_pos : 0 < momentOfInertia m q := momentOfInertia_pos hn hm hq
  have heuler := Dynamics.massInner_newtonianGrad_self m hq
  rw [hgrad, Dynamics.massInner_smul_left, ← Dynamics.massNormSq_def,
    ← two_mul_momentOfInertia] at heuler
  exact eq_div_of_mul_eq (by positivity) heuler

/-- For $n \ge 2$ positive masses, every central-configuration multiplier satisfies
$\lambda < 0$. -/
theorem IsPlanarCentralConfigWith.lam_neg (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hc : IsPlanarCentralConfigWith m q lam) :
    lam < 0 := by
  rw [hc.lam_eq hn hm, neg_div]
  exact neg_neg_of_pos (div_pos (Dynamics.newtonianPotential_pos hm hn hc.1)
    (mul_pos two_pos (momentOfInertia_pos hn hm hc.1)))

/-- Every planar central configuration of $n \ge 2$ positive masses has center of mass at $0$:
$\sum_{i=1}^n m_i q_i = 0$. -/
theorem IsPlanarCentralConfigWith.sum_smul_eq_zero (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : Fin n → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hc : IsPlanarCentralConfigWith m q lam) :
    ∑ i : Fin n, m i • q i = 0 := by
  have hsum : lam • ∑ i : Fin n, m i • q i = ∑ i : Fin n, m i • Dynamics.newtonianGrad m q i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hc.2 i, sum_force_eq_smul_newtonianGrad]
  rw [Dynamics.sum_smul_newtonianGrad] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left (hc.lam_neg hn hm).ne

/-- Center-of-mass vanishing for `IsPlanarCentralConfig`. -/
theorem IsPlanarCentralConfig.sum_smul_eq_zero (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hc : IsPlanarCentralConfig m q) :
    ∑ i : Fin n, m i • q i = 0 := by rcases hc with ⟨_, hlam⟩; exact hlam.sum_smul_eq_zero hn hm

/-! ### Planar rotations and equivalence classes -/

/-- Counterclockwise planar rotation by angle $\theta$ as a real linear isometric equivalence on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRot (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]
  map_add' u v := by apply euclid2_ext <;> simp <;> ring
  map_smul' c v := by apply euclid2_ext <;> simp <;> ring
  invFun v := !₂[Real.cos θ * v 0 + Real.sin θ * v 1, -Real.sin θ * v 0 + Real.cos θ * v 1]
  left_inv v := by
    have hcs := Real.cos_sq_add_sin_sq θ
    apply euclid2_ext <;>
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_mul]
    · linear_combination (v 0) * hcs
    · linear_combination (v 1) * hcs
  right_inv v := by
    have hcs := Real.cos_sq_add_sin_sq θ
    apply euclid2_ext <;>
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_mul]
    · linear_combination (v 0) * hcs
    · linear_combination (v 1) * hcs
  norm_map' v := by
    have hcs := Real.cos_sq_add_sin_sq θ
    rw [euclid2_norm, euclid2_norm]
    congr 1
    change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
      (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hcs

lemma planarRot_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ v =
      !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] := by rfl

@[simp, grind =]
lemma planarRot_apply_zero (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := by rfl

@[simp, grind =]
lemma planarRot_apply_one (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := by rfl

/-- Rotation by $0$ is the identity linear isometry. -/
@[simp, grind =]
theorem planarRot_zero :
    planarRot 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;> simp

/-- Composition law `planarRot (θ₁ + θ₂) = (planarRot θ₂).trans (planarRot θ₁)`. -/
theorem planarRot_add (θ₁ θ₂ : ℝ) :
    planarRot (θ₁ + θ₂) = (planarRot θ₂).trans (planarRot θ₁) := by
  ext v i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

@[simp, grind =]
lemma planarRot_apply_add (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot (θ₁ + θ₂) v = planarRot θ₁ (planarRot θ₂ v) := by rw [planarRot_add]; rfl

@[simp, grind =]
lemma planarRot_symm (θ : ℝ) : (planarRot θ).symm = planarRot (-θ) := by
  ext v i
  have h := planarRot_apply_add θ (-θ) v
  rw [add_neg_cancel, planarRot_zero] at h
  have hv : planarRot (-θ) v = (planarRot θ).symm v :=
    (planarRot θ).injective (by simpa using h.symm)
  rw [hv]

/-- Scaling by $c \ne 0$ and rotating by $\theta$ transforms the central-configuration multiplier
by $|c|^{-3}$. -/
theorem isPlanarCentralConfigWith_smul_planarRot_iff {c : ℝ} (hc : c ≠ 0) (θ : ℝ)
    (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin 2)) (lam : ℝ) :
    IsPlanarCentralConfigWith m (fun i ↦ c • planarRot θ (q i)) (|c|⁻¹ ^ 3 * lam) ↔
      IsPlanarCentralConfigWith m q lam := by
  have hcf :
      Dynamics.IsCollisionFree (fun i ↦ c • planarRot θ (q i)) ↔ Dynamics.IsCollisionFree q := by
    change Dynamics.IsCollisionFree (c • ((planarRot θ).toLinearIsometry ∘ q)) ↔ _
    rw [Dynamics.isCollisionFree_smul_iff hc, Dynamics.isCollisionFree_comp_linearIsometry_iff]
  rw [isPlanarCentralConfigWith_iff, isPlanarCentralConfigWith_iff, hcf]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hsum :
      (∑ j ∈ Finset.univ.erase i,
          (m i * m j / ‖c • planarRot θ (q i) - c • planarRot θ (q j)‖ ^ 3) •
            (c • planarRot θ (q j) - c • planarRot θ (q i))) =
        (|c|⁻¹ ^ 3 * c) •
          planarRot θ
            (∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q i - q j‖ ^ 3) • (q j - q i)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnorm : ‖c • planarRot θ (q i) - c • planarRot θ (q j)‖ = |c| * ‖q i - q j‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← map_sub, (planarRot θ).norm_map]
    rw [hnorm, ← smul_sub c, map_smul, map_sub, smul_smul, smul_smul]; congr 1; field_simp [habs]
  have hLHS :
      (|c|⁻¹ ^ 3 * lam) • (m i • (c • planarRot θ (q i))) =
        (|c|⁻¹ ^ 3 * c) • planarRot θ (lam • (m i • q i)) := by
    rw [map_smul, map_smul, smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
  rw [hsum, hLHS]
  have hcoef : |c|⁻¹ ^ 3 * c ≠ 0 := mul_ne_zero (pow_ne_zero 3 (inv_ne_zero habs)) hc
  exact ⟨fun h ↦ (planarRot θ).injective (smul_right_injective _ hcoef h), fun h ↦ by rw [h]⟩

/-- Invariance of `IsPlanarCentralConfig` under planar rotations and nonzero real scalings. -/
theorem isPlanarCentralConfig_smul_planarRot_iff {c : ℝ} (hc : c ≠ 0) (θ : ℝ)
    (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsPlanarCentralConfig m (fun i ↦ c • planarRot θ (q i)) ↔ IsPlanarCentralConfig m q := by
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  constructor
  · rintro ⟨lam', h'⟩
    refine ⟨|c| ^ 3 * lam', (isPlanarCentralConfigWith_smul_planarRot_iff hc θ m q _).mp ?_⟩
    have hmul : |c|⁻¹ ^ 3 * (|c| ^ 3 * lam') = lam' := by field_simp [habs]
    rwa [hmul]
  · rintro ⟨lam, h⟩
    exact ⟨|c|⁻¹ ^ 3 * lam, (isPlanarCentralConfigWith_smul_planarRot_iff hc θ m q lam).mpr h⟩

/-- Equivalence relation on planar $n$-body configurations generated by planar rotations and
nonzero real scalar multiplications. -/
def planarCentralConfigSetoid (n : ℕ) : Setoid (Fin n → EuclideanSpace ℝ (Fin 2)) where
  r q q' := ∃ c : ℝ, c ≠ 0 ∧ ∃ θ : ℝ, ∀ i : Fin n, q' i = c • planarRot θ (q i)
  iseqv := ⟨fun _ ↦ ⟨1, one_ne_zero, 0, fun _ ↦ by simp⟩,
    fun ⟨c, hc, θ, hq'⟩ ↦ ⟨c⁻¹, inv_ne_zero hc, -θ, fun i ↦ by
      rw [hq' i, map_smul, ← planarRot_apply_add, neg_add_cancel, planarRot_zero]
      simp [smul_smul, inv_mul_cancel₀ hc]⟩,
    fun ⟨c₁, hc₁, θ₁, h₁₂⟩ ⟨c₂, hc₂, θ₂, h₂₃⟩ ↦
      ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, θ₂ + θ₁, fun i ↦ by
        rw [h₂₃ i, h₁₂ i, map_smul, planarRot_apply_add, smul_smul]⟩⟩

lemma planarCentralConfigSetoid_rel_iff {q q' : Fin n → EuclideanSpace ℝ (Fin 2)} :
    (planarCentralConfigSetoid n).r q q' ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∃ θ : ℝ, ∀ i : Fin n, q' i = c • planarRot θ (q i) := by rfl

/-- Equivalent planar configurations under rotation and nonzero scaling simultaneously satisfy or
fail `IsPlanarCentralConfig`. -/
theorem isPlanarCentralConfig_congr (m : Fin n → ℝ)
    {q q' : Fin n → EuclideanSpace ℝ (Fin 2)} (hrel : (planarCentralConfigSetoid n).r q q') :
    IsPlanarCentralConfig m q ↔ IsPlanarCentralConfig m q' := by
  rcases hrel with ⟨c, hc, θ, hq'⟩
  rw [funext hq', isPlanarCentralConfig_smul_planarRot_iff hc θ]

/-! ### Critical points of $\sqrt{I}\, U$, $\sqrt{2 I}\, U$, and $U|_S$ -/

/-- Fréchet derivative of `scaledPotential` ($\sqrt{I}\, U$) at any collision-free configuration
of $n \ge 2$ positive masses. -/
theorem hasFDerivAt_scaledPotential (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : Dynamics.IsCollisionFree q) :
    HasFDerivAt (scaledPotential m)
      ((Dynamics.newtonianPotential m q / (2 * Real.sqrt (momentOfInertia m q))) •
          Dynamics.massInnerSL m q +
        Real.sqrt (momentOfInertia m q) •
          Dynamics.massInnerSL m (Dynamics.newtonianGrad m q)) q := by
  have hI_pos : 0 < momentOfInertia m q := momentOfInertia_pos hn hm hq
  have hsqrt := (hasFDerivAt_momentOfInertia m q).sqrt hI_pos.ne'
  have hU := Dynamics.hasFDerivAt_newtonianPotential m hq
  refine (hsqrt.mul hU).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- **Variational characterization via $\sqrt{I}\, U$**: for $n \ge 2$ positive masses and any
collision-free configuration $q$, $D(\sqrt{I}\, U)(q) = 0$ if and only if $q$ is a planar central
configuration. -/
theorem fderiv_scaledPotential_eq_zero_iff (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : Dynamics.IsCollisionFree q) :
    fderiv ℝ (scaledPotential m) q = 0 ↔ IsPlanarCentralConfig m q := by
  have hI_pos : 0 < momentOfInertia m q := momentOfInertia_pos hn hm hq
  have hsqrt_pos : 0 < Real.sqrt (momentOfInertia m q) := Real.sqrt_pos.mpr hI_pos
  rw [(hasFDerivAt_scaledPotential hn hm hq).fderiv]
  set lam0 : ℝ := -Dynamics.newtonianPotential m q / (2 * momentOfInertia m q)
  have hrel :
      Dynamics.newtonianPotential m q / (2 * Real.sqrt (momentOfInertia m q)) =
        -Real.sqrt (momentOfInertia m q) * lam0 := by
    have hsq : Real.sqrt (momentOfInertia m q) ^ 2 = momentOfInertia m q := Real.sq_sqrt hI_pos.le
    dsimp only [lam0]; field_simp [hsqrt_pos.ne', hI_pos.ne']; rw [hsq]
  constructor
  · intro hf
    refine ⟨lam0, (isPlanarCentralConfigWith_iff_newtonianGrad hm).mpr ⟨hq, ?_⟩⟩
    let w : Fin n → EuclideanSpace ℝ (Fin 2) := Dynamics.newtonianGrad m q - lam0 • q
    have hw_zero : Dynamics.massNormSq m w = 0 := by
      have happ := congr_arg (fun L ↦ L w) hf
      simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, Dynamics.massInnerSL_apply,
        smul_eq_mul, hrel] at happ
      have hmul : Real.sqrt (momentOfInertia m q) *
          (Dynamics.massInner m (Dynamics.newtonianGrad m q) w -
            lam0 * Dynamics.massInner m q w) = 0 := by linarith
      rw [Dynamics.massNormSq_def]
      dsimp only [w]
      rw [Dynamics.massInner_sub_left, Dynamics.massInner_smul_left]
      exact (mul_eq_zero.mp hmul).resolve_left hsqrt_pos.ne'
    exact sub_eq_zero.mp ((Dynamics.massNormSq_eq_zero_iff hm).mp hw_zero)
  · rintro ⟨lam, hlam⟩
    have hlam_eq : lam = lam0 := hlam.lam_eq hn hm
    obtain ⟨_, hgrad⟩ := (isPlanarCentralConfigWith_iff_newtonianGrad hm).mp hlam
    rw [hlam_eq] at hgrad
    ext v
    simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, Dynamics.massInnerSL_apply,
      smul_eq_mul, hrel, hgrad, Dynamics.massInner_smul_left]
    ring

/-- **Variational characterization via $\sqrt{2 I}\, U$**: for $n \ge 2$ positive masses and any
collision-free configuration $q$, $D(\sqrt{2 I}\, U)(q) = 0$ if and only if $q$ is a planar central
configuration. -/
theorem fderiv_sqrtTwoInertiaPotential_eq_zero_iff (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hq : Dynamics.IsCollisionFree q) :
    fderiv ℝ (sqrtTwoInertiaPotential m) q = 0 ↔ IsPlanarCentralConfig m q := by
  have heq : sqrtTwoInertiaPotential m = fun y ↦ Real.sqrt 2 * scaledPotential m y :=
    funext fun y ↦ sqrtTwoInertiaPotential_eq_sqrt_two_mul m y
  have hd : HasFDerivAt (sqrtTwoInertiaPotential m)
      (Real.sqrt 2 • fderiv ℝ (scaledPotential m) q) q := by
    rw [heq]
    exact (hasFDerivAt_scaledPotential hn hm hq).differentiableAt.hasFDerivAt.const_mul
      (Real.sqrt 2)
  rw [hd.fderiv, smul_eq_zero_iff_right (Real.sqrt_pos.mpr two_pos).ne',
    fderiv_scaledPotential_eq_zero_iff hn hm hq]

/-- **Lagrange-multiplier criticality on the inertia ellipsoid $S = \{I = 1\}$**: for $n \ge 2$
positive masses and a collision-free $q \in S$, there exists $\mu \in \mathbb{R}$ with
$DU(q) = \mu\, DI(q)$ if and only if $q$ is a planar central configuration. -/
theorem exists_fderiv_newtonianPotential_eq_smul_iff (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hq : Dynamics.IsCollisionFree q) (hS : q ∈ inertiaEllipsoid m) :
    (∃ μ : ℝ, fderiv ℝ (Dynamics.newtonianPotential m) q =
        μ • fderiv ℝ (momentOfInertia m) q) ↔
      IsPlanarCentralConfig m q := by
  have hI_pos : 0 < momentOfInertia m q := momentOfInertia_pos hn hm hq
  have hI_one : momentOfInertia m q = 1 := mem_inertiaEllipsoid_iff.mp hS
  rw [(Dynamics.hasFDerivAt_newtonianPotential m hq).fderiv, fderiv_momentOfInertia]
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨μ, (isPlanarCentralConfigWith_iff_newtonianGrad hm).mpr ⟨hq, ?_⟩⟩
    let w : Fin n → EuclideanSpace ℝ (Fin 2) := Dynamics.newtonianGrad m q - μ • q
    have hw_zero : Dynamics.massNormSq m w = 0 := by
      have happ := congr_arg (fun L ↦ L w) hμ
      simp only [_root_.smul_apply, Dynamics.massInnerSL_apply, smul_eq_mul] at happ
      rw [Dynamics.massNormSq_def]
      dsimp only [w]
      rw [Dynamics.massInner_sub_left, Dynamics.massInner_smul_left]
      linarith [hI_pos, hI_one]
    exact sub_eq_zero.mp ((Dynamics.massNormSq_eq_zero_iff hm).mp hw_zero)
  · rintro ⟨lam, hlam⟩
    obtain ⟨_, hgrad⟩ := (isPlanarCentralConfigWith_iff_newtonianGrad hm).mp hlam
    exact ⟨lam, by ext v; simp [hgrad, Dynamics.massInner_smul_left]⟩

/-- **Tangent-space criticality on the inertia ellipsoid $S = \{I = 1\}$**: for $n \ge 2$ positive
masses and a collision-free $q \in S$, $DU(q)$ vanishes on $\ker DI(q) = T_q S$ if and only if $q$
is a planar central configuration. -/
theorem ker_fderiv_momentOfInertia_le_ker_newtonianPotential_iff (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hq : Dynamics.IsCollisionFree q) (hS : q ∈ inertiaEllipsoid m) :
    (∀ v, fderiv ℝ (momentOfInertia m) q v = 0 →
        fderiv ℝ (Dynamics.newtonianPotential m) q v = 0) ↔
      IsPlanarCentralConfig m q := by
  rw [← exists_fderiv_newtonianPotential_eq_smul_iff hn hm hq hS]
  have hq_sq : Dynamics.massNormSq m q = 2 := by
    rw [← two_mul_momentOfInertia, mem_inertiaEllipsoid_iff.mp hS, mul_one]
  constructor
  · intro hker
    refine ⟨(1 / 2 : ℝ) * fderiv ℝ (Dynamics.newtonianPotential m) q q, ?_⟩
    ext v
    set c : ℝ := (1 / 2 : ℝ) * fderiv ℝ (momentOfInertia m) q v
    have hv_ker : fderiv ℝ (momentOfInertia m) q (v - c • q) = 0 := by
      rw [map_sub, map_smul, fderiv_momentOfInertia, Dynamics.massInnerSL_apply,
        Dynamics.massInnerSL_apply, ← Dynamics.massNormSq_def, hq_sq]
      simp only [c, fderiv_momentOfInertia, Dynamics.massInnerSL_apply, smul_eq_mul]; ring
    have hU_ker := hker (v - c • q) hv_ker
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hU_ker
    rw [hU_ker, _root_.smul_apply, smul_eq_mul]; dsimp only [c]; ring
  · rintro ⟨μ, hμ⟩ v hv
    rw [hμ, _root_.smul_apply, hv, smul_zero]

/-! ### Compiled-source upper-triangular sum counterexample on the square configuration -/

/-- On the equal-mass planar square configuration $q = ((2,0), (0,2), (-2,0), (0,-2))$,
`IsPlanarCentralConfig` holds, whereas replacing $\sum_{j \ne i}$ by the upper-triangular sum
$\sum_{i < j}$ admits no real multiplier $\lambda$. -/
theorem not_exists_upperTriangularCentralConfig_square :
    let m : Fin 4 → ℝ := fun _ ↦ 1
    let q : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[2, 0], !₂[0, 2], !₂[-2, 0], !₂[0, -2]]
    IsPlanarCentralConfig m q ∧
      ¬ ∃ lam : ℝ, ∀ i : Fin 4,
        lam • (m i • q i) =
          ∑ j ∈ Finset.univ.filter (i < ·),
            (m i * m j / ‖q i - q j‖ ^ 3) • (q j - q i) := by
  set m : Fin 4 → ℝ := fun _ ↦ 1
  set q : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[2, 0], !₂[0, 2], !₂[-2, 0], !₂[0, -2]]
  have hq0 : q 0 = !₂[2, 0] := rfl
  have hq1 : q 1 = !₂[0, 2] := rfl
  have hq2 : q 2 = !₂[-2, 0] := rfl
  have hq3 : q 3 = !₂[0, -2] := rfl
  have hs16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn01 : ‖q 0 - q 1‖ = Real.sqrt 8 := by rw [euclid2_norm, hq0, hq1]; norm_num
  have hn02 : ‖q 0 - q 2‖ = 4 := by rw [euclid2_norm, hq0, hq2]; norm_num [hs16]
  have hn03 : ‖q 0 - q 3‖ = Real.sqrt 8 := by rw [euclid2_norm, hq0, hq3]; norm_num
  have hn12 : ‖q 1 - q 2‖ = Real.sqrt 8 := by rw [euclid2_norm, hq1, hq2]; norm_num
  have hn13 : ‖q 1 - q 3‖ = 4 := by rw [euclid2_norm, hq1, hq3]; norm_num [hs16]
  have hn23 : ‖q 2 - q 3‖ = Real.sqrt 8 := by rw [euclid2_norm, hq2, hq3]; norm_num
  have hcf : Dynamics.IsCollisionFree q := by
    rw [Dynamics.isCollisionFree_iff]; intro a b hab heq
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hab heq
    all_goals try exact hab rfl
    all_goals
      first
      | (have h0 := congr_arg (· 0) heq; rw [hq0, hq1] at h0; norm_num at h0)
      | (have h0 := congr_arg (· 0) heq; rw [hq0, hq2] at h0; norm_num at h0)
      | (have h0 := congr_arg (· 0) heq; rw [hq0, hq3] at h0; norm_num at h0)
      | (have h0 := congr_arg (· 0) heq; rw [hq1, hq2] at h0; norm_num at h0)
      | (have h1 := congr_arg (· 1) heq; rw [hq1, hq3] at h1; norm_num at h1)
      | (have h0 := congr_arg (· 0) heq; rw [hq2, hq3] at h0; norm_num at h0)
  constructor
  · refine ⟨-(2 / (Real.sqrt 8) ^ 3 + 1 / 32), hcf, ?_⟩
    have he0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have he2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have he3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [he0]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      rw [hn01, hn02, hn03, hq0, hq1, hq2, hq3]; apply euclid2_ext <;> simp [m]; ring
    · rw [he1]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      rw [norm_sub_rev (q 1) (q 0), hn01, hn12, hn13, hq0, hq1, hq2, hq3]
      apply euclid2_ext <;> simp [m]; ring
    · rw [he2]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      rw [norm_sub_rev (q 2) (q 0), hn02, norm_sub_rev (q 2) (q 1), hn12, hn23, hq0, hq1, hq2, hq3]
      apply euclid2_ext <;> simp [m]; ring
    · rw [he3]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      rw [norm_sub_rev (q 3) (q 0), hn03, norm_sub_rev (q 3) (q 1), hn13, norm_sub_rev (q 3) (q 2),
        hn23, hq0, hq1, hq2, hq3]
      apply euclid2_ext <;> simp [m]; ring
  · rintro ⟨lam, hlam⟩
    have hfilt3 : Finset.univ.filter ((3 : Fin 4) < ·) = ∅ := by decide
    have h3 := hlam 3; rw [hfilt3, Finset.sum_empty, hq3] at h3
    have h3_y := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h3
    simp only [m, one_smul, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h3_y; norm_num at h3_y
    have hfilt0 : Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} := by decide
    have h0 := hlam 0; rw [h3_y, zero_smul, hfilt0] at h0
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at h0
    rw [hn01, hn02, hn03, hq0, hq1, hq2, hq3] at h0
    have h0_x := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [m, mul_one, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul] at h0_x; norm_num at h0_x
    have hs8_inv : 0 < ((Real.sqrt 8) ^ 3)⁻¹ :=
      inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr (by norm_num)) 3)
    linarith

end PlanarCentralConfig

/-! ### §2.2 Hamiltonian of the Planar $n$-Body Problem and Rotating Coordinates -/

section HamiltonianAndRotating

variable {n : ℕ}

/-- Kinetic energy $K(p) = \sum_{i=1}^n \frac{\|p_i\|^2}{2 m_i}$ in momentum coordinates. -/
noncomputable def nBodyKinetic (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin n, ‖p i‖ ^ 2 / (2 * m i)

lemma nBodyKinetic_def (m : Fin n → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    nBodyKinetic m p = ∑ i : Fin n, ‖p i‖ ^ 2 / (2 * m i) := by rfl

/-- Inertial planar $n$-body Hamiltonian $H(q, p) = K(p) - U(q)$. -/
noncomputable def nBodyHamiltonian (m : Fin n → ℝ)
    (q p : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  nBodyKinetic m p - Dynamics.newtonianPotential m q

lemma nBodyHamiltonian_def (m : Fin n → ℝ)
    (q p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    nBodyHamiltonian m q p = nBodyKinetic m p - Dynamics.newtonianPotential m q := by rfl

/-- Fréchet derivative of `nBodyKinetic m` at momentum `p`. -/
theorem hasFDerivAt_nBodyKinetic (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (nBodyKinetic m)
      (∑ i : Fin n,
        (innerSL ℝ ((m i)⁻¹ • p i)).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) i)) p := by
  let projE := fun i : Fin n ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) i
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun p' : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ‖p' i‖ ^ 2 / (2 * m i))
        ((innerSL ℝ ((m i)⁻¹ • p i)).comp (projE i)) p := by
    intro i _
    have hp : HasFDerivAt (fun p' : Fin n → EuclideanSpace ℝ (Fin 2) ↦ p' i) (projE i) p :=
      (projE i).hasFDerivAt
    have hd : HasFDerivAt (fun p' : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ‖p' i‖ ^ 2 * (2 * m i)⁻¹)
        ((2 * m i)⁻¹ • (2 • (innerSL ℝ (p i)).comp (projE i))) p :=
      hp.norm_sq.mul_const (2 * m i)⁻¹
    refine (hd.congr_of_eventuallyEq (.of_forall fun p' ↦ by simp [div_eq_mul_inv])).congr_fderiv
      ?_
    ext δp
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    rcases eq_or_ne (m i) 0 with hm0 | hm0
    · simp [hm0]
    · field_simp [hm0]
  exact (HasFDerivAt.sum hterm).congr_of_eventuallyEq
    (.of_forall fun p' ↦ by simp [nBodyKinetic_def])

/-- Momentum partial Fréchet derivative $\frac{\partial H}{\partial p}(q, p)$ corresponds to the
velocity vector $i \mapsto m_i^{-1} p_i$. -/
theorem hasFDerivAt_nBodyHamiltonian_mom (m : Fin n → ℝ)
    (q p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun p' ↦ nBodyHamiltonian m q p')
      (∑ i : Fin n,
        (innerSL ℝ ((m i)⁻¹ • p i)).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) i)) p :=
  (((hasFDerivAt_nBodyKinetic m p).sub
    (hasFDerivAt_const (Dynamics.newtonianPotential m q) p)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_fderiv (sub_zero _)

/-- Evaluation of $\frac{\partial H}{\partial p}(q, p)$ along $\delta p$. -/
theorem fderiv_nBodyHamiltonian_mom_apply (m : Fin n → ℝ)
    (q p δp : Fin n → EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun p' ↦ nBodyHamiltonian m q p') p δp =
      ∑ i : Fin n, ⟪(m i)⁻¹ • p i, δp i⟫_ℝ := by
  rw [(hasFDerivAt_nBodyHamiltonian_mom m q p).fderiv, _root_.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Position partial Fréchet derivative of `nBodyHamiltonian` at a collision-free configuration
$q$: $-\frac{\partial H}{\partial q}(q, p) = DU(q)$, represented by
$i \mapsto \sum_{j \ne i} \frac{m_i m_j}{\|q_i - q_j\|^3}(q_j - q_i)$. -/
theorem hasFDerivAt_nBodyHamiltonian_pos (m : Fin n → ℝ)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : Dynamics.IsCollisionFree q)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q' ↦ nBodyHamiltonian m q' p)
      (-(∑ i : Fin n,
        (innerSL ℝ
          (∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q i - q j‖ ^ 3) • (q j - q i))).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) i))) q := by
  refine ((hasFDerivAt_const (nBodyKinetic m p) q).sub
    (Dynamics.hasFDerivAt_newtonianPotential m hq)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
  ext δq
  simp only [zero_sub, _root_.neg_apply, Dynamics.massInnerSL_apply, Dynamics.massInner_def,
    _root_.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    innerSL_apply_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [sum_force_eq_smul_newtonianGrad, real_inner_smul_left]

/-- Negated position partial Fréchet derivative $-\frac{\partial H}{\partial q}(q, p)$ evaluated on
$\delta q$. -/
theorem neg_fderiv_nBodyHamiltonian_pos_apply (m : Fin n → ℝ)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : Dynamics.IsCollisionFree q)
    (p δq : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (-fderiv ℝ (fun q' ↦ nBodyHamiltonian m q' p) q) δq =
      ∑ i : Fin n,
        ⟪∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q i - q j‖ ^ 3) • (q j - q i), δq i⟫_ℝ := by
  rw [(hasFDerivAt_nBodyHamiltonian_pos m hq p).fderiv, neg_neg, _root_.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Inertial Hamilton's equations of motion for trajectories $q, p : \mathbb{R} \to
\mathrm{Fin}\, n \to \mathbb{R}^2$: collision-freeness together with $\dot{q}_i = p_i / m_i$ and
$\dot{p}_i = \sum_{j \ne i} \frac{m_i m_j}{\|q_i - q_j\|^3}(q_j - q_i)$. -/
def IsInertialHamiltonSolution (m : Fin n → ℝ)
    (q p : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ℝ,
    Dynamics.IsCollisionFree (q t) ∧
      (∀ i : Fin n, HasDerivAt (fun s ↦ q s i) ((m i)⁻¹ • p t i) t) ∧
      (∀ i : Fin n,
        HasDerivAt (fun s ↦ p s i)
          (∑ j ∈ Finset.univ.erase i,
            (m i * m j / ‖q t i - q t j‖ ^ 3) • (q t j - q t i)) t)

lemma isInertialHamiltonSolution_def (m : Fin n → ℝ)
    (q p : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsInertialHamiltonSolution m q p =
      ∀ t : ℝ,
        Dynamics.IsCollisionFree (q t) ∧
          (∀ i : Fin n, HasDerivAt (fun s ↦ q s i) ((m i)⁻¹ • p t i) t) ∧
          (∀ i : Fin n,
            HasDerivAt (fun s ↦ p s i)
              (∑ j ∈ Finset.univ.erase i,
                (m i * m j / ‖q t i - q t j‖ ^ 3) • (q t j - q t i)) t) := by rfl

@[simp, grind =]
lemma isInertialHamiltonSolution_iff {m : Fin n → ℝ}
    {q p : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsInertialHamiltonSolution m q p ↔
      ∀ t : ℝ,
        Dynamics.IsCollisionFree (q t) ∧
          (∀ i : Fin n, HasDerivAt (fun s ↦ q s i) ((m i)⁻¹ • p t i) t) ∧
          (∀ i : Fin n,
            HasDerivAt (fun s ↦ p s i)
              (∑ j ∈ Finset.univ.erase i,
                (m i * m j / ‖q t i - q t j‖ ^ 3) • (q t j - q t i)) t) := by rfl

/-! ### Symplectic generator $J$, rotation matrix $\exp(-\omega J t)$, and relative equilibria -/

/-- Standard planar symplectic matrix $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def planarJ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]

lemma planarJ_def : planarJ = Matrix.of ![![0, 1], ![-1, 0]] := by rfl

/-- Complex-structure identity $J^2 = -I_2$. -/
@[simp]
theorem planarJ_sq : planarJ ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, planarJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Linear endomorphism on `EuclideanSpace ℝ (Fin 2)` induced by `planarJ`, sending
$(x, y) \mapsto (y, -x)$. -/
def planarJLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 1, -v 0]
  map_add' u v := by apply euclid2_ext <;> simp; ring
  map_smul' c v := by apply euclid2_ext <;> simp

lemma planarJLin_def (v : EuclideanSpace ℝ (Fin 2)) : planarJLin v = !₂[v 1, -v 0] := by rfl

@[simp, grind =]
lemma planarJLin_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : planarJLin v 0 = v 1 := by rfl

@[simp, grind =]
lemma planarJLin_apply_one (v : EuclideanSpace ℝ (Fin 2)) : planarJLin v 1 = -v 0 := by rfl

/-- `planarJLin` agrees with the matrix action `Matrix.toLpLin 2 2 planarJ`. -/
theorem planarJLin_eq_toLpLin : planarJLin = Matrix.toLpLin 2 2 planarJ := by
  ext v i; fin_cases i <;> simp [planarJLin, planarJ, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_two]

@[simp, grind =]
lemma planarJLin_planarJLin (v : EuclideanSpace ℝ (Fin 2)) :
    planarJLin (planarJLin v) = -v := by apply euclid2_ext <;> simp

@[simp, grind =]
lemma norm_planarJLin (v : EuclideanSpace ℝ (Fin 2)) : ‖planarJLin v‖ = ‖v‖ := by
  rw [euclid2_norm, euclid2_norm]; congr 1
  simp only [planarJLin_apply_zero, planarJLin_apply_one]; ring

lemma inner_planarJLin_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarJLin u, v⟫_ℝ = -⟪u, planarJLin v⟫_ℝ := by
  rw [euclid2_inner, euclid2_inner]; simp only [planarJLin_apply_zero, planarJLin_apply_one]; ring

@[simp, grind =]
lemma planarJLin_planarRot (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarJLin (planarRot θ v) = planarRot θ (planarJLin v) := by
  apply euclid2_ext <;> simp <;> ring

/-- Uniform rotation matrix
$\exp(-\omega J t) = \begin{pmatrix} \cos(\omega t) & -\sin(\omega t) \\
\sin(\omega t) & \cos(\omega t) \end{pmatrix}$. -/
noncomputable def expNegOmegaJt (ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos (ω * t), -Real.sin (ω * t)], ![Real.sin (ω * t), Real.cos (ω * t)]]

lemma expNegOmegaJt_def (ω t : ℝ) :
    expNegOmegaJt ω t =
      Matrix.of ![![Real.cos (ω * t), -Real.sin (ω * t)],
        ![Real.sin (ω * t), Real.cos (ω * t)]] := by rfl

/-- At $t = 0$, $\exp(-\omega J \cdot 0) = I_2$. -/
@[simp, grind =]
theorem expNegOmegaJt_zero (ω : ℝ) : expNegOmegaJt ω 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [expNegOmegaJt]

/-- The linear action of `expNegOmegaJt ω t` on `EuclideanSpace ℝ (Fin 2)` coincides with
`(planarRot (ω * t)).toLinearMap`. -/
theorem toLpLin_expNegOmegaJt (ω t : ℝ) :
    Matrix.toLpLin 2 2 (expNegOmegaJt ω t) = (planarRot (ω * t)).toLinearMap := by
  ext v i; fin_cases i <;>
    simp [expNegOmegaJt, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]; ring

section MatrixNormed
open scoped Matrix.Norms.Elementwise

/-- Matrix time-derivative $\frac{d}{dt} \exp(-\omega J t) = -\omega J \exp(-\omega J t)$ with
respect to the elementwise normed space structure on $2 \times 2$ real matrices. -/
theorem hasDerivAt_expNegOmegaJt (ω t : ℝ) :
    HasDerivAt (fun s ↦ expNegOmegaJt ω s) ((-ω) • (planarJ * expNegOmegaJt ω t)) t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul ω
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, expNegOmegaJt, planarJ, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smul_eq_mul]
  · exact hlin.cos.congr_deriv (by ring)
  · exact hlin.sin.neg.congr_deriv (by ring)
  · exact hlin.sin.congr_deriv (by ring)
  · exact hlin.cos.congr_deriv (by ring)

end MatrixNormed

/-- Time derivative of a uniformly rotating planar vector:
$\frac{d}{dt} (\exp(-\omega J t) a) = -\omega J \exp(-\omega J t) a$. -/
theorem hasDerivAt_planarRot_mul_const (ω : ℝ) (a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ planarRot (ω * s) a) ((-ω) • planarJLin (planarRot (ω * t) a)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul ω
  refine hasDerivAt_euclid2.mpr ⟨?_, ?_⟩
  · simp only [planarRot_apply_zero, PiLp.smul_apply, planarJLin_apply_zero,
      planarRot_apply_one, smul_eq_mul]
    exact ((hlin.cos.mul_const (a 0)).sub (hlin.sin.mul_const (a 1))).congr_deriv (by ring)
  · simp only [planarRot_apply_one, PiLp.smul_apply, planarJLin_apply_one,
      planarRot_apply_zero, smul_eq_mul]
    exact ((hlin.sin.mul_const (a 0)).add (hlin.cos.mul_const (a 1))).congr_deriv (by ring)

/-- Product rule for a rotating trajectory $t \mapsto \exp(-\omega J t) x(t)$: if $\dot{x}(t) = x'$,
then $\frac{d}{dt}(\exp(-\omega J t) x(t)) = \exp(-\omega J t)(x' - \omega J x(t))$. -/
theorem hasDerivAt_planarRot_apply (ω : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ planarRot (ω * s) (x s))
      (planarRot (ω * t) (x' - ω • planarJLin (x t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul ω
  obtain ⟨hx0, hx1⟩ := hasDerivAt_euclid2.mp hx
  refine hasDerivAt_euclid2.mpr ⟨?_, ?_⟩
  · simp only [planarRot_apply_zero, PiLp.sub_apply, PiLp.smul_apply, planarJLin_apply_zero,
      planarJLin_apply_one, smul_eq_mul]
    exact ((hlin.cos.mul hx0).sub (hlin.sin.mul hx1)).congr_deriv (by ring)
  · simp only [planarRot_apply_one, PiLp.sub_apply, PiLp.smul_apply, planarJLin_apply_zero,
      planarJLin_apply_one, smul_eq_mul]
    exact ((hlin.sin.mul hx0).add (hlin.cos.mul hx1)).congr_deriv (by ring)

/-- Circular relative-equilibrium position ansatz $q_i^*(t) = \exp(-\omega J t) a_i$. -/
noncomputable def relEquilibriumPos (ω : ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  planarRot (ω * t) (a i)

lemma relEquilibriumPos_def (ω : ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (i : Fin n) : relEquilibriumPos ω a t i = planarRot (ω * t) (a i) := by rfl

/-- Circular relative-equilibrium momentum ansatz
$p_i^*(t) = -m_i \omega J \exp(-\omega J t) a_i$. -/
noncomputable def relEquilibriumMom (m : Fin n → ℝ) (ω : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  (-m i * ω) • planarJLin (planarRot (ω * t) (a i))

lemma relEquilibriumMom_def (m : Fin n → ℝ) (ω : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin n) :
    relEquilibriumMom m ω a t i = (-m i * ω) • planarJLin (planarRot (ω * t) (a i)) := by rfl

/-- Angular-velocity central-configuration equation
$\omega^2 a_i + \sum_{j \ne i} \frac{m_j (a_j - a_i)}{\|a_j - a_i\|^3} = 0$ for a collision-free
planar configuration $a$. -/
def IsOmegaCentralConfig (m : Fin n → ℝ) (ω : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Dynamics.IsCollisionFree a ∧
    ∀ i : Fin n,
      ω ^ 2 • a i +
        ∑ j ∈ Finset.univ.erase i, (m j / ‖a j - a i‖ ^ 3) • (a j - a i) = 0

lemma isOmegaCentralConfig_def (m : Fin n → ℝ) (ω : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsOmegaCentralConfig m ω a =
      (Dynamics.IsCollisionFree a ∧
        ∀ i : Fin n,
          ω ^ 2 • a i +
            ∑ j ∈ Finset.univ.erase i, (m j / ‖a j - a i‖ ^ 3) • (a j - a i) = 0) := by rfl

@[simp, grind =]
lemma isOmegaCentralConfig_iff {m : Fin n → ℝ} {ω : ℝ}
    {a : Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsOmegaCentralConfig m ω a ↔
      Dynamics.IsCollisionFree a ∧
        ∀ i : Fin n,
          ω ^ 2 • a i +
            ∑ j ∈ Finset.univ.erase i, (m j / ‖a j - a i‖ ^ 3) • (a j - a i) = 0 := by rfl

private lemma sum_force_swap_eq_smul (m : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, (m i * m j / ‖a j - a i‖ ^ 3) • (a j - a i)) =
      m i • ∑ j ∈ Finset.univ.erase i, (m j / ‖a j - a i‖ ^ 3) • (a j - a i) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_assoc]

/-- Bridge between `IsOmegaCentralConfig m ω a` and `IsPlanarCentralConfigWith m a (-ω ^ 2)` for
positive masses. -/
theorem isOmegaCentralConfig_iff_isPlanarCentralConfigWith {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (ω : ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsOmegaCentralConfig m ω a ↔ IsPlanarCentralConfigWith m a (-ω ^ 2) := by
  rw [isOmegaCentralConfig_iff, isPlanarCentralConfigWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hsum :
      (∑ j ∈ Finset.univ.erase i, (m i * m j / ‖a i - a j‖ ^ 3) • (a j - a i)) =
        m i • ∑ j ∈ Finset.univ.erase i, (m j / ‖a j - a i‖ ^ 3) • (a j - a i) := by
    rw [← sum_force_swap_eq_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev (a i) (a j)]
  rw [hsum]
  constructor
  · intro h
    rw [eq_neg_of_add_eq_zero_right h, smul_neg, neg_smul, smul_comm (ω ^ 2) (m i) (a i)]
  · intro h
    rw [neg_smul, smul_comm (ω ^ 2) (m i) (a i), ← smul_neg] at h
    have h1 : -(ω ^ 2 • a i) = ∑ j ∈ Finset.univ.erase i, (m j / ‖a j - a i‖ ^ 3) • (a j - a i) :=
      smul_right_injective _ (hm i).ne' h
    rw [← h1, add_neg_cancel]

/-- For positive masses and any real angular velocity $\omega$, the circular relative-equilibrium
ansatz $(q^*, p^*)$ solves the inertial Hamilton equations if and only if $a$ satisfies
`IsOmegaCentralConfig m ω a`. -/
theorem isInertialHamiltonSolution_relEquilibrium_iff {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (ω : ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsInertialHamiltonSolution m (relEquilibriumPos ω a) (relEquilibriumMom m ω a) ↔
      IsOmegaCentralConfig m ω a := by
  constructor
  · intro hsol; obtain ⟨hcf0, _, hdp0⟩ := hsol 0
    refine ⟨by simpa [relEquilibriumPos, mul_zero, planarRot_zero] using hcf0, fun i ↦ ?_⟩
    have heq : (fun s ↦ relEquilibriumMom m ω a s i) =
        fun s ↦ (-m i * ω) • planarRot (ω * s) (planarJLin (a i)) :=
      funext fun s ↦ by simp [relEquilibriumMom, planarJLin_planarRot]
    have hp_deriv : HasDerivAt (fun s ↦ relEquilibriumMom m ω a s i) ((-m i * ω ^ 2) • a i) 0 := by
      rw [heq]
      refine ((hasDerivAt_planarRot_mul_const ω (planarJLin (a i)) 0).const_smul
        (-m i * ω)).congr_deriv ?_
      rw [mul_zero, planarRot_zero, LinearIsometryEquiv.coe_refl, id_eq, planarJLin_planarJLin,
        smul_neg, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
    have hrhs := (hdp0 i).unique hp_deriv
    simp only [relEquilibriumPos, mul_zero, planarRot_zero, LinearIsometryEquiv.coe_refl,
      id_eq] at hrhs
    have hsum : (∑ j ∈ Finset.univ.erase i, (m i * m j / ‖a i - a j‖ ^ 3) • (a j - a i)) =
        m i • ∑ j ∈ Finset.univ.erase i, (m j / ‖a j - a i‖ ^ 3) • (a j - a i) := by
      rw [← sum_force_swap_eq_smul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
    have hmi : (-m i * ω ^ 2) • a i = m i • (-(ω ^ 2 • a i)) := by
      rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
    rw [hsum, hmi] at hrhs
    rw [smul_right_injective _ (hm i).ne' hrhs, add_neg_cancel]
  · rintro ⟨ha_cf, homega⟩ t
    refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · change Dynamics.IsCollisionFree ((planarRot (ω * t)).toLinearIsometry ∘ a)
      rwa [Dynamics.isCollisionFree_comp_linearIsometry_iff]
    · refine (hasDerivAt_planarRot_mul_const ω (a i) t).congr_deriv ?_
      rw [relEquilibriumMom_def, smul_smul]; congr 1; field_simp [(hm i).ne']
    · have heq : (fun s ↦ relEquilibriumMom m ω a s i) =
          fun s ↦ (-m i * ω) • planarRot (ω * s) (planarJLin (a i)) :=
        funext fun s ↦ by simp [relEquilibriumMom, planarJLin_planarRot]
      rw [heq]
      refine ((hasDerivAt_planarRot_mul_const ω (planarJLin (a i)) t).const_smul
        (-m i * ω)).congr_deriv ?_
      rw [planarJLin_planarRot, planarJLin_planarJLin, map_neg, smul_neg, smul_neg, smul_smul,
        ← neg_smul]
      have hcoef : -((-m i * ω) * -ω) = -(m i * ω ^ 2) := by ring
      have hforce :
          (∑ j ∈ Finset.univ.erase i,
              (m i * m j / ‖relEquilibriumPos ω a t i - relEquilibriumPos ω a t j‖ ^ 3) •
                (relEquilibriumPos ω a t j - relEquilibriumPos ω a t i)) =
            planarRot (ω * t)
              (m i • ∑ j ∈ Finset.univ.erase i, (m j / ‖a j - a i‖ ^ 3) • (a j - a i)) := by
        rw [map_smul, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [relEquilibriumPos]
        rw [← map_sub, (planarRot (ω * t)).norm_map, norm_sub_rev (a i) (a j),
          ← map_sub, map_smul, smul_smul, mul_div_assoc]
      rw [hcoef, hforce, eq_neg_of_add_eq_zero_right (homega i), smul_neg, map_neg, map_smul,
        map_smul, smul_smul, neg_smul]

/-- For $n \ge 2$ positive masses, a planar configuration $a$ admits $\omega > 0$ solving
`IsOmegaCentralConfig m ω a` if and only if $a$ is a planar central configuration. -/
theorem exists_pos_isOmegaCentralConfig_iff (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (∃ ω > 0, IsOmegaCentralConfig m ω a) ↔ IsPlanarCentralConfig m a := by
  constructor
  · rintro ⟨ω, _, hω⟩
    exact ⟨-ω ^ 2, (isOmegaCentralConfig_iff_isPlanarCentralConfigWith hm ω a).mp hω⟩
  · rintro ⟨lam, hlam⟩
    have hpos : 0 < -lam := neg_pos.mpr (hlam.lam_neg hn hm)
    refine ⟨Real.sqrt (-lam), Real.sqrt_pos.mpr hpos, ?_⟩
    rw [isOmegaCentralConfig_iff_isPlanarCentralConfigWith hm, Real.sq_sqrt hpos.le, neg_neg]
    exact hlam

/-! ### Uniformly rotating coordinates and second-order rotating ODE -/

/-- Planar $n$-body Hamiltonian in uniformly rotating coordinates of frequency $\omega$:
$H_{\mathrm{rot}}(x, y) = \sum_{i=1}^n \left(\frac{\|y_i\|^2}{2 m_i} - \omega x_i^T J y_i\right)
- U(x)$, where $x_i^T J y_i = \langle x_i, J y_i \rangle$. -/
noncomputable def rotatingHamiltonian (m : Fin n → ℝ) (ω : ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ i : Fin n, (‖y i‖ ^ 2 / (2 * m i) - ω * ⟪x i, planarJLin (y i)⟫_ℝ)) -
    Dynamics.newtonianPotential m x

lemma rotatingHamiltonian_def (m : Fin n → ℝ) (ω : ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    rotatingHamiltonian m ω x y =
      (∑ i : Fin n, (‖y i‖ ^ 2 / (2 * m i) - ω * ⟪x i, planarJLin (y i)⟫_ℝ)) -
        Dynamics.newtonianPotential m x := by rfl

/-- Bilinear coordinate check $x_i^T J y_i = \langle x_i, J y_i \rangle$. -/
lemma inner_planarJLin_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, planarJLin v⟫_ℝ = u.ofLp ⬝ᵥ (planarJ *ᵥ v.ofLp) := by
  rw [euclid2_inner]; simp [planarJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Momentum partial Fréchet derivative $\frac{\partial H_{\mathrm{rot}}}{\partial y}(x, y)$
corresponds to $i \mapsto \omega J x_i + m_i^{-1} y_i$. -/
theorem hasFDerivAt_rotatingHamiltonian_mom (m : Fin n → ℝ) (ω : ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y' ↦ rotatingHamiltonian m ω x y')
      (∑ i : Fin n,
        (innerSL ℝ (ω • planarJLin (x i) + (m i)⁻¹ • y i)).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) i)) y := by
  let projE := fun i : Fin n ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) i
  let JCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    planarJLin.toContinuousLinearMap
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt
        (fun y' : Fin n → EuclideanSpace ℝ (Fin 2) ↦
          ‖y' i‖ ^ 2 / (2 * m i) - ω * ⟪x i, planarJLin (y' i)⟫_ℝ)
        ((innerSL ℝ (ω • planarJLin (x i) + (m i)⁻¹ • y i)).comp (projE i)) y := by
    intro i _
    have hp : HasFDerivAt (fun y' : Fin n → EuclideanSpace ℝ (Fin 2) ↦ y' i) (projE i) y :=
      (projE i).hasFDerivAt
    have hk : HasFDerivAt
        (fun y' : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ‖y' i‖ ^ 2 / (2 * m i))
        ((2 * m i)⁻¹ • (2 • (innerSL ℝ (y i)).comp (projE i))) y :=
      (hp.norm_sq.mul_const (2 * m i)⁻¹).congr_of_eventuallyEq
        (.of_forall fun y' ↦ by simp [div_eq_mul_inv])
    let hL : (Fin n → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (innerSL ℝ (x i)).comp (JCLM.comp (projE i))
    have hrot : HasFDerivAt
        (fun y' : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ω * ⟪x i, planarJLin (y' i)⟫_ℝ)
        (ω • hL) y := hL.hasFDerivAt.const_mul ω
    refine ((hk.sub hrot).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext δy
    simp only [hL, JCLM, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply, inner_add_left,
      real_inner_smul_left, inner_planarJLin_left, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    rcases eq_or_ne (m i) 0 with hm0 | hm0
    · simp [hm0]
    · field_simp [hm0]; ring
  exact (((HasFDerivAt.sum hterm).sub
    (hasFDerivAt_const (Dynamics.newtonianPotential m x) y)).congr_of_eventuallyEq
      (.of_forall fun y' ↦ by simp [rotatingHamiltonian_def])).congr_fderiv (sub_zero _)

/-- Evaluation of $\frac{\partial H_{\mathrm{rot}}}{\partial y}(x, y)$ along $\delta y$. -/
theorem fderiv_rotatingHamiltonian_mom_apply (m : Fin n → ℝ) (ω : ℝ)
    (x y δy : Fin n → EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y' ↦ rotatingHamiltonian m ω x y') y δy =
      ∑ i : Fin n, ⟪ω • planarJLin (x i) + (m i)⁻¹ • y i, δy i⟫_ℝ := by
  rw [(hasFDerivAt_rotatingHamiltonian_mom m ω x y).fderiv, _root_.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Position partial Fréchet derivative of `rotatingHamiltonian` at a collision-free configuration
$x$: $-\frac{\partial H_{\mathrm{rot}}}{\partial x}(x, y)$ corresponds to
$i \mapsto \omega J y_i + \sum_{j \ne i} \frac{m_i m_j}{\|x_j - x_i\|^3}(x_j - x_i)$. -/
theorem hasFDerivAt_rotatingHamiltonian_pos (m : Fin n → ℝ) (ω : ℝ)
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : Dynamics.IsCollisionFree x)
    (y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x' ↦ rotatingHamiltonian m ω x' y)
      (-(∑ i : Fin n,
        (innerSL ℝ
          (ω • planarJLin (y i) +
            ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖x j - x i‖ ^ 3) • (x j - x i))).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) i))) x := by
  let projE := fun i : Fin n ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) i
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt
        (fun x' : Fin n → EuclideanSpace ℝ (Fin 2) ↦
          ‖y i‖ ^ 2 / (2 * m i) - ω * ⟪x' i, planarJLin (y i)⟫_ℝ)
        (-(ω • (innerSL ℝ (planarJLin (y i))).comp (projE i))) x := by
    intro i _
    let hL : (Fin n → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (innerSL ℝ (planarJLin (y i))).comp (projE i)
    have hrot : HasFDerivAt
        (fun x' : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ω * ⟪x' i, planarJLin (y i)⟫_ℝ)
        (ω • hL) x :=
      (hL.hasFDerivAt.const_mul ω).congr_of_eventuallyEq (.of_forall fun x' ↦ by
        simp only [hL, projE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          innerSL_apply_apply]; rw [real_inner_comm])
    exact (((hasFDerivAt_const (‖y i‖ ^ 2 / (2 * m i)) x).sub hrot).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_fderiv (zero_sub _)
  refine ((HasFDerivAt.sum hterm).sub
    (Dynamics.hasFDerivAt_newtonianPotential m hx)).congr_of_eventuallyEq
      (.of_forall fun x' ↦ by simp [rotatingHamiltonian_def]) |>.congr_fderiv ?_
  ext δx
  simp only [projE, _root_.sub_apply, _root_.sum_apply, _root_.neg_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
    Dynamics.massInnerSL_apply, Dynamics.massInner_def, inner_add_left, real_inner_smul_left,
    smul_eq_mul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm_swap :
      (∑ j ∈ Finset.univ.erase i, (m i * m j / ‖x j - x i‖ ^ 3) • (x j - x i)) =
        m i • Dynamics.newtonianGrad m x i := by
    rw [← sum_force_eq_smul_newtonianGrad]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev (x j) (x i)]
  rw [hnorm_swap, real_inner_smul_left]

/-- Negated position partial Fréchet derivative
$-\frac{\partial H_{\mathrm{rot}}}{\partial x}(x, y)$ evaluated on $\delta x$. -/
theorem neg_fderiv_rotatingHamiltonian_pos_apply (m : Fin n → ℝ) (ω : ℝ)
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : Dynamics.IsCollisionFree x)
    (y δx : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (-fderiv ℝ (fun x' ↦ rotatingHamiltonian m ω x' y) x) δx =
      ∑ i : Fin n,
        ⟪ω • planarJLin (y i) +
          ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖x j - x i‖ ^ 3) • (x j - x i), δx i⟫_ℝ := by
  rw [(hasFDerivAt_rotatingHamiltonian_pos m ω hx y).fderiv, neg_neg, _root_.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- First-order Hamilton equations in uniformly rotating coordinates of frequency $\omega$:
collision-freeness together with $\dot{x}_i = \omega J x_i + \frac{y_i}{m_i}$ and
$\dot{y}_i = \omega J y_i + \sum_{j \ne i} \frac{m_i m_j (x_j - x_i)}{\|x_j - x_i\|^3}$. -/
def IsRotatingHamiltonSolution (m : Fin n → ℝ) (ω : ℝ)
    (x y : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ℝ,
    Dynamics.IsCollisionFree (x t) ∧
      (∀ i : Fin n, HasDerivAt (fun s ↦ x s i) (ω • planarJLin (x t i) + (m i)⁻¹ • y t i) t) ∧
      (∀ i : Fin n,
        HasDerivAt (fun s ↦ y s i)
          (ω • planarJLin (y t i) +
            ∑ j ∈ Finset.univ.erase i,
              (m i * m j / ‖x t j - x t i‖ ^ 3) • (x t j - x t i)) t)

lemma isRotatingHamiltonSolution_def (m : Fin n → ℝ) (ω : ℝ)
    (x y : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsRotatingHamiltonSolution m ω x y =
      ∀ t : ℝ,
        Dynamics.IsCollisionFree (x t) ∧
          (∀ i : Fin n,
            HasDerivAt (fun s ↦ x s i) (ω • planarJLin (x t i) + (m i)⁻¹ • y t i) t) ∧
          (∀ i : Fin n,
            HasDerivAt (fun s ↦ y s i)
              (ω • planarJLin (y t i) +
                ∑ j ∈ Finset.univ.erase i,
                  (m i * m j / ‖x t j - x t i‖ ^ 3) • (x t j - x t i)) t) := by rfl

@[simp, grind =]
lemma isRotatingHamiltonSolution_iff {m : Fin n → ℝ} {ω : ℝ}
    {x y : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsRotatingHamiltonSolution m ω x y ↔
      ∀ t : ℝ,
        Dynamics.IsCollisionFree (x t) ∧
          (∀ i : Fin n,
            HasDerivAt (fun s ↦ x s i) (ω • planarJLin (x t i) + (m i)⁻¹ • y t i) t) ∧
          (∀ i : Fin n,
            HasDerivAt (fun s ↦ y s i)
              (ω • planarJLin (y t i) +
                ∑ j ∈ Finset.univ.erase i,
                  (m i * m j / ‖x t j - x t i‖ ^ 3) • (x t j - x t i)) t) := by rfl

/-- **Equivalence between inertial and rotating Hamilton equations**: under
$q_i(t) = \exp(-\omega J t) x_i(t)$ and $p_i(t) = \exp(-\omega J t) y_i(t)$, `(q, p)` solves
`IsInertialHamiltonSolution` if and only if `(x, y)` solves `IsRotatingHamiltonSolution`. -/
theorem isInertialHamiltonSolution_rot_iff (m : Fin n → ℝ) (ω : ℝ)
    (x y : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsInertialHamiltonSolution m
        (fun t i ↦ planarRot (ω * t) (x t i))
        (fun t i ↦ planarRot (ω * t) (y t i)) ↔
      IsRotatingHamiltonSolution m ω x y := by
  rw [isInertialHamiltonSolution_iff, isRotatingHamiltonSolution_iff]
  refine forall_congr' fun t ↦ ?_
  have hcf : Dynamics.IsCollisionFree (fun i ↦ planarRot (ω * t) (x t i)) ↔
      Dynamics.IsCollisionFree (x t) := by
    change Dynamics.IsCollisionFree ((planarRot (ω * t)).toLinearIsometry ∘ x t) ↔ _
    rw [Dynamics.isCollisionFree_comp_linearIsometry_iff]
  rw [hcf]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
  · constructor
    · intro hq
      have hx_inv : (fun s ↦ x s i) = fun s ↦ planarRot ((-ω) * s) (planarRot (ω * s) (x s i)) :=
        funext fun s ↦ by rw [neg_mul, ← planarRot_apply_add, neg_add_cancel, planarRot_zero]; rfl
      rw [hx_inv]; refine (hasDerivAt_planarRot_apply (-ω) hq).congr_deriv ?_
      rw [neg_mul, map_sub, map_smul, neg_smul, map_neg, sub_neg_eq_add, map_smul,
        planarJLin_planarRot, ← planarRot_apply_add, ← planarRot_apply_add, neg_add_cancel,
        planarRot_zero]; simp [add_comm]
    · intro hx
      exact (hasDerivAt_planarRot_apply ω hx).congr_deriv (by rw [add_sub_cancel_left, map_smul])
  · have hforce :
        (∑ j ∈ Finset.univ.erase i,
            (m i * m j / ‖planarRot (ω * t) (x t i) - planarRot (ω * t) (x t j)‖ ^ 3) •
              (planarRot (ω * t) (x t j) - planarRot (ω * t) (x t i))) =
          planarRot (ω * t)
            (∑ j ∈ Finset.univ.erase i, (m i * m j / ‖x t j - x t i‖ ^ 3) • (x t j - x t i)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_sub, (planarRot (ω * t)).norm_map, norm_sub_rev (x t i) (x t j),
        ← map_sub, map_smul]
    rw [hforce]; constructor
    · intro hp
      have hy_inv : (fun s ↦ y s i) = fun s ↦ planarRot ((-ω) * s) (planarRot (ω * s) (y s i)) :=
        funext fun s ↦ by rw [neg_mul, ← planarRot_apply_add, neg_add_cancel, planarRot_zero]; rfl
      rw [hy_inv]; refine (hasDerivAt_planarRot_apply (-ω) hp).congr_deriv ?_
      rw [neg_mul, map_sub, neg_smul, map_neg, sub_neg_eq_add, map_smul, planarJLin_planarRot,
        ← planarRot_apply_add, ← planarRot_apply_add, neg_add_cancel, planarRot_zero]
      simp [add_comm]
    · intro hy
      exact (hasDerivAt_planarRot_apply ω hy).congr_deriv (by rw [add_sub_cancel_left])

/-- **Equilibria in rotating coordinates**: for positive masses, a constant trajectory
$(t \mapsto a,\, t \mapsto y_0)$ solves `IsRotatingHamiltonSolution m ω` if and only if $a$
satisfies `IsOmegaCentralConfig m ω a` and $y_{0,i} = -m_i \omega J a_i$ for every $i$. -/
theorem isRotatingHamiltonSolution_const_iff {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (ω : ℝ) (a y₀ : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsRotatingHamiltonSolution m ω (fun _ ↦ a) (fun _ ↦ y₀) ↔
      IsOmegaCentralConfig m ω a ∧ ∀ i : Fin n, y₀ i = (-m i * ω) • planarJLin (a i) := by
  constructor
  · intro hsol; obtain ⟨hcf, hdx, hdy⟩ := hsol 0
    have hy0 : ∀ i : Fin n, y₀ i = (-m i * ω) • planarJLin (a i) := fun i ↦ by
      have h2 := congr_arg (fun v ↦ m i • v)
        (eq_neg_of_add_eq_zero_right ((hdx i).unique (hasDerivAt_const 0 (a i))))
      simp only [smul_smul, mul_inv_cancel₀ (hm i).ne', one_smul, smul_neg] at h2
      rw [h2, ← neg_smul]; congr 1; ring
    refine ⟨⟨hcf, fun i ↦ ?_⟩, hy0⟩
    have h0 : ω • planarJLin (y₀ i) +
        ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖a j - a i‖ ^ 3) • (a j - a i) = 0 :=
      (hdy i).unique (hasDerivAt_const 0 (y₀ i))
    rw [hy0 i, map_smul, planarJLin_planarJLin, smul_neg, smul_neg, smul_smul, ← neg_smul] at h0
    have hrew : -((ω * (-m i * ω))) • a i = m i • (ω ^ 2 • a i) := by rw [smul_smul]; congr 1; ring
    rw [hrew, sum_force_swap_eq_smul, ← smul_add] at h0
    exact (smul_eq_zero.mp h0).resolve_left (hm i).ne'
  · rintro ⟨⟨hcf, homega⟩, hy0⟩ t
    refine ⟨hcf, fun i ↦ (hasDerivAt_const t (a i)).congr_deriv ?_,
      fun i ↦ (hasDerivAt_const t (y₀ i)).congr_deriv ?_⟩
    · change 0 = ω • planarJLin (a i) + (m i)⁻¹ • y₀ i; rw [hy0 i, smul_smul]
      have hcoef : (m i)⁻¹ * (-m i * ω) = -ω := by field_simp [(hm i).ne']
      rw [hcoef, neg_smul, add_neg_cancel]
    · change 0 = ω • planarJLin (y₀ i) +
        ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖a j - a i‖ ^ 3) • (a j - a i)
      rw [hy0 i, map_smul, planarJLin_planarJLin, smul_neg, smul_neg, smul_smul, ← neg_smul]
      have hrew : -(ω * (-m i * ω)) • a i = m i • (ω ^ 2 • a i) := by rw [smul_smul]; congr 1; ring
      rw [hrew, sum_force_swap_eq_smul, ← smul_add, homega i, smul_zero]

/-- Second-order rotating equations of motion obtained by eliminating $y_i$:
collision-freeness together with
$\ddot{x}_i = 2 \omega J \dot{x}_i + \omega^2 x_i +
\frac{1}{m_i} \sum_{j \ne i} \frac{m_i m_j (x_j - x_i)}{\|x_j - x_i\|^3}$, requiring $x_i$ to be
differentiable at every $t$ so `deriv (fun s ↦ x s i)` is genuine everywhere. -/
def IsRotatingSecondOrderSolution (m : Fin n → ℝ) (ω : ℝ)
    (x : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ℝ,
    Dynamics.IsCollisionFree (x t) ∧
      ∀ i : Fin n,
        DifferentiableAt ℝ (fun s ↦ x s i) t ∧
          HasDerivAt (deriv fun s ↦ x s i)
            ((2 * ω) • planarJLin (deriv (fun s ↦ x s i) t) + ω ^ 2 • x t i +
              (m i)⁻¹ • ∑ j ∈ Finset.univ.erase i,
                (m i * m j / ‖x t j - x t i‖ ^ 3) • (x t j - x t i)) t

lemma isRotatingSecondOrderSolution_def (m : Fin n → ℝ) (ω : ℝ)
    (x : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsRotatingSecondOrderSolution m ω x =
      ∀ t : ℝ,
        Dynamics.IsCollisionFree (x t) ∧
          ∀ i : Fin n,
            DifferentiableAt ℝ (fun s ↦ x s i) t ∧
              HasDerivAt (deriv fun s ↦ x s i)
                ((2 * ω) • planarJLin (deriv (fun s ↦ x s i) t) + ω ^ 2 • x t i +
                  (m i)⁻¹ • ∑ j ∈ Finset.univ.erase i,
                    (m i * m j / ‖x t j - x t i‖ ^ 3) • (x t j - x t i)) t := by rfl

@[simp, grind =]
lemma isRotatingSecondOrderSolution_iff {m : Fin n → ℝ} {ω : ℝ}
    {x : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsRotatingSecondOrderSolution m ω x ↔
      ∀ t : ℝ,
        Dynamics.IsCollisionFree (x t) ∧
          ∀ i : Fin n,
            DifferentiableAt ℝ (fun s ↦ x s i) t ∧
              HasDerivAt (deriv fun s ↦ x s i)
                ((2 * ω) • planarJLin (deriv (fun s ↦ x s i) t) + ω ^ 2 • x t i +
                  (m i)⁻¹ • ∑ j ∈ Finset.univ.erase i,
                    (m i * m j / ‖x t j - x t i‖ ^ 3) • (x t j - x t i)) t := by rfl

private lemma hasDerivAt_planarJLin_comp {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ planarJLin (f s)) (planarJLin f') t := by
  obtain ⟨hf0, hf1⟩ := hasDerivAt_euclid2.mp hf
  exact hasDerivAt_euclid2.mpr ⟨hf1, hf0.neg⟩

/-- **Elimination of rotating momenta**: for positive masses, `(x, y)` solves
`IsRotatingHamiltonSolution m ω x y` if and only if $x$ solves `IsRotatingSecondOrderSolution m ω x`
and $y_i(t) = m_i (\dot{x}_i(t) - \omega J x_i(t))$ for all $t, i$. -/
theorem isRotatingHamiltonSolution_iff_secondOrder {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (ω : ℝ) (x y : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsRotatingHamiltonSolution m ω x y ↔
      IsRotatingSecondOrderSolution m ω x ∧
        ∀ t i, y t i = m i • (deriv (fun s ↦ x s i) t - ω • planarJLin (x t i)) := by
  constructor
  · intro hsol
    have hy_eq : ∀ t i, y t i = m i • (deriv (fun s ↦ x s i) t - ω • planarJLin (x t i)) := by
      intro t i
      rw [((hsol t).2.1 i).deriv, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (hm i).ne',
        one_smul]
    refine ⟨fun t ↦ ⟨(hsol t).1, fun i ↦ ⟨((hsol t).2.1 i).differentiableAt, ?_⟩⟩, hy_eq⟩
    have hJx := (hasDerivAt_planarJLin_comp ((hsol t).2.1 i)).const_smul ω
    have hy_d := ((hsol t).2.2 i).const_smul (m i)⁻¹
    have hd_sum : HasDerivAt (deriv fun s ↦ x s i) _ t :=
      (hJx.add hy_d).congr_of_eventuallyEq (.of_forall fun s ↦ by
        simp only [Pi.add_apply, Pi.smul_apply]; exact ((hsol s).2.1 i).deriv)
    refine hd_sum.congr_deriv ?_
    rw [← ((hsol t).2.1 i).deriv, hy_eq t i, map_smul, map_sub, map_smul, planarJLin_planarJLin]
    simp only [smul_add, smul_sub, smul_neg, smul_smul]
    have hc1 : (m i)⁻¹ * (ω * m i) = ω := by field_simp [(hm i).ne']
    have hc2 : (m i)⁻¹ * (ω * (m i * ω)) = ω ^ 2 := by field_simp [(hm i).ne']
    rw [hc1, hc2, two_mul ω, add_smul]
    abel
  · rintro ⟨hx2, hy_eq⟩ t
    refine ⟨(hx2 t).1, fun i ↦ ?_, fun i ↦ ?_⟩
    · refine ((hx2 t).2 i).1.hasDerivAt.congr_deriv ?_
      rw [hy_eq t i, smul_smul, inv_mul_cancel₀ (hm i).ne', one_smul, add_sub_cancel]
    · have hddx := ((hx2 t).2 i).2
      have hJx := (hasDerivAt_planarJLin_comp ((hx2 t).2 i).1.hasDerivAt).const_smul ω
      have hd_sub : HasDerivAt (fun s ↦ y s i) _ t :=
        (((hddx.sub hJx).const_smul (m i)).congr_of_eventuallyEq (.of_forall fun s ↦ by
          simp only [Pi.smul_apply, Pi.sub_apply]; exact hy_eq s i))
      refine hd_sub.congr_deriv ?_
      rw [hy_eq t i, ((hx2 t).2 i).1.hasDerivAt.deriv, map_smul, map_sub, map_smul,
        planarJLin_planarJLin]
      simp only [smul_add, smul_sub, smul_neg, smul_smul]
      have hc1 : m i * (m i)⁻¹ = 1 := mul_inv_cancel₀ (hm i).ne'
      have hc2 : m i * (2 * ω) = m i * ω + m i * ω := by ring
      have hc3 : ω * m i = m i * ω := mul_comm ω (m i)
      have hc4 : ω * (m i * ω) = m i * ω ^ 2 := by ring
      rw [hc1, one_smul, hc2, hc3, hc4, add_smul]
      abel

/-- For positive masses, a trajectory $x$ satisfies the second-order rotating ODE
`IsRotatingSecondOrderSolution m ω x` if and only if there exists a momentum trajectory $y$ such
that `(x, y)` solves `IsRotatingHamiltonSolution m ω x y`. -/
theorem exists_isRotatingHamiltonSolution_iff_secondOrder {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (ω : ℝ) (x : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)) :
    (∃ y, IsRotatingHamiltonSolution m ω x y) ↔ IsRotatingSecondOrderSolution m ω x :=
  ⟨fun ⟨y, hy⟩ ↦ ((isRotatingHamiltonSolution_iff_secondOrder hm ω x y).mp hy).1,
   fun hx ↦ ⟨fun t i ↦ m i • (deriv (fun s ↦ x s i) t - ω • planarJLin (x t i)),
     (isRotatingHamiltonSolution_iff_secondOrder hm ω x _).mpr ⟨hx, fun _ _ ↦ rfl⟩⟩⟩

end HamiltonianAndRotating

end Papers.arxiv_2106_06346

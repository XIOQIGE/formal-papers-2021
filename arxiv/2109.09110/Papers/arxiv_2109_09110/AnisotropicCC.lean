module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.Moulton
public import Papers.arxiv_2109_09110.NormalizedCC

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Central Configurations in Anisotropic Space and Moment Identities

This module formalizes the restricted $k$-light-body central configuration problem (central
configurations in anisotropic space), its variational formulation, discrete and scaling symmetries,
center-of-mass component laws, moment-of-inertia and virial identities, non-existence for
nonpositive anisotropy parameters, and the $a = 0, b = 1$ horizontal-translation family,
corresponding to Sections 5–5.1 and Appendix A.1 of Moczurad and Zgliczyński,
*Central configurations on the plane with $N$ heavy and $k$ light bodies* (`arXiv:2109.09110v1`).

## Main declarations

- `planarReflectX`, `planarReflectY`, `planarSwap`,
  `xAxisEmbed`, `yAxisEmbed`: coordinate reflections, coordinate swap, and
  coordinate-axis isometric embeddings into `EuclideanSpace ℝ (Fin 2)`.
- `anisotropicPotential`, `anisotropicResidual`, `IsAnisotropicCC`,
  `isAnisotropicCC_iff_anisotropicResidual_eq_zero`,
  `isAnisotropicCC_iff_of_pos`, `hasFDerivAt_anisotropicPotential`,
  `isAnisotropicCC_iff_fderiv_eq_zero`, `isAnisotropicCC_one_one_iff`,
  `isAnisotropicCC_same_pos_iff`: anisotropic effective potential $W$, residual operator,
  central configurations in anisotropic space, positive-mass and critical-point characterizations,
  isotropic specialization, and reflection, swap, scaling, and permutation invariances.
- `mul_sum_x_eq_zero_of_isAnisotropicCC`,
  `mul_sum_y_eq_zero_of_isAnisotropicCC`,
  `barycenter_eq_zero_of_isAnisotropicCC`,
  `verticalTranslatedTriple`, `isAnisotropicCC_verticalTranslatedTriple`,
  `barycenter_verticalTranslatedTriple_ne_zero`,
  `infinite_isAnisotropicCC_zero_one`: componentwise mass-moment identities, vanishing
  barycenter for $a \ne 0$ and $b \ne 0$, and the $a = 0, b = 1$ horizontal-translation family.
- `anisotropic_moment_x_eq_pairwise`, `anisotropic_moment_x_eq_force`,
  `anisotropic_moment_y_eq_pairwise`, `anisotropic_moment_y_eq_force`,
  `anisotropic_virial_identity`, `not_exists_isAnisotropicCC_of_nonpos`:
  anisotropic moment-of-inertia and virial identities and non-existence for $a, b \le 0$.

## Source correspondence

From `loc-pot-main.tex`:
- ``, ``, `` (Section 5):
  `anisotropicPotential`, `anisotropicResidual`, `IsAnisotropicCC`,
  `hasFDerivAt_anisotropicPotential`, `isAnisotropicCC_iff_fderiv_eq_zero`,
  `isAnisotropicCC_one_one_iff`, and scaling/symmetry lemmas.
- `` (Section 5): `mul_sum_x_eq_zero_of_isAnisotropicCC`,
  `mul_sum_y_eq_zero_of_isAnisotropicCC`,
  `barycenter_eq_zero_of_isAnisotropicCC`.
- ``, ``, ``, ``, and
  `` (Section 5.1 and Appendix A.1):
  `anisotropic_moment_x_eq_pairwise`, `anisotropic_moment_x_eq_force`,
  `anisotropic_moment_y_eq_pairwise`, `anisotropic_moment_y_eq_force`,
  `anisotropic_virial_identity`.
- `` (first bullet, Section 5.1):
  `not_exists_isAnisotropicCC_of_nonpos`.

## Formalization Notes

- In Section 5 (`` and `` of `arXiv:2109.09110v1`), summing
  the first and second component equations of `` yields $a \sum_i \mu_i x_i = 0$ and
  $b \sum_i \mu_i y_i = 0$, so $\sum_i \mu_i p_i = 0$ requires $a \ne 0$ and $b \ne 0$
  (`barycenter_eq_zero_of_isAnisotropicCC`). At the boundary $a = 0, b > 0$ (and
  symmetrically $a > 0, b = 0$), `` is invariant under uniform translations along
  the degenerate axis, producing a one-parameter family $\mathbb{R} \times S_k$ of solutions rather
  than $k!$ isolated axis solutions (`isAnisotropicCC_verticalTranslatedTriple`,
  `barycenter_verticalTranslatedTriple_ne_zero`,
  `infinite_isAnisotropicCC_zero_one`).
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics

open scoped InnerProductSpace

/-! ### Planar coordinate reflections, coordinate swap, and axis embeddings -/

section PlanarSymmetries

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ across the $y$-axis on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarReflectX :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := planarVec (-v 0) (v 1)
  map_add' u v := by
    rw [planarVec_add, planarVec_ext_iff]
    simp only [PiLp.add_apply]
    exact ⟨by ring, trivial⟩
  map_smul' c v := by
    rw [RingHom.id_apply, planarVec_smul, planarVec_ext_iff]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨by ring, trivial⟩
  invFun v := planarVec (-v 0) (v 1)
  left_inv v := by simp
  right_inv v := by simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖planarVec (-v 0) (v 1)‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_planarVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring

lemma planarReflectX_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX v = planarVec (-v 0) (v 1) := by rfl

@[simp, grind =]
lemma planarReflectX_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX v 0 = -v 0 := by
  rw [planarReflectX_apply, planarVec_apply_zero]

@[simp, grind =]
lemma planarReflectX_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX v 1 = v 1 := by
  rw [planarReflectX_apply, planarVec_apply_one]

@[simp, grind =]
lemma planarReflectX_symm : planarReflectX.symm = planarReflectX := by rfl

/-- Vertical reflection $(x, y) \mapsto (x, -y)$ across the $x$-axis on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarReflectY :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := planarVec (v 0) (-v 1)
  map_add' u v := by
    rw [planarVec_add, planarVec_ext_iff]
    simp only [PiLp.add_apply]
    exact ⟨trivial, by ring⟩
  map_smul' c v := by
    rw [RingHom.id_apply, planarVec_smul, planarVec_ext_iff]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨trivial, by ring⟩
  invFun v := planarVec (v 0) (-v 1)
  left_inv v := by simp
  right_inv v := by simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖planarVec (v 0) (-v 1)‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_planarVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring

lemma planarReflectY_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY v = planarVec (v 0) (-v 1) := by rfl

@[simp, grind =]
lemma planarReflectY_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY v 0 = v 0 := by
  rw [planarReflectY_apply, planarVec_apply_zero]

@[simp, grind =]
lemma planarReflectY_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY v 1 = -v 1 := by
  rw [planarReflectY_apply, planarVec_apply_one]

@[simp, grind =]
lemma planarReflectY_symm : planarReflectY.symm = planarReflectY := by rfl

/-- Coordinate swap $(x, y) \mapsto (y, x)$ across the diagonal on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarSwap :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := planarVec (v 1) (v 0)
  map_add' u v := by
    rw [planarVec_add, planarVec_ext_iff]
    simp only [PiLp.add_apply, and_self]
  map_smul' c v := by
    rw [RingHom.id_apply, planarVec_smul, planarVec_ext_iff]
    simp only [PiLp.smul_apply, smul_eq_mul, and_self]
  invFun v := planarVec (v 1) (v 0)
  left_inv v := by simp
  right_inv v := by simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖planarVec (v 1) (v 0)‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_planarVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring

lemma planarSwap_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarSwap v = planarVec (v 1) (v 0) := by rfl

@[simp, grind =]
lemma planarSwap_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    planarSwap v 0 = v 1 := by
  rw [planarSwap_apply, planarVec_apply_zero]

@[simp, grind =]
lemma planarSwap_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    planarSwap v 1 = v 0 := by
  rw [planarSwap_apply, planarVec_apply_one]

@[simp, grind =]
lemma planarSwap_symm : planarSwap.symm = planarSwap := by rfl

@[simp, grind =]
lemma planarSwap_planarSwap (v : EuclideanSpace ℝ (Fin 2)) :
    planarSwap (planarSwap v) = v := by simp [planarSwap_apply]

/-- Linear isometric embedding $x \mapsto (x, 0)$ of $\mathbb{R}$ onto the $x$-axis of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def xAxisEmbed : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := planarVec x 0
  map_add' x y := by simp
  map_smul' c x := by simp
  norm_map' x := by
    change ‖planarVec x 0‖ = ‖x‖
    rw [norm_planarVec]
    simp [Real.sqrt_sq_eq_abs]

lemma xAxisEmbed_apply (x : ℝ) : xAxisEmbed x = planarVec x 0 := by rfl

@[simp, grind =]
lemma xAxisEmbed_apply_zero (x : ℝ) : xAxisEmbed x 0 = x := by
  rw [xAxisEmbed_apply, planarVec_apply_zero]

@[simp, grind =]
lemma xAxisEmbed_apply_one (x : ℝ) : xAxisEmbed x 1 = 0 := by
  rw [xAxisEmbed_apply, planarVec_apply_one]

/-- Linear isometric embedding $y \mapsto (0, y)$ of $\mathbb{R}$ onto the $y$-axis of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def yAxisEmbed : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := planarVec 0 y
  map_add' x y := by simp
  map_smul' c y := by simp
  norm_map' y := by
    change ‖planarVec 0 y‖ = ‖y‖
    rw [norm_planarVec]
    simp [Real.sqrt_sq_eq_abs]

lemma yAxisEmbed_apply (y : ℝ) : yAxisEmbed y = planarVec 0 y := by rfl

@[simp, grind =]
lemma yAxisEmbed_apply_zero (y : ℝ) : yAxisEmbed y 0 = 0 := by
  rw [yAxisEmbed_apply, planarVec_apply_zero]

@[simp, grind =]
lemma yAxisEmbed_apply_one (y : ℝ) : yAxisEmbed y 1 = y := by
  rw [yAxisEmbed_apply, planarVec_apply_one]

private lemma norm_sq_planarVec_eq_add_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma abs_coord_le_planarNorm (v : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    |v c| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_planarVec_eq_add_sq]
  fin_cases c
  · change (v 0) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2; nlinarith [sq_nonneg (v 1)]
  · change (v 1) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2; nlinarith [sq_nonneg (v 0)]

end PlanarSymmetries

/-! ### Anisotropic potential, residual, central configurations, variational form, and symmetries -/

section AnisotropicDefs

variable {k : ℕ}

private lemma gravForce_coord (μ : Fin k → ℝ) (p : Fin k → EuclideanSpace ℝ (Fin 2))
    (i : Fin k) (c : Fin 2) :
    gravForce μ p i c =
      ∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i c - p j c) / ‖p i - p j‖ ^ 3 := by
  rw [gravForce_def]
  change (WithLp.ofLp (∑ j ∈ Finset.univ.erase i,
    (μ i * μ j / ‖p i - p j‖ ^ 3) • (p i - p j))) c = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Effective potential
$W(p) = \sum_{i=1}^k \frac{\mu_i}{2}(a x_i^2 + b y_i^2) +
  \sum_{i < j} \frac{\mu_i \mu_j}{\|p_i - p_j\|}$
of the restricted $k$-light-body problem (central configuration problem in anisotropic space). -/
noncomputable def anisotropicPotential (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ i : Fin k, (μ i / 2) * (a * (p i 0) ^ 2 + b * (p i 1) ^ 2)) + newtonianPotential μ p

lemma anisotropicPotential_def (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicPotential μ a b p =
      (∑ i : Fin k, (μ i / 2) * (a * (p i 0) ^ 2 + b * (p i 1) ^ 2)) + newtonianPotential μ p := by
  rfl

@[simp, grind =]
lemma anisotropicPotential_one_one (m : Fin k → ℝ) (q : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicPotential m 1 1 q = ccPotential m q := by
  rw [anisotropicPotential_def, ccPotential_def, massNormSq_eq_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sq_planarVec_eq_add_sq]
  ring

/-- Mass-weighted anisotropic central-configuration residual
$R_i^{(a,b)}(p) = (\mu_i a x_i, \mu_i b y_i) - f_i(p)$. -/
noncomputable def anisotropicResidual (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) : Fin k → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ planarVec (μ i * a * p i 0) (μ i * b * p i 1) - gravForce μ p i

lemma anisotropicResidual_def (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicResidual μ a b p =
      fun i ↦ planarVec (μ i * a * p i 0) (μ i * b * p i 1) - gravForce μ p i := by rfl

@[simp, grind =]
lemma anisotropicResidual_apply (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    anisotropicResidual μ a b p i =
      planarVec (μ i * a * p i 0) (μ i * b * p i 1) - gravForce μ p i := by rfl

@[simp, grind =]
lemma anisotropicResidual_one_one (m : Fin k → ℝ) (q : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicResidual m 1 1 q = ccResidual m q := by
  ext i c
  fin_cases c <;> simp [anisotropicResidual_apply, ccResidual_apply]

/-- A planar $k$-body configuration $p : \mathrm{Fin}\, k \to \mathbb{R}^2$ is a **central
configuration in anisotropic space** (restricted $k$-light-body central configuration) with mass
vector $\mu$ and anisotropy parameters $(a, b)$ if it is collision-free and satisfies
$\mu_i a x_i = \sum_{j \ne i} \mu_i \mu_j (x_i - x_j) / \|p_i - p_j\|^3$ and
$\mu_i b y_i = \sum_{j \ne i} \mu_i \mu_j (y_i - y_j) / \|p_i - p_j\|^3$ for all $i$. -/
def IsAnisotropicCC (μ : Fin k → ℝ) (a b : ℝ) (p : Fin k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsCollisionFree p ∧
    ∀ i : Fin k,
      μ i * a * p i 0 =
        (∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3) ∧
      μ i * b * p i 1 =
        (∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 1 - p j 1) / ‖p i - p j‖ ^ 3)

lemma isAnisotropicCC_def (μ : Fin k → ℝ) (a b : ℝ) (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsAnisotropicCC μ a b p =
      (IsCollisionFree p ∧
        ∀ i : Fin k,
          μ i * a * p i 0 =
            (∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3) ∧
          μ i * b * p i 1 =
            (∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 1 - p j 1) / ‖p i - p j‖ ^ 3)) := by rfl

@[simp, grind =]
lemma isAnisotropicCC_iff {μ : Fin k → ℝ} {a b : ℝ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ a b p ↔
      IsCollisionFree p ∧
        ∀ i : Fin k,
          μ i * a * p i 0 =
            (∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3) ∧
          μ i * b * p i 1 =
            (∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 1 - p j 1) / ‖p i - p j‖ ^ 3) := by rfl

lemma IsAnisotropicCC.isCollisionFree {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    IsCollisionFree p := hp.1

lemma IsAnisotropicCC.eq_x {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) (i : Fin k) :
    μ i * a * p i 0 =
      ∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 :=
  (hp.2 i).1

lemma IsAnisotropicCC.eq_y {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) (i : Fin k) :
    μ i * b * p i 1 =
      ∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 1 - p j 1) / ‖p i - p j‖ ^ 3 :=
  (hp.2 i).2

/-- **Residual characterization** of `IsAnisotropicCC`: $p$ is an anisotropic central
configuration if and only if $p$ is collision-free and `anisotropicResidual μ a b p = 0`. -/
theorem isAnisotropicCC_iff_anisotropicResidual_eq_zero {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ a b p ↔ IsCollisionFree p ∧ anisotropicResidual μ a b p = 0 := by
  rw [isAnisotropicCC_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← planarVec_eta (anisotropicResidual μ a b p i), Pi.zero_apply, ← planarVec_zero,
    planarVec_ext_iff]
  simp only [anisotropicResidual_apply, PiLp.sub_apply, planarVec_apply_zero, planarVec_apply_one,
    gravForce_coord, sub_eq_zero]

/-- **Positive-mass characterization** of `IsAnisotropicCC`: when $\mu_i > 0$ for all $i$,
cancelling $\mu_i$ from each equation yields
$a x_i = \sum_{j \ne i} \mu_j (x_i - x_j) / \|p_i - p_j\|^3$ and
$b y_i = \sum_{j \ne i} \mu_j (y_i - y_j) / \|p_i - p_j\|^3$. -/
theorem isAnisotropicCC_iff_of_pos {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ a b p ↔
      IsCollisionFree p ∧
        ∀ i : Fin k,
          a * p i 0 = (∑ j ∈ Finset.univ.erase i, μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3) ∧
          b * p i 1 = (∑ j ∈ Finset.univ.erase i, μ j * (p i 1 - p j 1) / ‖p i - p j‖ ^ 3) := by
  rw [isAnisotropicCC_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hfactor : ∀ c : Fin 2,
      (∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i c - p j c) / ‖p i - p j‖ ^ 3) =
        μ i * ∑ j ∈ Finset.univ.erase i, μ j * (p i c - p j c) / ‖p i - p j‖ ^ 3 := by
    intro c
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor 0, hfactor 1, mul_assoc (μ i) a, mul_assoc (μ i) b,
    mul_right_inj' (hμ i).ne', mul_right_inj' (hμ i).ne']

lemma IsAnisotropicCC.x_eq_of_pos {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) (i : Fin k) :
    a * p i 0 = ∑ j ∈ Finset.univ.erase i, μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 :=
  ((isAnisotropicCC_iff_of_pos hμ).mp hp).2 i |>.1

lemma IsAnisotropicCC.y_eq_of_pos {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) (i : Fin k) :
    b * p i 1 = ∑ j ∈ Finset.univ.erase i, μ j * (p i 1 - p j 1) / ‖p i - p j‖ ^ 3 :=
  ((isAnisotropicCC_iff_of_pos hμ).mp hp).2 i |>.2

/-- **Fréchet derivative of `anisotropicPotential`** away from collisions: at any
collision-free configuration $p$, $DW(p)(v) = \sum_{i=1}^k \langle R_i^{(a,b)}(p), v_i \rangle$. -/
theorem hasFDerivAt_anisotropicPotential (μ : Fin k → ℝ) (a b : ℝ)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsCollisionFree p) :
    HasFDerivAt (anisotropicPotential μ a b)
      (∑ i : Fin k, (innerSL ℝ (anisotropicResidual μ a b p i)).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) i)) p := by
  let projP := fun i : Fin k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) i
  let coord0 := fun i : Fin k ↦ (innerSL ℝ (planarVec 1 0)).comp (projP i)
  let coord1 := fun i : Fin k ↦ (innerSL ℝ (planarVec 0 1)).comp (projP i)
  have hc0_val : ∀ (q : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k), coord0 i q = q i 0 := by
    intro q i
    change ⟪planarVec 1 0, q i⟫_ℝ = q i 0
    nth_rw 1 [← planarVec_eta (q i)]
    rw [inner_planarVec]
    ring
  have hc1_val : ∀ (q : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k), coord1 i q = q i 1 := by
    intro q i
    change ⟪planarVec 0 1, q i⟫_ℝ = q i 1
    nth_rw 1 [← planarVec_eta (q i)]
    rw [inner_planarVec]
    ring
  have hquad_term : ∀ i : Fin k,
      HasFDerivAt (fun q : Fin k → EuclideanSpace ℝ (Fin 2) ↦
          (μ i / 2) * (a * (q i 0) ^ 2 + b * (q i 1) ^ 2))
        ((innerSL ℝ (planarVec (μ i * a * p i 0) (μ i * b * p i 1))).comp (projP i)) p := by
    intro i
    have h0 : HasFDerivAt (fun q ↦ (coord0 i q) ^ 2) ((2 * p i 0) • coord0 i) p := by
      simpa [hc0_val, pow_one, nsmul_eq_mul, smul_smul] using
        ((coord0 i).hasFDerivAt (x := p)).pow 2
    have h1 : HasFDerivAt (fun q ↦ (coord1 i q) ^ 2) ((2 * p i 1) • coord1 i) p := by
      simpa [hc1_val, pow_one, nsmul_eq_mul, smul_smul] using
        ((coord1 i).hasFDerivAt (x := p)).pow 2
    have hsum := ((h0.const_mul a).add (h1.const_mul b)).const_mul (μ i / 2)
    refine (hsum.congr_of_eventuallyEq (.of_forall fun q ↦ by
      simp [hc0_val, hc1_val])).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, projP, hc0_val, hc1_val,
      smul_eq_mul]
    change (μ i / 2) * (a * (2 * p i 0 * v i 0) + b * (2 * p i 1 * v i 1)) =
      ⟪planarVec (μ i * a * p i 0) (μ i * b * p i 1), v i⟫_ℝ
    nth_rw 3 [← planarVec_eta (v i)]
    rw [inner_planarVec]
    ring
  have hquad := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hquad_term i
  refine ((hquad.congr_of_eventuallyEq (.of_forall fun q ↦ by
    simp)).add (hasFDerivAt_newtonianPotential μ hp)).congr_fderiv ?_
  ext v
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, massInnerSL_apply, massInner_def,
    anisotropicResidual_apply, inner_sub_left, ← Finset.sum_add_distrib, projP]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gravForce_eq_neg_smul_newtonianGrad, inner_neg_left, real_inner_smul_left, sub_neg_eq_add]

/-- Evaluation of `fderiv ℝ (anisotropicPotential μ a b) p` on direction $v$ at a collision-free
configuration $p$. -/
theorem fderiv_anisotropicPotential_apply (μ : Fin k → ℝ) (a b : ℝ)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsCollisionFree p)
    (v : Fin k → EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (anisotropicPotential μ a b) p v =
      ∑ i : Fin k, ⟪anisotropicResidual μ a b p i, v i⟫_ℝ := by
  rw [(hasFDerivAt_anisotropicPotential μ a b hp).fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply]

/-- **Variational characterization** of `IsAnisotropicCC`: $p$ is an anisotropic central
configuration if and only if $p$ is collision-free and is a critical point of
`anisotropicPotential` (`fderiv ℝ (anisotropicPotential μ a b) p = 0`). -/
theorem isAnisotropicCC_iff_fderiv_eq_zero {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ a b p ↔
      IsCollisionFree p ∧ fderiv ℝ (anisotropicPotential μ a b) p = 0 := by
  rw [isAnisotropicCC_iff_anisotropicResidual_eq_zero]
  refine and_congr_right fun hp ↦ ⟨fun hR ↦ ?_, fun hdf ↦ ?_⟩
  · ext v
    rw [fderiv_anisotropicPotential_apply μ a b hp, hR]
    simp
  · have hv : fderiv ℝ (anisotropicPotential μ a b) p (anisotropicResidual μ a b p) = 0 := by
      simp [hdf]
    rw [fderiv_anisotropicPotential_apply μ a b hp] at hv
    have hsq : ∑ i : Fin k, ‖anisotropicResidual μ a b p i‖ ^ 2 = 0 := by
      simpa only [real_inner_self_eq_norm_sq] using hv
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hsq
    ext i c
    have hi : anisotropicResidual μ a b p i = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i)))
    rw [hi]
    rfl

/-- **Isotropic specialization** ($a = b = 1$): for positive masses, `IsAnisotropicCC m 1 1 q`
coincides with `IsNormalizedCC m q`. -/
theorem isAnisotropicCC_one_one_iff {m : Fin k → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC m 1 1 q ↔ IsNormalizedCC m q := by
  rw [isAnisotropicCC_iff_anisotropicResidual_eq_zero, anisotropicResidual_one_one,
    isNormalizedCC_iff_ccResidual_eq_zero hm]

/-- General isotropic specialization ($a = b > 0$): for positive masses $m$ and $a > 0$,
`IsAnisotropicCC m a a q` is equivalent to `IsNormalizedCC (a⁻¹ • m) q` (with $a$ acting as the
inverse gravitational constant). -/
theorem isAnisotropicCC_same_pos_iff {m : Fin k → ℝ} (hm : ∀ i, 0 < m i) {a : ℝ} (ha : 0 < a)
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC m a a q ↔ IsNormalizedCC (a⁻¹ • m) q := by
  have ham : ∀ i, 0 < (a⁻¹ • m) i := fun i ↦ mul_pos (inv_pos.mpr ha) (hm i)
  rw [isAnisotropicCC_iff_of_pos hm, ← isAnisotropicCC_one_one_iff ham,
    isAnisotropicCC_iff_of_pos ham]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have h0 : (∑ j ∈ Finset.univ.erase i, (a⁻¹ • m) j * (q i 0 - q j 0) / ‖q i - q j‖ ^ 3) =
      a⁻¹ * ∑ j ∈ Finset.univ.erase i, m j * (q i 0 - q j 0) / ‖q i - q j‖ ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h1 : (∑ j ∈ Finset.univ.erase i, (a⁻¹ • m) j * (q i 1 - q j 1) / ‖q i - q j‖ ^ 3) =
      a⁻¹ * ∑ j ∈ Finset.univ.erase i, m j * (q i 1 - q j 1) / ‖q i - q j‖ ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h0, h1, one_mul, one_mul]
  refine ⟨fun ⟨hx, hy⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ⟨?_, ?_⟩⟩
  · calc q i 0
        = a⁻¹ * (a * q i 0) := by rw [inv_mul_cancel_left₀ ha.ne']
      _ = a⁻¹ * ∑ j ∈ Finset.univ.erase i, m j * (q i 0 - q j 0) / ‖q i - q j‖ ^ 3 := by rw [hx]
  · calc q i 1
        = a⁻¹ * (a * q i 1) := by rw [inv_mul_cancel_left₀ ha.ne']
      _ = a⁻¹ * ∑ j ∈ Finset.univ.erase i, m j * (q i 1 - q j 1) / ‖q i - q j‖ ^ 3 := by rw [hy]
  · calc a * q i 0
        = a * (a⁻¹ * ∑ j ∈ Finset.univ.erase i, m j * (q i 0 - q j 0) / ‖q i - q j‖ ^ 3) := by
          nth_rw 1 [hx]
      _ = ∑ j ∈ Finset.univ.erase i, m j * (q i 0 - q j 0) / ‖q i - q j‖ ^ 3 := by
          rw [mul_inv_cancel_left₀ ha.ne']
  · calc a * q i 1
        = a * (a⁻¹ * ∑ j ∈ Finset.univ.erase i, m j * (q i 1 - q j 1) / ‖q i - q j‖ ^ 3) := by
          nth_rw 1 [hy]
      _ = ∑ j ∈ Finset.univ.erase i, m j * (q i 1 - q j 1) / ‖q i - q j‖ ^ 3 := by
          rw [mul_inv_cancel_left₀ ha.ne']

/-! ### Reflection, coordinate-swap, scaling, and permutation invariances -/

@[simp]
theorem anisotropicPotential_planarReflectX (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicPotential μ a b (fun i ↦ planarReflectX (p i)) = anisotropicPotential μ a b p := by
  rw [anisotropicPotential_def, anisotropicPotential_def]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp
  · exact newtonianPotential_comp_linearIsometry planarReflectX.toLinearIsometry μ p

@[simp]
theorem anisotropicPotential_planarReflectY (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicPotential μ a b (fun i ↦ planarReflectY (p i)) = anisotropicPotential μ a b p := by
  rw [anisotropicPotential_def, anisotropicPotential_def]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp
  · exact newtonianPotential_comp_linearIsometry planarReflectY.toLinearIsometry μ p

@[simp, grind =]
theorem anisotropicPotential_neg (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicPotential μ a b (-p) = anisotropicPotential μ a b p := by
  rw [anisotropicPotential_def, anisotropicPotential_def, newtonianPotential_neg]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp

@[simp]
theorem anisotropicPotential_planarSwap (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicPotential μ b a (fun i ↦ planarSwap (p i)) = anisotropicPotential μ a b p := by
  rw [anisotropicPotential_def, anisotropicPotential_def]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [add_comm]
  · exact newtonianPotential_comp_linearIsometry planarSwap.toLinearIsometry μ p

/-- Equivariance of `anisotropicResidual` under horizontal reflection. -/
theorem anisotropicResidual_planarReflectX (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    anisotropicResidual μ a b (fun j ↦ planarReflectX (p j)) i =
      planarReflectX (anisotropicResidual μ a b p i) := by
  have hg := gravForce_comp_linearIsometry planarReflectX.toLinearIsometry μ p i
  rw [anisotropicResidual_apply, anisotropicResidual_apply]
  change planarVec (μ i * a * (planarReflectX (p i)) 0) (μ i * b * (planarReflectX (p i)) 1) -
      gravForce μ (planarReflectX.toLinearIsometry ∘ p) i = _
  rw [hg]
  ext c
  fin_cases c <;> simp

/-- Equivariance of `anisotropicResidual` under vertical reflection. -/
theorem anisotropicResidual_planarReflectY (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    anisotropicResidual μ a b (fun j ↦ planarReflectY (p j)) i =
      planarReflectY (anisotropicResidual μ a b p i) := by
  have hg := gravForce_comp_linearIsometry planarReflectY.toLinearIsometry μ p i
  rw [anisotropicResidual_apply, anisotropicResidual_apply]
  change planarVec (μ i * a * (planarReflectY (p i)) 0) (μ i * b * (planarReflectY (p i)) 1) -
      gravForce μ (planarReflectY.toLinearIsometry ∘ p) i = _
  rw [hg]
  ext c
  fin_cases c <;> simp

/-- Equivariance of `anisotropicResidual` under coordinate swap $(x, y) \mapsto (y, x)$. -/
theorem anisotropicResidual_planarSwap (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    anisotropicResidual μ b a (fun j ↦ planarSwap (p j)) i =
      planarSwap (anisotropicResidual μ a b p i) := by
  have hg := gravForce_comp_linearIsometry planarSwap.toLinearIsometry μ p i
  rw [anisotropicResidual_apply, anisotropicResidual_apply]
  change planarVec (μ i * b * (planarSwap (p i)) 0) (μ i * a * (planarSwap (p i)) 1) -
      gravForce μ (planarSwap.toLinearIsometry ∘ p) i = _
  rw [hg]
  ext c
  fin_cases c <;> simp

/-- Invariance of `IsAnisotropicCC` under horizontal reflection
$(x, y) \mapsto (-x, y)$. -/
theorem isAnisotropicCC_planarReflectX_iff {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ a b (fun i ↦ planarReflectX (p i)) ↔ IsAnisotropicCC μ a b p := by
  rw [isAnisotropicCC_iff_anisotropicResidual_eq_zero,
    isAnisotropicCC_iff_anisotropicResidual_eq_zero]
  refine and_congr (isCollisionFree_comp_linearIsometry_iff planarReflectX.toLinearIsometry) ?_
  simp only [funext_iff, Pi.zero_apply, anisotropicResidual_planarReflectX,
    map_eq_zero_iff planarReflectX planarReflectX.injective]

/-- Invariance of `IsAnisotropicCC` under vertical reflection $(x, y) \mapsto (x, -y)$. -/
theorem isAnisotropicCC_planarReflectY_iff {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ a b (fun i ↦ planarReflectY (p i)) ↔ IsAnisotropicCC μ a b p := by
  rw [isAnisotropicCC_iff_anisotropicResidual_eq_zero,
    isAnisotropicCC_iff_anisotropicResidual_eq_zero]
  refine and_congr (isCollisionFree_comp_linearIsometry_iff planarReflectY.toLinearIsometry) ?_
  simp only [funext_iff, Pi.zero_apply, anisotropicResidual_planarReflectY,
    map_eq_zero_iff planarReflectY planarReflectY.injective]

/-- Invariance of `IsAnisotropicCC` under spatial inversion $p \mapsto -p$. -/
theorem isAnisotropicCC_neg_iff {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ a b (-p) ↔ IsAnisotropicCC μ a b p := by
  have hneg : (-p) = fun i ↦ planarReflectX (planarReflectY (p i)) := by
    ext i c; fin_cases c <;> simp
  rw [hneg, isAnisotropicCC_planarReflectX_iff, isAnisotropicCC_planarReflectY_iff]

/-- Coordinate-swap symmetry of `IsAnisotropicCC`: swapping $(x, y) \mapsto (y, x)$
exchanges the anisotropy parameters $(a, b) \leftrightarrow (b, a)$. -/
theorem isAnisotropicCC_planarSwap_iff {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ b a (fun i ↦ planarSwap (p i)) ↔ IsAnisotropicCC μ a b p := by
  rw [isAnisotropicCC_iff_anisotropicResidual_eq_zero,
    isAnisotropicCC_iff_anisotropicResidual_eq_zero]
  refine and_congr (isCollisionFree_comp_linearIsometry_iff planarSwap.toLinearIsometry) ?_
  simp only [funext_iff, Pi.zero_apply, anisotropicResidual_planarSwap,
    map_eq_zero_iff planarSwap planarSwap.injective]

/-- **Positive dilation equivariance** of `IsAnisotropicCC`: scaling positions by $r > 0$
rescales the anisotropy parameters $(a, b)$ by $r^3$. -/
theorem isAnisotropicCC_smul_pos_iff {r : ℝ} (hr : 0 < r) {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ a b (r • p) ↔ IsAnisotropicCC μ (r ^ 3 * a) (r ^ 3 * b) p := by
  rw [isAnisotropicCC_iff, isAnisotropicCC_iff, isCollisionFree_smul_iff hr.ne']
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hsum : ∀ c : Fin 2,
      (∑ j ∈ Finset.univ.erase i,
          μ i * μ j * ((r • p) i c - (r • p) j c) / ‖(r • p) i - (r • p) j‖ ^ 3) =
        (r ^ 2)⁻¹ * ∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i c - p j c) / ‖p i - p j‖ ^ 3 := by
    intro c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnorm : ‖(r • p) i - (r • p) j‖ = r * ‖p i - p j‖ := by
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    rw [hnorm]
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  rw [hsum 0, hsum 1]
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  have hr2 : (r ^ 2 : ℝ) * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')
  refine and_congr ?_ ?_
  · constructor <;> intro h
    · have h' := congr_arg (r ^ 2 * ·) h
      calc μ i * (r ^ 3 * a) * p i 0
          = r ^ 2 * (μ i * a * (r * p i 0)) := by ring
        _ = r ^ 2 * ((r ^ 2)⁻¹ * ∑ j ∈ Finset.univ.erase i,
              μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3) := h'
        _ = (r ^ 2 * (r ^ 2)⁻¹) * ∑ j ∈ Finset.univ.erase i,
              μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 := by ring
        _ = ∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 := by
            rw [hr2, one_mul]
    · rw [← h]
      field_simp [hr.ne']
  · constructor <;> intro h
    · have h' := congr_arg (r ^ 2 * ·) h
      calc μ i * (r ^ 3 * b) * p i 1
          = r ^ 2 * (μ i * b * (r * p i 1)) := by ring
        _ = r ^ 2 * ((r ^ 2)⁻¹ * ∑ j ∈ Finset.univ.erase i,
              μ i * μ j * (p i 1 - p j 1) / ‖p i - p j‖ ^ 3) := h'
        _ = (r ^ 2 * (r ^ 2)⁻¹) * ∑ j ∈ Finset.univ.erase i,
              μ i * μ j * (p i 1 - p j 1) / ‖p i - p j‖ ^ 3 := by ring
        _ = ∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i 1 - p j 1) / ‖p i - p j‖ ^ 3 := by
            rw [hr2, one_mul]
    · rw [← h]
      field_simp [hr.ne']

/-- **Nonzero mass-scaling equivariance** of `IsAnisotropicCC`: multiplying all masses by
$c \ne 0$ at fixed positions rescales $(a, b)$ to $(c^{-1} a, c^{-1} b)$. -/
theorem isAnisotropicCC_smul_mass_iff {c : ℝ} (hc : c ≠ 0) {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC (c • μ) a b p ↔ IsAnisotropicCC μ (c⁻¹ * a) (c⁻¹ * b) p := by
  rw [isAnisotropicCC_iff, isAnisotropicCC_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hsum : ∀ d : Fin 2,
      (∑ j ∈ Finset.univ.erase i,
          (c • μ) i * (c • μ) j * (p i d - p j d) / ‖p i - p j‖ ^ 3) =
        c ^ 2 * ∑ j ∈ Finset.univ.erase i, μ i * μ j * (p i d - p j d) / ‖p i - p j‖ ^ 3 := by
    intro d
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum 0, hsum 1]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  refine and_congr ?_ ?_ <;>
    (constructor <;> intro h
     · have h' := congr_arg ((c ^ 2)⁻¹ * ·) h
       rw [inv_mul_cancel_left₀ hc2] at h'
       rw [← h']
       field_simp [hc]
     · rw [← h]
       field_simp [hc])

lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- **Combined mass-position scaling invariance** of `IsAnisotropicCC`: multiplying all
masses by $c > 0$ and scaling positions by $c^{1/3}$ preserves $(a, b)$ unchanged (enabling
normalization to $\sum_i \mu_i = 1$). -/
theorem isAnisotropicCC_smul_mass_pos_iff {c : ℝ} (hc : 0 < c) {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC (c • μ) a b (c ^ ((1 : ℝ) / 3) • p) ↔ IsAnisotropicCC μ a b p := by
  have hr : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  rw [isAnisotropicCC_smul_pos_iff hr, isAnisotropicCC_smul_mass_iff hc.ne',
    rpow_one_third_cube hc.le, inv_mul_cancel_left₀ hc.ne', inv_mul_cancel_left₀ hc.ne']

/-- **Parameter-position scaling invariance** of `IsAnisotropicCC`: multiplying $(a, b)$
by $s > 0$ and scaling positions by $s^{-1/3}$ preserves the system at fixed masses (enabling
normalization to $|a| = 1$ or $|b| = 1$). -/
theorem isAnisotropicCC_mul_param_iff {s : ℝ} (hs : 0 < s) {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC μ (s * a) (s * b) (s ^ (-(1 : ℝ) / 3) • p) ↔ IsAnisotropicCC μ a b p := by
  have hr : 0 < s ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hs _
  have hcube : (s ^ (-(1 : ℝ) / 3)) ^ 3 = s⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
    exact Real.rpow_neg_one s
  rw [isAnisotropicCC_smul_pos_iff hr, hcube, inv_mul_cancel_left₀ hs.ne',
    inv_mul_cancel_left₀ hs.ne']

/-- Permutation invariance of `anisotropicPotential`. -/
@[simp, grind =]
theorem anisotropicPotential_comp_equiv (σ : Fin k ≃ Fin k) (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicPotential (μ ∘ σ) a b (p ∘ σ) = anisotropicPotential μ a b p := by
  rw [anisotropicPotential_def, anisotropicPotential_def, newtonianPotential_comp_equiv]
  congr 1
  simpa [Function.comp_apply] using
    Equiv.sum_comp σ fun i ↦ (μ i / 2) * (a * (p i 0) ^ 2 + b * (p i 1) ^ 2)

/-- Permutation equivariance of `anisotropicResidual`. -/
@[simp, grind =]
theorem anisotropicResidual_comp_equiv (σ : Fin k ≃ Fin k) (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anisotropicResidual (μ ∘ σ) a b (p ∘ σ) = anisotropicResidual μ a b p ∘ σ := by
  ext i c
  simp [anisotropicResidual_apply, gravForce_comp_equiv]

/-- Permutation invariance of `IsAnisotropicCC`. -/
@[grind =]
theorem isAnisotropicCC_comp_equiv_iff (σ : Fin k ≃ Fin k) {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsAnisotropicCC (μ ∘ σ) a b (p ∘ σ) ↔ IsAnisotropicCC μ a b p := by
  rw [isAnisotropicCC_iff_anisotropicResidual_eq_zero,
    isAnisotropicCC_iff_anisotropicResidual_eq_zero, isCollisionFree_comp_equiv_iff,
    anisotropicResidual_comp_equiv]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ funext fun i ↦ by simpa [Function.comp_apply] using congr_fun h (σ.symm i),
    fun h ↦ funext fun i ↦ by simp [Function.comp_apply, h]⟩

end AnisotropicDefs

/-! ### Center-of-mass component laws and translation invariance -/

section CenterOfMassAnisotropic

variable {k : ℕ}

/-- Sum of anisotropic residuals equals $(a \sum_i \mu_i x_i, b \sum_i \mu_i y_i)$ by cancellation
of mutual Newtonian forces. -/
theorem sum_anisotropicResidual (μ : Fin k → ℝ) (a b : ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin k, anisotropicResidual μ a b p i =
      planarVec (a * ∑ i : Fin k, μ i * p i 0) (b * ∑ i : Fin k, μ i * p i 1) := by
  simp only [anisotropicResidual_apply, Finset.sum_sub_distrib, sum_gravForce_eq_zero, sub_zero]
  ext c
  change (WithLp.ofLp (∑ i : Fin k, planarVec (μ i * a * p i 0) (μ i * b * p i 1))) c = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  fin_cases c
  · simp only [Fin.zero_eta, planarVec_apply_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [Fin.mk_one, planarVec_apply_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Summing the first-coordinate equations of `IsAnisotropicCC` gives
$a \sum_{i=1}^k \mu_i x_i = 0$. -/
theorem mul_sum_x_eq_zero_of_isAnisotropicCC {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    a * ∑ i : Fin k, μ i * p i 0 = 0 := by
  have hR := (isAnisotropicCC_iff_anisotropicResidual_eq_zero.mp hp).2
  have hsum := sum_anisotropicResidual μ a b p
  rw [hR] at hsum
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
  simpa using (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum).symm

/-- Summing the second-coordinate equations of `IsAnisotropicCC` gives
$b \sum_{i=1}^k \mu_i y_i = 0$. -/
theorem mul_sum_y_eq_zero_of_isAnisotropicCC {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    b * ∑ i : Fin k, μ i * p i 1 = 0 := by
  have hR := (isAnisotropicCC_iff_anisotropicResidual_eq_zero.mp hp).2
  have hsum := sum_anisotropicResidual μ a b p
  rw [hR] at hsum
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
  simpa using (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum).symm

/-- When $a \ne 0$, every anisotropic central configuration has $\sum_i \mu_i x_i = 0$. -/
theorem sum_x_eq_zero_of_isAnisotropicCC {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) (ha : a ≠ 0) :
    ∑ i : Fin k, μ i * p i 0 = 0 :=
  (mul_eq_zero.mp (mul_sum_x_eq_zero_of_isAnisotropicCC hp)).resolve_left ha

/-- When $b \ne 0$, every anisotropic central configuration has $\sum_i \mu_i y_i = 0$. -/
theorem sum_y_eq_zero_of_isAnisotropicCC {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) (hb : b ≠ 0) :
    ∑ i : Fin k, μ i * p i 1 = 0 :=
  (mul_eq_zero.mp (mul_sum_y_eq_zero_of_isAnisotropicCC hp)).resolve_left hb

/-- When $a \ne 0$ and $b \ne 0$, the total mass moment $\sum_i \mu_i p_i$ vanishes. -/
theorem sum_smul_eq_zero_of_isAnisotropicCC {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ∑ i : Fin k, μ i • p i = 0 := by
  ext c
  change (WithLp.ofLp (∑ i : Fin k, μ i • p i)) c = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  fin_cases c
  · simpa using sum_x_eq_zero_of_isAnisotropicCC hp ha
  · simpa using sum_y_eq_zero_of_isAnisotropicCC hp hb

/-- **Vanishing barycenter for nondegenerate anisotropy** ($a \ne 0$ and $b \ne 0$): every solution
of `IsAnisotropicCC μ a b p` has center of mass at the origin (`barycenter μ p = 0`). -/
theorem barycenter_eq_zero_of_isAnisotropicCC {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    barycenter μ p = 0 := by
  rw [barycenter_def, sum_smul_eq_zero_of_isAnisotropicCC hp ha hb, smul_zero]

/-- At $a = 0$, `IsAnisotropicCC` is invariant under arbitrary uniform horizontal
translations $p_i \mapsto p_i + (c, 0)$. -/
theorem isAnisotropicCC_zero_left_add_x_iff {μ : Fin k → ℝ} {b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (c : ℝ) :
    IsAnisotropicCC μ 0 b (fun i ↦ p i + planarVec c 0) ↔ IsAnisotropicCC μ 0 b p := by
  rw [isAnisotropicCC_iff_anisotropicResidual_eq_zero,
    isAnisotropicCC_iff_anisotropicResidual_eq_zero,
    isCollisionFree_add_const_iff (planarVec c 0)]
  refine and_congr_right fun _ ↦ ?_
  have hR : anisotropicResidual μ 0 b (fun i ↦ p i + planarVec c 0) =
      anisotropicResidual μ 0 b p := by
    ext i d
    rw [anisotropicResidual_apply, anisotropicResidual_apply, gravForce_add_const]
    fin_cases d <;> simp
  rw [hR]

/-- At $b = 0$, `IsAnisotropicCC` is invariant under arbitrary uniform vertical
translations $p_i \mapsto p_i + (0, c)$. -/
theorem isAnisotropicCC_zero_right_add_y_iff {μ : Fin k → ℝ} {a : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (c : ℝ) :
    IsAnisotropicCC μ a 0 (fun i ↦ p i + planarVec 0 c) ↔ IsAnisotropicCC μ a 0 p := by
  rw [← isAnisotropicCC_planarSwap_iff (a := a) (b := 0),
    ← isAnisotropicCC_planarSwap_iff (a := a) (b := 0) (p := p)]
  have hswap : (fun i ↦ planarSwap (p i + planarVec 0 c)) =
      fun i ↦ planarSwap (p i) + planarVec c 0 := by
    ext i d; fin_cases d <;> simp
  rw [hswap, isAnisotropicCC_zero_left_add_x_iff]

end CenterOfMassAnisotropic

/-! ### Moment-of-inertia and virial identities -/

section MomentIdentities

variable {k : ℕ}

private lemma sum_filter_lt_symm (F : Fin k → Fin k → ℝ) (hdiag : ∀ i, F i i = 0)
    (hsym : ∀ i j, F j i = F i j) :
    2 * (∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2), F ij.1 ij.2) =
      ∑ i : Fin k, ∑ j : Fin k, F i j := by
  rw [Finset.mul_sum]
  have htwo : ∀ ij : Fin k × Fin k, 2 * F ij.1 ij.2 = F ij.1 ij.2 + F ij.2 ij.1 :=
    fun ij ↦ by rw [hsym ij.2 ij.1, two_mul]
  rw [Finset.sum_congr rfl fun ij _ ↦ htwo ij, Finset.sum_add_distrib, Finset.sum_filter,
    Finset.sum_filter]
  have hswap : (∑ ij : Fin k × Fin k, if ij.1 < ij.2 then F ij.2 ij.1 else 0) =
      ∑ ij : Fin k × Fin k, if ij.2 < ij.1 then F ij.1 ij.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin k) (Fin k)) _ _ fun _ ↦ rfl
  rw [hswap, ← Finset.sum_add_distrib]
  have htrich : (∑ ij : Fin k × Fin k,
      ((if ij.1 < ij.2 then F ij.1 ij.2 else 0) + if ij.2 < ij.1 then F ij.1 ij.2 else 0)) =
      ∑ ij : Fin k × Fin k, F ij.1 ij.2 := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rcases lt_trichotomy ij.1 ij.2 with hlt | heq | hgt
    · simp [hlt, lt_asymm hlt]
    · simp [heq, hdiag]
    · simp [hgt, lt_asymm hgt]
  rw [htrich, Fintype.sum_prod_type]

private lemma pairwise_coord_sq_identity (μ : Fin k → ℝ) (x : Fin k → ℝ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
        μ ij.1 * μ ij.2 * (x ij.1 - x ij.2) ^ 2) =
      totalMass μ * (∑ i : Fin k, μ i * (x i) ^ 2) - (∑ i : Fin k, μ i * x i) ^ 2 := by
  have h2 := sum_filter_lt_symm (fun i j ↦ μ i * μ j * (x i - x j) ^ 2)
    (fun i ↦ by simp) (fun i j ↦ by ring)
  have hexpand : (∑ i : Fin k, ∑ j : Fin k, μ i * μ j * (x i - x j) ^ 2) =
      2 * (totalMass μ * (∑ i : Fin k, μ i * (x i) ^ 2) - (∑ i : Fin k, μ i * x i) ^ 2) := by
    have hsplit : (∑ i : Fin k, ∑ j : Fin k, μ i * μ j * (x i - x j) ^ 2) =
        (∑ i : Fin k, ∑ j : Fin k, μ j * (μ i * (x i) ^ 2)) -
          2 * (∑ i : Fin k, ∑ j : Fin k, (μ i * x i) * (μ j * x j)) +
          ∑ i : Fin k, ∑ j : Fin k, μ i * (μ j * (x j) ^ 2) := by
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hs1 : (∑ i : Fin k, ∑ j : Fin k, μ j * (μ i * (x i) ^ 2)) =
        totalMass μ * ∑ i : Fin k, μ i * (x i) ^ 2 := by
      rw [totalMass_def, Finset.sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    have hs2 : (∑ i : Fin k, ∑ j : Fin k, (μ i * x i) * (μ j * x j)) =
        (∑ i : Fin k, μ i * x i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have hs3 : (∑ i : Fin k, ∑ j : Fin k, μ i * (μ j * (x j) ^ 2)) =
        totalMass μ * ∑ j : Fin k, μ j * (x j) ^ 2 := by
      rw [totalMass_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsplit, hs1, hs2, hs3]
    ring
  linarith

/-- **Pairwise first-moment-of-inertia identity**: when $\sum_i \mu_i = 1$, every solution of
`IsAnisotropicCC μ a b p` satisfies
$a \sum_i \mu_i x_i^2 = a \sum_{i < j} \mu_i \mu_j (x_i - x_j)^2$. -/
theorem anisotropic_moment_x_eq_pairwise {μ : Fin k → ℝ} (hM : totalMass μ = 1) {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    a * (∑ i : Fin k, μ i * (p i 0) ^ 2) =
      a * ∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
        μ ij.1 * μ ij.2 * (p ij.1 0 - p ij.2 0) ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [pairwise_coord_sq_identity μ (fun i ↦ p i 0), hM, one_mul,
      sum_x_eq_zero_of_isAnisotropicCC hp ha]
    ring

/-- **Gravitational first-moment-of-inertia identity**: every solution of
`IsAnisotropicCC μ a b p` satisfies
$a \sum_i \mu_i x_i^2 = \sum_{i < j} \mu_i \mu_j (x_i - x_j)^2 / \|p_i - p_j\|^3$. -/
theorem anisotropic_moment_x_eq_force {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    a * (∑ i : Fin k, μ i * (p i 0) ^ 2) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
        μ ij.1 * μ ij.2 * (p ij.1 0 - p ij.2 0) ^ 2 / ‖p ij.1 - p ij.2‖ ^ 3 := by
  have hlhs : a * (∑ i : Fin k, μ i * (p i 0) ^ 2) =
      ∑ i : Fin k, ∑ j : Fin k,
        μ i * μ j * (p i 0 - p j 0) * p i 0 / ‖p i - p j‖ ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi : a * (μ i * (p i 0) ^ 2) = (μ i * a * p i 0) * p i 0 := by ring
    rw [hxi, hp.eq_x i, Finset.sum_mul,
      ← Finset.add_sum_erase _ (fun j ↦ μ i * μ j * (p i 0 - p j 0) * p i 0 / ‖p i - p j‖ ^ 3)
        (Finset.mem_univ i)]
    simp only [sub_self, mul_zero, zero_mul, zero_div, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 := sum_filter_lt_symm
    (fun i j ↦ μ i * μ j * (p i 0 - p j 0) ^ 2 / ‖p i - p j‖ ^ 3)
    (fun i ↦ by simp)
    (fun i j ↦ by rw [norm_sub_rev (p j) (p i)]; ring)
  have hdouble : (∑ i : Fin k, ∑ j : Fin k,
        μ i * μ j * (p i 0 - p j 0) ^ 2 / ‖p i - p j‖ ^ 3) =
      2 * ∑ i : Fin k, ∑ j : Fin k,
        μ i * μ j * (p i 0 - p j 0) * p i 0 / ‖p i - p j‖ ^ 3 := by
    have hsplit : (∑ i : Fin k, ∑ j : Fin k,
          μ i * μ j * (p i 0 - p j 0) ^ 2 / ‖p i - p j‖ ^ 3) =
        (∑ i : Fin k, ∑ j : Fin k,
          μ i * μ j * (p i 0 - p j 0) * p i 0 / ‖p i - p j‖ ^ 3) +
        ∑ i : Fin k, ∑ j : Fin k,
          -(μ i * μ j * (p i 0 - p j 0) * p j 0 / ‖p i - p j‖ ^ 3) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hcomm : (∑ i : Fin k, ∑ j : Fin k,
          -(μ i * μ j * (p i 0 - p j 0) * p j 0 / ‖p i - p j‖ ^ 3)) =
        ∑ j : Fin k, ∑ i : Fin k,
          μ j * μ i * (p j 0 - p i 0) * p j 0 / ‖p j - p i‖ ^ 3 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_sub_rev (p i) (p j)]
      ring
    rw [hsplit, hcomm, two_mul]
  linarith

/-- Pairwise-to-force identity for $x$-coordinates under $\sum_i \mu_i = 1$:
$a \sum_{i < j} \mu_i \mu_j (x_i - x_j)^2 =
  \sum_{i < j} \mu_i \mu_j (x_i - x_j)^2 / \|p_i - p_j\|^3$. -/
theorem anisotropic_pairwise_x_eq_force {μ : Fin k → ℝ} (hM : totalMass μ = 1) {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    a * (∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
        μ ij.1 * μ ij.2 * (p ij.1 0 - p ij.2 0) ^ 2) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
        μ ij.1 * μ ij.2 * (p ij.1 0 - p ij.2 0) ^ 2 / ‖p ij.1 - p ij.2‖ ^ 3 := by
  rw [← anisotropic_moment_x_eq_pairwise hM hp, anisotropic_moment_x_eq_force hp]

/-- **Pairwise second-moment-of-inertia identity**: when $\sum_i \mu_i = 1$, every solution of
`IsAnisotropicCC μ a b p` satisfies
$b \sum_i \mu_i y_i^2 = b \sum_{i < j} \mu_i \mu_j (y_i - y_j)^2$. -/
theorem anisotropic_moment_y_eq_pairwise {μ : Fin k → ℝ} (hM : totalMass μ = 1) {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    b * (∑ i : Fin k, μ i * (p i 1) ^ 2) =
      b * ∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
        μ ij.1 * μ ij.2 * (p ij.1 1 - p ij.2 1) ^ 2 := by
  simpa using anisotropic_moment_x_eq_pairwise hM (isAnisotropicCC_planarSwap_iff.mpr hp)

/-- **Gravitational second-moment-of-inertia identity**: every solution of
`IsAnisotropicCC μ a b p` satisfies
$b \sum_i \mu_i y_i^2 = \sum_{i < j} \mu_i \mu_j (y_i - y_j)^2 / \|p_i - p_j\|^3$. -/
theorem anisotropic_moment_y_eq_force {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    b * (∑ i : Fin k, μ i * (p i 1) ^ 2) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
        μ ij.1 * μ ij.2 * (p ij.1 1 - p ij.2 1) ^ 2 / ‖p ij.1 - p ij.2‖ ^ 3 := by
  have h := anisotropic_moment_x_eq_force (isAnisotropicCC_planarSwap_iff.mpr hp)
  have hnorm : ∀ ij : Fin k × Fin k,
      ‖planarSwap (p ij.1) - planarSwap (p ij.2)‖ = ‖p ij.1 - p ij.2‖ := fun ij ↦ by
    rw [← map_sub, planarSwap.norm_map]
  simpa [hnorm] using h

/-- Pairwise-to-force identity for $y$-coordinates under $\sum_i \mu_i = 1$:
$b \sum_{i < j} \mu_i \mu_j (y_i - y_j)^2 =
  \sum_{i < j} \mu_i \mu_j (y_i - y_j)^2 / \|p_i - p_j\|^3$. -/
theorem anisotropic_pairwise_y_eq_force {μ : Fin k → ℝ} (hM : totalMass μ = 1) {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    b * (∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
        μ ij.1 * μ ij.2 * (p ij.1 1 - p ij.2 1) ^ 2) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
        μ ij.1 * μ ij.2 * (p ij.1 1 - p ij.2 1) ^ 2 / ‖p ij.1 - p ij.2‖ ^ 3 := by
  rw [← anisotropic_moment_y_eq_pairwise hM hp, anisotropic_moment_y_eq_force hp]

/-- **Anisotropic virial (Euler homogeneity) identity**: every solution of
`IsAnisotropicCC μ a b p` satisfies
$a \sum_i \mu_i x_i^2 + b \sum_i \mu_i y_i^2 = \sum_{i < j} \mu_i \mu_j / \|p_i - p_j\|$. -/
theorem anisotropic_virial_identity {μ : Fin k → ℝ} {a b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    a * (∑ i : Fin k, μ i * (p i 0) ^ 2) + b * (∑ i : Fin k, μ i * (p i 1) ^ 2) =
      newtonianPotential μ p := by
  rw [anisotropic_moment_x_eq_force hp, anisotropic_moment_y_eq_force hp, ← Finset.sum_add_distrib,
    newtonianPotential_def]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
  have hr : ‖p ij.1 - p ij.2‖ ≠ 0 := hp.isCollisionFree.norm_sub_ne_zero (ne_of_lt hij)
  have hsq : (p ij.1 0 - p ij.2 0) ^ 2 + (p ij.1 1 - p ij.2 1) ^ 2 = ‖p ij.1 - p ij.2‖ ^ 2 := by
    rw [norm_sq_planarVec_eq_add_sq]; rfl
  calc μ ij.1 * μ ij.2 * (p ij.1 0 - p ij.2 0) ^ 2 / ‖p ij.1 - p ij.2‖ ^ 3 +
        μ ij.1 * μ ij.2 * (p ij.1 1 - p ij.2 1) ^ 2 / ‖p ij.1 - p ij.2‖ ^ 3
      = μ ij.1 * μ ij.2 * ((p ij.1 0 - p ij.2 0) ^ 2 + (p ij.1 1 - p ij.2 1) ^ 2) /
          ‖p ij.1 - p ij.2‖ ^ 3 := by ring
    _ = μ ij.1 * μ ij.2 * ‖p ij.1 - p ij.2‖ ^ 2 / ‖p ij.1 - p ij.2‖ ^ 3 := by rw [hsq]
    _ = μ ij.1 * μ ij.2 / ‖p ij.1 - p ij.2‖ := by field_simp [hr]

/-- **Non-existence for $a \le 0$ and $b \le 0$**: for $k \ge 2$ bodies with positive masses, if
$a \le 0$ and $b \le 0$, there are no anisotropic central configurations. -/
theorem not_exists_isAnisotropicCC_of_nonpos (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    ¬ ∃ p : Fin k → EuclideanSpace ℝ (Fin 2), IsAnisotropicCC μ a b p := by
  rintro ⟨p, hp⟩
  have hvir := anisotropic_virial_identity hp
  have hx_nn : 0 ≤ ∑ i : Fin k, μ i * (p i 0) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i).le (sq_nonneg _)
  have hy_nn : 0 ≤ ∑ i : Fin k, μ i * (p i 1) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i).le (sq_nonneg _)
  have hlhs : a * (∑ i : Fin k, μ i * (p i 0) ^ 2) + b * (∑ i : Fin k, μ i * (p i 1) ^ 2) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hx_nn) (mul_nonpos_of_nonpos_of_nonneg hb hy_nn)
  linarith [newtonianPotential_pos hμ hk hp.isCollisionFree]

end MomentIdentities

/-! ### Explicit $a = 0, b = 1$ horizontal-translation family counterexample -/

section ZeroOneCounterexample

/-- Embedding a 1D configuration $y : \mathrm{Fin}\, k \to \mathbb{R}$ onto the $y$-axis gives an
anisotropic central configuration (for positive masses and $b > 0$, regardless of $a$) if and only
if $y$ is a centered collinear central configuration with multiplier $b$. -/
theorem isAnisotropicCC_yAxisEmbed_iff {k : ℕ} {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) (a : ℝ) {b : ℝ}
    (hb : 0 < b) {y : Fin k → ℝ} :
    IsAnisotropicCC μ a b (yAxisEmbed ∘ y) ↔
      barycenter μ y = 0 ∧ IsCentralConfigWith μ y b := by
  rw [isAnisotropicCC_iff_anisotropicResidual_eq_zero,
    isCollisionFree_comp_linearIsometry_iff yAxisEmbed]
  have hres : anisotropicResidual μ a b (yAxisEmbed ∘ y) = 0 ↔
      ∀ i : Fin k, newtonianGrad μ y i + b • y i = 0 := by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [anisotropicResidual_apply, gravForce_comp_linearIsometry yAxisEmbed μ y i,
      gravForce_eq_neg_smul_newtonianGrad, map_neg, map_smul, sub_neg_eq_add]
    simp only [Function.comp_apply, yAxisEmbed_apply, planarVec_smul, planarVec_add, mul_zero,
      Pi.zero_apply, ← planarVec_zero, planarVec_ext_iff, planarVec_apply_zero,
      planarVec_apply_one, add_zero, smul_eq_mul]
    have hlin : μ i * b * y i + μ i * newtonianGrad μ y i =
        μ i * (newtonianGrad μ y i + b * y i) := by ring
    rw [true_and, hlin, mul_eq_zero]
    exact or_iff_right (hμ i).ne'
  rw [hres]
  constructor
  · rintro ⟨hcf, heq⟩
    have hsum : ∑ i : Fin k, μ i • (newtonianGrad μ y i + b • y i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [heq i, smul_zero]
    simp only [smul_add, Finset.sum_add_distrib, sum_smul_newtonianGrad, zero_add] at hsum
    have hsum_y : ∑ i : Fin k, μ i • y i = 0 := by
      have hb_pull : (∑ i : Fin k, μ i • b • y i) = b • ∑ i : Fin k, μ i • y i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
      rw [hb_pull] at hsum
      exact (smul_eq_zero.mp hsum).resolve_left hb.ne'
    have hbary : barycenter μ y = 0 := by rw [barycenter_def, hsum_y, smul_zero]
    refine ⟨hbary, isCentralConfigWith_iff.mpr ⟨hcf, fun i ↦ ?_⟩⟩
    rw [hbary, sub_zero]
    exact heq i
  · rintro ⟨hbary, hcc⟩
    rw [isCentralConfigWith_iff] at hcc
    refine ⟨hcc.1, fun i ↦ ?_⟩
    simpa [hbary] using hcc.2 i

/-- Embedding a 1D configuration $x : \mathrm{Fin}\, k \to \mathbb{R}$ onto the $x$-axis gives an
anisotropic central configuration (for positive masses and $a > 0$, regardless of $b$) if and only
if $x$ is a centered collinear central configuration with multiplier $a$. -/
theorem isAnisotropicCC_xAxisEmbed_iff {k : ℕ} {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a : ℝ}
    (ha : 0 < a) (b : ℝ) {x : Fin k → ℝ} :
    IsAnisotropicCC μ a b (xAxisEmbed ∘ x) ↔
      barycenter μ x = 0 ∧ IsCentralConfigWith μ x a := by
  rw [← isAnisotropicCC_planarSwap_iff (a := a) (b := b)]
  have hcomp : (fun i ↦ planarSwap ((xAxisEmbed ∘ x) i)) = yAxisEmbed ∘ x := by
    ext i c; fin_cases c <;> simp
  rw [hcomp, isAnisotropicCC_yAxisEmbed_iff hμ b ha]

/-- Equal-mass three-body Euler configuration along the vertical line $x = c$:
$p_0 = (c, -(5/12)^{1/3})$, $p_1 = (c, 0)$, $p_2 = (c, (5/12)^{1/3})$. -/
noncomputable def verticalTranslatedTriple (c : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![planarVec c (-(5 / 12 : ℝ) ^ ((1 : ℝ) / 3)), planarVec c 0,
    planarVec c ((5 / 12 : ℝ) ^ ((1 : ℝ) / 3))]

lemma verticalTranslatedTriple_def (c : ℝ) :
    verticalTranslatedTriple c =
      ![planarVec c (-(5 / 12 : ℝ) ^ ((1 : ℝ) / 3)), planarVec c 0,
        planarVec c ((5 / 12 : ℝ) ^ ((1 : ℝ) / 3))] := by rfl

@[simp, grind =]
lemma verticalTranslatedTriple_zero (c : ℝ) :
    verticalTranslatedTriple c 0 = planarVec c (-(5 / 12 : ℝ) ^ ((1 : ℝ) / 3)) := by rfl

@[simp, grind =]
lemma verticalTranslatedTriple_one (c : ℝ) :
    verticalTranslatedTriple c 1 = planarVec c 0 := by rfl

@[simp, grind =]
lemma verticalTranslatedTriple_two (c : ℝ) :
    verticalTranslatedTriple c 2 = planarVec c ((5 / 12 : ℝ) ^ ((1 : ℝ) / 3)) := by rfl

private lemma isAnisotropicCC_verticalTranslatedTriple_zero :
    IsAnisotropicCC (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 0 1 (verticalTranslatedTriple 0) := by
  let d : ℝ := (5 / 12 : ℝ) ^ ((1 : ℝ) / 3)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos (by positivity) _
  have hd_cube : d ^ 3 = 5 / 12 := by
    dsimp only [d]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1 : (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) = (1 / 3 : ℝ) • (fun _ : Fin 3 ↦ (1 : ℝ)) := by
    ext i; simp
  have hv1 : ‖(1 : ℝ)‖ = 1 := by simp
  have heuler := isCentralConfigWith_triple_neg_zero_self hv1
  have hm_cc : IsCentralConfigWith (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ![(-1 : ℝ), 0, 1]
      ((1 / 3 : ℝ) * (5 / 4 : ℝ)) := by
    rw [h1, isCentralConfigWith_smul_mass_iff (by norm_num : (1 / 3 : ℝ) ≠ 0),
      inv_mul_cancel_left₀ (by norm_num)]
    exact heuler
  have hd_cc : IsCentralConfigWith (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ![-d, 0, d] 1 := by
    have hsmul : d • ![(-1 : ℝ), 0, 1] = ![-d, 0, d] := by
      ext i; fin_cases i <;> simp
    rw [← hsmul, isCentralConfigWith_smul_iff hd_pos, hd_cube]
    convert hm_cc using 1
    norm_num
  have hbary : barycenter (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ![-d, 0, d] = 0 := by
    rw [barycenter_def, Fin.sum_univ_three]
    simp
  have hy_eq : verticalTranslatedTriple 0 = yAxisEmbed ∘ ![-d, 0, d] := by
    ext i c
    fin_cases i <;> fin_cases c <;> simp [d]
  rw [hy_eq]
  exact (isAnisotropicCC_yAxisEmbed_iff (fun _ ↦ by norm_num) 0 zero_lt_one).mpr ⟨hbary, hd_cc⟩

/-- For every horizontal shift $c \in \mathbb{R}$, `verticalTranslatedTriple c` solves
`IsAnisotropicCC (fun _ : Fin 3 ↦ 1 / 3) 0 1` (with unit total positive mass). -/
theorem isAnisotropicCC_verticalTranslatedTriple (c : ℝ) :
    IsAnisotropicCC (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 0 1 (verticalTranslatedTriple c) := by
  have hshift : verticalTranslatedTriple c =
      fun i ↦ verticalTranslatedTriple 0 i + planarVec c 0 := by
    ext i d
    fin_cases i <;> fin_cases d <;> simp
  rw [hshift]
  exact (isAnisotropicCC_zero_left_add_x_iff c).mpr isAnisotropicCC_verticalTranslatedTriple_zero

/-- The shifted solution `verticalTranslatedTriple 1` has nonzero barycenter $(1, 0) \ne 0$,
demonstrating that $c = \sum_i \mu_i p_i = 0$ fails at the boundary $a = 0$. -/
theorem barycenter_verticalTranslatedTriple_ne_zero :
    barycenter (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (verticalTranslatedTriple 1) ≠ 0 := by
  intro h0
  have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  rw [barycenter_def, totalMass_def, Fin.sum_univ_three, Fin.sum_univ_three] at h00
  change ((1 / 3 + 1 / 3 + 1 / 3 : ℝ)⁻¹ *
      (1 / 3 * (verticalTranslatedTriple 1 0 0) +
       1 / 3 * (verticalTranslatedTriple 1 1 0) +
       1 / 3 * (verticalTranslatedTriple 1 2 0))) = 0 at h00
  simp only [verticalTranslatedTriple_zero, verticalTranslatedTriple_one,
    verticalTranslatedTriple_two, planarVec_apply_zero] at h00
  norm_num at h00

/-- Not every solution at $a = 0, b = 1$ lies on the $y$-axis (`verticalTranslatedTriple 1` has
$x_i = 1 \ne 0$). -/
theorem not_forall_x_eq_zero_verticalTranslatedTriple :
    ¬ ∀ i : Fin 3, verticalTranslatedTriple 1 i 0 = 0 := by
  intro h
  have h0 := h 0
  simp at h0

/-- At $a = 0, b = 1$, there are infinitely many solutions to `IsAnisotropicCC` (a one-parameter
horizontal-translation continuum rather than $3! = 6$ isolated configurations). -/
theorem infinite_isAnisotropicCC_zero_one :
    Set.Infinite
      { p : Fin 3 → EuclideanSpace ℝ (Fin 2) |
        IsAnisotropicCC (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 0 1 p } := by
  refine Set.infinite_of_injective_forall_mem (f := verticalTranslatedTriple) ?_
    isAnisotropicCC_verticalTranslatedTriple
  intro c₁ c₂ h
  have h0 := congr_arg (fun p : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ p 0 0) h
  simpa using h0

end ZeroOneCounterexample

end Papers.arxiv_2109_09110

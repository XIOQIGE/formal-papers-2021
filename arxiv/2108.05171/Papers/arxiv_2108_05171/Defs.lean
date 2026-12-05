module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cintia T. Willemyns, Claude Semay, "Some
   specific solutions to the translation-invariant $N$-body harmonic oscillator Hamiltonian",
   arXiv:2108.05171 (v1), https://arxiv.org/abs/2108.05171, DOI:
   https://doi.org/10.1088/2399-6528/ac314e. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IsotropicHarmonicOscillator
public import PaperLib.Dynamics.NBody.SequentialJacobi
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Translation-Invariant $N$-Body Harmonic Oscillator Hamiltonians and Decoupling

Core definitions and general orthogonal decoupling for the translation-invariant $N$-body
harmonic oscillator Hamiltonian in $D$ spatial dimensions with one-body and two-body harmonic
interactions (Eqs. (1)-(4) in `main.tex`, arXiv:2108.05171v1), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `nBodyHarmonicPotential`, `nBodyHarmonicClassicalH`, `nBodyHarmonicOp`: one-body and two-body
  harmonic potential, classical translation-invariant Hamiltonian, and relative quantum
  Schrödinger operator.
* `matF`, `matG`, `matJ`, `isHermitian_matF`, `isHermitian_matG`, `isHermitian_matJ`: $(N - 1)
  \times (N - 1)$ Jacobi interaction matrices and their symmetry.
* `nBodyHarmonicPotential_eq_quadForm`, `modeRotateEquiv`, `nBodyHarmonicClassicalH_decoupled`,
  `nBodyHarmonicOp_comp_modeRotate`, `exists_nBodyHarmonicEigenfun`: quadratic-form
  rewriting, orthogonal mode rotation, classical/quantum decoupling, and exact eigensolutions.
* `isHermitian_diagonal_eigenvalues_multiset`, `isHermitian_diagonal_spectrum`,
  `isHermitian_diagonal_const_eigenvalues`, `exists_nBodyHarmonicEigenfun_of_diagonal`:
  diagonal matrix spectrum and direct diagonal eigenfunctions.
-/

public section

namespace Papers.arxiv_2108_05171

open Filter InnerProductSpace Laplacian MeasureTheory
open scoped InnerProductSpace Laplacian Matrix

/-! ### 1. Translation-Invariant $N$-Body Harmonic Oscillator Hamiltonians -/

/-- Translation-invariant $N$-body harmonic oscillator potential in $D$ dimensions with one-body
couplings `k : Fin N → ℝ` relative to the barycenter and two-body couplings
`g : Fin N → Fin N → ℝ` over ordered pairs `i < j`. -/
noncomputable def nBodyHarmonicPotential {N D : ℕ} (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (m : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin N, k i * ‖r i - Dynamics.barycenter m r‖ ^ 2 +
    ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, g i j * ‖r i - r j‖ ^ 2

/-- Defining equation for `nBodyHarmonicPotential`. -/
theorem nBodyHarmonicPotential_def {N D : ℕ} (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (m : Fin N → ℝ) :
    nBodyHarmonicPotential (D := D) k g m = fun r ↦
      ∑ i : Fin N, k i * ‖r i - Dynamics.barycenter m r‖ ^ 2 +
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, g i j * ‖r i - r j‖ ^ 2 :=
  funext fun r ↦ nBodyHarmonicPotential.eq_1 k g m r

/-- Evaluation formula for `nBodyHarmonicPotential`. -/
@[simp, grind =]
theorem nBodyHarmonicPotential_apply {N D : ℕ} (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (m : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicPotential k g m r =
      ∑ i : Fin N, k i * ‖r i - Dynamics.barycenter m r‖ ^ 2 +
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, g i j * ‖r i - r j‖ ^ 2 :=
  nBodyHarmonicPotential.eq_1 k g m r

/-- Translation invariance of `nBodyHarmonicPotential` when total mass is nonzero. -/
theorem nBodyHarmonicPotential_add_const {N D : ℕ} (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0) (r : Fin N → EuclideanSpace ℝ (Fin D))
    (c : EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicPotential k g m (fun i ↦ r i + c) = nBodyHarmonicPotential k g m r := by
  simp only [nBodyHarmonicPotential_apply, Dynamics.barycenter_add_const hm,
    add_sub_add_right_eq_sub]

/-- Mass-scale invariance of `nBodyHarmonicPotential` under nonzero rescaling of masses. -/
theorem nBodyHarmonicPotential_smul_mass {N D : ℕ} (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    {c : ℝ} (hc : c ≠ 0) (m : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicPotential k g (c • m) r = nBodyHarmonicPotential k g m r := by
  simp only [nBodyHarmonicPotential_apply, Dynamics.barycenter_smul_mass hc]

/-- Classical translation-invariant $N$-body harmonic oscillator Hamiltonian in $D$ dimensions,
with center-of-mass kinetic energy subtracted. -/
noncomputable def nBodyHarmonicClassicalH {N D : ℕ} (m k : Fin N → ℝ)
    (g : Fin N → Fin N → ℝ) (r p : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ i : Fin N, ‖p i‖ ^ 2 / (2 * m i) -
      ‖∑ i : Fin N, p i‖ ^ 2 / (2 * Dynamics.totalMass m)) +
    nBodyHarmonicPotential k g m r

/-- Defining equation for `nBodyHarmonicClassicalH`. -/
theorem nBodyHarmonicClassicalH_def {N D : ℕ} (m k : Fin N → ℝ) (g : Fin N → Fin N → ℝ) :
    nBodyHarmonicClassicalH (D := D) m k g = fun r p ↦
      (∑ i : Fin N, ‖p i‖ ^ 2 / (2 * m i) -
          ‖∑ i : Fin N, p i‖ ^ 2 / (2 * Dynamics.totalMass m)) +
        nBodyHarmonicPotential k g m r :=
  funext fun r ↦ funext fun p ↦ nBodyHarmonicClassicalH.eq_1 m k g r p

/-- Evaluation formula for `nBodyHarmonicClassicalH`. -/
@[simp, grind =]
theorem nBodyHarmonicClassicalH_apply {N D : ℕ} (m k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (r p : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicClassicalH m k g r p =
      (∑ i : Fin N, ‖p i‖ ^ 2 / (2 * m i) -
          ‖∑ i : Fin N, p i‖ ^ 2 / (2 * Dynamics.totalMass m)) +
        nBodyHarmonicPotential k g m r :=
  nBodyHarmonicClassicalH.eq_1 m k g r p

/-- Relative quantum Schrödinger operator for the translation-invariant $N$-body harmonic
oscillator in $D$ dimensions. -/
noncomputable def nBodyHarmonicOp {N D : ℕ} (m k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  Dynamics.nBodyRelKineticOp m Φ r + nBodyHarmonicPotential k g m r * Φ r

/-- Defining equation for `nBodyHarmonicOp`. -/
theorem nBodyHarmonicOp_def {N D : ℕ} (m k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ) :
    nBodyHarmonicOp m k g Φ = fun r ↦
      Dynamics.nBodyRelKineticOp m Φ r + nBodyHarmonicPotential k g m r * Φ r :=
  funext fun r ↦ nBodyHarmonicOp.eq_1 m k g Φ r

/-- Evaluation formula for `nBodyHarmonicOp`. -/
@[simp, grind =]
theorem nBodyHarmonicOp_apply {N D : ℕ} (m k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicOp m k g Φ r =
      Dynamics.nBodyRelKineticOp m Φ r + nBodyHarmonicPotential k g m r * Φ r :=
  nBodyHarmonicOp.eq_1 m k g Φ r

/-! ### 2. Jacobi Interaction Matrices $\mathbb{F}, \mathbb{G}, \mathbb{J}$ -/

/-- One-body Jacobi interaction matrix $\mathbb{F}$ of order `N - 1` associated with relative
mass parameters `α` and one-body harmonic couplings `k`. -/
noncomputable def matF {N : ℕ} (α k : Fin N → ℝ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun l m ↦
    Dynamics.seqJacobiScale α l * Dynamics.seqJacobiScale α m *
      ∑ i : Fin N, k i * Dynamics.seqJacobiB α i l * Dynamics.seqJacobiB α i m

/-- Defining equation for `matF`. -/
theorem matF_def {N : ℕ} (α k : Fin N → ℝ) :
    matF α k = Matrix.of fun l m ↦
      Dynamics.seqJacobiScale α l * Dynamics.seqJacobiScale α m *
        ∑ i : Fin N, k i * Dynamics.seqJacobiB α i l * Dynamics.seqJacobiB α i m :=
  matF.eq_1 α k

/-- Entry evaluation formula for `matF`. -/
@[simp, grind =]
theorem matF_apply {N : ℕ} (α k : Fin N → ℝ) (l m : Fin (N - 1)) :
    matF α k l m =
      Dynamics.seqJacobiScale α l * Dynamics.seqJacobiScale α m *
        ∑ i : Fin N, k i * Dynamics.seqJacobiB α i l * Dynamics.seqJacobiB α i m := by
  rw [matF_def, Matrix.of_apply]

/-- Symmetry (Hermiticity) of the one-body Jacobi interaction matrix `matF`. -/
theorem isHermitian_matF {N : ℕ} (α k : Fin N → ℝ) : (matF α k).IsHermitian := by
  ext l m
  simp only [Matrix.conjTranspose_apply, star_trivial, matF_apply]
  rw [mul_comm (Dynamics.seqJacobiScale α m) (Dynamics.seqJacobiScale α l)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Two-body Jacobi interaction matrix $\mathbb{G}$ of order `N - 1` associated with relative
mass parameters `α` and pairwise harmonic couplings `g`. -/
noncomputable def matG {N : ℕ} (α : Fin N → ℝ) (g : Fin N → Fin N → ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun l m ↦
    Dynamics.seqJacobiScale α l * Dynamics.seqJacobiScale α m *
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        g i j * (Dynamics.seqJacobiB α i l - Dynamics.seqJacobiB α j l) *
          (Dynamics.seqJacobiB α i m - Dynamics.seqJacobiB α j m)

/-- Defining equation for `matG`. -/
theorem matG_def {N : ℕ} (α : Fin N → ℝ) (g : Fin N → Fin N → ℝ) :
    matG α g = Matrix.of fun l m ↦
      Dynamics.seqJacobiScale α l * Dynamics.seqJacobiScale α m *
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          g i j * (Dynamics.seqJacobiB α i l - Dynamics.seqJacobiB α j l) *
            (Dynamics.seqJacobiB α i m - Dynamics.seqJacobiB α j m) :=
  matG.eq_1 α g

/-- Entry evaluation formula for `matG`. -/
@[simp, grind =]
theorem matG_apply {N : ℕ} (α : Fin N → ℝ) (g : Fin N → Fin N → ℝ) (l m : Fin (N - 1)) :
    matG α g l m =
      Dynamics.seqJacobiScale α l * Dynamics.seqJacobiScale α m *
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          g i j * (Dynamics.seqJacobiB α i l - Dynamics.seqJacobiB α j l) *
            (Dynamics.seqJacobiB α i m - Dynamics.seqJacobiB α j m) := by
  rw [matG_def, Matrix.of_apply]

/-- Symmetry (Hermiticity) of the two-body Jacobi interaction matrix `matG`. -/
theorem isHermitian_matG {N : ℕ} (α : Fin N → ℝ) (g : Fin N → Fin N → ℝ) :
    (matG α g).IsHermitian := by
  ext l m
  simp only [Matrix.conjTranspose_apply, star_trivial, matG_apply]
  rw [mul_comm (Dynamics.seqJacobiScale α m) (Dynamics.seqJacobiScale α l)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Total Jacobi interaction matrix $\mathbb{J} = \mathbb{F} + \mathbb{G}$ of order `N - 1`. -/
noncomputable def matJ {N : ℕ} (α k : Fin N → ℝ) (g : Fin N → Fin N → ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  matF α k + matG α g

/-- Defining equation for `matJ`. -/
theorem matJ_def {N : ℕ} (α k : Fin N → ℝ) (g : Fin N → Fin N → ℝ) :
    matJ α k g = matF α k + matG α g :=
  matJ.eq_1 α k g

/-- Entry evaluation formula for `matJ`. -/
@[simp, grind =]
theorem matJ_apply {N : ℕ} (α k : Fin N → ℝ) (g : Fin N → Fin N → ℝ) (l m : Fin (N - 1)) :
    matJ α k g l m = matF α k l m + matG α g l m := by
  rw [matJ_def, Matrix.add_apply]

/-- Symmetry (Hermiticity) of the total Jacobi interaction matrix `matJ`. -/
theorem isHermitian_matJ {N : ℕ} (α k : Fin N → ℝ) (g : Fin N → Fin N → ℝ) :
    (matJ α k g).IsHermitian :=
  (isHermitian_matF α k).add (isHermitian_matG α g)

/-! ### 3. Quadratic-Form Rewrite, Orthogonal Mode Rotation, and Decoupling -/

private lemma norm_sq_sum_smul {K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : Fin K → ℝ) (v : Fin K → E) :
    ‖∑ l : Fin K, c l • v l‖ ^ 2 =
      ∑ l : Fin K, ∑ s : Fin K, c l * c s * ⟪v l, v s⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Quadratic-form rewrite of the one-body barycentric potential in terms of `matF`. -/
theorem sum_mul_sub_barycenter_norm_sq_eq_matF {N D : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (k : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    ∑ i : Fin N, k i * ‖r i - Dynamics.barycenter (fun j ↦ m₀ * α j) r‖ ^ 2 =
      ∑ l : Fin (N - 1), ∑ s : Fin (N - 1), matF α k l s *
        ⟪Dynamics.seqJacobiWeightedCoord α r l,
          Dynamics.seqJacobiWeightedCoord α r s⟫_ℝ := by
  let z := Dynamics.seqJacobiWeightedCoord α r
  have hterm (i : Fin N) :
      k i * ‖r i - Dynamics.barycenter (fun j ↦ m₀ * α j) r‖ ^ 2 =
        ∑ l : Fin (N - 1), ∑ s : Fin (N - 1),
          (k i * (Dynamics.seqJacobiScale α l * Dynamics.seqJacobiB α i l) *
            (Dynamics.seqJacobiScale α s * Dynamics.seqJacobiB α i s)) * ⟪z l, z s⟫_ℝ := by
    rw [Dynamics.sub_barycenter_eq_sum_seqJacobiB_smul hm₀ hα r i, norm_sq_sum_smul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [matF_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic-form rewrite of the two-body pairwise potential in terms of `matG`. -/
theorem sum_mul_pair_diff_norm_sq_eq_matG {N D : ℕ} {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    (g : Fin N → Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, g i j * ‖r i - r j‖ ^ 2 =
      ∑ l : Fin (N - 1), ∑ s : Fin (N - 1), matG α g l s *
        ⟪Dynamics.seqJacobiWeightedCoord α r l,
          Dynamics.seqJacobiWeightedCoord α r s⟫_ℝ := by
  let z := Dynamics.seqJacobiWeightedCoord α r
  have hterm (i j : Fin N) :
      g i j * ‖r i - r j‖ ^ 2 =
        ∑ l : Fin (N - 1), ∑ s : Fin (N - 1),
          (g i j *
            (Dynamics.seqJacobiScale α l *
              (Dynamics.seqJacobiB α i l - Dynamics.seqJacobiB α j l)) *
            (Dynamics.seqJacobiScale α s *
              (Dynamics.seqJacobiB α i s - Dynamics.seqJacobiB α j s))) * ⟪z l, z s⟫_ℝ := by
    rw [Dynamics.pair_diff_eq_sum_seqJacobiB_sub hα r i j, norm_sq_sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hterm]
  have hinner (i : Fin N) :
      (∑ j ∈ Finset.Ioi i, ∑ l : Fin (N - 1), ∑ s : Fin (N - 1),
        g i j *
          (Dynamics.seqJacobiScale α l *
            (Dynamics.seqJacobiB α i l - Dynamics.seqJacobiB α j l)) *
          (Dynamics.seqJacobiScale α s *
            (Dynamics.seqJacobiB α i s - Dynamics.seqJacobiB α j s)) * ⟪z l, z s⟫_ℝ) =
      ∑ l : Fin (N - 1), ∑ s : Fin (N - 1), ∑ j ∈ Finset.Ioi i,
        g i j *
          (Dynamics.seqJacobiScale α l *
            (Dynamics.seqJacobiB α i l - Dynamics.seqJacobiB α j l)) *
          (Dynamics.seqJacobiScale α s *
            (Dynamics.seqJacobiB α i s - Dynamics.seqJacobiB α j s)) * ⟪z l, z s⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [matG_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic-form representation of `nBodyHarmonicPotential` in terms of `matJ` and the
mass-weighted sequential Jacobi coordinates. -/
theorem nBodyHarmonicPotential_eq_quadForm {N D : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicPotential k g (fun i ↦ m₀ * α i) r =
      ∑ l : Fin (N - 1), ∑ s : Fin (N - 1), matJ α k g l s *
        ⟪Dynamics.seqJacobiWeightedCoord α r l,
          Dynamics.seqJacobiWeightedCoord α r s⟫_ℝ := by
  rw [nBodyHarmonicPotential_apply, sum_mul_sub_barycenter_norm_sq_eq_matF hm₀ hα k r,
    sum_mul_pair_diff_norm_sq_eq_matG hα g r, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [matJ_apply, add_mul]

/-- Orthogonal mode-rotation linear isometry equivalence on
`PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))` sending `z` to
`WithLp.toLp 2 (fun i ↦ ∑ l : Fin K, U l i • z l)` (`Uᵀ` acting on the mode index). -/
noncomputable def modeRotateEquiv {K D : ℕ} (U : Matrix (Fin K) (Fin K) ℝ) (hU : Uᵀ * U = 1) :
    PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) where
  toFun z := WithLp.toLp 2 (fun i ↦ ∑ l : Fin K, U l i • z l)
  invFun y := WithLp.toLp 2 (fun l ↦ ∑ i : Fin K, U l i • y i)
  map_add' z₁ z₂ := PiLp.ext fun i ↦ by
    simp only [PiLp.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c z := PiLp.ext fun i ↦ by
    simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun l _ ↦ by congr 1; ring
  left_inv z := by
    have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
    refine PiLp.ext fun l ↦ ?_
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hentry (m : Fin K) :
        ∑ i : Fin K, (U l i * U m i) • z m = (U * Uᵀ) l m • z m := by
      rw [← Finset.sum_smul, Matrix.mul_apply]
      simp [Matrix.transpose_apply]
    simp_rw [hentry, hUUT, Matrix.one_apply]
    simp
  right_inv y := by
    refine PiLp.ext fun i ↦ ?_
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hentry (m : Fin K) :
        ∑ l : Fin K, (U l i * U l m) • y m = (Uᵀ * U) i m • y m := by
      rw [← Finset.sum_smul, Matrix.mul_apply]
      simp [Matrix.transpose_apply]
    simp_rw [hentry, hU, Matrix.one_apply]
    simp
  norm_map' z := by
    have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
    change ‖WithLp.toLp 2 (fun i ↦ ∑ l : Fin K, U l i • z l)‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply]
    have hterm (i : Fin K) :
        ⟪∑ l : Fin K, U l i • z l, ∑ s : Fin K, U s i • z s⟫_ℝ =
          ∑ l : Fin K, ∑ s : Fin K, (U l i * U s i) * ⟪z l, z s⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    have hrow (s : Fin K) :
        ∑ i : Fin K, U l i * U s i * ⟪z l, z s⟫_ℝ = (U * Uᵀ) l s * ⟪z l, z s⟫_ℝ := by
      rw [← Finset.sum_mul, Matrix.mul_apply]
      simp [Matrix.transpose_apply]
    rw [Finset.sum_congr rfl fun s _ ↦ hrow s]
    simp [hUUT, Matrix.one_apply]

/-- Defining formula for `modeRotateEquiv`. -/
theorem modeRotateEquiv_def {K D : ℕ} (U : Matrix (Fin K) (Fin K) ℝ) (hU : Uᵀ * U = 1) :
    (modeRotateEquiv (D := D) U hU :
        PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) →
          PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) =
      fun z ↦ WithLp.toLp 2 (fun i ↦ ∑ l : Fin K, U l i • z l) := by
  rw [modeRotateEquiv.eq_1]
  rfl

/-- Mode-wise evaluation formula for `modeRotateEquiv`. -/
@[simp, grind =]
theorem modeRotateEquiv_apply {K D : ℕ} (U : Matrix (Fin K) (Fin K) ℝ) (hU : Uᵀ * U = 1)
    (z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) (i : Fin K) :
    modeRotateEquiv U hU z i = ∑ l : Fin K, U l i • z l := by
  rw [modeRotateEquiv.eq_1]
  rfl

/-- Mode-wise evaluation formula for `(modeRotateEquiv U hU).symm`. -/
@[simp, grind =]
theorem modeRotateEquiv_symm_apply {K D : ℕ} (U : Matrix (Fin K) (Fin K) ℝ) (hU : Uᵀ * U = 1)
    (y : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) (l : Fin K) :
    (modeRotateEquiv U hU).symm y l = ∑ i : Fin K, U l i • y i := by
  rw [modeRotateEquiv.eq_1]
  rfl

/-- `modeRotateEquiv` for the identity matrix acts as the identity map. -/
theorem modeRotateEquiv_one {K D : ℕ} (h1 : (1 : Matrix (Fin K) (Fin K) ℝ)ᵀ * 1 = 1)
    (z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) :
    modeRotateEquiv (1 : Matrix (Fin K) (Fin K) ℝ) h1 z = z := by
  refine PiLp.ext fun i ↦ ?_
  simp [Matrix.one_apply]

/-- Orthogonality of `hA.eigenvectorUnitary` over `ℝ` expressed as `Uᵀ * U = 1`. -/
theorem eigenvectorUnitary_transpose_mul_self {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᵀ * hA.eigenvectorUnitary = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary

/-- Orthogonal diagonalization of a real Hermitian matrix by `hA.eigenvectorUnitary`. -/
theorem eigenvectorUnitary_diag {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᵀ * A * hA.eigenvectorUnitary =
      Matrix.diagonal hA.eigenvalues := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    Function.id_comp, mul_assoc] using hA.conjStarAlgAut_star_eigenvectorUnitary

/-- Diagonalization of a quadratic form by any orthogonal matrix `U` satisfying
`Uᵀ * A * U = Matrix.diagonal d`. -/
theorem quadForm_eq_sum_diag_of_orthogonal {K D : ℕ} {A U : Matrix (Fin K) (Fin K) ℝ}
    (hU : Uᵀ * U = 1) {d : Fin K → ℝ} (hdiag : Uᵀ * A * U = Matrix.diagonal d)
    (w : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) :
    ∑ l : Fin K, ∑ s : Fin K, A l s * ⟪w l, w s⟫_ℝ =
      ∑ i : Fin K, d i * ‖modeRotateEquiv U hU w i‖ ^ 2 := by
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hA : A = U * Matrix.diagonal d * Uᵀ := by
    calc A = (U * Uᵀ) * A * (U * Uᵀ) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * A * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᵀ := by rw [hdiag]
  have hentry (l s : Fin K) : A l s = ∑ i : Fin K, d i * U l i * U s i := by
    rw [hA, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hentry, Finset.sum_mul]
  have hswap_inner (l : Fin K) :
      (∑ s : Fin K, ∑ i : Fin K, d i * U l i * U s i * ⟪w l, w s⟫_ℝ) =
        ∑ i : Fin K, ∑ s : Fin K, d i * U l i * U s i * ⟪w l, w s⟫_ℝ :=
    Finset.sum_comm
  simp_rw [hswap_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modeRotateEquiv_apply, norm_sq_sum_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma sum_norm_sq_modeRotateEquiv {K D : ℕ} (U : Matrix (Fin K) (Fin K) ℝ)
    (hU : Uᵀ * U = 1) (w : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) :
    ∑ i : Fin K, ‖modeRotateEquiv U hU w i‖ ^ 2 = ∑ l : Fin K, ‖w l‖ ^ 2 := by
  have hnorm : ‖modeRotateEquiv U hU w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [(modeRotateEquiv U hU).norm_map]
  simpa only [← real_inner_self_eq_norm_sq, PiLp.inner_apply] using hnorm

/-- Decoupling of the classical $N$-body harmonic oscillator Hamiltonian into $N - 1$ independent
harmonic oscillators in normal-mode weighted Jacobi coordinates and momenta. -/
theorem nBodyHarmonicClassicalH_decoupled {N D : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (hd : ∀ i : Fin (N - 1), 0 < (isHermitian_matJ α k g).eigenvalues i)
    (r p : Fin N → EuclideanSpace ℝ (Fin D)) :
    let hJ := isHermitian_matJ α k g
    let U : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := hJ.eigenvectorUnitary
    let hU := eigenvectorUnitary_transpose_mul_self hJ
    let z := modeRotateEquiv U hU (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r))
    let σ := modeRotateEquiv U hU (WithLp.toLp 2 (Dynamics.seqJacobiWeightedMomentum α p))
    let ω : Fin (N - 1) → ℝ := fun i ↦ Real.sqrt (2 * hJ.eigenvalues i / m₀)
    nBodyHarmonicClassicalH (fun i ↦ m₀ * α i) k g r p =
      ∑ i : Fin (N - 1), (‖σ i‖ ^ 2 / (2 * m₀) + (1 / 2) * m₀ * ω i ^ 2 * ‖z i‖ ^ 2) := by
  dsimp only
  let hJ := isHermitian_matJ α k g
  let U : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := hJ.eigenvectorUnitary
  let hU := eigenvectorUnitary_transpose_mul_self hJ
  have hkin :
      ∑ i : Fin N, ‖p i‖ ^ 2 / (2 * (m₀ * α i)) -
          ‖∑ i : Fin N, p i‖ ^ 2 / (2 * Dynamics.totalMass (fun i ↦ m₀ * α i)) =
        ∑ i : Fin (N - 1),
          ‖modeRotateEquiv U hU (WithLp.toLp 2 (Dynamics.seqJacobiWeightedMomentum α p)) i‖ ^ 2 /
            (2 * m₀) := by
    rw [Dynamics.sum_norm_sq_div_two_mul_mass_sub_totalMass_eq_seqJacobi hm₀ hα p,
      ← Finset.sum_div]
    congr 1
    exact (sum_norm_sq_modeRotateEquiv U hU
      (WithLp.toLp 2 (Dynamics.seqJacobiWeightedMomentum α p))).symm
  have hpot :
      nBodyHarmonicPotential k g (fun i ↦ m₀ * α i) r =
        ∑ i : Fin (N - 1),
          (1 / 2) * m₀ * (Real.sqrt (2 * hJ.eigenvalues i / m₀)) ^ 2 *
            ‖modeRotateEquiv U hU
              (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r)) i‖ ^ 2 := by
    rw [nBodyHarmonicPotential_eq_quadForm hm₀ hα k g r]
    have hq := quadForm_eq_sum_diag_of_orthogonal (U := U) hU (eigenvectorUnitary_diag hJ)
      (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r))
    rw [hq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnonneg : 0 ≤ 2 * hJ.eigenvalues i / m₀ := div_nonneg (by linarith [hd i]) hm₀.le
    rw [Real.sq_sqrt hnonneg]
    have hm0 : m₀ ≠ 0 := hm₀.ne'
    field_simp [hm0]
  rw [nBodyHarmonicClassicalH_apply, hkin, hpot, ← Finset.sum_add_distrib]

/-- Decoupling of the quantum Schrödinger operator `nBodyHarmonicOp` under any orthogonal mode
rotation `U` satisfying `Uᵀ * matJ α k g * U = Matrix.diagonal d` with `∀ i, 0 ≤ d i`. -/
theorem nBodyHarmonicOp_comp_modeRotate_of_diag {N D : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    {U : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ} (hU : Uᵀ * U = 1) {d : Fin (N - 1) → ℝ}
    (hd : ∀ i : Fin (N - 1), 0 ≤ d i)
    (hdiag : Uᵀ * matJ α k g * U = Matrix.diagonal d)
    {Υ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ}
    (hΥ : ContDiff ℝ 2 Υ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    let L := modeRotateEquiv (D := D) U hU
    let ω : Fin (N - 1) → ℝ := fun i ↦ Real.sqrt (2 * d i / m₀)
    let Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ :=
      fun q ↦ Υ (L (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α q)))
    nBodyHarmonicOp (fun i ↦ m₀ * α i) k g Φ r =
      Real.decoupledHarmonicOscillatorOp m₀ ω Υ
        (L (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r))) := by
  dsimp only
  let L := modeRotateEquiv (D := D) U hU
  let w := WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord (E := EuclideanSpace ℝ (Fin D)) α r)
  have hkin :
      Dynamics.nBodyRelKineticOp (fun i ↦ m₀ * α i)
          (fun q ↦ Υ (L (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α q)))) r =
        -(1 / (2 * m₀)) * Δ Υ (L w) := by
    have hcomp : ContDiff ℝ 2 (Υ ∘ L) :=
      hΥ.comp ((L.toContinuousLinearEquiv.contDiff).of_le le_top)
    rw [show (fun q ↦ Υ (L (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α q)))) =
        fun q ↦ (Υ ∘ L) (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α q)) from rfl,
      Dynamics.nBodyRelKineticOp_comp_seqJacobiWeightedCoord hm₀ hα hcomp r,
      TauCeti.laplacian_comp_linearIsometryEquiv_right L Υ, Function.comp_apply]
  have hpot :
      nBodyHarmonicPotential k g (fun i ↦ m₀ * α i) r =
        ∑ i : Fin (N - 1), (1 / 2) * m₀ * (Real.sqrt (2 * d i / m₀)) ^ 2 * ‖L w i‖ ^ 2 := by
    rw [nBodyHarmonicPotential_eq_quadForm hm₀ hα k g r]
    have hq := quadForm_eq_sum_diag_of_orthogonal hU hdiag w
    rw [hq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnonneg : 0 ≤ 2 * d i / m₀ := div_nonneg (mul_nonneg zero_le_two (hd i)) hm₀.le
    rw [Real.sq_sqrt hnonneg]
    have hm0 : m₀ ≠ 0 := hm₀.ne'
    dsimp only [L]
    field_simp [hm0]
  rw [nBodyHarmonicOp_apply, hkin, hpot, Real.decoupledHarmonicOscillatorOp_apply]

/-- Decoupling of the relative quantum Schrödinger operator `nBodyHarmonicOp` into
`Real.decoupledHarmonicOscillatorOp` via the eigenbasis rotation of `matJ α k g`. -/
theorem nBodyHarmonicOp_comp_modeRotate {N D : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (hd : ∀ i : Fin (N - 1), 0 < (isHermitian_matJ α k g).eigenvalues i)
    {Υ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ}
    (hΥ : ContDiff ℝ 2 Υ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    let hJ := isHermitian_matJ α k g
    let U : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := hJ.eigenvectorUnitary
    let hU := eigenvectorUnitary_transpose_mul_self hJ
    let L := modeRotateEquiv (D := D) U hU
    let ω : Fin (N - 1) → ℝ := fun i ↦ Real.sqrt (2 * hJ.eigenvalues i / m₀)
    let Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ :=
      fun q ↦ Υ (L (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α q)))
    nBodyHarmonicOp (fun i ↦ m₀ * α i) k g Φ r =
      Real.decoupledHarmonicOscillatorOp m₀ ω Υ
        (L (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r))) :=
  nBodyHarmonicOp_comp_modeRotate_of_diag hm₀ hα k g
    (eigenvectorUnitary_transpose_mul_self (isHermitian_matJ α k g))
    (fun i ↦ (hd i).le) (eigenvectorUnitary_diag (isHermitian_matJ α k g)) hΥ r

private noncomputable def seqJacobiWeightedCoordCLM {N D : ℕ} (α : Fin N → ℝ) :
    (Fin N → EuclideanSpace ℝ (Fin D)) →L[ℝ]
      PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r)
      map_add' := fun r₁ r₂ ↦ PiLp.ext fun l ↦ Dynamics.seqJacobiWeightedCoord_add α r₁ r₂ l
      map_smul' := fun c r ↦ PiLp.ext fun l ↦ Dynamics.seqJacobiWeightedCoord_smul α c r l }

private lemma seqJacobiWeightedCoord_surjective {N D : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i, 0 < α i) (z : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D))) :
    ∃ r : Fin N → EuclideanSpace ℝ (Fin D),
      WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r) = z := by
  refine ⟨fun i ↦ ∑ l : Fin (N - 1),
    (Dynamics.seqJacobiScale α l * Dynamics.seqJacobiB α i l) • z l, PiLp.ext fun m ↦ ?_⟩
  simp only [Dynamics.seqJacobiWeightedCoord_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hcoeff (l : Fin (N - 1)) :
      (∑ i : Fin N,
        (Dynamics.seqJacobiScale α m *
          (α i * Dynamics.seqJacobiB α i m *
            (Dynamics.seqJacobiScale α l * Dynamics.seqJacobiB α i l))) • z l) =
        (if l = m then (1 : ℝ) else 0) • z l := by
    rw [← Finset.sum_smul]
    congr 1
    have hsum :
        (∑ i : Fin N, Dynamics.seqJacobiScale α m *
          (α i * Dynamics.seqJacobiB α i m *
            (Dynamics.seqJacobiScale α l * Dynamics.seqJacobiB α i l))) =
          Dynamics.seqJacobiScale α m * Dynamics.seqJacobiScale α l *
            ∑ i : Fin N, α i * Dynamics.seqJacobiB α i l * Dynamics.seqJacobiB α i m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, Dynamics.sum_mul_seqJacobiB_mul_seqJacobiB hα l m]
    by_cases hlm : l = m
    · subst hlm
      have hs : Dynamics.seqJacobiScale α l ≠ 0 := (Dynamics.seqJacobiScale_pos hα l).ne'
      simp only [ite_true, sq]
      field_simp [hs]
    · simp [hlm]
  rw [Finset.sum_congr rfl fun l _ ↦ hcoeff l]
  simp

private lemma eigenfun_transfer_of_diag {N D : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀) {α : Fin N → ℝ}
    (hα : ∀ i, 0 < α i) (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    {U : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ} (hU : Uᵀ * U = 1) {d : Fin (N - 1) → ℝ}
    (hd : ∀ i : Fin (N - 1), 0 ≤ d i) (hdiag : Uᵀ * matJ α k g * U = Matrix.diagonal d)
    {E : ℝ} {Υ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ}
    (hΥ_smooth : ContDiff ℝ ⊤ Υ) (hΥ_int : Integrable (fun z ↦ (Υ z) ^ 2))
    (hΥ_norm : ∫ z, (Υ z) ^ 2 = 1)
    (hΥ_eig : ∀ z, Real.decoupledHarmonicOscillatorOp m₀
      (fun i ↦ Real.sqrt (2 * d i / m₀)) Υ z = E * Υ z) :
    let Ψ := Υ ∘ modeRotateEquiv (D := D) U hU
    let Φ := fun r ↦ Ψ (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r))
    (Φ = fun r ↦ Ψ (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r))) ∧
    ContDiff ℝ ⊤ Ψ ∧ Integrable (fun z ↦ (Ψ z) ^ 2) ∧ (∫ z, (Ψ z) ^ 2 = 1) ∧
    ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
    ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) k g Φ r = E * Φ r := by
  let L := modeRotateEquiv (D := D) U hU
  let Ψ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ := Υ ∘ L
  let Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ :=
    fun r ↦ Ψ (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r))
  have hΨ_smooth : ContDiff ℝ ⊤ Ψ := hΥ_smooth.comp L.toContinuousLinearEquiv.contDiff
  have hΨ_int : Integrable (fun z ↦ (Ψ z) ^ 2) :=
    ((L.measurePreserving).integrable_comp_emb L.toMeasurableEquiv.measurableEmbedding).mpr hΥ_int
  have hΨ_norm : ∫ z, (Ψ z) ^ 2 = 1 := by
    have hmp : MeasurePreserving L.toMeasurableEquiv := L.measurePreserving
    simpa [Ψ, L.coe_toMeasurableEquiv] using (hmp.integral_comp' (fun y ↦ (Υ y) ^ 2)).trans
      hΥ_norm
  have hΦ_smooth : ContDiff ℝ ⊤ Φ :=
    hΨ_smooth.comp (seqJacobiWeightedCoordCLM (D := D) α).contDiff
  have hΦ_trans : ∀ r c, Φ (fun i ↦ r i + c) = Φ r := fun r c ↦ by
    simp only [Φ]
    congr 2
    exact funext fun m ↦ Dynamics.seqJacobiWeightedCoord_add_const α r c m
  have hΦ_ne : ∃ r, Φ r ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hΨ_zero : ∀ z, Ψ z = 0 := fun z ↦ by
      obtain ⟨r, hr⟩ := seqJacobiWeightedCoord_surjective hα z
      simpa [Φ, hr] using hzero r
    have h0 : ∫ z : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)), (Ψ z) ^ 2 = 0 := by
      simp [hΨ_zero]
    exact zero_ne_one (h0.symm.trans hΨ_norm)
  refine ⟨rfl, hΨ_smooth, hΨ_int, hΨ_norm, hΦ_smooth, hΦ_trans, hΦ_ne, fun r ↦ ?_⟩
  dsimp only [Φ, Ψ, Function.comp_apply]
  rw [nBodyHarmonicOp_comp_modeRotate_of_diag hm₀ hα k g hU hd hdiag (hΥ_smooth.of_le le_top) r]
  exact hΥ_eig (L (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r)))

/-- General existence of smooth translation-invariant eigenfunctions of `nBodyHarmonicOp` for
positive dimension `1 ≤ D`, positive mass scale `0 < m₀`, positive relative masses `α`, and
strictly positive eigenvalues of `matJ α k g`. -/
theorem exists_nBodyHarmonicEigenfun {N D : ℕ} (hD : 1 ≤ D) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (hd : ∀ i : Fin (N - 1), 0 < (isHermitian_matJ α k g).eigenvalues i)
    (n l : Fin (N - 1) → ℕ) :
    let ω : Fin (N - 1) → ℝ := fun i ↦
      Real.sqrt (2 * (isHermitian_matJ α k g).eigenvalues i / m₀)
    ∃ (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ)
      (Ψ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ),
      (Φ = fun r ↦ Ψ (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r))) ∧
      ContDiff ℝ ⊤ Ψ ∧ Integrable (fun z ↦ (Ψ z) ^ 2) ∧ (∫ z, (Ψ z) ^ 2 = 1) ∧
      ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
      ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) k g Φ r =
        (∑ i : Fin (N - 1), ω i * Real.harmonicOscillatorQuantumFactor D (n i) (l i)) * Φ r := by
  let hJ := isHermitian_matJ α k g
  let ω : Fin (N - 1) → ℝ := fun i ↦ Real.sqrt (2 * hJ.eigenvalues i / m₀)
  have hω : ∀ i : Fin (N - 1), 0 < ω i := fun i ↦
    Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two (hd i)) hm₀)
  obtain ⟨Υ, hΥ_s, hΥ_i, hΥ_n, hΥ_e⟩ :=
    Real.exists_decoupledHarmonicOscillatorEigenfun hD hm₀ hω n l
  exact ⟨_, _, eigenfun_transfer_of_diag hm₀ hα k g (eigenvectorUnitary_transpose_mul_self hJ)
    (fun i ↦ (hd i).le) (eigenvectorUnitary_diag hJ) hΥ_s hΥ_i hΥ_n hΥ_e⟩

/-! ### 4. Diagonal Matrix Spectrum and Direct Diagonal Eigenfunctions -/

/-- The multiset of eigenvalues of a diagonal real Hermitian matrix coincides with the multiset
of its diagonal entries. -/
theorem isHermitian_diagonal_eigenvalues_multiset {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {d : n → ℝ} (hdiag : A = Matrix.diagonal d) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  have h2 : A.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (d i)) := by
    rw [hdiag, Matrix.charpoly_diagonal]
  have h3 : (∏ i : n, (Polynomial.X - Polynomial.C (d i))).roots =
      Multiset.map d Finset.univ.val := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Polynomial.X_sub_C_ne_zero (d i))]
    simp
  rw [h2, h3] at h1
  simpa [RCLike.ofReal_real_eq_id] using h1.symm

/-- The real spectrum of a diagonal real Hermitian matrix `A = Matrix.diagonal d` equals
`Set.range d`. -/
theorem isHermitian_diagonal_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {d : n → ℝ} (hdiag : A = Matrix.diagonal d) :
    spectrum ℝ A = Set.range d := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  ext x
  have hmem : x ∈ Multiset.map hA.eigenvalues Finset.univ.val ↔
      x ∈ Multiset.map d Finset.univ.val := by
    rw [isHermitian_diagonal_eigenvalues_multiset hA hdiag]
  simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Set.mem_range]
    using hmem

/-- Every eigenvalue of a scalar diagonal real Hermitian matrix `Matrix.diagonal (fun _ ↦ c)`
equals `c`. -/
theorem isHermitian_diagonal_const_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hdiag : A = Matrix.diagonal (fun _ ↦ c)) (i : n) :
    hA.eigenvalues i = c := by
  have hmem : hA.eigenvalues i ∈ spectrum ℝ A := hA.eigenvalues_mem_spectrum_real i
  rw [isHermitian_diagonal_spectrum hA hdiag] at hmem
  obtain ⟨_, hj⟩ := hmem
  exact hj.symm

/-- If a real Hermitian matrix equals `Matrix.diagonal d` with `∀ i, 0 < d i`, then all of its
eigenvalues are strictly positive. -/
theorem isHermitian_diagonal_eigenvalues_pos_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {d : n → ℝ} (hdiag : A = Matrix.diagonal d)
    (hd : ∀ i, 0 < d i) (i : n) :
    0 < hA.eigenvalues i := by
  have hmem : hA.eigenvalues i ∈ spectrum ℝ A := hA.eigenvalues_mem_spectrum_real i
  rw [isHermitian_diagonal_spectrum hA hdiag] at hmem
  obtain ⟨j, hj⟩ := hmem
  exact hj ▸ hd j

/-- Direct eigenfunction construction when `matJ α k g = Matrix.diagonal d` with `∀ i, 0 < d i`,
using `modeRotateEquiv 1` directly so that each mode `i` preserves its diagonal frequency
`Real.sqrt (2 * d i / m₀)` and quantum numbers `(n i, l i)`. -/
theorem exists_nBodyHarmonicEigenfun_of_diagonal {N D : ℕ} (hD : 1 ≤ D) {m₀ : ℝ}
    (hm₀ : 0 < m₀) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (k : Fin N → ℝ)
    (g : Fin N → Fin N → ℝ) {d : Fin (N - 1) → ℝ} (hdiag : matJ α k g = Matrix.diagonal d)
    (hd : ∀ i : Fin (N - 1), 0 < d i) (n l : Fin (N - 1) → ℕ) :
    let ω : Fin (N - 1) → ℝ := fun i ↦ Real.sqrt (2 * d i / m₀)
    ∃ (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ)
      (Ψ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ),
      (Φ = fun r ↦ Ψ (WithLp.toLp 2 (Dynamics.seqJacobiWeightedCoord α r))) ∧
      ContDiff ℝ ⊤ Ψ ∧ Integrable (fun z ↦ (Ψ z) ^ 2) ∧ (∫ z, (Ψ z) ^ 2 = 1) ∧
      ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
      ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) k g Φ r =
        (∑ i : Fin (N - 1), ω i * Real.harmonicOscillatorQuantumFactor D (n i) (l i)) * Φ r := by
  let ω : Fin (N - 1) → ℝ := fun i ↦ Real.sqrt (2 * d i / m₀)
  have hω : ∀ i : Fin (N - 1), 0 < ω i := fun i ↦
    Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two (hd i)) hm₀)
  obtain ⟨Υ, hΥ_s, hΥ_i, hΥ_n, hΥ_e⟩ :=
    Real.exists_decoupledHarmonicOscillatorEigenfun hD hm₀ hω n l
  exact ⟨_, _, eigenfun_transfer_of_diag hm₀ hα k g (U := 1) (by simp) (fun i ↦ (hd i).le)
    (by simp [hdiag]) hΥ_s hΥ_i hΥ_n hΥ_e⟩

end Papers.arxiv_2108_05171

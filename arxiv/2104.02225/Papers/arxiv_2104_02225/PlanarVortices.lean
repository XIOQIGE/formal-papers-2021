module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boris Khesin and Hanchun Wang,
"The Golden Ratio and Hydrodynamics", arXiv:2104.02225 (v1),
https://arxiv.org/abs/2104.02225. Original paper copyright (c) 2021 Boris Khesin and
Hanchun Wang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Planar Point-Vortex Hamiltonian Dynamics, Weighted Poisson Brackets, and Helmholtz Equilibria

This module formalizes under standard Lean axioms the planar $N$-vortex Hamiltonian system,
circulation-weighted Poisson bracket, Euclidean $E(2)$ invariance and commuting Noether first
integrals, Helmholtz's $N = 1, 2$ relative equilibria, vorticity-center collinearity and segment
dichotomy, translating vortex dipoles, and absence of isolated pairwise collisions from
*"Dynamics of point vortices"* in Boris Khesin and Hanchun Wang,
*The Golden Ratio and Hydrodynamics* (`arXiv:2104.02225v1`).

## Main declarations

* `Papers.arxiv_2104_02225.planarPointVortexHamiltonian`,
  `Papers.arxiv_2104_02225.planarPointVortexHamiltonian_eq_half_kirchhoffHamiltonian`:
  upper-triangular planar Hamiltonian
  $\mathcal{H}(z_1, \dots, z_N) = -\frac{1}{4\pi} \sum_{j < k} \Gamma_j \Gamma_k \ln \|z_j - z_k\|$
  and its identity $\mathcal{H} = \frac{1}{2} H_\Gamma$ with `TauCeti.PDE.kirchhoffHamiltonian`.
* `Papers.arxiv_2104_02225.vortexPartialX`, `Papers.arxiv_2104_02225.vortexPartialY`,
  `Papers.arxiv_2104_02225.vortexPartialX_eq_fderiv`,
  `Papers.arxiv_2104_02225.vortexPartialY_eq_fderiv`,
  `Papers.arxiv_2104_02225.vortexPartialY_planarPointVortexHamiltonian`,
  `Papers.arxiv_2104_02225.vortexPartialX_planarPointVortexHamiltonian`: coordinate partial
  derivatives and evaluation on $\mathcal{H}$.
* `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_iff_velocity`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_univ_iff_kirchhoff`: coordinate
  Hamiltonian ODE, velocity form, and global time-rescaling equivalence $s \mapsto z(2 s)$.
* `Papers.arxiv_2104_02225.weightedVortexBracket`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.hasDerivWithinAt_comp`,
  `Papers.arxiv_2104_02225.planarPointVortexHamiltonian_add_const`,
  `Papers.arxiv_2104_02225.planarPointVortexHamiltonian_exp_mul_I`,
  `Papers.arxiv_2104_02225.weightedVortexBracket_linearImpulseX_linearImpulseY`,
  `Papers.arxiv_2104_02225.weightedVortexBracket_linearImpulseNormSq_hamiltonian`,
  `Papers.arxiv_2104_02225.weightedVortexBracket_angularImpulse_hamiltonian`,
  `Papers.arxiv_2104_02225.weightedVortexBracket_linearImpulseNormSq_angularImpulse`: weighted
  Poisson bracket, observable evolution, $E(2)$ symmetry, conservation laws, and commuting
  integrals.
* `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_one_const`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.eq_of_one`,
  `Papers.arxiv_2104_02225.vorticityCenter`,
  `Papers.arxiv_2104_02225.vorticityCenter_mem_affineSpan`,
  `Papers.arxiv_2104_02225.vorticityCenter_mem_openSegment_iff`,
  `Papers.arxiv_2104_02225.vorticityCenter_notMem_segment_iff`,
  `Papers.arxiv_2104_02225.helmholtzRotatingPair`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_helmholtzRotatingPair`,
  `Papers.arxiv_2104_02225.helmholtzDipole`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_helmholtzDipole`,
  `Papers.arxiv_2104_02225.midpoint_helmholtzDipole_mem_perpBisector`: Helmholtz's $N = 1, 2$
  theorems.
* `Papers.arxiv_2104_02225.norm_planarBiotSavartKernel_sub`,
  `Papers.arxiv_2104_02225.kirchhoff_norm_sub_sq_mul_exp_le`,
  `Papers.arxiv_2104_02225.kirchhoff_exists_norm_sub_sq_mul_exp_le`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.exists_norm_sub_sq_mul_exp_le`: Grönwall
  separation lower bound ruling out isolated pairwise collisions in $N$-vortex motion.

## Source correspondence

* Subsection *"Dynamics of point vortices"* (`goldenhydro2.tex`,
  lines 304–331) — `Papers.arxiv_2104_02225.planarPointVortexHamiltonian`,
  `Papers.arxiv_2104_02225.planarPointVortexHamiltonian_eq_half_kirchhoffHamiltonian`,
  `Papers.arxiv_2104_02225.vortexPartialX`, `Papers.arxiv_2104_02225.vortexPartialY`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_iff_velocity`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_univ_iff_kirchhoff`,
  `Papers.arxiv_2104_02225.weightedVortexBracket`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.hasDerivWithinAt_comp`,
  `Papers.arxiv_2104_02225.planarPointVortexHamiltonian_add_const`,
  `Papers.arxiv_2104_02225.planarPointVortexHamiltonian_exp_mul_I`,
  `Papers.arxiv_2104_02225.linearImpulseX`,
  `Papers.arxiv_2104_02225.linearImpulseY`, `Papers.arxiv_2104_02225.linearImpulseNormSq`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.planarPointVortexHamiltonian_eq`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.linearImpulse_eq`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.angularImpulse_eq`,
  `Papers.arxiv_2104_02225.weightedVortexBracket_linearImpulseX_linearImpulseY`,
  `Papers.arxiv_2104_02225.weightedVortexBracket_linearImpulseNormSq_hamiltonian`,
  `Papers.arxiv_2104_02225.weightedVortexBracket_angularImpulse_hamiltonian`,
  `Papers.arxiv_2104_02225.weightedVortexBracket_linearImpulseNormSq_angularImpulse`.
* Subsection *"Dynamics of point vortices"*, `` and ``
  (`goldenhydro2.tex`, lines 334–374) —
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_one_const`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.eq_of_one`,
  `Papers.arxiv_2104_02225.vorticityCenter`,
  `Papers.arxiv_2104_02225.vorticityCenter_self`,
  `Papers.arxiv_2104_02225.vorticityCenter_mem_affineSpan`,
  `Papers.arxiv_2104_02225.vorticityCenter_mem_openSegment_iff`,
  `Papers.arxiv_2104_02225.vorticityCenter_notMem_segment_iff`,
  `Papers.arxiv_2104_02225.helmholtzRotatingPair`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_helmholtzRotatingPair`,
  `Papers.arxiv_2104_02225.helmholtzDipole`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_helmholtzDipole`,
  `Papers.arxiv_2104_02225.midpoint_helmholtzDipole_mem_perpBisector`,
  `Papers.arxiv_2104_02225.norm_planarBiotSavartKernel_sub`,
  `Papers.arxiv_2104_02225.kirchhoff_norm_sub_sq_mul_exp_le`,
  `Papers.arxiv_2104_02225.kirchhoff_exists_norm_sub_sq_mul_exp_le`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.exists_norm_sub_sq_mul_exp_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_02225

open InnerProductSpace Set TauCeti.PDE
open scoped InnerProductSpace

/-! ### Planar $N$-vortex Hamiltonian and coordinate partial-derivative ODE -/

/-- Upper-triangular planar $N$-vortex Hamiltonian
$\mathcal{H}(z_1, \dots, z_N) = -\frac{1}{4\pi} \sum_{j < k} \Gamma_j \Gamma_k \ln \|z_j - z_k\|$
on $(\mathbb{R}^2)^N \cong \mathbb{C}^N$. -/
def planarPointVortexHamiltonian (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  -(1 / (4 * Real.pi)) * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    Γ p.1 * Γ p.2 * Real.log ‖z p.1 - z p.2‖

/-- Definitional unfolding of `planarPointVortexHamiltonian`. -/
theorem planarPointVortexHamiltonian_def (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    planarPointVortexHamiltonian N Γ z = -(1 / (4 * Real.pi)) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        Γ p.1 * Γ p.2 * Real.log ‖z p.1 - z p.2‖ := rfl

@[simp, grind =]
theorem planarPointVortexHamiltonian_apply (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    planarPointVortexHamiltonian N Γ z = -(1 / (4 * Real.pi)) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        Γ p.1 * Γ p.2 * Real.log ‖z p.1 - z p.2‖ := rfl

/-- **Bridge between upper-triangular and full double-sum Kirchhoff Hamiltonians:**
$\mathcal{H}(z) = \frac{1}{2} H_\Gamma(z)$ for all $N$, $\Gamma$, and $z$. -/
theorem planarPointVortexHamiltonian_eq_half_kirchhoffHamiltonian
    (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    planarPointVortexHamiltonian N Γ z = (1 / 2 : ℝ) * kirchhoffHamiltonian Γ z := by
  let f : Fin N × Fin N → ℝ := fun p ↦ Γ p.1 * Γ p.2 * Real.log ‖z p.1 - z p.2‖
  let Slt := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  let Sgt := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1)
  let Seq := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)
  have hdisj1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne' h2⟩
  have hunion : (Slt ∪ Sgt) ∪ Seq = Finset.univ := by
    ext p; simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact (lt_trichotomy p.1 p.2).imp_left Or.inl |>.elim Or.inl fun h ↦
      h.elim Or.inr (Or.inl ∘ Or.inr)
  have hgt : ∑ p ∈ Sgt, f p = ∑ p ∈ Slt, f p :=
    Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa [Slt, Sgt] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [Slt, Sgt] using hp, p.swap_swap⟩)
      (fun p _ ↦ by simp only [f, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]; ring)
  have heq : ∑ p ∈ Seq, f p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by simp [f, (Finset.mem_filter.mp hp).2]
  have hdouble : ∑ j : Fin N, ∑ k : Fin N, f (j, k) = 2 * ∑ p ∈ Slt, f p := by
    rw [← Fintype.sum_prod_type, ← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
      hgt, heq]; ring
  have hkern : (∑ j : Fin N, ∑ k : Fin N,
        Γ j * Γ k * TauCeti.planarNewtonianKernel (z j - z k)) =
      -(2 * Real.pi)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, f (j, k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.planarNewtonianKernel_def]; simp only [f]; ring
  rw [planarPointVortexHamiltonian_apply, kirchhoffHamiltonian_apply, hkern, hdouble]; ring

private lemma hasFDerivAt_planarPointVortexHamiltonian (N : ℕ) (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : Pairwise fun j k ↦ z j ≠ z k) :
    HasFDerivAt (planarPointVortexHamiltonian N Γ)
      ((1 / 2 : ℝ) • ∑ j : Fin N, Γ j • (innerSL ℝ (Complex.I * kirchhoffVelocity Γ z j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j)) z := by
  rw [funext (planarPointVortexHamiltonian_eq_half_kirchhoffHamiltonian N Γ)]
  exact (hasFDerivAt_kirchhoffHamiltonian Γ hz).const_mul (1 / 2 : ℝ)

/-- At pairwise distinct positions, `planarPointVortexHamiltonian N Γ` is Fréchet differentiable. -/
theorem differentiableAt_planarPointVortexHamiltonian (N : ℕ) (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : Pairwise fun j k ↦ z j ≠ z k) :
    DifferentiableAt ℝ (planarPointVortexHamiltonian N Γ) z :=
  (hasFDerivAt_planarPointVortexHamiltonian N Γ hz).differentiableAt

/-- Real horizontal partial derivative $\frac{\partial F}{\partial x_j}(z)$ wrt
$x_j = \mathrm{Re}(z_j)$. -/
def vortexPartialX {ι : Type*} [DecidableEq ι] (F : (ι → ℂ) → ℝ) (z : ι → ℂ) (j : ι) : ℝ :=
  deriv (fun x : ℝ ↦
    F (Function.update z j (Complex.ofReal x + Complex.ofReal (z j).im * Complex.I))) (z j).re

/-- Definitional unfolding of `vortexPartialX`. -/
theorem vortexPartialX_def {ι : Type*} [DecidableEq ι] (F : (ι → ℂ) → ℝ) (z : ι → ℂ) (j : ι) :
    vortexPartialX F z j = deriv (fun x : ℝ ↦
      F (Function.update z j (Complex.ofReal x + Complex.ofReal (z j).im * Complex.I)))
        (z j).re := rfl

/-- Real vertical partial derivative $\frac{\partial F}{\partial y_j}(z)$ wrt
$y_j = \mathrm{Im}(z_j)$. -/
def vortexPartialY {ι : Type*} [DecidableEq ι] (F : (ι → ℂ) → ℝ) (z : ι → ℂ) (j : ι) : ℝ :=
  deriv (fun y : ℝ ↦
    F (Function.update z j (Complex.ofReal (z j).re + Complex.ofReal y * Complex.I))) (z j).im

/-- Definitional unfolding of `vortexPartialY`. -/
theorem vortexPartialY_def {ι : Type*} [DecidableEq ι] (F : (ι → ℂ) → ℝ) (z : ι → ℂ) (j : ι) :
    vortexPartialY F z j = deriv (fun y : ℝ ↦
      F (Function.update z j (Complex.ofReal (z j).re + Complex.ofReal y * Complex.I)))
        (z j).im := rfl

/-- When $F$ is Fréchet differentiable at $z$, `vortexPartialX F z j` equals
$D F(z)(\mathrm{Pi.single}\,j\,1)$. -/
theorem vortexPartialX_eq_fderiv {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℂ) → ℝ} {z : ι → ℂ} (hF : DifferentiableAt ℝ F z) (j : ι) :
    vortexPartialX F z j = fderiv ℝ F z (Pi.single j 1) := by
  cases nonempty_fintype ι
  let γ : ℝ → ι → ℂ := fun x ↦
    Function.update z j (Complex.ofReal x + Complex.ofReal (z j).im * Complex.I)
  have hγ0 : γ (z j).re = z := by simp only [γ, Complex.re_add_im, Function.update_eq_self]
  have hγd : HasDerivAt γ (Pi.single j 1) (z j).re := by
    rw [hasDerivAt_pi]; intro k; by_cases hkj : k = j
    · subst hkj; simp only [γ, Function.update_self, Pi.single_eq_same]
      simpa using ((hasDerivAt_id (z k).re).ofReal_comp).add_const
        (Complex.ofReal (z k).im * Complex.I)
    · simp only [γ, Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]
      exact hasDerivAt_const (z j).re (z k)
  have hF' : HasFDerivAt F (fderiv ℝ F z) (γ (z j).re) := by rw [hγ0]; exact hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (z j).re hγd).deriv

/-- When $F$ is Fréchet differentiable at $z$, `vortexPartialY F z j` equals
$D F(z)(\mathrm{Pi.single}\,j\,i)$. -/
theorem vortexPartialY_eq_fderiv {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℂ) → ℝ} {z : ι → ℂ} (hF : DifferentiableAt ℝ F z) (j : ι) :
    vortexPartialY F z j = fderiv ℝ F z (Pi.single j Complex.I) := by
  cases nonempty_fintype ι
  let γ : ℝ → ι → ℂ := fun y ↦
    Function.update z j (Complex.ofReal (z j).re + Complex.ofReal y * Complex.I)
  have hγ0 : γ (z j).im = z := by simp only [γ, Complex.re_add_im, Function.update_eq_self]
  have hγd : HasDerivAt γ (Pi.single j Complex.I) (z j).im := by
    rw [hasDerivAt_pi]; intro k; by_cases hkj : k = j
    · subst hkj; simp only [γ, Function.update_self, Pi.single_eq_same]
      have hy : HasDerivAt (fun y : ℝ ↦ Complex.ofReal y * Complex.I) Complex.I (z k).im := by
        simpa using ((hasDerivAt_id (z k).im).ofReal_comp).mul_const Complex.I
      simpa using hy.const_add (Complex.ofReal (z k).re)
    · simp only [γ, Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]
      exact hasDerivAt_const (z j).im (z k)
  have hF' : HasFDerivAt F (fderiv ℝ F z) (γ (z j).im) := by rw [hγ0]; exact hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (z j).im hγd).deriv

private lemma fderiv_apply_eq_sum_vortexPartial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℂ) → ℝ} {z : ι → ℂ} (hF : DifferentiableAt ℝ F z) (dz : ι → ℂ) :
    fderiv ℝ F z dz =
      ∑ j : ι, (vortexPartialX F z j * (dz j).re + vortexPartialY F z j * (dz j).im) := by
  have hdecomp : dz = ∑ j : ι, ((dz j).re • Pi.single (M := fun _ : ι ↦ ℂ) j 1 +
      (dz j).im • Pi.single (M := fun _ : ι ↦ ℂ) j Complex.I) := by
    ext k; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
      smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Complex.real_smul, mul_one, Complex.re_add_im]
  conv_lhs => rw [hdecomp]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← vortexPartialX_eq_fderiv hF j, ← vortexPartialY_eq_fderiv hF j]; ring

private lemma fderiv_hamiltonian_single (N : ℕ) (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : Pairwise fun j k ↦ z j ≠ z k) (j : Fin N) (u : ℂ) :
    fderiv ℝ (planarPointVortexHamiltonian N Γ) z (Pi.single j u) =
      (1 / 2 : ℝ) * (Γ j * ⟪Complex.I * kirchhoffVelocity Γ z j, u⟫_ℝ) := by
  rw [(hasFDerivAt_planarPointVortexHamiltonian N Γ hz).fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1; exact Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj) |>.trans (by simp)

/-- **Vertical partial derivative of `planarPointVortexHamiltonian`:**
$\frac{\partial \mathcal{H}}{\partial y_j}(z) = \Gamma_j \mathrm{Re}\!\left(\frac{1}{2}
V_\Gamma(z)_j\right)$ at collision-free $z$. -/
theorem vortexPartialY_planarPointVortexHamiltonian (N : ℕ) (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : Pairwise fun j k ↦ z j ≠ z k) (j : Fin N) :
    vortexPartialY (planarPointVortexHamiltonian N Γ) z j =
      Γ j * ((1 / 2 : ℝ) • kirchhoffVelocity Γ z j).re := by
  rw [vortexPartialY_eq_fderiv (differentiableAt_planarPointVortexHamiltonian N Γ hz),
    fderiv_hamiltonian_single N Γ hz j Complex.I]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.smul_re, smul_eq_mul]; ring

/-- **Horizontal partial derivative of `planarPointVortexHamiltonian`:**
$\frac{\partial \mathcal{H}}{\partial x_j}(z) = -\Gamma_j \mathrm{Im}\!\left(\frac{1}{2}
V_\Gamma(z)_j\right)$ at collision-free $z$. -/
theorem vortexPartialX_planarPointVortexHamiltonian (N : ℕ) (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : Pairwise fun j k ↦ z j ≠ z k) (j : Fin N) :
    vortexPartialX (planarPointVortexHamiltonian N Γ) z j =
      -Γ j * ((1 / 2 : ℝ) • kirchhoffVelocity Γ z j).im := by
  rw [vortexPartialX_eq_fderiv (differentiableAt_planarPointVortexHamiltonian N Γ hz),
    fderiv_hamiltonian_single N Γ hz j 1]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.smul_im, smul_eq_mul]; ring

/-- Coordinate Hamiltonian ODE system for $N$ planar point vortices on $J \subseteq \mathbb{R}$:
positions are pairwise distinct on $J$ and satisfy $\Gamma_j \dot{x}_j = \partial_{y_j}
\mathcal{H}$, $\Gamma_j \dot{y}_j = -\partial_{x_j} \mathcal{H}$ within $J$. -/
def IsPlanarPointVortexSystemOn (N : ℕ) (Γ : Fin N → ℝ) (J : Set ℝ) (z : ℝ → Fin N → ℂ) : Prop :=
  (∀ t ∈ J, Pairwise fun j k ↦ z t j ≠ z t k) ∧
    ∀ t ∈ J, ∀ j : Fin N, ∃ v : ℂ, HasDerivWithinAt (fun s ↦ z s j) v J t ∧
      Γ j * v.re = vortexPartialY (planarPointVortexHamiltonian N Γ) (z t) j ∧
      Γ j * v.im = -vortexPartialX (planarPointVortexHamiltonian N Γ) (z t) j

/-- Definitional unfolding of `IsPlanarPointVortexSystemOn`. -/
theorem isPlanarPointVortexSystemOn_def (N : ℕ) (Γ : Fin N → ℝ) (J : Set ℝ)
    (z : ℝ → Fin N → ℂ) :
    IsPlanarPointVortexSystemOn N Γ J z ↔ (∀ t ∈ J, Pairwise fun j k ↦ z t j ≠ z t k) ∧
      ∀ t ∈ J, ∀ j : Fin N, ∃ v : ℂ, HasDerivWithinAt (fun s ↦ z s j) v J t ∧
        Γ j * v.re = vortexPartialY (planarPointVortexHamiltonian N Γ) (z t) j ∧
        Γ j * v.im = -vortexPartialX (planarPointVortexHamiltonian N Γ) (z t) j := Iff.rfl

@[simp, grind =]
theorem isPlanarPointVortexSystemOn_iff {N : ℕ} {Γ : Fin N → ℝ} {J : Set ℝ}
    {z : ℝ → Fin N → ℂ} :
    IsPlanarPointVortexSystemOn N Γ J z ↔ (∀ t ∈ J, Pairwise fun j k ↦ z t j ≠ z t k) ∧
      ∀ t ∈ J, ∀ j : Fin N, ∃ v : ℂ, HasDerivWithinAt (fun s ↦ z s j) v J t ∧
        Γ j * v.re = vortexPartialY (planarPointVortexHamiltonian N Γ) (z t) j ∧
        Γ j * v.im = -vortexPartialX (planarPointVortexHamiltonian N Γ) (z t) j := Iff.rfl

private lemma isPlanarPointVortexSystemOn_of_velocity {N : ℕ} {Γ : Fin N → ℝ}
    {J : Set ℝ} {z : ℝ → Fin N → ℂ} (hpw : ∀ t ∈ J, Pairwise fun j k ↦ z t j ≠ z t k)
    (hvel : ∀ t ∈ J, ∀ j : Fin N,
      HasDerivWithinAt (fun s ↦ z s j) ((1 / 2 : ℝ) • kirchhoffVelocity Γ (z t) j) J t) :
    IsPlanarPointVortexSystemOn N Γ J z :=
  ⟨hpw, fun t ht j ↦ ⟨(1 / 2 : ℝ) • kirchhoffVelocity Γ (z t) j, hvel t ht j,
    (vortexPartialY_planarPointVortexHamiltonian N Γ (hpw t ht) j).symm,
    by rw [vortexPartialX_planarPointVortexHamiltonian N Γ (hpw t ht) j]; ring⟩⟩

/-- **Velocity characterization of `IsPlanarPointVortexSystemOn`.** When $\Gamma_j \neq 0$ for all
$j$, `IsPlanarPointVortexSystemOn` is equivalent to $\dot{z}_j = \frac{1}{2} V_\Gamma(z)_j$. -/
theorem isPlanarPointVortexSystemOn_iff_velocity {N : ℕ} {Γ : Fin N → ℝ}
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) {J : Set ℝ} {z : ℝ → Fin N → ℂ} :
    IsPlanarPointVortexSystemOn N Γ J z ↔ (∀ t ∈ J, Pairwise fun j k ↦ z t j ≠ z t k) ∧
      ∀ t ∈ J, ∀ j : Fin N,
        HasDerivWithinAt (fun s ↦ z s j) ((1 / 2 : ℝ) • kirchhoffVelocity Γ (z t) j) J t := by
  refine ⟨fun hz ↦ ⟨hz.1, fun t ht j ↦ ?_⟩,
    fun ⟨hpw, hvel⟩ ↦ isPlanarPointVortexSystemOn_of_velocity hpw hvel⟩
  rcases hz.2 t ht j with ⟨v, hv, hre, him⟩
  rw [vortexPartialY_planarPointVortexHamiltonian N Γ (hz.1 t ht) j] at hre
  rw [vortexPartialX_planarPointVortexHamiltonian N Γ (hz.1 t ht) j, neg_mul, neg_neg] at him
  exact Complex.ext (mul_left_cancel₀ (hΓ j) hre) (mul_left_cancel₀ (hΓ j) him) ▸ hv

private lemma isPlanarPointVortexSystemOn_iff_kirchhoff_half {N : ℕ} {Γ : Fin N → ℝ}
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) {J : Set ℝ} {z : ℝ → Fin N → ℂ} :
    IsPlanarPointVortexSystemOn N Γ J z ↔
      IsKirchhoffVortexTrajectoryOn ((1 / 2 : ℝ) • Γ) J z := by
  rw [isPlanarPointVortexSystemOn_iff_velocity hΓ, isKirchhoffVortexTrajectoryOn_iff]
  have hvel_eq : ∀ (w : Fin N → ℂ) (j : Fin N),
      (1 / 2 : ℝ) • kirchhoffVelocity Γ w j = kirchhoffVelocity ((1 / 2 : ℝ) • Γ) w j := by
    intro w j; rw [kirchhoffVelocity_apply, kirchhoffVelocity_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_eq_mul, smul_smul]
  simp_rw [hvel_eq]

/-- **Global time-rescaling equivalence with `IsKirchhoffVortexTrajectoryOn`.** When $\Gamma_j \neq
0$ for all $j$, $z$ solves `IsPlanarPointVortexSystemOn N Γ Set.univ z` if and only if
$s \mapsto z(2 s)$ solves `IsKirchhoffVortexTrajectoryOn Γ Set.univ`. -/
theorem isPlanarPointVortexSystemOn_univ_iff_kirchhoff {N : ℕ} {Γ : Fin N → ℝ}
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) {z : ℝ → Fin N → ℂ} :
    IsPlanarPointVortexSystemOn N Γ univ z ↔
      IsKirchhoffVortexTrajectoryOn Γ univ (fun s ↦ z (2 * s)) := by
  rw [isPlanarPointVortexSystemOn_iff_velocity hΓ, isKirchhoffVortexTrajectoryOn_univ_iff]
  simp only [mem_univ, forall_const, hasDerivWithinAt_univ]
  refine ⟨fun ⟨hpw, hvel⟩ ↦ ⟨fun s ↦ hpw (2 * s), fun s j ↦ ?_⟩,
    fun ⟨hpw, hvel⟩ ↦ ⟨fun t ↦ ?_, fun t j ↦ ?_⟩⟩
  · have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    refine ((hvel (2 * s) j).scomp s h2).congr_deriv ?_
    rw [smul_smul]; norm_num
  · simpa [show 2 * (t / 2) = t by ring] using hpw (t / 2)
  · have hhalf : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) t := by
      simpa [div_eq_inv_mul] using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
    have hcomp := (hvel (t / 2) j).scomp t hhalf
    have hfun : ((fun s ↦ z (2 * s) j) ∘ fun r : ℝ ↦ r / 2) = fun r : ℝ ↦ z r j := by
      ext r; simp only [Function.comp_apply]; congr 1; ring
    rwa [hfun, show 2 * (t / 2) = t by ring] at hcomp

/-! ### Weighted Poisson bracket, $E(2)$ invariance, and commuting Noether first integrals -/

/-- Circulation-weighted standard Poisson bracket on $(\mathbb{R}^2)^N \cong \mathbb{C}^N$:
$\{F, G\}_\Gamma(z) = \sum_{j=1}^N \Gamma_j^{-1} (\partial_{x_j} F \, \partial_{y_j} G -
\partial_{y_j} F \, \partial_{x_j} G)$. -/
def weightedVortexBracket (N : ℕ) (Γ : Fin N → ℝ)
    (F G : (Fin N → ℂ) → ℝ) (z : Fin N → ℂ) : ℝ :=
  ∑ j : Fin N, (Γ j)⁻¹ *
    (vortexPartialX F z j * vortexPartialY G z j - vortexPartialY F z j * vortexPartialX G z j)

/-- Definitional unfolding of `weightedVortexBracket`. -/
theorem weightedVortexBracket_def (N : ℕ) (Γ : Fin N → ℝ)
    (F G : (Fin N → ℂ) → ℝ) (z : Fin N → ℂ) :
    weightedVortexBracket N Γ F G z = ∑ j : Fin N, (Γ j)⁻¹ *
      (vortexPartialX F z j * vortexPartialY G z j -
        vortexPartialY F z j * vortexPartialX G z j) := rfl

@[simp, grind =]
theorem weightedVortexBracket_apply (N : ℕ) (Γ : Fin N → ℝ)
    (F G : (Fin N → ℂ) → ℝ) (z : Fin N → ℂ) :
    weightedVortexBracket N Γ F G z = ∑ j : Fin N, (Γ j)⁻¹ *
      (vortexPartialX F z j * vortexPartialY G z j -
        vortexPartialY F z j * vortexPartialX G z j) := rfl

/-- **Skew-symmetry of `weightedVortexBracket`:** $\{F, G\}_\Gamma = -\{G, F\}_\Gamma$. -/
theorem weightedVortexBracket_anticomm (N : ℕ) (Γ : Fin N → ℝ)
    (F G : (Fin N → ℂ) → ℝ) (z : Fin N → ℂ) :
    weightedVortexBracket N Γ F G z = -weightedVortexBracket N Γ G F z := by
  rw [weightedVortexBracket_apply, weightedVortexBracket_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every observable commutes with itself under `weightedVortexBracket`: $\{F, F\}_\Gamma = 0$. -/
theorem weightedVortexBracket_self (N : ℕ) (Γ : Fin N → ℝ)
    (F : (Fin N → ℂ) → ℝ) (z : Fin N → ℂ) :
    weightedVortexBracket N Γ F F z = 0 := by
  rw [weightedVortexBracket_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- **Poisson-bracket evolution of differentiable observables** along `IsPlanarPointVortexSystemOn`
when $\Gamma_j \neq 0$ for all $j$: $\dot{F}(z(t)) = \{F, \mathcal{H}\}_\Gamma(z(t))$. -/
theorem IsPlanarPointVortexSystemOn.hasDerivWithinAt_comp {N : ℕ} {Γ : Fin N → ℝ}
    {J : Set ℝ} {z : ℝ → Fin N → ℂ} (hz : IsPlanarPointVortexSystemOn N Γ J z)
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) {t : ℝ} (ht : t ∈ J)
    {F : (Fin N → ℂ) → ℝ} (hF : DifferentiableAt ℝ F (z t)) :
    HasDerivWithinAt (fun s ↦ F (z s))
      (weightedVortexBracket N Γ F (planarPointVortexHamiltonian N Γ) (z t)) J t := by
  have hvel := (isPlanarPointVortexSystemOn_iff_velocity hΓ).mp hz
  refine (hF.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mpr (hvel.2 t ht))).congr_deriv ?_
  rw [fderiv_apply_eq_sum_vortexPartial hF, weightedVortexBracket_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vortexPartialY_planarPointVortexHamiltonian N Γ (hz.1 t ht) j,
    vortexPartialX_planarPointVortexHamiltonian N Γ (hz.1 t ht) j]
  have hj : Γ j ≠ 0 := hΓ j
  field_simp; ring

/-- **Translational invariance of `planarPointVortexHamiltonian`.** -/
theorem planarPointVortexHamiltonian_add_const (N : ℕ) (Γ : Fin N → ℝ)
    (z : Fin N → ℂ) (w : ℂ) :
    planarPointVortexHamiltonian N Γ (fun j ↦ z j + w) = planarPointVortexHamiltonian N Γ z := by
  simp only [planarPointVortexHamiltonian_apply, add_sub_add_right_eq_sub]

/-- **Rotational $SO(2)$ invariance of `planarPointVortexHamiltonian`.** -/
theorem planarPointVortexHamiltonian_exp_mul_I (N : ℕ) (Γ : Fin N → ℝ)
    (z : Fin N → ℂ) (θ : ℝ) :
    planarPointVortexHamiltonian N Γ
      (fun j ↦ Complex.exp (Complex.ofReal θ * Complex.I) * z j) =
      planarPointVortexHamiltonian N Γ z := by
  rw [planarPointVortexHamiltonian_apply, planarPointVortexHamiltonian_apply]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Horizontal linear impulse observable $P_x(z) = \mathrm{Re}(M_\Gamma(z))$. -/
def linearImpulseX (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ := (linearImpulse Γ z).re

/-- Definitional unfolding of `linearImpulseX`. -/
theorem linearImpulseX_def (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    linearImpulseX N Γ z = (linearImpulse Γ z).re := rfl

@[simp, grind =]
theorem linearImpulseX_apply (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    linearImpulseX N Γ z = (linearImpulse Γ z).re := rfl

/-- Vertical linear impulse observable $P_y(z) = \mathrm{Im}(M_\Gamma(z))$. -/
def linearImpulseY (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ := (linearImpulse Γ z).im

/-- Definitional unfolding of `linearImpulseY`. -/
theorem linearImpulseY_def (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    linearImpulseY N Γ z = (linearImpulse Γ z).im := rfl

@[simp, grind =]
theorem linearImpulseY_apply (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    linearImpulseY N Γ z = (linearImpulse Γ z).im := rfl

/-- Squared Euclidean norm of the linear impulse $\|M_\Gamma(z)\|^2 = P_x(z)^2 + P_y(z)^2$. -/
def linearImpulseNormSq (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ := ‖linearImpulse Γ z‖ ^ 2

/-- Definitional unfolding of `linearImpulseNormSq`. -/
theorem linearImpulseNormSq_def (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    linearImpulseNormSq N Γ z = ‖linearImpulse Γ z‖ ^ 2 := rfl

@[simp, grind =]
theorem linearImpulseNormSq_apply (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    linearImpulseNormSq N Γ z = ‖linearImpulse Γ z‖ ^ 2 := rfl

private lemma hasFDerivAt_sum_clm (N : ℕ) (Γ : Fin N → ℝ) (φ : ℂ →L[ℝ] ℝ) (z : Fin N → ℂ) :
    HasFDerivAt (fun w : Fin N → ℂ ↦ ∑ k : Fin N, Γ k * φ (w k))
      (∑ k : Fin N, Γ k • φ.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k)) z :=
  HasFDerivAt.fun_sum fun k _ ↦
    (φ.hasFDerivAt.comp z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k).hasFDerivAt).const_mul (Γ k)

private lemma fderiv_sum_clm_single (N : ℕ) (Γ : Fin N → ℝ) (φ : ℂ →L[ℝ] ℝ)
    (z : Fin N → ℂ) (j : Fin N) (u : ℂ) :
    fderiv ℝ (fun w : Fin N → ℂ ↦ ∑ k : Fin N, Γ k * φ (w k)) z (Pi.single j u) = Γ j * φ u := by
  rw [(hasFDerivAt_sum_clm N Γ φ z).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj) |>.trans (by simp)

private lemma linearImpulseX_eq_sum (N : ℕ) (Γ : Fin N → ℝ) :
    linearImpulseX N Γ = fun w ↦ ∑ k : Fin N, Γ k * Complex.reCLM (w k) := by
  ext w; simp [linearImpulseX_apply, linearImpulse_apply]

private lemma linearImpulseY_eq_sum (N : ℕ) (Γ : Fin N → ℝ) :
    linearImpulseY N Γ = fun w ↦ ∑ k : Fin N, Γ k * Complex.imCLM (w k) := by
  ext w; simp [linearImpulseY_apply, linearImpulse_apply]

private lemma vortexPartial_linearImpulse (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) (j : Fin N) :
    vortexPartialX (linearImpulseX N Γ) z j = Γ j ∧
      vortexPartialY (linearImpulseX N Γ) z j = 0 ∧
      vortexPartialX (linearImpulseY N Γ) z j = 0 ∧
      vortexPartialY (linearImpulseY N Γ) z j = Γ j := by
  have hdx : DifferentiableAt ℝ (linearImpulseX N Γ) z :=
    linearImpulseX_eq_sum N Γ ▸ (hasFDerivAt_sum_clm N Γ Complex.reCLM z).differentiableAt
  have hdy : DifferentiableAt ℝ (linearImpulseY N Γ) z :=
    linearImpulseY_eq_sum N Γ ▸ (hasFDerivAt_sum_clm N Γ Complex.imCLM z).differentiableAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vortexPartialX_eq_fderiv hdx, linearImpulseX_eq_sum, fderiv_sum_clm_single]; simp
  · rw [vortexPartialY_eq_fderiv hdx, linearImpulseX_eq_sum, fderiv_sum_clm_single]; simp
  · rw [vortexPartialX_eq_fderiv hdy, linearImpulseY_eq_sum, fderiv_sum_clm_single]; simp
  · rw [vortexPartialY_eq_fderiv hdy, linearImpulseY_eq_sum, fderiv_sum_clm_single]; simp

private lemma vortexPartial_linearImpulseNormSq (N : ℕ) (Γ : Fin N → ℝ)
    (z : Fin N → ℂ) (j : Fin N) :
    vortexPartialX (linearImpulseNormSq N Γ) z j = 2 * Γ j * linearImpulseX N Γ z ∧
      vortexPartialY (linearImpulseNormSq N Γ) z j = 2 * Γ j * linearImpulseY N Γ z := by
  have hx := (linearImpulseX_eq_sum N Γ ▸
    (hasFDerivAt_sum_clm N Γ Complex.reCLM z).differentiableAt).hasFDerivAt
  have hy := (linearImpulseY_eq_sum N Γ ▸
    (hasFDerivAt_sum_clm N Γ Complex.imCLM z).differentiableAt).hasFDerivAt
  have hfun : linearImpulseNormSq N Γ = fun w ↦
      linearImpulseX N Γ w * linearImpulseX N Γ w +
        linearImpulseY N Γ w * linearImpulseY N Γ w := by
    ext w; rw [linearImpulseNormSq_apply, linearImpulseX_apply, linearImpulseY_apply,
      Complex.sq_norm, Complex.normSq_apply]
  have hd : HasFDerivAt (linearImpulseNormSq N Γ)
      ((2 * linearImpulseX N Γ z) • fderiv ℝ (linearImpulseX N Γ) z +
        (2 * linearImpulseY N Γ z) • fderiv ℝ (linearImpulseY N Γ) z) z := by
    rw [hfun]; refine ((hx.fun_mul hx).add (hy.fun_mul hy)).congr_fderiv ?_
    ext dz; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  obtain ⟨hxx, hyx, hxy, hyy⟩ := vortexPartial_linearImpulse N Γ z j
  refine ⟨?_, ?_⟩
  · rw [vortexPartialX_eq_fderiv hd.differentiableAt, hd.fderiv, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← vortexPartialX_eq_fderiv hx.differentiableAt,
      ← vortexPartialX_eq_fderiv hy.differentiableAt, hxx, hxy]; ring
  · rw [vortexPartialY_eq_fderiv hd.differentiableAt, hd.fderiv, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← vortexPartialY_eq_fderiv hx.differentiableAt,
      ← vortexPartialY_eq_fderiv hy.differentiableAt, hyx, hyy]; ring

private lemma vortexPartial_angularImpulse (N : ℕ) (Γ : Fin N → ℝ) (z : Fin N → ℂ) (j : Fin N) :
    vortexPartialX (angularImpulse (ι := Fin N) Γ) z j = 2 * Γ j * (z j).re ∧
      vortexPartialY (angularImpulse (ι := Fin N) Γ) z j = 2 * Γ j * (z j).im := by
  let P : Fin N → (Fin N → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ)
  have hd : HasFDerivAt (angularImpulse (ι := Fin N) Γ)
      (∑ k : Fin N, (2 * Γ k) • (innerSL ℝ (z k)).comp (P k)) z := by
    rw [funext (angularImpulse_apply Γ)]
    have hterm : ∀ k : Fin N, HasFDerivAt (fun w : Fin N → ℂ ↦ Γ k * ‖w k‖ ^ 2)
        ((Γ k) • (2 • innerSL ℝ (z k)).comp (P k)) z := fun k ↦ by
      have hn : HasFDerivAt (fun u : ℂ ↦ ‖u‖ ^ 2) (2 • innerSL ℝ (z k)) (z k) := by
        simpa only [id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
          (hasFDerivAt_id (z k)).norm_sq
      exact (hn.comp z (P k).hasFDerivAt).const_mul (Γ k)
    refine (HasFDerivAt.fun_sum fun k _ ↦ hterm k).congr_fderiv ?_
    ext dz; simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, P,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsingle : ∀ u : ℂ, fderiv ℝ (angularImpulse (ι := Fin N) Γ) z (Pi.single j u) =
      2 * Γ j * ⟪z j, u⟫_ℝ := fun u ↦ by
    rw [hd.fderiv]; simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, P,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
    exact Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj) |>.trans (by simp)
  exact ⟨by rw [vortexPartialX_eq_fderiv hd.differentiableAt, hsingle]; simp [Complex.inner],
    by rw [vortexPartialY_eq_fderiv hd.differentiableAt, hsingle]; simp [Complex.inner]⟩

/-- **Conservation of `planarPointVortexHamiltonian`** along `IsPlanarPointVortexSystemOn` on any
convex time set $J$ when $\Gamma_j \neq 0$ for all $j$. -/
theorem IsPlanarPointVortexSystemOn.planarPointVortexHamiltonian_eq {N : ℕ} {Γ : Fin N → ℝ}
    {J : Set ℝ} {z : ℝ → Fin N → ℂ} (hz : IsPlanarPointVortexSystemOn N Γ J z)
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    planarPointVortexHamiltonian N Γ (z t₁) = planarPointVortexHamiltonian N Γ (z t₂) := by
  have hderiv : ∀ t ∈ J,
      HasDerivWithinAt (fun s ↦ planarPointVortexHamiltonian N Γ (z s)) 0 J t := fun t ht ↦ by
    have hd := hz.hasDerivWithinAt_comp hΓ ht
      (differentiableAt_planarPointVortexHamiltonian N Γ (hz.1 t ht))
    rwa [weightedVortexBracket_self] at hd
  exact hJ.isPreconnected.eq_of_hasDerivWithinAt_zero hderiv ht₁ ht₂

/-- **Conservation of complex linear impulse** along `IsPlanarPointVortexSystemOn` on any convex
time set $J$ when $\Gamma_j \neq 0$ for all $j$. -/
theorem IsPlanarPointVortexSystemOn.linearImpulse_eq {N : ℕ} {Γ : Fin N → ℝ}
    {J : Set ℝ} {z : ℝ → Fin N → ℂ} (hz : IsPlanarPointVortexSystemOn N Γ J z)
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    linearImpulse Γ (z t₁) = linearImpulse Γ (z t₂) := by
  have hk := ((isPlanarPointVortexSystemOn_iff_kirchhoff_half hΓ).mp hz).linearImpulse_eq hJ ht₁ ht₂
  have hscale : ∀ w : Fin N → ℂ,
      linearImpulse ((1 / 2 : ℝ) • Γ) w = (1 / 2 : ℝ) • linearImpulse Γ w := fun w ↦ by
    rw [linearImpulse_apply, linearImpulse_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.smul_apply, smul_eq_mul, smul_smul]
  rw [hscale, hscale] at hk
  exact smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) hk

/-- **Conservation of angular impulse** along `IsPlanarPointVortexSystemOn` on any convex time set
$J$ when $\Gamma_j \neq 0$ for all $j$. -/
theorem IsPlanarPointVortexSystemOn.angularImpulse_eq {N : ℕ} {Γ : Fin N → ℝ}
    {J : Set ℝ} {z : ℝ → Fin N → ℂ} (hz : IsPlanarPointVortexSystemOn N Γ J z)
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    angularImpulse Γ (z t₁) = angularImpulse Γ (z t₂) := by
  have hk :=
    ((isPlanarPointVortexSystemOn_iff_kirchhoff_half hΓ).mp hz).angularImpulse_eq hJ ht₁ ht₂
  have hscale : ∀ w : Fin N → ℂ,
      angularImpulse ((1 / 2 : ℝ) • Γ) w = (1 / 2 : ℝ) * angularImpulse Γ w := fun w ↦ by
    rw [angularImpulse_apply, angularImpulse_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.smul_apply]; ring
  rw [hscale, hscale] at hk; linarith

/-- **Poisson bracket of horizontal and vertical linear impulses:**
$\{P_x, P_y\}_\Gamma(z) = \Gamma_{\mathrm{tot}}$ when $\Gamma_j \neq 0$ for all $j$. -/
theorem weightedVortexBracket_linearImpulseX_linearImpulseY {N : ℕ} {Γ : Fin N → ℝ}
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) (z : Fin N → ℂ) :
    weightedVortexBracket N Γ (linearImpulseX N Γ) (linearImpulseY N Γ) z =
      totalCirculation Γ := by
  rw [weightedVortexBracket_apply, totalCirculation_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨hxx, hyx, hxy, hyy⟩ := vortexPartial_linearImpulse N Γ z j
  have hj : Γ j ≠ 0 := hΓ j
  rw [hxx, hyy, hyx, hxy]; field_simp; ring

/-- **Involution of squared linear impulse and the Hamiltonian:**
$\{\|M_\Gamma\|^2, \mathcal{H}\}_\Gamma(z) = 0$ when $\Gamma_j \neq 0$ and $z$ is collision-free.
-/
theorem weightedVortexBracket_linearImpulseNormSq_hamiltonian {N : ℕ} {Γ : Fin N → ℝ}
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) {z : Fin N → ℂ} (hz : Pairwise fun j k ↦ z j ≠ z k) :
    weightedVortexBracket N Γ (linearImpulseNormSq N Γ)
      (planarPointVortexHamiltonian N Γ) z = 0 := by
  rw [weightedVortexBracket_apply]
  have hx0 : (∑ j : Fin N, Γ j * ((1 / 2 : ℝ) • kirchhoffVelocity Γ z j).re) = 0 := by
    have h := congr_arg Complex.re (sum_smul_kirchhoffVelocity_eq_zero Γ z)
    simp only [Complex.re_sum, Complex.smul_re, Complex.zero_re, smul_eq_mul] at h ⊢
    calc (∑ j : Fin N, Γ j * ((1 / 2 : ℝ) * (kirchhoffVelocity Γ z j).re))
        = (1 / 2 : ℝ) * ∑ j : Fin N, Γ j * (kirchhoffVelocity Γ z j).re := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [h, mul_zero]
  have hy0 : (∑ j : Fin N, Γ j * ((1 / 2 : ℝ) • kirchhoffVelocity Γ z j).im) = 0 := by
    have h := congr_arg Complex.im (sum_smul_kirchhoffVelocity_eq_zero Γ z)
    simp only [Complex.im_sum, Complex.smul_im, Complex.zero_im, smul_eq_mul] at h ⊢
    calc (∑ j : Fin N, Γ j * ((1 / 2 : ℝ) * (kirchhoffVelocity Γ z j).im))
        = (1 / 2 : ℝ) * ∑ j : Fin N, Γ j * (kirchhoffVelocity Γ z j).im := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [h, mul_zero]
  have hterm : ∀ j : Fin N, (Γ j)⁻¹ * (vortexPartialX (linearImpulseNormSq N Γ) z j *
        vortexPartialY (planarPointVortexHamiltonian N Γ) z j -
      vortexPartialY (linearImpulseNormSq N Γ) z j *
        vortexPartialX (planarPointVortexHamiltonian N Γ) z j) =
      2 * linearImpulseX N Γ z * (Γ j * ((1 / 2 : ℝ) • kirchhoffVelocity Γ z j).re) +
        2 * linearImpulseY N Γ z * (Γ j * ((1 / 2 : ℝ) • kirchhoffVelocity Γ z j).im) := fun j ↦ by
    obtain ⟨hnx, hny⟩ := vortexPartial_linearImpulseNormSq N Γ z j
    have hj : Γ j ≠ 0 := hΓ j
    rw [hnx, hny, vortexPartialY_planarPointVortexHamiltonian N Γ hz j,
      vortexPartialX_planarPointVortexHamiltonian N Γ hz j]; field_simp; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hx0, hy0]; ring

/-- **Involution of angular impulse and the Hamiltonian:**
$\{L_\Gamma, \mathcal{H}\}_\Gamma(z) = 0$ when $\Gamma_j \neq 0$ and $z$ is collision-free. -/
theorem weightedVortexBracket_angularImpulse_hamiltonian {N : ℕ} {Γ : Fin N → ℝ}
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) {z : Fin N → ℂ} (hz : Pairwise fun j k ↦ z j ≠ z k) :
    weightedVortexBracket N Γ (angularImpulse Γ) (planarPointVortexHamiltonian N Γ) z = 0 := by
  rw [weightedVortexBracket_apply]
  have hsum : (∑ j : Fin N, (Γ j)⁻¹ * (vortexPartialX (angularImpulse Γ) z j *
        vortexPartialY (planarPointVortexHamiltonian N Γ) z j -
      vortexPartialY (angularImpulse Γ) z j *
        vortexPartialX (planarPointVortexHamiltonian N Γ) z j)) =
      ∑ j : Fin N, Γ j * ⟪z j, kirchhoffVelocity Γ z j⟫_ℝ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨hlx, hly⟩ := vortexPartial_angularImpulse N Γ z j
    rw [hlx, hly, vortexPartialY_planarPointVortexHamiltonian N Γ hz j,
      vortexPartialX_planarPointVortexHamiltonian N Γ hz j]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    have hj : Γ j ≠ 0 := hΓ j
    field_simp
  rw [hsum, sum_mul_inner_kirchhoffVelocity_eq_zero]

/-- **Involution of squared linear impulse and angular impulse:**
$\{\|M_\Gamma\|^2, L_\Gamma\}_\Gamma(z) = 0$ when $\Gamma_j \neq 0$ for all $j$. -/
theorem weightedVortexBracket_linearImpulseNormSq_angularImpulse {N : ℕ} {Γ : Fin N → ℝ}
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) (z : Fin N → ℂ) :
    weightedVortexBracket N Γ (linearImpulseNormSq N Γ) (angularImpulse Γ) z = 0 := by
  rw [weightedVortexBracket_apply]
  have hterm : ∀ j : Fin N, (Γ j)⁻¹ * (vortexPartialX (linearImpulseNormSq N Γ) z j *
        vortexPartialY (angularImpulse Γ) z j -
      vortexPartialY (linearImpulseNormSq N Γ) z j *
        vortexPartialX (angularImpulse Γ) z j) =
      4 * linearImpulseX N Γ z * (Γ j * (z j).im) -
        4 * linearImpulseY N Γ z * (Γ j * (z j).re) := fun j ↦ by
    obtain ⟨hnx, hny⟩ := vortexPartial_linearImpulseNormSq N Γ z j
    obtain ⟨hlx, hly⟩ := vortexPartial_angularImpulse N Γ z j
    have hj : Γ j ≠ 0 := hΓ j
    rw [hnx, hny, hlx, hly]; field_simp; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hx : ∑ j : Fin N, Γ j * (z j).re = linearImpulseX N Γ z := by
    simp [linearImpulseX_apply, linearImpulse_apply]
  have hy : ∑ j : Fin N, Γ j * (z j).im = linearImpulseY N Γ z := by
    simp [linearImpulseY_apply, linearImpulse_apply]
  rw [hx, hy]; ring

/-! ### Helmholtz's $N = 1$ and $N = 2$ theorems: rest, vorticity center, rotation, and dipole -/

/-- **Helmholtz's $N = 1$ theorem (stationary solutions):** every constant configuration
$t \mapsto z_0$ solves `IsPlanarPointVortexSystemOn 1 Γ Set.univ`. -/
theorem isPlanarPointVortexSystemOn_one_const (Γ : Fin 1 → ℝ) (z₀ : Fin 1 → ℂ) :
    IsPlanarPointVortexSystemOn 1 Γ univ (fun _ ↦ z₀) := by
  refine isPlanarPointVortexSystemOn_of_velocity
    (fun _ _ j k hjk ↦ absurd (Subsingleton.elim j k) hjk) fun t _ j ↦ ?_
  have hv : kirchhoffVelocity Γ z₀ j = 0 := by
    rw [kirchhoffVelocity_apply, Fintype.sum_subsingleton _ j, sub_self,
      planarBiotSavartKernel_zero, smul_zero]
  rw [hv, smul_zero, hasDerivWithinAt_univ]; exact hasDerivAt_const t (z₀ j)

/-- **Helmholtz's $N = 1$ theorem (stationarity of every solution):** for $\Gamma_0 \neq 0$, every
solution of `IsPlanarPointVortexSystemOn 1 Γ J z` on convex $J$ satisfies $z(t_1)_0 = z(t_2)_0$. -/
theorem IsPlanarPointVortexSystemOn.eq_of_one {Γ : Fin 1 → ℝ} (hΓ : Γ 0 ≠ 0)
    {J : Set ℝ} {z : ℝ → Fin 1 → ℂ} (hz : IsPlanarPointVortexSystemOn 1 Γ J z)
    (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    z t₁ 0 = z t₂ 0 := by
  have hvel := (isPlanarPointVortexSystemOn_iff_velocity
    (fun j ↦ Subsingleton.elim j 0 ▸ hΓ)).mp hz
  have hderiv : ∀ t ∈ J, HasDerivWithinAt (fun s ↦ z s 0) 0 J t := fun t ht ↦ by
    have hv : kirchhoffVelocity Γ (z t) 0 = 0 := by
      rw [kirchhoffVelocity_apply, Fintype.sum_subsingleton _ 0, sub_self,
        planarBiotSavartKernel_zero, smul_zero]
    have hd := hvel.2 t ht 0; rwa [hv, smul_zero] at hd
  exact hJ.isPreconnected.eq_of_hasDerivWithinAt_zero hderiv ht₁ ht₂

/-- Center of vorticity $z_c = \frac{\Gamma_0 z_0 + \Gamma_1 z_1}{\Gamma_0 + \Gamma_1}$ of two
planar point vortices. -/
def vorticityCenter (Γ₀ Γ₁ : ℝ) (z₀ z₁ : ℂ) : ℂ := (Γ₀ + Γ₁)⁻¹ • (Γ₀ • z₀ + Γ₁ • z₁)

/-- Definitional unfolding of `vorticityCenter`. -/
theorem vorticityCenter_def (Γ₀ Γ₁ : ℝ) (z₀ z₁ : ℂ) :
    vorticityCenter Γ₀ Γ₁ z₀ z₁ = (Γ₀ + Γ₁)⁻¹ • (Γ₀ • z₀ + Γ₁ • z₁) := rfl

/-- For equal nonzero vortex strengths $\gamma \neq 0$, `vorticityCenter` is the midpoint. -/
@[simp]
theorem vorticityCenter_self {γ : ℝ} (hγ : γ ≠ 0) (z₀ z₁ : ℂ) :
    vorticityCenter γ γ z₀ z₁ = (2 : ℝ)⁻¹ • (z₀ + z₁) := by
  rw [vorticityCenter_def, ← smul_add, smul_smul, ← two_mul]; congr 1; field_simp

private lemma vorticityCenter_eq_lineMap {Γ₀ Γ₁ : ℝ} (hsum : Γ₀ + Γ₁ ≠ 0) (z₀ z₁ : ℂ) :
    vorticityCenter Γ₀ Γ₁ z₀ z₁ = AffineMap.lineMap z₀ z₁ (Γ₁ / (Γ₀ + Γ₁)) := by
  rw [vorticityCenter_def, AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul]
  rw [show (Γ₀ + Γ₁)⁻¹ * Γ₀ = 1 - Γ₁ / (Γ₀ + Γ₁) by field_simp; ring, div_eq_inv_mul]

/-- **Collinearity of `vorticityCenter`:** for $\Gamma_0 + \Gamma_1 \neq 0$, `vorticityCenter` lies
on the real affine line through $z_0$ and $z_1$. -/
theorem vorticityCenter_mem_affineSpan {Γ₀ Γ₁ : ℝ} (hsum : Γ₀ + Γ₁ ≠ 0) (z₀ z₁ : ℂ) :
    vorticityCenter Γ₀ Γ₁ z₀ z₁ ∈ affineSpan ℝ ({z₀, z₁} : Set ℂ) := by
  rw [vorticityCenter_eq_lineMap hsum]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- **Same-sign open-segment criterion:** for $\Gamma_0 + \Gamma_1 \neq 0$ and $z_0 \neq z_1$,
`vorticityCenter Γ₀ Γ₁ z₀ z₁ ∈ openSegment ℝ z₀ z₁` if and only if $0 < \Gamma_0 \Gamma_1$. -/
theorem vorticityCenter_mem_openSegment_iff {Γ₀ Γ₁ : ℝ} {z₀ z₁ : ℂ}
    (hsum : Γ₀ + Γ₁ ≠ 0) (hne : z₀ ≠ z₁) :
    vorticityCenter Γ₀ Γ₁ z₀ z₁ ∈ openSegment ℝ z₀ z₁ ↔ 0 < Γ₀ * Γ₁ := by
  rw [vorticityCenter_eq_lineMap hsum, openSegment_eq_image_lineMap,
    (AffineMap.lineMap_injective ℝ hne).mem_set_image, mem_Ioo]
  have h1 : 1 - Γ₁ / (Γ₀ + Γ₁) = Γ₀ / (Γ₀ + Γ₁) := by field_simp; ring
  refine ⟨fun ⟨hr0, hr1⟩ ↦ ?_, fun hprod ↦ ?_⟩
  · have hmul := mul_pos (mul_pos (by linarith [sub_pos.mpr hr1] : 0 < Γ₀ / (Γ₀ + Γ₁)) hr0)
      (sq_pos_of_ne_zero hsum)
    rwa [show (Γ₀ / (Γ₀ + Γ₁)) * (Γ₁ / (Γ₀ + Γ₁)) * (Γ₀ + Γ₁) ^ 2 = Γ₀ * Γ₁ by field_simp] at hmul
  · rcases lt_trichotomy Γ₀ 0 with h0neg | rfl | h0pos
    · have hs : Γ₀ + Γ₁ < 0 := by nlinarith
      exact ⟨div_pos_of_neg_of_neg (by nlinarith) hs, by linarith [div_pos_of_neg_of_neg h0neg hs]⟩
    · simp at hprod
    · have hs : 0 < Γ₀ + Γ₁ := by nlinarith
      exact ⟨div_pos (by nlinarith) hs, by linarith [div_pos h0pos hs]⟩

/-- **Opposite-sign exterior criterion:** for $\Gamma_0 + \Gamma_1 \neq 0$ and $z_0 \neq z_1$,
`vorticityCenter Γ₀ Γ₁ z₀ z₁ ∉ segment ℝ z₀ z₁` if and only if $\Gamma_0 \Gamma_1 < 0$. -/
theorem vorticityCenter_notMem_segment_iff {Γ₀ Γ₁ : ℝ} {z₀ z₁ : ℂ}
    (hsum : Γ₀ + Γ₁ ≠ 0) (hne : z₀ ≠ z₁) :
    vorticityCenter Γ₀ Γ₁ z₀ z₁ ∉ segment ℝ z₀ z₁ ↔ Γ₀ * Γ₁ < 0 := by
  suffices hseg : vorticityCenter Γ₀ Γ₁ z₀ z₁ ∈ segment ℝ z₀ z₁ ↔ 0 ≤ Γ₀ * Γ₁ by
    rw [hseg, not_le]
  rw [vorticityCenter_eq_lineMap hsum, segment_eq_image_lineMap,
    (AffineMap.lineMap_injective ℝ hne).mem_set_image, mem_Icc]
  have h1 : 1 - Γ₁ / (Γ₀ + Γ₁) = Γ₀ / (Γ₀ + Γ₁) := by field_simp; ring
  refine ⟨fun ⟨hr0, hr1⟩ ↦ ?_, fun hprod ↦ ?_⟩
  · have hmul := mul_nonneg
      (mul_nonneg (by linarith [sub_nonneg.mpr hr1] : 0 ≤ Γ₀ / (Γ₀ + Γ₁)) hr0)
      (sq_nonneg (Γ₀ + Γ₁))
    rwa [show (Γ₀ / (Γ₀ + Γ₁)) * (Γ₁ / (Γ₀ + Γ₁)) * (Γ₀ + Γ₁) ^ 2 = Γ₀ * Γ₁ by field_simp] at hmul
  · rcases lt_or_gt_of_ne hsum with hsneg | hspos
    · exact ⟨div_nonneg_of_nonpos (by nlinarith) hsneg.le,
        by linarith [div_nonneg_of_nonpos (by nlinarith : Γ₀ ≤ 0) hsneg.le]⟩
    · exact ⟨div_nonneg (by nlinarith) hspos.le,
        by linarith [div_nonneg (by nlinarith : 0 ≤ Γ₀) hspos.le]⟩

private lemma pairwise_fin_two_ne {f : Fin 2 → ℂ} (h : f 0 ≠ f 1) :
    Pairwise fun j k ↦ f j ≠ f k := by
  intro j k hjk; fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact h
  · exact h.symm
  · exact absurd rfl hjk

/-- Global Helmholtz trajectory of two planar vortices rotating around `vorticityCenter` with
angular velocity $\omega = \frac{\Gamma_0 + \Gamma_1}{4 \pi \|z_0 - z_1\|^2}$. -/
def helmholtzRotatingPair (Γ₀ Γ₁ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  let c := vorticityCenter Γ₀ Γ₁ z₀ z₁
  let u := Complex.exp (Complex.ofReal ((Γ₀ + Γ₁) / (4 * Real.pi * ‖z₀ - z₁‖ ^ 2) * t) * Complex.I)
  ![c + u * (z₀ - c), c + u * (z₁ - c)]

/-- Definitional unfolding of `helmholtzRotatingPair`. -/
theorem helmholtzRotatingPair_def (Γ₀ Γ₁ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) :
    helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t =
      ![vorticityCenter Γ₀ Γ₁ z₀ z₁ +
          Complex.exp
            (Complex.ofReal ((Γ₀ + Γ₁) / (4 * Real.pi * ‖z₀ - z₁‖ ^ 2) * t) * Complex.I) *
            (z₀ - vorticityCenter Γ₀ Γ₁ z₀ z₁),
        vorticityCenter Γ₀ Γ₁ z₀ z₁ +
          Complex.exp
            (Complex.ofReal ((Γ₀ + Γ₁) / (4 * Real.pi * ‖z₀ - z₁‖ ^ 2) * t) * Complex.I) *
            (z₁ - vorticityCenter Γ₀ Γ₁ z₀ z₁)] := rfl

@[simp, grind =]
theorem helmholtzRotatingPair_apply_zero (Γ₀ Γ₁ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) :
    helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t 0 = vorticityCenter Γ₀ Γ₁ z₀ z₁ +
      Complex.exp (Complex.ofReal ((Γ₀ + Γ₁) / (4 * Real.pi * ‖z₀ - z₁‖ ^ 2) * t) * Complex.I) *
        (z₀ - vorticityCenter Γ₀ Γ₁ z₀ z₁) := rfl

@[simp, grind =]
theorem helmholtzRotatingPair_apply_one (Γ₀ Γ₁ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) :
    helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t 1 = vorticityCenter Γ₀ Γ₁ z₀ z₁ +
      Complex.exp (Complex.ofReal ((Γ₀ + Γ₁) / (4 * Real.pi * ‖z₀ - z₁‖ ^ 2) * t) * Complex.I) *
        (z₁ - vorticityCenter Γ₀ Γ₁ z₀ z₁) := rfl

/-- Initial condition `helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ 0 = ![z₀, z₁]`. -/
@[simp]
theorem helmholtzRotatingPair_zero (Γ₀ Γ₁ : ℝ) (z₀ z₁ : ℂ) :
    helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ 0 = ![z₀, z₁] := by ext j; fin_cases j <;> simp

/-- **Constant distances to `vorticityCenter`** along `helmholtzRotatingPair`. -/
theorem norm_helmholtzRotatingPair_sub_vorticityCenter
    (Γ₀ Γ₁ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) (j : Fin 2) :
    ‖helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t j - vorticityCenter Γ₀ Γ₁ z₀ z₁‖ =
      ‖![z₀, z₁] j - vorticityCenter Γ₀ Γ₁ z₀ z₁‖ := by
  fin_cases j
  · change ‖helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t 0 - vorticityCenter Γ₀ Γ₁ z₀ z₁‖ =
      ‖![z₀, z₁] 0 - vorticityCenter Γ₀ Γ₁ z₀ z₁‖
    simp only [Matrix.cons_val_zero, helmholtzRotatingPair_apply_zero, add_sub_cancel_left,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · change ‖helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t 1 - vorticityCenter Γ₀ Γ₁ z₀ z₁‖ =
      ‖![z₀, z₁] 1 - vorticityCenter Γ₀ Γ₁ z₀ z₁‖
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, helmholtzRotatingPair_apply_one,
      add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Pointwise conservation of `vorticityCenter` along `helmholtzRotatingPair`.** -/
theorem vorticityCenter_helmholtzRotatingPair {Γ₀ Γ₁ : ℝ} (hsum : Γ₀ + Γ₁ ≠ 0)
    (z₀ z₁ : ℂ) (t : ℝ) :
    vorticityCenter Γ₀ Γ₁
      (helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t 0) (helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t 1) =
      vorticityCenter Γ₀ Γ₁ z₀ z₁ := by
  set c := vorticityCenter Γ₀ Γ₁ z₀ z₁
  set u := Complex.exp (Complex.ofReal ((Γ₀ + Γ₁) / (4 * Real.pi * ‖z₀ - z₁‖ ^ 2) * t) * Complex.I)
  have hsumC : (Γ₀ : ℂ) + (Γ₁ : ℂ) ≠ 0 := by exact_mod_cast hsum
  have hc : (Γ₀ : ℂ) * z₀ + (Γ₁ : ℂ) * z₁ = ((Γ₀ : ℂ) + (Γ₁ : ℂ)) * c := by
    simp only [c, vorticityCenter_def, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add]
    field_simp
  rw [vorticityCenter_def, helmholtzRotatingPair_apply_zero, helmholtzRotatingPair_apply_one]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add]
  rw [show (Γ₀ : ℂ) * (c + u * (z₀ - c)) + (Γ₁ : ℂ) * (c + u * (z₁ - c)) =
    ((Γ₀ : ℂ) + (Γ₁ : ℂ)) * c by linear_combination u * hc, inv_mul_cancel_left₀ hsumC]

/-- **Conservation of `vorticityCenter` along any two-vortex solution** on convex $J$. -/
theorem IsPlanarPointVortexSystemOn.vorticityCenter_eq {Γ₀ Γ₁ : ℝ}
    (hΓ₀ : Γ₀ ≠ 0) (hΓ₁ : Γ₁ ≠ 0) {J : Set ℝ} {z : ℝ → Fin 2 → ℂ}
    (hz : IsPlanarPointVortexSystemOn 2 ![Γ₀, Γ₁] J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    vorticityCenter Γ₀ Γ₁ (z t₁ 0) (z t₁ 1) = vorticityCenter Γ₀ Γ₁ (z t₂ 0) (z t₂ 1) := by
  have hΓ : ∀ j : Fin 2, (![Γ₀, Γ₁] : Fin 2 → ℝ) j ≠ 0 := by intro j; fin_cases j <;> assumption
  have hM := hz.linearImpulse_eq hΓ hJ ht₁ ht₂
  simp only [linearImpulse_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hM
  rw [vorticityCenter_def, vorticityCenter_def, hM]

/-- **Helmholtz's $N = 2$ rotating-pair theorem:** for $\Gamma_0 + \Gamma_1 \neq 0$ and
$z_0 \neq z_1$, `helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁` solves
`IsPlanarPointVortexSystemOn 2 ![Γ₀, Γ₁] Set.univ`. -/
theorem isPlanarPointVortexSystemOn_helmholtzRotatingPair {Γ₀ Γ₁ : ℝ} {z₀ z₁ : ℂ}
    (hsum : Γ₀ + Γ₁ ≠ 0) (hne : z₀ ≠ z₁) :
    IsPlanarPointVortexSystemOn 2 ![Γ₀, Γ₁] univ (helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁) := by
  let c := vorticityCenter Γ₀ Γ₁ z₀ z₁
  let ω := (Γ₀ + Γ₁) / (4 * Real.pi * ‖z₀ - z₁‖ ^ 2)
  let u : ℝ → ℂ := fun t ↦ Complex.exp (Complex.ofReal (ω * t) * Complex.I)
  have hdiff : ∀ t : ℝ,
      helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t 0 - helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t 1 =
        u t * (z₀ - z₁) := fun t ↦ by
    simp only [helmholtzRotatingPair_apply_zero, helmholtzRotatingPair_apply_one, u, ω]; ring
  have hpw : ∀ t ∈ (univ : Set ℝ), Pairwise fun j k : Fin 2 ↦
      helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t j ≠ helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t k :=
    fun t _ ↦ pairwise_fin_two_ne <| sub_ne_zero.mp <|
      (hdiff t).symm ▸ mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr hne)
  refine isPlanarPointVortexSystemOn_of_velocity hpw fun t _ j ↦ ?_
  rw [hasDerivWithinAt_univ]
  have hu_deriv : HasDerivAt u (Complex.ofReal ω * Complex.I * u t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.ofReal (ω * s) * Complex.I)
        (Complex.ofReal ω * Complex.I) t := by
      simpa using (((hasDerivAt_id t).const_mul ω).ofReal_comp).mul_const Complex.I
    simpa only [u, mul_comm (u t)] using hlin.cexp
  have hnorm_ut : ‖u t * (z₀ - z₁)‖ = ‖z₀ - z₁‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsumC : (Γ₀ : ℂ) + (Γ₁ : ℂ) ≠ 0 := by exact_mod_cast hsum
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnormC : (‖z₀ - z₁‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hz0c : z₀ - c = ((Γ₁ : ℂ) / ((Γ₀ : ℂ) + (Γ₁ : ℂ))) * (z₀ - z₁) := by
    simp only [c, vorticityCenter_def, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add]
    field_simp; ring
  have hz1c : z₁ - c = -((Γ₀ : ℂ) / ((Γ₀ : ℂ) + (Γ₁ : ℂ))) * (z₀ - z₁) := by
    simp only [c, vorticityCenter_def, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add]
    field_simp; ring
  fin_cases j
  · change HasDerivAt (fun s ↦ helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ s 0)
      ((1 / 2 : ℝ) • kirchhoffVelocity ![Γ₀, Γ₁] (helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t) 0) t
    refine ((hu_deriv.mul_const (z₀ - c)).const_add c).congr_deriv ?_
    simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, planarBiotSavartKernel_zero, smul_zero, zero_add]
    rw [hdiff t, planarBiotSavartKernel_def, hnorm_ut, hz0c]
    simp only [Complex.real_smul, ω]; push_cast; field_simp; ring
  · change HasDerivAt (fun s ↦ helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ s 1)
      ((1 / 2 : ℝ) • kirchhoffVelocity ![Γ₀, Γ₁] (helmholtzRotatingPair Γ₀ Γ₁ z₀ z₁ t) 1) t
    refine ((hu_deriv.mul_const (z₁ - c)).const_add c).congr_deriv ?_
    simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, planarBiotSavartKernel_zero, smul_zero, add_zero]
    rw [planarBiotSavartKernel_sub_comm, hdiff t, planarBiotSavartKernel_def, hnorm_ut, hz1c]
    simp only [Complex.real_smul, ω]; push_cast; field_simp; ring

/-- Global Helmholtz dipole trajectory for circulations $(\gamma, -\gamma)$ starting at $z_0, z_1$,
translating uniformly with velocity $-\frac{\gamma}{2} K(z_0 - z_1)$. -/
def helmholtzDipole (γ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  let v := (-(γ / 2)) • planarBiotSavartKernel (z₀ - z₁)
  ![z₀ + t • v, z₁ + t • v]

/-- Definitional unfolding of `helmholtzDipole`. -/
theorem helmholtzDipole_def (γ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) :
    helmholtzDipole γ z₀ z₁ t =
      ![z₀ + t • ((-(γ / 2)) • planarBiotSavartKernel (z₀ - z₁)),
        z₁ + t • ((-(γ / 2)) • planarBiotSavartKernel (z₀ - z₁))] := rfl

@[simp, grind =]
theorem helmholtzDipole_apply_zero (γ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) :
    helmholtzDipole γ z₀ z₁ t 0 = z₀ + t • ((-(γ / 2)) • planarBiotSavartKernel (z₀ - z₁)) := rfl

@[simp, grind =]
theorem helmholtzDipole_apply_one (γ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) :
    helmholtzDipole γ z₀ z₁ t 1 = z₁ + t • ((-(γ / 2)) • planarBiotSavartKernel (z₀ - z₁)) := rfl

/-- Initial condition `helmholtzDipole γ z₀ z₁ 0 = ![z₀, z₁]`. -/
@[simp]
theorem helmholtzDipole_zero (γ : ℝ) (z₀ z₁ : ℂ) :
    helmholtzDipole γ z₀ z₁ 0 = ![z₀, z₁] := by ext j; fin_cases j <;> simp

/-- **Helmholtz's $N = 2$ dipole theorem:** for $z_0 \neq z_1$, `helmholtzDipole γ z₀ z₁` solves
`IsPlanarPointVortexSystemOn 2 ![γ, -γ] Set.univ`. -/
theorem isPlanarPointVortexSystemOn_helmholtzDipole (γ : ℝ) {z₀ z₁ : ℂ} (hne : z₀ ≠ z₁) :
    IsPlanarPointVortexSystemOn 2 ![γ, -γ] univ (helmholtzDipole γ z₀ z₁) := by
  let v := (-(γ / 2)) • planarBiotSavartKernel (z₀ - z₁)
  have hdiff : ∀ t : ℝ,
      helmholtzDipole γ z₀ z₁ t 0 - helmholtzDipole γ z₀ z₁ t 1 = z₀ - z₁ := fun t ↦ by
    simp only [helmholtzDipole_apply_zero, helmholtzDipole_apply_one]; abel
  have hpw : ∀ t ∈ (univ : Set ℝ), Pairwise fun j k : Fin 2 ↦
      helmholtzDipole γ z₀ z₁ t j ≠ helmholtzDipole γ z₀ z₁ t k :=
    fun t _ ↦ pairwise_fin_two_ne <| sub_ne_zero.mp <| (hdiff t).symm ▸ sub_ne_zero.mpr hne
  refine isPlanarPointVortexSystemOn_of_velocity hpw fun t _ j ↦ ?_
  rw [hasDerivWithinAt_univ]
  have hlin : HasDerivAt (fun s : ℝ ↦ s • v) v t := by simpa using (hasDerivAt_id t).smul_const v
  fin_cases j
  · change HasDerivAt (fun s ↦ helmholtzDipole γ z₀ z₁ s 0)
      ((1 / 2 : ℝ) • kirchhoffVelocity ![γ, -γ] (helmholtzDipole γ z₀ z₁ t) 0) t
    refine (hlin.const_add z₀).congr_deriv ?_
    simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, planarBiotSavartKernel_zero, smul_zero, zero_add]
    rw [hdiff t, smul_smul]; simp only [v]; congr 1; ring
  · change HasDerivAt (fun s ↦ helmholtzDipole γ z₀ z₁ s 1)
      ((1 / 2 : ℝ) • kirchhoffVelocity ![γ, -γ] (helmholtzDipole γ z₀ z₁ t) 1) t
    refine (hlin.const_add z₁).congr_deriv ?_
    simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, planarBiotSavartKernel_zero, smul_zero, add_zero]
    rw [planarBiotSavartKernel_sub_comm, hdiff t, smul_neg, ← neg_smul, smul_smul]
    simp only [v]; congr 1; ring

private lemma deriv_helmholtzDipole (γ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) (j : Fin 2) :
    deriv (fun s ↦ helmholtzDipole γ z₀ z₁ s j) t =
      (-(γ / 2)) • planarBiotSavartKernel (z₀ - z₁) := by
  let v := (-(γ / 2)) • planarBiotSavartKernel (z₀ - z₁)
  have hlin : HasDerivAt (fun s : ℝ ↦ s • v) v t := by simpa using (hasDerivAt_id t).smul_const v
  fin_cases j
  · exact (hlin.const_add z₀).deriv
  · exact (hlin.const_add z₁).deriv

/-- Orthogonality of the `helmholtzDipole` velocity to $z_0 - z_1$. -/
theorem inner_sub_deriv_helmholtzDipole (γ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) (j : Fin 2) :
    ⟪z₀ - z₁, deriv (fun s ↦ helmholtzDipole γ z₀ z₁ s j) t⟫_ℝ = 0 := by
  rw [deriv_helmholtzDipole, real_inner_smul_right, inner_self_planarBiotSavartKernel, mul_zero]

/-- Constant Euclidean speed $\frac{|\gamma|}{4 \pi \|z_0 - z_1\|}$ of each vortex in
`helmholtzDipole`. -/
theorem norm_deriv_helmholtzDipole (γ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) (j : Fin 2) :
    ‖deriv (fun s ↦ helmholtzDipole γ z₀ z₁ s j) t‖ = |γ| / (4 * Real.pi * ‖z₀ - z₁‖) := by
  rw [deriv_helmholtzDipole, norm_smul, norm_planarBiotSavartKernel, Real.norm_eq_abs, abs_neg,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- For $\gamma \neq 0$ and $z_0 \neq z_1$, `helmholtzDipole` translates at strictly positive
constant speed. -/
theorem norm_deriv_helmholtzDipole_pos {γ : ℝ} {z₀ z₁ : ℂ} (hγ : γ ≠ 0) (hne : z₀ ≠ z₁)
    (t : ℝ) (j : Fin 2) :
    0 < ‖deriv (fun s ↦ helmholtzDipole γ z₀ z₁ s j) t‖ := by
  rw [norm_deriv_helmholtzDipole]
  have hγpos : 0 < |γ| := abs_pos.mpr hγ
  have hnpos : 0 < ‖z₀ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  positivity

/-- **Uniform dipole motion along the perpendicular bisector:** for every $t \in \mathbb{R}$, the
midpoint of `helmholtzDipole` lies in $\{w \in \mathbb{C} \mid \|w - z_0\| = \|w - z_1\|\}$. -/
theorem midpoint_helmholtzDipole_mem_perpBisector (γ : ℝ) (z₀ z₁ : ℂ) (t : ℝ) :
    (2 : ℝ)⁻¹ • (helmholtzDipole γ z₀ z₁ t 0 + helmholtzDipole γ z₀ z₁ t 1) ∈
      {w : ℂ | ‖w - z₀‖ = ‖w - z₁‖} := by
  set v := (-(γ / 2)) • planarBiotSavartKernel (z₀ - z₁)
  set m := (2 : ℝ)⁻¹ • (helmholtzDipole γ z₀ z₁ t 0 + helmholtzDipole γ z₀ z₁ t 1)
  change ‖m - z₀‖ = ‖m - z₁‖
  have hm0 : m - z₀ = (-(2 : ℝ)⁻¹) • (z₀ - z₁) + t • v := by
    simp only [m, v, helmholtzDipole_apply_zero, helmholtzDipole_apply_one, Complex.real_smul]
    push_cast; ring
  have hm1 : m - z₁ = (2 : ℝ)⁻¹ • (z₀ - z₁) + t • v := by
    simp only [m, v, helmholtzDipole_apply_zero, helmholtzDipole_apply_one, Complex.real_smul]
    push_cast; ring
  have horth : ⟪z₀ - z₁, v⟫_ℝ = 0 := by
    simp only [v, real_inner_smul_right, inner_self_planarBiotSavartKernel, mul_zero]
  have hsq : ‖m - z₀‖ ^ 2 = ‖m - z₁‖ ^ 2 := by
    rw [hm0, hm1, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, horth]
    simp [Real.norm_eq_abs]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-! ### Absence of isolated pairwise collisions in $N$-vortex motion -/

private lemma planarBiotSavartKernel_eq_div_conj {a : ℂ} (ha : a ≠ 0) :
    planarBiotSavartKernel a = Complex.I / (2 * Real.pi * starRingEnd ℂ a) := by
  rw [planarBiotSavartKernel_def, show ((‖a‖ : ℂ) ^ 2) = a * starRingEnd ℂ a by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hca : starRingEnd ℂ a ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr ha
  field_simp

/-- **Exact difference-norm identity for the planar Biot–Savart kernel:** for nonzero
$a, b \in \mathbb{C}$, $\|K(a) - K(b)\| = \frac{\|a - b\|}{2 \pi \|a\| \|b\|}$. -/
theorem norm_planarBiotSavartKernel_sub {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖planarBiotSavartKernel a - planarBiotSavartKernel b‖ =
      ‖a - b‖ / (2 * Real.pi * ‖a‖ * ‖b‖) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hca : starRingEnd ℂ a ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr ha
  have hcb : starRingEnd ℂ b ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hb
  have hdiff : planarBiotSavartKernel a - planarBiotSavartKernel b =
      (-Complex.I * starRingEnd ℂ (a - b)) /
        (2 * Real.pi * starRingEnd ℂ a * starRingEnd ℂ b) := by
    rw [planarBiotSavartKernel_eq_div_conj ha, planarBiotSavartKernel_eq_div_conj hb, map_sub]
    field_simp; ring
  rw [hdiff, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_conj, norm_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_conj, Complex.norm_conj]

/-- **Explicit exponential Grönwall separation bound for Kirchhoff trajectories** when vortices
$j \neq k$ stay at distance at least $\delta > 0$ from all $m \notin \{j, k\}$ on $[0, T]$. -/
theorem kirchhoff_norm_sub_sq_mul_exp_le {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {T : ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ (Icc 0 T) z) (hT : 0 ≤ T)
    {j k : ι} (hjk : j ≠ k) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ t ∈ Icc 0 T, ∀ m : ι, m ≠ j → m ≠ k →
      δ ≤ ‖z t j - z t m‖ ∧ δ ≤ ‖z t k - z t m‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖z 0 j - z 0 k‖ ^ 2 * Real.exp (-((∑ m : ι, |Γ m|) / (Real.pi * δ ^ 2)) * t) ≤
      ‖z t j - z t k‖ ^ 2 := by
  classical
  let C : ℝ := (∑ m : ι, |Γ m|) / (Real.pi * δ ^ 2)
  let f : ℝ → ℝ := fun s ↦ ‖z s j - z s k‖ ^ 2
  let f' : ℝ → ℝ := fun s ↦
    2 * ⟪z s j - z s k, kirchhoffVelocity Γ (z s) j - kirchhoffVelocity Γ (z s) k⟫_ℝ
  have hf_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s := fun s hs ↦ by
    have hr := (hz.hasDerivWithinAt hs j).sub (hz.hasDerivWithinAt hs k)
    have hnorm2 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ (z s j - z s k))
        (z s j - z s k) := by
      simpa only [id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
        (hasFDerivAt_id (z s j - z s k)).norm_sq
    simpa only [f, f', Function.comp_def, Pi.sub_apply, smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat] using hnorm2.comp_hasDerivWithinAt s hr
  have hf_ineq : ∀ s ∈ Icc 0 T, 0 ≤ f' s + C * f s := fun s hs ↦ by
    have hf'_expand : f' s = ∑ m : ι, 2 * Γ m *
        ⟪z s j - z s k,
          planarBiotSavartKernel (z s j - z s m) - planarBiotSavartKernel (z s k - z s m)⟫_ℝ := by
      simp only [f', kirchhoffVelocity_apply, ← Finset.sum_sub_distrib, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [← smul_sub, real_inner_smul_right]; ring
    have hterm_bound : ∀ m : ι, -(2 * |Γ m| * (f s / (2 * Real.pi * δ ^ 2))) ≤
        2 * Γ m * ⟪z s j - z s k,
          planarBiotSavartKernel (z s j - z s m) - planarBiotSavartKernel (z s k - z s m)⟫_ℝ :=
      fun m ↦ by
        have h0 : 0 ≤ 2 * |Γ m| * (f s / (2 * Real.pi * δ ^ 2)) := by dsimp [f]; positivity
        by_cases hmj : m = j
        · subst hmj
          rw [sub_self, planarBiotSavartKernel_zero, zero_sub,
            planarBiotSavartKernel_sub_comm (z s k) (z s m), neg_neg,
            inner_self_planarBiotSavartKernel, mul_zero]; linarith
        · by_cases hmk : m = k
          · subst hmk
            rw [sub_self, planarBiotSavartKernel_zero, sub_zero,
              inner_self_planarBiotSavartKernel, mul_zero]; linarith
          · obtain ⟨hdj, hdk⟩ := hsep s hs m hmj hmk
            have haj : z s j - z s m ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hdj)
            have hak : z s k - z s m ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hdk)
            have hKnorm : ‖planarBiotSavartKernel (z s j - z s m) -
                planarBiotSavartKernel (z s k - z s m)‖ ≤
                  ‖z s j - z s k‖ / (2 * Real.pi * δ ^ 2) := by
              rw [norm_planarBiotSavartKernel_sub haj hak,
                show (z s j - z s m) - (z s k - z s m) = z s j - z s k by ring]
              refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
              nlinarith [mul_le_mul hdj hdk hδ.le (norm_nonneg _), Real.pi_pos]
            have hcs := (abs_real_inner_le_norm (z s j - z s k)
              (planarBiotSavartKernel (z s j - z s m) -
                planarBiotSavartKernel (z s k - z s m))).trans
              (mul_le_mul_of_nonneg_left hKnorm (norm_nonneg _))
            refine neg_le_of_abs_le ?_
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            calc 2 * |Γ m| * |⟪z s j - z s k, planarBiotSavartKernel (z s j - z s m) -
                  planarBiotSavartKernel (z s k - z s m)⟫_ℝ|
                ≤ 2 * |Γ m| * (‖z s j - z s k‖ * (‖z s j - z s k‖ / (2 * Real.pi * δ ^ 2))) :=
                  mul_le_mul_of_nonneg_left hcs (by positivity)
              _ = 2 * |Γ m| * (f s / (2 * Real.pi * δ ^ 2)) := by dsimp [f]; ring
    have hsum_le := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hterm_bound m
    rw [← hf'_expand, Finset.sum_neg_distrib] at hsum_le
    have hCeq : (∑ m : ι, 2 * |Γ m| * (f s / (2 * Real.pi * δ ^ 2))) = C * f s := by
      simp only [C, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
      field_simp
    linarith
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (C * s)
  have hg_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt g ((f' s + C * f s) * Real.exp (C * s)) (Icc 0 T) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (C * r))
        (Real.exp (C * s) * C) (Icc 0 T) s := by
      simpa using ((hasDerivWithinAt_id s (Icc 0 T)).const_mul C).exp
    convert (hf_deriv s hs).mul hexp using 1; ring
  have hmono : MonotoneOn g (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonneg (hf_ineq s (interior_subset hs)) (Real.exp_pos _).le)
  have h0le : g 0 ≤ g t := hmono ⟨le_rfl, hT⟩ ht ht.1
  dsimp [g] at h0le; rw [mul_zero, Real.exp_zero, mul_one] at h0le
  rw [show -C * t = -(C * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  exact h0le

/-- **Absence of isolated pairwise collisions for Kirchhoff trajectories.** -/
theorem kirchhoff_exists_norm_sub_sq_mul_exp_le {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {T : ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ (Icc 0 T) z) (hT : 0 ≤ T)
    {j k : ι} (hjk : j ≠ k) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ t ∈ Icc 0 T, ∀ m : ι, m ≠ j → m ≠ k →
      δ ≤ ‖z t j - z t m‖ ∧ δ ≤ ‖z t k - z t m‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ Icc 0 T, ‖z 0 j - z 0 k‖ ^ 2 * Real.exp (-C * t) ≤ ‖z t j - z t k‖ ^ 2) ∧
      ∀ t ∈ Icc 0 T, 0 < ‖z t j - z t k‖ := by
  let C : ℝ := (∑ m : ι, |Γ m|) / (Real.pi * δ ^ 2)
  have hC : 0 ≤ C := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have hbound : ∀ t ∈ Icc 0 T, ‖z 0 j - z 0 k‖ ^ 2 * Real.exp (-C * t) ≤ ‖z t j - z t k‖ ^ 2 :=
    fun t ht ↦ kirchhoff_norm_sub_sq_mul_exp_le hz hT hjk hδ hsep ht
  have h0pos : 0 < ‖z 0 j - z 0 k‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hz.pairwise_ne ⟨le_rfl, hT⟩ hjk))
  refine ⟨C, hC, hbound, fun t ht ↦ ?_⟩
  have hsq_pos : 0 < ‖z t j - z t k‖ ^ 2 :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos h0pos) (Real.exp_pos _)) (hbound t ht)
  nlinarith [norm_nonneg (z t j - z t k)]

/-- **Absence of isolated pairwise collisions for `IsPlanarPointVortexSystemOn`.** -/
theorem IsPlanarPointVortexSystemOn.exists_norm_sub_sq_mul_exp_le {N : ℕ}
    {Γ : Fin N → ℝ} {T : ℝ} {z : ℝ → Fin N → ℂ}
    (hz : IsPlanarPointVortexSystemOn N Γ (Icc 0 T) z) (hΓ : ∀ m : Fin N, Γ m ≠ 0) (hT : 0 ≤ T)
    {j k : Fin N} (hjk : j ≠ k) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ t ∈ Icc 0 T, ∀ m : Fin N, m ≠ j → m ≠ k →
      δ ≤ ‖z t j - z t m‖ ∧ δ ≤ ‖z t k - z t m‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ Icc 0 T, ‖z 0 j - z 0 k‖ ^ 2 * Real.exp (-C * t) ≤ ‖z t j - z t k‖ ^ 2) ∧
      ∀ t ∈ Icc 0 T, 0 < ‖z t j - z t k‖ :=
  kirchhoff_exists_norm_sub_sq_mul_exp_le
    ((isPlanarPointVortexSystemOn_iff_kirchhoff_half hΓ).mp hz) hT hjk hδ hsep

end Papers.arxiv_2104_02225

end

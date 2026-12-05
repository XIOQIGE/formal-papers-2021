module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang, Xianzheng Jia, Gongsheng Li,
   "Uniqueness in determination of the fractional order in the TFDE using one measurement",
   arXiv:2111.13017 (v1), https://arxiv.org/abs/2111.13017. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2111_13017.Preliminaries

import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Basic
import PaperLib.Analysis.Fourier.DirichletSineBasis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Forward Problem and Measurement Map for the 1D Time-Fractional Diffusion Equation

This module formalizes Section 3 and the setup of Section 4.1 of Yi Zhang, Xianzheng Jia,
and Gongsheng Li, *Uniqueness in determination of the fractional order in the TFDE using one
measurement* (`arXiv:2111.13017v1`).

## Main declarations

- `Papers.arxiv_2111_13017.dirichletEigenval` and
  `Papers.arxiv_2111_13017.dirichletEigenfun`: Dirichlet Laplacian eigenvalues
  $\lambda_n = (n \pi / l)^2$ and eigenfunctions $\varphi_n(x) = \sin(n \pi x / l)$ on $(0, l)$.
- `Papers.arxiv_2111_13017.finiteModeInitial`: Finite-mode initial data
  $f(x) = \sum_{n \in \Sigma} f_n \sin(n x)$ on $(0, \pi)$ (eq. (4.2)), together with its
  $L^2(0, \pi)$ membership and Fourier sine coefficient identity (eq. (4.1)).
- `Papers.arxiv_2111_13017.forwardSolution`: Eigenfunction-expansion solution
  $u(\alpha)(x, t) = \sum_{n \in \Sigma} f_n E_\alpha(-D n^2 t^\alpha) \sin(n x)$ (eq. (4.3)),
  proved to satisfy the Caputo TFDE $\partial_t^\alpha u - D u_{xx} = 0$ (eq. (3.1)),
  homogeneous Dirichlet boundary conditions (eq. (3.2)), and initial condition (eq. (3.3)).
- `Papers.arxiv_2111_13017.measurementMap`,
  `Papers.arxiv_2111_13017.hasDerivAt_measurementMap`, and
  `Papers.arxiv_2111_13017.contDiffOn_one_measurementMap`: Single-point measurement map
  $F(\alpha) = u(\alpha)(x_0, t_1)$ (eq. (4.4)), its derivative series (eq. (4.5)), and its
  $C^1$ regularity on $(0, 1)$.

## Source correspondence

- Equations (3.1)–(3.5) (`Identification_orders_one-data.tex:204-224`):
  `dirichletEigenval`, `dirichletEigenfun`, `forwardSolution`, `forwardSolution_solves_tfde`,
  `forwardSolution_boundary_zero`, `forwardSolution_boundary_pi`, `forwardSolution_initial`.
- Equations (4.1)–(4.5) (`Identification_orders_one-data.tex:244-273`):
  `finiteModeInitial`, `memLp_finiteModeInitial`, `finiteModeInitial_fourier_coeff`,
  `measurementMap`, `hasDerivAt_measurementMap`, `contDiffOn_one_measurementMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13017

open MeasureTheory Set

/-! ### Dirichlet Laplacian eigenpairs on $(0, l)$ -/

/-- $n$-th Dirichlet eigenvalue $\lambda_n = (n \pi / l)^2$ on $(0, l)$. -/
noncomputable def dirichletEigenval (l : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * Real.pi / l) ^ 2

/-- Definitional unfolding of `dirichletEigenval`. -/
theorem dirichletEigenval_def (l : ℝ) (n : ℕ) :
    dirichletEigenval l n = ((n : ℝ) * Real.pi / l) ^ 2 := by
  rfl

/-- For $l = \pi$, $\lambda_n = n^2$. -/
@[simp]
theorem dirichletEigenval_pi (n : ℕ) : dirichletEigenval Real.pi n = (n : ℝ) ^ 2 := by
  rw [dirichletEigenval_def, mul_div_cancel_right₀ _ Real.pi_ne_zero]

/-- $n$-th Dirichlet eigenfunction $\varphi_n(x) = \sin(n \pi x / l)$ on $(0, l)$. -/
noncomputable def dirichletEigenfun (l : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * Real.pi * x / l)

/-- Definitional unfolding of `dirichletEigenfun`. -/
theorem dirichletEigenfun_def (l : ℝ) (n : ℕ) (x : ℝ) :
    dirichletEigenfun l n x = Real.sin ((n : ℝ) * Real.pi * x / l) := by
  rfl

/-- For $l = \pi$, $\varphi_n(x) = \sin(n x)$. -/
@[simp]
theorem dirichletEigenfun_pi (n : ℕ) (x : ℝ) :
    dirichletEigenfun Real.pi n x = Real.sin ((n : ℝ) * x) := by
  rw [dirichletEigenfun_def]
  congr 1
  field_simp [Real.pi_ne_zero]

/-! ### Finite-mode initial data on $(0, \pi)$ -/

/-- Finite-mode initial value function $f(x) = \sum_{n \in \Sigma} f_n \sin(n x)$. -/
noncomputable def finiteModeInitial (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ modes, fCoeff n * Real.sin ((n : ℝ) * x)

/-- Definitional unfolding of `finiteModeInitial`. -/
theorem finiteModeInitial_def (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (x : ℝ) :
    finiteModeInitial modes fCoeff x = ∑ n ∈ modes, fCoeff n * Real.sin ((n : ℝ) * x) := by
  rfl

/-- Every finite-mode initial function is continuous on $\mathbb{R}$. -/
theorem continuous_finiteModeInitial (modes : Finset ℕ) (fCoeff : ℕ → ℝ) :
    Continuous (finiteModeInitial modes fCoeff) := by
  classical
  have hfun : finiteModeInitial modes fCoeff =
      fun x ↦ ∑ n ∈ modes, fCoeff n * Real.sin ((n : ℝ) * x) :=
    funext (finiteModeInitial_def modes fCoeff)
  rw [hfun]
  clear hfun
  induction modes using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hstep : (fun x : ℝ ↦ ∑ n ∈ insert a s, fCoeff n * Real.sin ((n : ℝ) * x)) =
        fun x : ℝ ↦ fCoeff a * Real.sin ((a : ℝ) * x) +
          ∑ n ∈ s, fCoeff n * Real.sin ((n : ℝ) * x) := by
      ext x; exact Finset.sum_insert ha
    rw [hstep]
    exact (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).add ih

/-- Every finite-mode initial function belongs to $L^2(0, \pi)$. -/
theorem memLp_finiteModeInitial (modes : Finset ℕ) (fCoeff : ℕ → ℝ) :
    MemLp (finiteModeInitial modes fCoeff) 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
  MeasureTheory.memLp_intervalPi_of_continuousOn
    (continuous_finiteModeInitial modes fCoeff).continuousOn

private lemma integral_sin_mul_sin_pi {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∫ x in (0 : ℝ)..Real.pi, Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) =
      if m = n then Real.pi / 2 else 0 := by
  have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
    Real.mul_self_sqrt (div_nonneg zero_le_two Real.pi_pos.le)
  have hkn : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    exact_mod_cast this
  have hkm : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    have : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    exact_mod_cast this
  have horth := MeasureTheory.dirichletSinePiCoeff_dirichletSinePiFun (n - 1) (m - 1)
  rw [MeasureTheory.dirichletSinePiCoeff_def] at horth
  have hcongr : ∫ x in (0 : ℝ)..Real.pi,
      MeasureTheory.dirichletSinePiFun (n - 1) x * Real.sin (((m - 1 : ℕ) + 1 : ℝ) * x) =
      ∫ x in (0 : ℝ)..Real.pi,
        Real.sqrt (2 / Real.pi) * (Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [MeasureTheory.dirichletSinePiFun_apply, hkn, hkm, mul_assoc]
  rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc, hsq] at horth
  have hiff : m - 1 = n - 1 ↔ m = n := by omega
  rw [if_congr hiff rfl rfl] at horth
  have hpi : (2 : ℝ) / Real.pi ≠ 0 := div_ne_zero two_ne_zero Real.pi_ne_zero
  split_ifs at horth ⊢
  · have hcancel : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    calc ∫ x in (0 : ℝ)..Real.pi, Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)
        = (Real.pi / 2) * ((2 / Real.pi) *
            ∫ x in (0 : ℝ)..Real.pi, Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ = Real.pi / 2 := by rw [horth, mul_one]
  · exact (mul_eq_zero.mp horth).resolve_left hpi

private lemma intervalIntegral_finset_sum_sin (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (m : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi,
        ∑ n ∈ modes, fCoeff n * (Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) =
      ∑ n ∈ modes, ∫ x in (0 : ℝ)..Real.pi,
        fCoeff n * (Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) := by
  classical
  induction modes using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x : ℝ ↦ ∑ n ∈ insert a s,
          fCoeff n * (Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x))) =
        fun x : ℝ ↦ fCoeff a * (Real.sin ((a : ℝ) * x) * Real.sin ((m : ℝ) * x)) +
          ∑ n ∈ s, fCoeff n * (Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) := by
      ext x; exact Finset.sum_insert ha
    have ha_int : IntervalIntegrable
        (fun x : ℝ ↦ fCoeff a * (Real.sin ((a : ℝ) * x) * Real.sin ((m : ℝ) * x)))
        volume 0 Real.pi :=
      (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hs_int : IntervalIntegrable
        (fun x : ℝ ↦ ∑ n ∈ s, fCoeff n * (Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)))
        volume 0 Real.pi := by
      have hsc : Continuous (fun x : ℝ ↦
          finiteModeInitial s fCoeff x * Real.sin ((m : ℝ) * x)) :=
        (continuous_finiteModeInitial s fCoeff).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      have heq : (fun x : ℝ ↦ ∑ n ∈ s,
            fCoeff n * (Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x))) =
          fun x : ℝ ↦ finiteModeInitial s fCoeff x * Real.sin ((m : ℝ) * x) := by
        ext x; rw [finiteModeInitial_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [heq]
      exact hsc.intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_add ha_int hs_int, ih, Finset.sum_insert ha]

/-- Fourier sine orthogonality for `finiteModeInitial`: for any positive mode $m \ge 1$,
$\frac{2}{\pi} \int_0^\pi f(x) \sin(m x)\,dx$ equals $f_m$ if $m \in \Sigma$ and $0$
otherwise. -/
theorem finiteModeInitial_fourier_coeff {modes : Finset ℕ} (hmodes : ∀ n ∈ modes, 0 < n)
    (fCoeff : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi,
        finiteModeInitial modes fCoeff x * Real.sin ((m : ℝ) * x) =
      if m ∈ modes then fCoeff m else 0 := by
  have hfun : (fun x : ℝ ↦ finiteModeInitial modes fCoeff x * Real.sin ((m : ℝ) * x)) =
      fun x ↦ ∑ n ∈ modes, fCoeff n * (Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) := by
    ext x
    rw [finiteModeInitial_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hfun, intervalIntegral_finset_sum_sin]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.mul_sum]
  have hterm : ∀ n ∈ modes, (2 / Real.pi) * (fCoeff n *
      ∫ x in (0 : ℝ)..Real.pi, Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) =
      if m = n then fCoeff n else 0 := by
    intro n hn
    rw [integral_sin_mul_sin_pi (hmodes n hn) hm]
    split_ifs
    · field_simp [Real.pi_ne_zero]
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

/-! ### Forward solution of the 1D TFDE -/

/-- Eigenfunction-expansion solution $u(\alpha)(x, t) = \sum_{n \in \Sigma} f_n
E_\alpha(-D n^2 t^\alpha) \sin(n x)$ of the 1D time-fractional diffusion equation on
$(0, \pi)$. -/
noncomputable def forwardSolution (D : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ)
    (α x t : ℝ) : ℝ :=
  ∑ n ∈ modes, fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α) *
    Real.sin ((n : ℝ) * x)

/-- Definitional unfolding of `forwardSolution`. -/
theorem forwardSolution_def (D : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (α x t : ℝ) :
    forwardSolution D modes fCoeff α x t =
      ∑ n ∈ modes, fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α) *
        Real.sin ((n : ℝ) * x) := by
  rfl

/-- Homogeneous Dirichlet boundary condition at $x = 0$. -/
@[simp]
theorem forwardSolution_boundary_zero (D : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (α t : ℝ) :
    forwardSolution D modes fCoeff α 0 t = 0 := by
  rw [forwardSolution_def]
  exact Finset.sum_eq_zero fun n _ ↦ by simp

/-- Homogeneous Dirichlet boundary condition at $x = \pi$. -/
@[simp]
theorem forwardSolution_boundary_pi (D : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (α t : ℝ) :
    forwardSolution D modes fCoeff α Real.pi t = 0 := by
  rw [forwardSolution_def]
  exact Finset.sum_eq_zero fun n _ ↦ by simp [Real.sin_nat_mul_pi]

/-- Initial condition $u(\alpha)(x, 0) = f(x)$ for $\alpha > 0$. -/
theorem forwardSolution_initial (D : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ) {α : ℝ} (hα : 0 < α)
    (x : ℝ) :
    forwardSolution D modes fCoeff α x 0 = finiteModeInitial modes fCoeff x := by
  rw [forwardSolution_def, finiteModeInitial_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Real.zero_rpow hα.ne', mul_zero, Real.mittagLefflerOne_zero, mul_one]

private lemma riemannLiouvilleIntegrable_deriv_ml_mode {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (w : ℝ) (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0
      (deriv (fun s : ℝ ↦ Real.mittagLefflerOne α (w * s ^ α))) t := by
  have hint := (PaperLib.Real.riemannLiouvilleIntegrable_rpow_mul_mittagLeffler_self hα0
    (sub_pos.mpr hα1) w ht.le).smul w
  rw [riemannLiouvilleIntegrable_iff] at hint ⊢
  refine hint.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 w hs.1
  rw [hd.deriv]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma riemannLiouvilleIntegrable_deriv_ml_smul {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (c w : ℝ) (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0
      (deriv (fun r : ℝ ↦ c * Real.mittagLefflerOne α (w * r ^ α))) t := by
  have h1 := (riemannLiouvilleIntegrable_deriv_ml_mode hα0 hα1 w ht).smul c
  rw [riemannLiouvilleIntegrable_iff] at h1 ⊢
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hd1 := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 w hr.1
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [(hd1.const_mul c).deriv, hd1.deriv]

private lemma riemannLiouvilleIntegrable_deriv_sum_ml {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (s : Finset ℕ) (c w : ℕ → ℝ) :
    RiemannLiouvilleIntegrable (1 - α) 0
      (deriv (fun r : ℝ ↦ ∑ n ∈ s, c n * Real.mittagLefflerOne α (w n * r ^ α))) t := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hfun : (fun r : ℝ ↦ ∑ n ∈ (∅ : Finset ℕ), c n * Real.mittagLefflerOne α (w n * r ^ α)) =
        fun _ : ℝ ↦ (0 : ℝ) := by ext r; simp
    rw [hfun]
    have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by ext r; simp
    rw [hd0]
    exact riemannLiouvilleIntegrable_zero (1 - α) 0 t
  | @insert b s' hb ihs =>
    have hsum_int : RiemannLiouvilleIntegrable (1 - α) 0
        (deriv (fun r : ℝ ↦ c b * Real.mittagLefflerOne α (w b * r ^ α)) +
          deriv (fun r : ℝ ↦ ∑ n ∈ s', c n * Real.mittagLefflerOne α (w n * r ^ α))) t :=
      (riemannLiouvilleIntegrable_deriv_ml_smul hα0 hα1 (c b) (w b) ht).add ihs
    rw [riemannLiouvilleIntegrable_iff] at hsum_int ⊢
    refine hsum_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hdb := (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (w b) hr.1).const_mul (c b)
    have hds : HasDerivAt (fun u : ℝ ↦ ∑ n ∈ s', c n * Real.mittagLefflerOne α (w n * u ^ α))
        (∑ n ∈ s', c n * (w n * r ^ (α - 1) * Real.mittagLeffler α α (w n * r ^ α))) r :=
      HasDerivAt.fun_sum fun n _ ↦
        (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (w n) hr.1).const_mul (c n)
    have hdins : HasDerivAt
        (fun u : ℝ ↦ ∑ n ∈ insert b s', c n * Real.mittagLefflerOne α (w n * u ^ α))
        (c b * (w b * r ^ (α - 1) * Real.mittagLeffler α α (w b * r ^ α)) +
          ∑ n ∈ s', c n * (w n * r ^ (α - 1) * Real.mittagLeffler α α (w n * r ^ α))) r := by
      have : (fun u : ℝ ↦ ∑ n ∈ insert b s', c n * Real.mittagLefflerOne α (w n * u ^ α)) =
          fun u : ℝ ↦ c b * Real.mittagLefflerOne α (w b * u ^ α) +
            ∑ n ∈ s', c n * Real.mittagLefflerOne α (w n * u ^ α) := by
        ext u; exact Finset.sum_insert hb
      rw [this]
      exact hdb.add hds
    simp only [Pi.add_apply]
    rw [hdb.deriv, hds.deriv, hdins.deriv]

private lemma caputoDeriv_finset_sum_ml {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (modes : Finset ℕ) (c w : ℕ → ℝ) :
    caputoDeriv α 0 (fun s ↦ ∑ n ∈ modes, c n * Real.mittagLefflerOne α (w n * s ^ α)) t =
      ∑ n ∈ modes, c n * (w n * Real.mittagLefflerOne α (w n * t ^ α)) := by
  classical
  induction modes using Finset.induction with
  | empty =>
    rw [caputoDeriv_def, Finset.sum_empty]
    have hfun : (fun s : ℝ ↦ ∑ n ∈ (∅ : Finset ℕ), c n * Real.mittagLefflerOne α (w n * s ^ α)) =
        fun _ : ℝ ↦ (0 : ℝ) := by ext s; simp
    rw [hfun]
    have hd0' : deriv (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by ext r; simp
    rw [hd0', riemannLiouvilleIntegral_zero]
  | @insert a s ha ih =>
    have hfun : (fun r : ℝ ↦ ∑ n ∈ insert a s, c n * Real.mittagLefflerOne α (w n * r ^ α)) =
        (fun r : ℝ ↦ c a * Real.mittagLefflerOne α (w a * r ^ α)) +
        (fun r : ℝ ↦ ∑ n ∈ s, c n * Real.mittagLefflerOne α (w n * r ^ α)) := by
      ext r; simp [Finset.sum_insert ha]
    have hdiff_a : ∀ r ∈ Ioo 0 t, DifferentiableAt ℝ
        (fun u : ℝ ↦ c a * Real.mittagLefflerOne α (w a * u ^ α)) r := fun r hr ↦
      ((Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (w a) hr.1).const_mul (c a)).differentiableAt
    have hdiff_s : ∀ r ∈ Ioo 0 t, DifferentiableAt ℝ
        (fun u : ℝ ↦ ∑ n ∈ s, c n * Real.mittagLefflerOne α (w n * u ^ α)) r := by
      intro r hr
      have : HasDerivAt (fun u : ℝ ↦ ∑ n ∈ s, c n * Real.mittagLefflerOne α (w n * u ^ α))
          (∑ n ∈ s, c n * (w n * r ^ (α - 1) * Real.mittagLeffler α α (w n * r ^ α))) r :=
        HasDerivAt.fun_sum fun n _ ↦
          (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (w n) hr.1).const_mul (c n)
      exact this.differentiableAt
    have hderiv_eq : EqOn
        (deriv ((fun r : ℝ ↦ c a * Real.mittagLefflerOne α (w a * r ^ α)) +
          (fun r : ℝ ↦ ∑ n ∈ s, c n * Real.mittagLefflerOne α (w n * r ^ α))))
        (deriv (fun r : ℝ ↦ c a * Real.mittagLefflerOne α (w a * r ^ α)) +
          deriv (fun r : ℝ ↦ ∑ n ∈ s, c n * Real.mittagLefflerOne α (w n * r ^ α))) (Ioo 0 t) :=
      fun r hr ↦ deriv_add (hdiff_a r hr) (hdiff_s r hr)
    have hint_a := riemannLiouvilleIntegrable_deriv_ml_smul hα0 hα1 (c a) (w a) ht
    have hint_s := riemannLiouvilleIntegrable_deriv_sum_ml hα0 hα1 ht s c w
    rw [hfun, caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv_eq,
      riemannLiouvilleIntegral_add hint_a hint_s, ← caputoDeriv_def, ← caputoDeriv_def,
      ih, Finset.sum_insert ha]
    congr 1
    have hsmul_eq : EqOn (deriv (fun r : ℝ ↦ c a * Real.mittagLefflerOne α (w a * r ^ α)))
        (c a • deriv (fun r : ℝ ↦ Real.mittagLefflerOne α (w a * r ^ α))) (Ioo 0 t) := by
      intro r hr
      have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (w a) hr.1
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [(hd.const_mul (c a)).deriv, hd.deriv]
    rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hsmul_eq,
      riemannLiouvilleIntegral_const_smul, ← caputoDeriv_def,
      PaperLib.Real.caputoDeriv_mittagLefflerOne_mul_rpow hα0 hα1 (w a) ht]
    simp [smul_eq_mul]

/-- The finite-mode eigenfunction expansion `forwardSolution` solves the 1D time-fractional
diffusion equation $\partial_t^\alpha u - D u_{xx} = 0$ pointwise for all
$\alpha \in (0, 1)$, $x \in \mathbb{R}$, and $t > 0$. -/
theorem forwardSolution_solves_tfde (D : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fun s ↦ forwardSolution D modes fCoeff α x s) t -
      D * deriv (deriv (fun y ↦ forwardSolution D modes fCoeff α y t)) x = 0 := by
  have htime : caputoDeriv α 0 (fun s ↦ forwardSolution D modes fCoeff α x s) t =
      ∑ n ∈ modes, (fCoeff n * Real.sin ((n : ℝ) * x)) *
        ((-D * (n : ℝ) ^ 2) * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α)) := by
    have hfun : (fun s ↦ forwardSolution D modes fCoeff α x s) =
        fun s ↦ ∑ n ∈ modes, (fCoeff n * Real.sin ((n : ℝ) * x)) *
          Real.mittagLefflerOne α ((-D * (n : ℝ) ^ 2) * s ^ α) := by
      ext s
      rw [forwardSolution_def]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hfun]
    exact caputoDeriv_finset_sum_ml hα0 hα1 ht modes
      (fun n ↦ fCoeff n * Real.sin ((n : ℝ) * x)) (fun n ↦ -D * (n : ℝ) ^ 2)
  have hd1 : ∀ y : ℝ, deriv (fun z ↦ forwardSolution D modes fCoeff α z t) y =
      ∑ n ∈ modes, fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α) *
        ((n : ℝ) * Real.cos ((n : ℝ) * y)) := by
    intro y
    have hfun : (fun z ↦ forwardSolution D modes fCoeff α z t) =
        fun z ↦ ∑ n ∈ modes, (fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α)) *
          Real.sin ((n : ℝ) * z) := by
      ext z; exact forwardSolution_def D modes fCoeff α z t
    rw [hfun]
    have hd : HasDerivAt
        (fun z ↦ ∑ n ∈ modes, (fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α)) *
          Real.sin ((n : ℝ) * z))
        (∑ n ∈ modes, fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α) *
          ((n : ℝ) * Real.cos ((n : ℝ) * y))) y := by
      refine HasDerivAt.fun_sum fun n _ ↦ ?_
      have hs : HasDerivAt (fun z : ℝ ↦ Real.sin ((n : ℝ) * z))
          (Real.cos ((n : ℝ) * y) * (n : ℝ)) y := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sin ((n : ℝ) * y)).comp y ((hasDerivAt_id y).const_mul (n : ℝ))
      refine (hs.const_mul _).congr_deriv ?_
      ring
    exact hd.deriv
  have hd2 : deriv (deriv (fun z ↦ forwardSolution D modes fCoeff α z t)) x =
      ∑ n ∈ modes, fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α) *
        (-((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x)) := by
    have hfun : deriv (fun z ↦ forwardSolution D modes fCoeff α z t) =
        fun y ↦ ∑ n ∈ modes, (fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α) *
          (n : ℝ)) * Real.cos ((n : ℝ) * y) := by
      ext y; rw [hd1 y]; refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hfun]
    have hd : HasDerivAt
        (fun y ↦ ∑ n ∈ modes, (fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α) *
          (n : ℝ)) * Real.cos ((n : ℝ) * y))
        (∑ n ∈ modes, fCoeff n * Real.mittagLefflerOne α (-D * (n : ℝ) ^ 2 * t ^ α) *
          (-((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x))) x := by
      refine HasDerivAt.fun_sum fun n _ ↦ ?_
      have hc : HasDerivAt (fun y : ℝ ↦ Real.cos ((n : ℝ) * y))
          (-Real.sin ((n : ℝ) * x) * (n : ℝ)) x := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (n : ℝ))
      refine (hc.const_mul _).congr_deriv ?_
      ring
    exact hd.deriv
  rw [htime, hd2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun n _ ↦ by ring

/-! ### Single-point measurement map $F(\alpha)$ and its derivative -/

/-- Single-point measurement map $F(\alpha) = u(\alpha)(x_0, t_1)$. -/
noncomputable def measurementMap (D : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ)
    (x₀ t₁ α : ℝ) : ℝ :=
  forwardSolution D modes fCoeff α x₀ t₁

/-- Definitional unfolding of `measurementMap`. -/
theorem measurementMap_def (D : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (x₀ t₁ α : ℝ) :
    measurementMap D modes fCoeff x₀ t₁ α = forwardSolution D modes fCoeff α x₀ t₁ := by
  rfl

/-- Expansion of `measurementMap` in terms of `mittagLefflerOrderMap`. -/
theorem measurementMap_eq_sum (D : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (x₀ t₁ α : ℝ) :
    measurementMap D modes fCoeff x₀ t₁ α =
      ∑ n ∈ modes, (fCoeff n * Real.sin ((n : ℝ) * x₀)) *
        mittagLefflerOrderMap (D * (n : ℝ) ^ 2) t₁ α := by
  rw [measurementMap_def, forwardSolution_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mittagLefflerOrderMap_def]
  have harg : -D * (n : ℝ) ^ 2 * t₁ ^ α = -(D * (n : ℝ) ^ 2) * t₁ ^ α := by ring
  rw [harg]
  ring

/-- Derivative series for the measurement map $F(\alpha)$ at $\alpha \in (0, 1)$, obtained by
termwise differentiation of each eigenmode. -/
theorem hasDerivAt_measurementMap {D : ℝ} (hD : 0 < D) {modes : Finset ℕ}
    (hmodes : ∀ n ∈ modes, 0 < n) (fCoeff : ℕ → ℝ) (x₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt (measurementMap D modes fCoeff x₀ t₁)
      (∑ n ∈ modes, fCoeff n * Real.sin ((n : ℝ) * x₀) *
        ∑' j : ℕ, (-1 : ℝ) ^ j * (j : ℝ) * D ^ j * ((n : ℝ) ^ 2) ^ j * t₁ ^ (α * j) *
          ((Real.log t₁ + gammaTerm α j) / Real.Gamma (α * j + 1))) α := by
  have hfun : measurementMap D modes fCoeff x₀ t₁ =
      fun a ↦ ∑ n ∈ modes, (fCoeff n * Real.sin ((n : ℝ) * x₀)) *
        mittagLefflerOrderMap (D * (n : ℝ) ^ 2) t₁ a :=
    funext (measurementMap_eq_sum D modes fCoeff x₀ t₁)
  rw [hfun]
  refine HasDerivAt.fun_sum fun n hn ↦ ?_
  have hc : 0 < D * (n : ℝ) ^ 2 := mul_pos hD (sq_pos_of_pos (Nat.cast_pos.mpr (hmodes n hn)))
  have hd := (hasDerivAt_mittagLefflerOrderMap hc ht₁ hα0 hα1).const_mul
    (fCoeff n * Real.sin ((n : ℝ) * x₀))
  refine hd.congr_deriv ?_
  congr 1
  refine tsum_congr fun j ↦ ?_
  have hpow : (-(D * (n : ℝ) ^ 2)) ^ j = (-1 : ℝ) ^ j * D ^ j * ((n : ℝ) ^ 2) ^ j := by
    rw [show -(D * (n : ℝ) ^ 2) = (-1 : ℝ) * (D * (n : ℝ) ^ 2) by ring, mul_pow, mul_pow]
    ring
  rw [hpow]
  ring

/-- $C^1$ regularity of the measurement map $F(\alpha)$ on $(0, 1)$. -/
theorem contDiffOn_one_measurementMap {D : ℝ} (hD : 0 < D) {modes : Finset ℕ}
    (hmodes : ∀ n ∈ modes, 0 < n) (fCoeff : ℕ → ℝ) (x₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ContDiffOn ℝ 1 (measurementMap D modes fCoeff x₀ t₁) (Ioo 0 1) := by
  have hfun : measurementMap D modes fCoeff x₀ t₁ =
      fun a ↦ ∑ n ∈ modes, (fCoeff n * Real.sin ((n : ℝ) * x₀)) *
        mittagLefflerOrderMap (D * (n : ℝ) ^ 2) t₁ a :=
    funext (measurementMap_eq_sum D modes fCoeff x₀ t₁)
  rw [hfun]
  refine ContDiffOn.sum fun n hn ↦ ?_
  have hc : 0 < D * (n : ℝ) ^ 2 := mul_pos hD (sq_pos_of_pos (Nat.cast_pos.mpr (hmodes n hn)))
  exact contDiffOn_const.mul (contDiffOn_one_mittagLefflerOrderMap hc ht₁)

end Papers.arxiv_2111_13017

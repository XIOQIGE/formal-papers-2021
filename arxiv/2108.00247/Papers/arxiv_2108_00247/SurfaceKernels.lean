module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00247.SurfaceStructure
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.CornerKernel
public import Mathlib.Topology.UniformSpace.UniformConvergence

import all Papers.arxiv_2108_00247.SurfaceStructure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reproducing Kernels, Translation Operators, and Pseudo-Convolution on the Paraboloid Surface

This module formalizes Section 3.2b and Definitions 3.5 & 3.7 (`main.tex:654--808, 930--946,
968--978`) of Yuan Xu, *Fourier orthogonal series on a paraboloid* (`arXiv:2108.00247v1`), proved
under standard Lean axioms:

* Remark 3.1 non-eigenfunction witness (`exists_mem_surfaceOrthSubmodule_not_eigenfunction`).
* Reproducing, partial-sum, orthogonal projection, and Cesàro `(C, δ)` kernels and means on
  `paraboloidSurface d`, including orthonormal-basis and zonal Gegenbauer expansions, polynomial
  reproduction, and uniform Cesàro convergence on polynomial subspaces (`0 < δ`).
* Theorem 3.3 (`(3.9)`–`(3.10)`) and Corollary 3.4 expressing `surfaceReprodKernel` and rim
  `surfaceSumKernel` at `β = -1 / 2` via `ParabolicBiangle.parabolicReprodKernel` and univariate
  Jacobi integrals.
* Definitions 3.5 and 3.7 (`surfaceTransOp`, `surfacePseudoConv`) and kernel bridges `(3.14)`,
  `(3.18)`, and `(3.19)`.

## Main declarations

* `Papers.arxiv_2108_00247.exists_mem_surfaceOrthSubmodule_not_eigenfunction`
* `Papers.arxiv_2108_00247.surfaceReprodKernel`, `surfaceReprodKernel_eq_sum_basis`,
  `surfaceReprodKernel_eq_sum_zonalGegenbauerPoly`, `surfaceSumKernel`, `surfaceProj`,
  `integral_mul_surfaceSumKernel_eq`, `surfaceCesaroKernel`, `surfaceCesaroMean`, and
  `tendstoUniformly_surfaceCesaroMean_of_mem_surfacePolyLeSubmodule`
* `Papers.arxiv_2108_00247.surfaceReprodKernel_eq_double_integral`,
  `surfaceReprodKernel_neg_half_eq`, `surfaceSumKernel_rim_neg_half_eq`
* `Papers.arxiv_2108_00247.surfaceTransOp`, `surfacePseudoConv`,
  `surfaceReprodKernel_eq_surfaceTransOp`, `surfaceProj_eq_surfacePseudoConv`,
  `surfaceCesaroKernel_eq_surfaceTransOp`, `surfaceCesaroMean_eq_surfacePseudoConv`
* `Papers.arxiv_2108_00247.erratum_reprodV1_unprimed_const_ne`,
  `erratum_rim_cor_unprimed_const_ne`

## Formalization Notes

* `main.tex:677,795` write unprimed $c_{\frac{d-2}{2}, \beta - \frac12}$ instead of the
  $[-1, 1]$-normalized Jacobi constant $c'_{\frac{d-2}{2}, \beta - \frac12}$
  (`erratum_reprodV1_unprimed_const_ne`).
* `main.tex:753` writes unprimed $c_{\gamma + \frac{d}{2}, \frac{d-2}{2}}$ instead of
  $c'_{\gamma + \frac{d}{2}, \frac{d-2}{2}}$ (`erratum_rim_cor_unprimed_const_ne`).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## 1. Remark 3.1: Non-Eigenfunction Witness in `surfaceOrthSubmodule` -/

private lemma sphereRadialExt_eq {d : ℕ} (F : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    sphereRadialExt F y = if hy : y = 0 then 0 else F ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg y),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩ := rfl

private lemma ring_choose_add_nat_eq_poch (s : ℝ) (n : ℕ) :
    Ring.choose (s + (n : ℝ)) n = (ascPochhammer ℝ n).eval (s + 1) / (n ! : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm]
  have h : (n ! : ℝ) * Ring.multichoose (s + 1) n = (ascPochhammer ℕ n).smeval (s + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (s + 1) n
  rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rwa [show s + 1 + (n : ℝ) - 1 = s + (n : ℝ) by ring] at h

private lemma ring_choose_add_nat_pos {s : ℝ} (hs : -1 < s) (n : ℕ) :
    0 < Ring.choose (s + (n : ℝ)) n := by
  rw [ring_choose_add_nat_eq_poch]
  exact div_pos (ascPochhammer_pos n (s + 1) (by linarith)) (Nat.cast_pos.mpr n.factorial_pos)

private lemma contDiffAt_sphereRadialExt_harmonic {d m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ContDiffAt ℝ 2 (sphereRadialExt fun η ↦ (Y : C(_, ℝ)) η) (ξ : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨P, hP, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2
  have hxnorm : ‖(ξ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hxne : (ξ : EuclideanSpace ℝ (Fin d)) ≠ 0 := by intro h0; simp [h0] at hxnorm
  have hfeq : (sphereRadialExt fun η ↦ (Y : C(_, ℝ)) η) =ᶠ[𝓝 (ξ : EuclideanSpace ℝ (Fin d))]
      fun y : EuclideanSpace ℝ (Fin d) ↦
        (‖y‖ ^ 2) ^ (-(m : ℝ) / 2) * MvPolynomial.eval (fun i ↦ y i) P := by
    filter_upwards [isOpen_ne.mem_nhds hxne] with y hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [sphereRadialExt_eq, dite_eq_right_of_eq_false (eq_false hy), ← hPY,
      MvPolynomial.sphereEval_apply]
    have hsc := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1.eval_smul ‖y‖⁻¹ (fun i ↦ y i)
    simp only [Pi.smul_def, smul_eq_mul] at hsc
    change MvPolynomial.eval (fun i ↦ ‖y‖⁻¹ * y i) P = _; rw [hsc]; congr 1
    rw [← Real.rpow_natCast (‖y‖) 2, ← Real.rpow_mul hyn.le,
      show ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by push_cast; ring,
      Real.rpow_neg hyn.le, Real.rpow_natCast, inv_pow]
  have hrad : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ 2) ^ (-(m : ℝ) / 2))
      (ξ : EuclideanSpace ℝ (Fin d)) :=
    (Real.contDiffAt_rpow_const (Or.inl (by rw [hxnorm]; norm_num))).comp _
      (contDiff_norm_sq ℝ).contDiffAt
  refine (hrad.mul ?_).congr_of_eventuallyEq hfeq
  exact (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff.contDiffAt

private lemma surfaceBasisFun_clamp_diff {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ
        (fun s ↦ surfaceBasisFun d (-1 / 2) γ Y n (paraboloidSurfaceClamp d ξ s)) t ∧
      DifferentiableAt ℝ
        (deriv (fun s ↦ surfaceBasisFun d (-1 / 2) γ Y n (paraboloidSurfaceClamp d ξ s))) t := by
  let J := Polynomial.jacobiPoly ℝ (-1 / 2 + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)
  let c : ℝ := (Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) ξ
  let r : ℝ := (m : ℝ) / 2
  let u s := surfaceBasisFun d (-1 / 2) γ Y n (paraboloidSurfaceClamp d ξ s)
  let v₁ s :=
    (-2 * J.derivative.eval (1 - 2 * s) * s ^ r + J.eval (1 - 2 * s) * (r * s ^ (r - 1))) * c
  have hlin (s : ℝ) : HasDerivAt (fun w : ℝ ↦ 1 - 2 * w) (-2) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv (by ring)
  have hu_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (v₁ s) s := fun s hs ↦ by
    have hev : u =ᶠ[𝓝 s] fun w ↦ J.eval (1 - 2 * w) * w ^ r * c := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with w hw
      simp only [u, paraboloidSurfaceClamp_of_mem_Icc d ξ ⟨hw.1.le, hw.2.le⟩,
        surfaceBasisFun_paraboloidSurfaceMk d hd (-1 / 2) γ Y n ξ ⟨hw.1.le, hw.2.le⟩]; rfl
    have hg : HasDerivAt (fun w ↦ J.eval (1 - 2 * w)) (-2 * J.derivative.eval (1 - 2 * s)) s :=
      (((J.hasDerivAt (1 - 2 * s)).comp s (hlin s)).congr_deriv (by ring) :
        HasDerivAt (J.eval ∘ fun w : ℝ ↦ 1 - 2 * w) _ s)
    exact ((hg.mul (Real.hasDerivAt_rpow_const (p := r)
      (Or.inl hs.1.ne'))).mul_const c).congr_of_eventuallyEq hev
  refine ⟨(hu_eq t ht).differentiableAt, ?_⟩
  have hderiv_ev : deriv u =ᶠ[𝓝 t] v₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hu_eq s hs).deriv
  have hg1 : DifferentiableAt ℝ (fun w ↦ J.derivative.eval (1 - 2 * w)) t := by fun_prop
  have hg0 : DifferentiableAt ℝ (fun w ↦ J.eval (1 - 2 * w)) t := by fun_prop
  exact ((((hg1.const_mul (-2 : ℝ)).mul
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.1.ne')).differentiableAt).add
    (hg0.mul ((Real.hasDerivAt_rpow_const (p := r - 1)
      (Or.inl ht.1.ne')).differentiableAt.const_mul r))).mul_const c).congr_of_eventuallyEq
    hderiv_ev

/-- For `2 ≤ d`, `-1 < γ`, and `1 ≤ n`, `surfaceOrthSubmodule d (-1 / 2) γ n` contains an
explicit nonzero polynomial that is not an eigenfunction of `surfaceParaboloidDiffOp d γ`. -/
theorem exists_mem_surfaceOrthSubmodule_not_eigenfunction {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hγ : -1 < γ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q ∈ surfaceOrthSubmodule d (-1 / 2) γ n, Q ≠ 0 ∧
      ¬ ∃ lam : ℝ, ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          surfaceParaboloidDiffOp d γ
              (fun η s ↦ Q (paraboloidSurfaceClamp d η s)) ξ t =
            lam * Q (paraboloidSurfaceClamp d ξ t) := by
  have hd1 : 1 ≤ d := by omega
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : -(((d : ℝ) + 1) / 2) < (-1 / 2 : ℝ) := by linarith
  let i₀ : Fin d := ⟨0, by omega⟩
  let Y₀ : MvPolynomial.sphericalHarmonicSubmodule (Fin d) 0 :=
    ⟨MvPolynomial.sphereEval 1, MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero⟩
  let Y₁ : MvPolynomial.sphericalHarmonicSubmodule (Fin d) 1 :=
    ⟨MvPolynomial.sphereEval (MvPolynomial.X i₀),
      MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule
        (MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨MvPolynomial.isHomogeneous_X ℝ i₀,
          (MvPolynomial.isHomogeneous_X ℝ i₀).laplacian_eq_zero_of_le_one le_rfl⟩)⟩
  let Q₀ := surfaceBasisFun d (-1 / 2) γ Y₀ n
  let Q₁ := surfaceBasisFun d (-1 / 2) γ Y₁ n
  let Q := Q₀ + Q₁
  have hQ_mem : Q ∈ surfaceOrthSubmodule d (-1 / 2) γ n := Submodule.add_mem _
    (surfaceBasisFun_mem_surfaceOrthSubmodule hd1 hβ hγ (Nat.zero_le n) Y₀)
    (surfaceBasisFun_mem_surfaceOrthSubmodule hd1 hβ hγ hn Y₁)
  let ξp : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨EuclideanSpace.single i₀ 1, by simp⟩
  let ξm : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨-EuclideanSpace.single i₀ 1, by simp⟩
  have hY₀_eval (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (Y₀ : C(_, ℝ)) ξ = 1 := by simp [Y₀]
  have hY₁_p : (Y₁ : C(_, ℝ)) ξp = 1 := by simp [Y₁, MvPolynomial.sphereEval_apply, ξp]
  have hY₁_m : (Y₁ : C(_, ℝ)) ξm = -1 := by simp [Y₁, MvPolynomial.sphereEval_apply, ξm]
  have ha₀ : -1 / 2 + ((d : ℝ) - 1) / 2 = ((d : ℝ) - 2) / 2 := by ring
  have ha₁ : (-1 / 2 + (1 : ℝ) + ((d : ℝ) - 1) / 2) = ((d : ℝ) - 2) / 2 + 1 := by ring
  let J₀ := Polynomial.jacobiPoly ℝ (((d : ℝ) - 2) / 2) γ (n - 0)
  let J₁ := Polynomial.jacobiPoly ℝ (((d : ℝ) - 2) / 2 + 1) γ (n - 1)
  have hJ₀_pos : 0 < J₀.eval 1 := by
    rw [Polynomial.eval_one_jacobiPoly]; exact ring_choose_add_nat_pos (by linarith) _
  have hJ₁_pos : 0 < J₁.eval 1 := by
    rw [Polynomial.eval_one_jacobiPoly]; exact ring_choose_add_nat_pos (by linarith) _
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hp0 := congrArg (fun f : C(paraboloidSurface d, ℝ) ↦
      f (paraboloidSurfaceMk d ξp 0 ⟨le_rfl, zero_le_one⟩)) h0
    have hQ₀_0 : Q₀ (paraboloidSurfaceMk d ξp 0 ⟨le_rfl, zero_le_one⟩) = J₀.eval 1 := by
      dsimp only [Q₀]; rw [surfaceBasisFun_paraboloidSurfaceMk d hd1 (-1 / 2) γ Y₀ n ξp
        ⟨le_rfl, zero_le_one⟩, hY₀_eval]; simp [ha₀, J₀]
    have hQ₁_0 : Q₁ (paraboloidSurfaceMk d ξp 0 ⟨le_rfl, zero_le_one⟩) = 0 := by
      dsimp only [Q₁]; rw [surfaceBasisFun_paraboloidSurfaceMk d hd1 (-1 / 2) γ Y₁ n ξp
        ⟨le_rfl, zero_le_one⟩]; simp
    simp only [Q, ContinuousMap.add_apply, ContinuousMap.zero_apply, hQ₀_0, hQ₁_0] at hp0
    linarith
  refine ⟨Q, hQ_mem, hQ_ne, ?_⟩; rintro ⟨lam, hlam⟩
  have hop_add (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ}
      (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      surfaceParaboloidDiffOp d γ (fun η s ↦ Q (paraboloidSurfaceClamp d η s)) ξ t =
        surfaceEigenvalue d γ n 0 * Q₀ (paraboloidSurfaceMk d ξ t ⟨ht.1.le, ht.2.le⟩) +
          surfaceEigenvalue d γ n 1 * Q₁ (paraboloidSurfaceMk d ξ t ⟨ht.1.le, ht.2.le⟩) := by
    let u₀ (η : sphere _ 1) (s : ℝ) := Q₀ (paraboloidSurfaceClamp d η s)
    let u₁ (η : sphere _ 1) (s : ℝ) := Q₁ (paraboloidSurfaceClamp d η s)
    have h0_diff := surfaceBasisFun_clamp_diff hd1 γ Y₀ n ξ ht
    have h1_diff := surfaceBasisFun_clamp_diff hd1 γ Y₁ n ξ ht
    have hd1_ev : deriv (fun s ↦ u₀ ξ s + u₁ ξ s) =ᶠ[𝓝 t]
        fun s ↦ deriv (u₀ ξ) s + deriv (u₁ ξ) s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact deriv_fun_add (surfaceBasisFun_clamp_diff hd1 γ Y₀ n ξ hs).1
        (surfaceBasisFun_clamp_diff hd1 γ Y₁ n ξ hs).1
    have hrad_ext (m : ℕ) (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) :
        ContDiffAt ℝ 2 (sphereRadialExt fun η ↦
          surfaceBasisFun d (-1 / 2) γ Y n (paraboloidSurfaceClamp d η t))
          (ξ : EuclideanSpace ℝ (Fin d)) := by
      let c := (Polynomial.jacobiPoly ℝ (-1 / 2 + (m : ℝ) + ((d : ℝ) - 1) / 2) γ
        (n - m)).eval (1 - 2 * t) * t ^ ((m : ℝ) / 2)
      have hsc : (sphereRadialExt fun η ↦
          surfaceBasisFun d (-1 / 2) γ Y n (paraboloidSurfaceClamp d η t)) =
          c • sphereRadialExt fun η ↦ (Y : C(_, ℝ)) η := by
        ext y; by_cases hy : y = 0
        · simp [sphereRadialExt_eq, hy]
        · rw [sphereRadialExt_eq, dite_eq_right_of_eq_false (eq_false hy), Pi.smul_apply,
            smul_eq_mul, sphereRadialExt_eq, dite_eq_right_of_eq_false (eq_false hy),
            paraboloidSurfaceClamp_of_mem_Icc d _ ⟨ht.1.le, ht.2.le⟩,
            surfaceBasisFun_paraboloidSurfaceMk d hd1 (-1 / 2) γ Y n _ ⟨ht.1.le, ht.2.le⟩]
      rw [hsc]; exact (contDiffAt_sphereRadialExt_harmonic Y ξ).const_smul c
    have hlb_eq : sphereLaplaceBeltrami (fun η ↦ u₀ η t + u₁ η t) ξ =
        sphereLaplaceBeltrami (fun η ↦ u₀ η t) ξ + sphereLaplaceBeltrami (fun η ↦ u₁ η t) ξ := by
      have hsr : (sphereRadialExt fun η ↦ u₀ η t + u₁ η t) =
          (sphereRadialExt fun η ↦ u₀ η t) + (sphereRadialExt fun η ↦ u₁ η t) := by
        ext y; by_cases hy : y = 0 <;> simp [sphereRadialExt_eq, hy]
      rw [sphereLaplaceBeltrami_def, sphereLaplaceBeltrami_def, sphereLaplaceBeltrami_def, hsr]
      exact (hrad_ext 0 Y₀).laplacian_add (hrad_ext 1 Y₁)
    have hadd_op : surfaceParaboloidDiffOp d γ (fun η s ↦ Q (paraboloidSurfaceClamp d η s)) ξ t =
        surfaceParaboloidDiffOp d γ u₀ ξ t + surfaceParaboloidDiffOp d γ u₁ ξ t := by
      change surfaceParaboloidDiffOp d γ (fun η s ↦ u₀ η s + u₁ η s) ξ t = _
      rw [surfaceParaboloidDiffOp_apply, deriv_fun_add h0_diff.1 h1_diff.1, hd1_ev.deriv_eq,
        deriv_fun_add h0_diff.2 h1_diff.2, hlb_eq]
      simp only [surfaceParaboloidDiffOp_apply]; ring
    rw [hadd_op, surfaceBasisFun_pde_on_Ioo hd hγ (Nat.zero_le n) Y₀ ξ ht,
      surfaceBasisFun_pde_on_Ioo hd hγ hn Y₁ ξ ht]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ J₀.eval (1 - 2 * t)) 0)
    (J₀.eval 1 / 2) (half_pos hJ₀_pos)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ J₁.eval (1 - 2 * t)) 0)
    (J₁.eval 1 / 2) (half_pos hJ₁_pos)
  set t₀ : ℝ := min (1 / 2) (min (δ₀ / 2) (δ₁ / 2))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos))
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht₀_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩
  have hJ₀_ne : J₀.eval (1 - 2 * t₀) ≠ 0 := by
    have ht₀_d : dist t₀ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have h := hδ₀ ht₀_d; simp only [mul_zero, sub_zero, Real.dist_eq, abs_lt] at h; linarith
  have hJ₁_ne : J₁.eval (1 - 2 * t₀) ≠ 0 := by
    have ht₀_d : dist t₀ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have h := hδ₁ ht₀_d; simp only [mul_zero, sub_zero, Real.dist_eq, abs_lt] at h; linarith
  have hp_eq := hlam ξp t₀ ht₀_Ioo; have hm_eq := hlam ξm t₀ ht₀_Ioo
  rw [hop_add ξp ht₀_Ioo, paraboloidSurfaceClamp_of_mem_Icc d ξp ht₀_Icc] at hp_eq
  rw [hop_add ξm ht₀_Ioo, paraboloidSurfaceClamp_of_mem_Icc d ξm ht₀_Icc] at hm_eq
  have hQ₀_eq (ξ : sphere _ 1) :
      Q₀ (paraboloidSurfaceMk d ξ t₀ ht₀_Icc) = J₀.eval (1 - 2 * t₀) := by
    dsimp only [Q₀]; rw [surfaceBasisFun_paraboloidSurfaceMk d hd1 (-1 / 2) γ Y₀ n ξ ht₀_Icc,
      hY₀_eval]; simp [ha₀, J₀]
  have hQ₁_p : Q₁ (paraboloidSurfaceMk d ξp t₀ ht₀_Icc) =
      J₁.eval (1 - 2 * t₀) * t₀ ^ ((1 : ℝ) / 2) := by
    dsimp only [Q₁]; rw [surfaceBasisFun_paraboloidSurfaceMk d hd1 (-1 / 2) γ Y₁ n ξp ht₀_Icc,
      hY₁_p, Nat.cast_one, mul_one, ha₁]
  have hQ₁_m : Q₁ (paraboloidSurfaceMk d ξm t₀ ht₀_Icc) =
      -(J₁.eval (1 - 2 * t₀) * t₀ ^ ((1 : ℝ) / 2)) := by
    dsimp only [Q₁]; rw [surfaceBasisFun_paraboloidSurfaceMk d hd1 (-1 / 2) γ Y₁ n ξm ht₀_Icc,
      hY₁_m, Nat.cast_one, ha₁]; ring
  simp only [Q, ContinuousMap.add_apply, hQ₀_eq, hQ₁_p, hQ₁_m] at hp_eq hm_eq
  have hlam₀ : surfaceEigenvalue d γ n 0 = lam := mul_right_cancel₀ hJ₀_ne (by linarith)
  have hlam₁ : surfaceEigenvalue d γ n 1 = lam :=
    mul_right_cancel₀ (mul_ne_zero hJ₁_ne (Real.rpow_pos_of_pos ht₀_pos _).ne') (by linarith)
  exact surfaceEigenvalue_ne_of_ne hd hγ (Nat.zero_le n) hn (by decide) (hlam₀.trans hlam₁.symm)

/-! ## 2. Reproducing, Partial-Sum, and Projection Kernels -/

/-- Reproducing kernel `P_n(ϖ_{β, γ}; p, q)` of `surfaceOrthSubmodule d β γ n`, defined
basis-independently via `MvPolynomial.zonalHarmonic`. -/
def surfaceReprodKernel (d : ℕ) (β γ : ℝ) (n : ℕ) (p q : paraboloidSurface d) : ℝ :=
  if hd : 1 ≤ d then ∑ m ∈ Finset.range (n + 1),
    ((Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * p.1.2) *
      (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval
        (1 - 2 * q.1.2) / surfaceBasisNormSq d β γ m n) * p.1.2 ^ ((m : ℝ) / 2) *
      q.1.2 ^ ((m : ℝ) / 2) * (MvPolynomial.zonalHarmonic m (surfaceUnitDir d hd p) :
        C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) (surfaceUnitDir d hd q)
  else 0

/-- Definitional unfolding of `surfaceReprodKernel`. -/
theorem surfaceReprodKernel_def (d : ℕ) (β γ : ℝ) (n : ℕ) (p q : paraboloidSurface d) :
    surfaceReprodKernel d β γ n p q = if hd : 1 ≤ d then ∑ m ∈ Finset.range (n + 1),
      ((Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * p.1.2) *
        (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * q.1.2) / surfaceBasisNormSq d β γ m n) * p.1.2 ^ ((m : ℝ) / 2) *
        q.1.2 ^ ((m : ℝ) / 2) * (MvPolynomial.zonalHarmonic m (surfaceUnitDir d hd p) :
          C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) (surfaceUnitDir d hd q)
    else 0 := by rfl

/-- Symmetry of `surfaceReprodKernel` in `p` and `q`. -/
theorem surfaceReprodKernel_symm (d : ℕ) (β γ : ℝ) (n : ℕ) (p q : paraboloidSurface d) :
    surfaceReprodKernel d β γ n p q = surfaceReprodKernel d β γ n q p := by
  rw [surfaceReprodKernel_def, surfaceReprodKernel_def]; split_ifs with hd
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.zonalHarmonic_symm m (surfaceUnitDir d hd p) (surfaceUnitDir d hd q)]; ring
  · rfl

/-- Degree-zero specialization `surfaceReprodKernel d β γ 0 p q = 1` for `1 ≤ d`,
`-(((d : ℝ) + 1) / 2) < β`, and `-1 < γ`. -/
@[simp]
theorem surfaceReprodKernel_zero {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β)
    (hγ : -1 < γ) (p q : paraboloidSurface d) : surfaceReprodKernel d β γ 0 p q = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [surfaceReprodKernel_def, dite_eq_left_of_eq_true (eq_true hd), Finset.sum_range_one]
  simp [surfaceBasisNormSq_zero hβ hγ, MvPolynomial.zonalHarmonic_zero]

/-- Basis expansion of `surfaceReprodKernel d β γ n` in terms of any family of spherical-harmonic
orthonormal bases `b`. -/
theorem surfaceReprodKernel_eq_sum_basis {d : ℕ} (hd : 1 ≤ d) (β γ : ℝ) (n : ℕ)
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    (p q : paraboloidSurface d) :
    surfaceReprodKernel d β γ n p q = ∑ m ∈ Finset.range (n + 1), ∑ l : ι m,
      surfaceBasisFun d β γ ((MvPolynomial.sphericalHarmonicEquivLp m).symm (b m l)) n p *
        surfaceBasisFun d β γ ((MvPolynomial.sphericalHarmonicEquivLp m).symm (b m l)) n q /
        surfaceBasisNormSq d β γ m n := by
  rw [surfaceReprodKernel_def, dite_eq_left_of_eq_true (eq_true hd)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis m (b m)
      (surfaceUnitDir d hd p) (surfaceUnitDir d hd q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [surfaceBasisFun_apply_unitDir d hd, surfaceBasisFun_apply_unitDir d hd]; ring

/-- Joint continuity of `surfaceReprodKernel d β γ n` on
`paraboloidSurface d × paraboloidSurface d`. -/
theorem continuous_surfaceReprodKernel (d : ℕ) (β γ : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (surfaceReprodKernel d β γ n)) := by
  by_cases hd : 1 ≤ d
  · let b := fun m ↦ stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m)
    let Yb (m : ℕ) (l : _) := (MvPolynomial.sphericalHarmonicEquivLp m).symm (b m l)
    have heq : Function.uncurry (surfaceReprodKernel d β γ n) =
        fun pq : paraboloidSurface d × paraboloidSurface d ↦ ∑ m ∈ Finset.range (n + 1), ∑ l,
          surfaceBasisFun d β γ (Yb m l) n pq.1 * surfaceBasisFun d β γ (Yb m l) n pq.2 /
            surfaceBasisNormSq d β γ m n := by
      ext pq; exact surfaceReprodKernel_eq_sum_basis hd β γ n b pq.1 pq.2
    rw [heq]; exact continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun l _ ↦
      (((surfaceBasisFun d β γ _ n).continuous.comp continuous_fst).mul
        ((surfaceBasisFun d β γ _ n).continuous.comp continuous_snd)).div_const _
  · have hzero : Function.uncurry (surfaceReprodKernel d β γ n) = fun _ ↦ 0 := funext fun pq ↦ by
      change surfaceReprodKernel d β γ n pq.1 pq.2 = 0
      rw [surfaceReprodKernel_def, dite_eq_right_of_eq_false (eq_false hd)]
    rw [hzero]; exact continuous_const

private lemma continuous_surfaceReprodKernel_right (d : ℕ) (β γ : ℝ) (n : ℕ)
    (p : paraboloidSurface d) : Continuous (fun q ↦ surfaceReprodKernel d β γ n p q) :=
  (continuous_surfaceReprodKernel d β γ n).comp₂ continuous_const continuous_id

private lemma integrable_mul_surfaceReprodKernel {d : ℕ} {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (n : ℕ) {f : paraboloidSurface d → ℝ}
    (hf : Integrable f (paraboloidSurfaceMeasure d β γ)) (p : paraboloidSurface d) :
    Integrable (fun q ↦ f q * surfaceReprodKernel d β γ n p q)
      (paraboloidSurfaceMeasure d β γ) := by
  have : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  have hcont := continuous_surfaceReprodKernel_right d β γ n p
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards with q; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using hC q (Set.mem_univ _)) (abs_nonneg _)

/-- Zonal Gegenbauer expansion of `surfaceReprodKernel d β γ n` across all dimensions `2 ≤ d`. -/
theorem surfaceReprodKernel_eq_sum_zonalGegenbauerPoly {d : ℕ} (hd : 2 ≤ d) (β γ : ℝ) (n : ℕ)
    (p q : paraboloidSurface d) :
    surfaceReprodKernel d β γ n p q = ∑ m ∈ Finset.range (n + 1),
      ((Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * p.1.2) *
        (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * q.1.2) / surfaceBasisNormSq d β γ m n) * p.1.2 ^ ((m : ℝ) / 2) *
        q.1.2 ^ ((m : ℝ) / 2) * (Polynomial.zonalGegenbauerPoly (((d : ℝ) - 2) / 2) m).eval
          ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
            (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))⟫ := by
  rw [surfaceReprodKernel_def, dite_eq_left_of_eq_true (eq_true (by omega))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.zonalHarmonic_apply_eq_zonalGegenbauerPoly hd m, real_inner_comm]

/-- Polar-coordinate zonal Gegenbauer expansion of `surfaceReprodKernel d β γ n` valid on all of
`Set.Icc 0 1`, including the vertex `t = 0` or `s = 0`. -/
theorem surfaceReprodKernel_paraboloidSurfaceMk {d : ℕ} (hd : 2 ≤ d) (β γ : ℝ) (n : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    surfaceReprodKernel d β γ n (paraboloidSurfaceMk d ξ t ht) (paraboloidSurfaceMk d η s hs) =
      ∑ m ∈ Finset.range (n + 1),
        ((Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * t) *
          (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval
            (1 - 2 * s) / surfaceBasisNormSq d β γ m n) * t ^ ((m : ℝ) / 2) *
          s ^ ((m : ℝ) / 2) * (Polynomial.zonalGegenbauerPoly (((d : ℝ) - 2) / 2) m).eval
            ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫ := by
  rw [surfaceReprodKernel_eq_sum_zonalGegenbauerPoly hd]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Polynomial.zonalGegenbauerPoly_zero]
  · have hm2 : (m : ℝ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [Real.zero_rpow hm2]
    · rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp [Real.zero_rpow hm2]
      · simp only [coe_paraboloidSurfaceMk, paraboloidSurfaceMap_apply,
          surfaceUnitDir_paraboloidSurfaceMk d (by omega) ξ ht ht0,
          surfaceUnitDir_paraboloidSurfaceMk d (by omega) η hs hs0]

/-- Partial-sum kernel `K_n(ϖ_{β, γ}; p, q) = ∑ m ∈ range (n + 1), P_m(ϖ_{β, γ}; p, q)`. -/
def surfaceSumKernel (d : ℕ) (β γ : ℝ) (n : ℕ) (p q : paraboloidSurface d) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), surfaceReprodKernel d β γ m p q

/-- Definitional unfolding of `surfaceSumKernel`. -/
theorem surfaceSumKernel_def (d : ℕ) (β γ : ℝ) (n : ℕ) (p q : paraboloidSurface d) :
    surfaceSumKernel d β γ n p q =
      ∑ m ∈ Finset.range (n + 1), surfaceReprodKernel d β γ m p q := by rfl

/-- Symmetry of `surfaceSumKernel` in `p` and `q`. -/
theorem surfaceSumKernel_symm (d : ℕ) (β γ : ℝ) (n : ℕ) (p q : paraboloidSurface d) :
    surfaceSumKernel d β γ n p q = surfaceSumKernel d β γ n q p :=
  Finset.sum_congr rfl fun m _ ↦ surfaceReprodKernel_symm d β γ m p q

/-- Joint continuity of `surfaceSumKernel d β γ n` on
`paraboloidSurface d × paraboloidSurface d`. -/
theorem continuous_surfaceSumKernel (d : ℕ) (β γ : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (surfaceSumKernel d β γ n)) := by
  have h : Function.uncurry (surfaceSumKernel d β γ n) = fun pq ↦
      ∑ m ∈ Finset.range (n + 1), Function.uncurry (surfaceReprodKernel d β γ m) pq :=
    funext fun _ ↦ rfl
  rw [h]; exact continuous_finsetSum _ fun m _ ↦ continuous_surfaceReprodKernel d β γ m

/-- Degree-zero specialization `surfaceSumKernel d β γ 0 p q = 1` for `1 ≤ d`,
`-(((d : ℝ) + 1) / 2) < β`, and `-1 < γ`. -/
@[simp]
theorem surfaceSumKernel_zero {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β)
    (hγ : -1 < γ) (p q : paraboloidSurface d) :
    surfaceSumKernel d β γ 0 p q = 1 := by
  rw [surfaceSumKernel_def, Finset.sum_range_one, surfaceReprodKernel_zero hd hβ hγ]

/-- Orthogonal projection operator onto `surfaceOrthSubmodule d β γ n`. -/
def surfaceProj (d : ℕ) (β γ : ℝ) (n : ℕ) (f : paraboloidSurface d → ℝ)
    (p : paraboloidSurface d) : ℝ :=
  ∫ q, f q * surfaceReprodKernel d β γ n p q ∂(paraboloidSurfaceMeasure d β γ)

/-- Definitional unfolding of `surfaceProj`. -/
theorem surfaceProj_def (d : ℕ) (β γ : ℝ) (n : ℕ) (f : paraboloidSurface d → ℝ)
    (p : paraboloidSurface d) :
    surfaceProj d β γ n f p =
      ∫ q, f q * surfaceReprodKernel d β γ n p q ∂(paraboloidSurfaceMeasure d β γ) := by rfl

private lemma surfaceProj_surfaceBasisFun_of_basis {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (n : ℕ) {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    {m' n' : ℕ} (hm'n' : m' ≤ n')
    (Y' : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m') (p : paraboloidSurface d) :
    surfaceProj d β γ n (fun q ↦ surfaceBasisFun d β γ Y' n' q) p =
      if n = n' then surfaceBasisFun d β γ Y' n' p else 0 := by
  have : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  let Yb (m : ℕ) (l : ι m) := (MvPolynomial.sphericalHarmonicEquivLp m).symm (b m l)
  have hint (m : ℕ) (l : ι m) : Integrable (fun q ↦
      (surfaceBasisFun d β γ (Yb m l) n p / surfaceBasisNormSq d β γ m n) *
        (surfaceBasisFun d β γ Y' n' q * surfaceBasisFun d β γ (Yb m l) n q))
      (paraboloidSurfaceMeasure d β γ) :=
    ((surfaceBasisFun d β γ Y' n' * surfaceBasisFun d β γ (Yb m l) n).continuous
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have hsum : (fun q ↦ surfaceBasisFun d β γ Y' n' q * surfaceReprodKernel d β γ n p q) =
      fun q ↦ ∑ m ∈ Finset.range (n + 1), ∑ l : ι m,
        (surfaceBasisFun d β γ (Yb m l) n p / surfaceBasisNormSq d β γ m n) *
          (surfaceBasisFun d β γ Y' n' q * surfaceBasisFun d β γ (Yb m l) n q) := by
    ext q; rw [surfaceReprodKernel_eq_sum_basis hd β γ n b p q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [Yb]; ring
  rw [surfaceProj_def, hsum, MeasureTheory.integral_finsetSum (Finset.range (n + 1)) fun m _ ↦
    integrable_finsetSum _ fun l _ ↦ hint m l]
  have hterm : ∀ m ∈ Finset.range (n + 1), (∫ q, (∑ l : ι m,
        (surfaceBasisFun d β γ (Yb m l) n p / surfaceBasisNormSq d β γ m n) *
          (surfaceBasisFun d β γ Y' n' q * surfaceBasisFun d β γ (Yb m l) n q))
        ∂(paraboloidSurfaceMeasure d β γ)) = if n = n' then if m = m' then
        ∑ l : ι m', ⟪b m' l, MvPolynomial.sphericalHarmonicEquivLp m' Y'⟫ *
          surfaceBasisFun d β γ (Yb m' l) n p else 0 else 0 := fun m hm ↦ by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hint m l]
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases hcond : m' = m ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := hcond; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [MeasureTheory.integral_const_mul, integral_surfaceBasisFun_mul hd hβ hγ hm'n' hmn,
        dite_eq_left_of_eq_true (eq_true rfl), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        LinearEquiv.apply_symm_apply, real_inner_comm]
      field_simp [surfaceBasisNormSq_ne_zero hβ hγ m' n']
    · have hzero (l : ι m) : ∫ q, (surfaceBasisFun d β γ (Yb m l) n p /
          surfaceBasisNormSq d β γ m n) * (surfaceBasisFun d β γ Y' n' q *
          surfaceBasisFun d β γ (Yb m l) n q) ∂(paraboloidSurfaceMeasure d β γ) = 0 := by
        rw [MeasureTheory.integral_const_mul, integral_surfaceBasisFun_mul hd hβ hγ hm'n' hmn]
        by_cases hm' : m' = m
        · subst hm'; simp [show n' ≠ n from fun h ↦ hcond ⟨rfl, h⟩]
        · simp [hm']
      simp only [hzero, Finset.sum_const_zero]
      split_ifs with h1 h2 <;> [exact (hcond ⟨h2.symm, h1.symm⟩).elim; rfl; rfl]
  rw [Finset.sum_congr rfl hterm]
  by_cases hnn' : n = n'
  · subst hnn'; simp only [↓reduceIte]; rw [Finset.sum_eq_single m']
    · simp only [↓reduceIte]
      have hrepr := congrArg (MvPolynomial.sphericalHarmonicEquivLp m').symm
        ((b m').sum_repr' (MvPolynomial.sphericalHarmonicEquivLp m' Y'))
      rw [LinearEquiv.symm_apply_apply, map_sum] at hrepr
      have heval := congrArg (fun Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m' ↦
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) (surfaceUnitDir d hd p)) hrepr
      simp only [Submodule.coe_sum, ContinuousMap.sum_apply, map_smul,
        Submodule.coe_smul_of_tower, ContinuousMap.smul_apply, smul_eq_mul] at heval
      rw [surfaceBasisFun_apply_unitDir d hd, ← heval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [surfaceBasisFun_apply_unitDir d hd]; ring
    · intro m _ hm; simp [hm]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm'n')) hm
  · simp [hnn']

/-- Action of `surfaceProj d β γ n` on a basis function `surfaceBasisFun d β γ Y' n'`. -/
theorem surfaceProj_surfaceBasisFun {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (n : ℕ) {m' n' : ℕ} (hm'n' : m' ≤ n')
    (Y' : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m') (p : paraboloidSurface d) :
    surfaceProj d β γ n (fun q ↦ surfaceBasisFun d β γ Y' n' q) p =
      if n = n' then surfaceBasisFun d β γ Y' n' p else 0 :=
  surfaceProj_surfaceBasisFun_of_basis hd hβ hγ n
    (fun m ↦ stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    hm'n' Y' p

/-- Orthogonal projection `surfaceProj d β γ n` acts as the identity on
`surfaceOrthSubmodule d β γ n` and annihilates `surfaceOrthSubmodule d β γ k` for `k ≠ n`. -/
theorem surfaceProj_of_mem_surfaceOrthSubmodule {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (n : ℕ) {k : ℕ}
    {P : C(paraboloidSurface d, ℝ)} (hP : P ∈ surfaceOrthSubmodule d β γ k)
    (p : paraboloidSurface d) :
    surfaceProj d β γ n P p = if n = k then P p else 0 := by
  have : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  let b := fun m ↦ stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m)
  let B := surfaceOrthBasis hd hβ hγ b k
  have hrepr := congrArg Subtype.val (B.sum_repr ⟨P, hP⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrepr
  have hsum : (fun q ↦ P q * surfaceReprodKernel d β γ n p q) = fun q ↦
      ∑ idx, (B.repr ⟨P, hP⟩ idx) *
        ((B idx : C(paraboloidSurface d, ℝ)) q * surfaceReprodKernel d β γ n p q) := by
    ext q; conv_lhs => rw [← hrepr]
    simp [ContinuousMap.sum_apply, Finset.sum_mul, mul_assoc]
  rw [surfaceProj_def, hsum, MeasureTheory.integral_finsetSum Finset.univ fun idx _ ↦
    (integrable_mul_surfaceReprodKernel hβ hγ n ((B idx : C(paraboloidSurface d, ℝ)).continuous
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)) p).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul, ← surfaceProj_def, B, coe_surfaceOrthBasis_apply]
  have hbasis (idx : Σ m : Fin (k + 1),
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m.1))) :
      surfaceProj d β γ n (fun q ↦ surfaceBasisFun d β γ
        ((MvPolynomial.sphericalHarmonicEquivLp idx.1.1).symm (b idx.1.1 idx.2)) k q) p =
        if n = k then (surfaceOrthBasis hd hβ hγ b k idx : C(_, ℝ)) p else 0 := by
    rw [surfaceProj_surfaceBasisFun (by omega) hβ hγ n (Nat.lt_succ_iff.mp idx.1.2),
      coe_surfaceOrthBasis_apply]
  simp_rw [hbasis]
  split_ifs with hnk
  · conv_rhs => rw [← hrepr]
    simp [ContinuousMap.sum_apply, B]
  · exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _

private lemma mem_surfacePolyLeSubmodule_induction {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (n : ℕ)
    {motive : C(paraboloidSurface d, ℝ) → Prop}
    (h_orth : ∀ k ≤ n, ∀ Q ∈ surfaceOrthSubmodule d β γ k, motive Q)
    (h_zero : motive 0) (h_add : ∀ Q₁ Q₂, motive Q₁ → motive Q₂ → motive (Q₁ + Q₂))
    {P : C(paraboloidSurface d, ℝ)} (hP : P ∈ surfacePolyLeSubmodule d n) : motive P := by
  rw [surfacePolyLeSubmodule_eq_biSup_surfaceOrthSubmodule (by omega) hβ hγ n] at hP
  refine Submodule.iSup_induction _ (motive := motive) hP ?_ h_zero h_add
  intro k Q hQ; exact Submodule.iSup_induction _ (motive := motive) hQ
    (fun hk Q' hQ' ↦ h_orth k hk Q' hQ') h_zero h_add

private lemma surfaceProj_add {d : ℕ} {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ)
    (n : ℕ) (Q₁ Q₂ : C(paraboloidSurface d, ℝ)) (p : paraboloidSurface d) :
    surfaceProj d β γ n ⇑(Q₁ + Q₂) p = surfaceProj d β γ n Q₁ p + surfaceProj d β γ n Q₂ p := by
  have : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  simp only [surfaceProj_def, ContinuousMap.add_apply, add_mul]
  exact integral_add
    (integrable_mul_surfaceReprodKernel hβ hγ n
      (Q₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) p)
    (integrable_mul_surfaceReprodKernel hβ hγ n
      (Q₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) p)

/-- Every polynomial `P ∈ surfacePolyLeSubmodule d n` equals the sum of its orthogonal projections
`∑ m ∈ range (n + 1), surfaceProj d β γ m P`. -/
theorem sum_surfaceProj_eq_of_mem_surfacePolyLeSubmodule {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (n : ℕ) {P : C(paraboloidSurface d, ℝ)}
    (hP : P ∈ surfacePolyLeSubmodule d n) (p : paraboloidSurface d) :
    ∑ m ∈ Finset.range (n + 1), surfaceProj d β γ m P p = P p := by
  refine mem_surfacePolyLeSubmodule_induction hd hβ hγ n
    (motive := fun Q : C(paraboloidSurface d, ℝ) ↦
      ∑ m ∈ Finset.range (n + 1), surfaceProj d β γ m Q p = Q p) ?_ ?_ ?_ hP
  · intro k hk Q hQ
    have hproj (m : ℕ) : surfaceProj d β γ m Q p = if m = k then Q p else 0 :=
      surfaceProj_of_mem_surfaceOrthSubmodule hd hβ hγ m hQ p
    simp only [hproj, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff, hk, ↓reduceIte]
  · simp [surfaceProj_def]
  · intro Q₁ Q₂ h₁ h₂
    rw [Finset.sum_congr rfl (fun m _ ↦ surfaceProj_add hβ hγ m Q₁ Q₂ p), Finset.sum_add_distrib,
      h₁, h₂, ContinuousMap.add_apply]

/-- Reproducing property of `surfaceSumKernel d β γ n` on `surfacePolyLeSubmodule d n`. -/
theorem integral_mul_surfaceSumKernel_eq {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (n : ℕ) {P : C(paraboloidSurface d, ℝ)}
    (hP : P ∈ surfacePolyLeSubmodule d n) (p : paraboloidSurface d) :
    ∫ q, P q * surfaceSumKernel d β γ n p q ∂(paraboloidSurfaceMeasure d β γ) = P p := by
  have : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  have hP_int : Integrable (P : paraboloidSurface d → ℝ) (paraboloidSurfaceMeasure d β γ) :=
    P.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfn : (fun q ↦ P q * surfaceSumKernel d β γ n p q) =
      fun q ↦ ∑ m ∈ Finset.range (n + 1), P q * surfaceReprodKernel d β γ m p q := by
    ext q; rw [surfaceSumKernel_def, Finset.mul_sum]
  rw [hfn, MeasureTheory.integral_finsetSum (Finset.range (n + 1)) fun m _ ↦
    integrable_mul_surfaceReprodKernel hβ hγ m hP_int p]
  simp_rw [← surfaceProj_def]
  exact sum_surfaceProj_eq_of_mem_surfacePolyLeSubmodule hd hβ hγ n hP p

/-! ## 3. Cesàro `(C, δ)` Kernels, Means, and Uniform Polynomial Convergence -/

/-- Cesàro `(C, δ)` summability kernel `K_n^δ(ϖ_{β, γ}; p, q)` on `paraboloidSurface d`. -/
def surfaceCesaroKernel (d : ℕ) (β γ δ : ℝ) (n : ℕ) (p q : paraboloidSurface d) : ℝ :=
  (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
    Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) * surfaceSumKernel d β γ m p q

/-- Definitional unfolding of `surfaceCesaroKernel`. -/
theorem surfaceCesaroKernel_def (d : ℕ) (β γ δ : ℝ) (n : ℕ) (p q : paraboloidSurface d) :
    surfaceCesaroKernel d β γ δ n p q =
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) * surfaceSumKernel d β γ m p q := by rfl

/-- Symmetry of `surfaceCesaroKernel` in `p` and `q`. -/
theorem surfaceCesaroKernel_symm (d : ℕ) (β γ δ : ℝ) (n : ℕ) (p q : paraboloidSurface d) :
    surfaceCesaroKernel d β γ δ n p q = surfaceCesaroKernel d β γ δ n q p := by
  rw [surfaceCesaroKernel_def, surfaceCesaroKernel_def]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [surfaceSumKernel_symm]

/-- Joint continuity of `surfaceCesaroKernel d β γ δ n` on
`paraboloidSurface d × paraboloidSurface d`. -/
theorem continuous_surfaceCesaroKernel (d : ℕ) (β γ δ : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (surfaceCesaroKernel d β γ δ n)) := by
  have h : Function.uncurry (surfaceCesaroKernel d β γ δ n) = fun pq ↦
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
          Function.uncurry (surfaceSumKernel d β γ m) pq := funext fun _ ↦ rfl
  rw [h]; exact continuous_const.mul (continuous_finsetSum _ fun m _ ↦
    continuous_const.mul (continuous_surfaceSumKernel d β γ m))

/-- Degree-zero specialization `surfaceCesaroKernel d β γ δ 0 p q = 1` for `1 ≤ d`,
`-(((d : ℝ) + 1) / 2) < β`, and `-1 < γ`. -/
@[simp]
theorem surfaceCesaroKernel_zero {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β)
    (hγ : -1 < γ) (δ : ℝ) (p q : paraboloidSurface d) :
    surfaceCesaroKernel d β γ δ 0 p q = 1 := by
  rw [surfaceCesaroKernel_def, Finset.sum_range_one]; simp [surfaceSumKernel_zero hd hβ hγ]

private lemma sum_ring_choose_hockey_stick (δ : ℝ) (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), Ring.choose (δ - 1 + (r : ℝ)) r =
      Ring.choose (δ + (N : ℝ)) N := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ,
      show δ + ((M : ℝ) + 1) = (δ + (M : ℝ)) + 1 by ring,
      Ring.choose_succ_succ (δ + (M : ℝ)) M,
      show δ - 1 + ((M : ℝ) + 1) = δ + (M : ℝ) by ring, add_comm]

/-- Direct expansion of `surfaceCesaroKernel` in terms of `surfaceReprodKernel`. -/
theorem surfaceCesaroKernel_eq_sum_reprodKernel (d : ℕ) (β γ δ : ℝ) (n : ℕ)
    (p q : paraboloidSurface d) :
    surfaceCesaroKernel d β γ δ n p q =
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) * surfaceReprodKernel d β γ m p q := by
  rw [surfaceCesaroKernel_def]; congr 1
  simp_rw [surfaceSumKernel_def, Finset.mul_sum, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_Ico_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  rw [← sum_ring_choose_hockey_stick δ (n - k), Finset.range_eq_Ico]
  exact Finset.sum_bij' (fun m _ ↦ n - m) (fun r _ ↦ n - r)
    (fun m hm ↦ by simp only [Finset.mem_Ico] at hm ⊢; omega)
    (fun r hr ↦ by simp only [Finset.mem_Ico] at hk hr ⊢; omega)
    (fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega)
    (fun r hr ↦ by simp only [Finset.mem_Ico] at hr; omega) (fun _ _ ↦ rfl)

/-- Cesàro `(C, δ)` mean operator `S_n^δ(ϖ_{β, γ}; f)` on `paraboloidSurfaceMeasure d β γ`. -/
def surfaceCesaroMean (d : ℕ) (β γ δ : ℝ) (n : ℕ) (f : paraboloidSurface d → ℝ)
    (p : paraboloidSurface d) : ℝ :=
  ∫ q, f q * surfaceCesaroKernel d β γ δ n p q ∂(paraboloidSurfaceMeasure d β γ)

/-- Definitional unfolding of `surfaceCesaroMean`. -/
theorem surfaceCesaroMean_def (d : ℕ) (β γ δ : ℝ) (n : ℕ) (f : paraboloidSurface d → ℝ)
    (p : paraboloidSurface d) :
    surfaceCesaroMean d β γ δ n f p =
      ∫ q, f q * surfaceCesaroKernel d β γ δ n p q ∂(paraboloidSurfaceMeasure d β γ) := by rfl

/-- Projection expansion of `surfaceCesaroMean d β γ δ n f p` for any
`paraboloidSurfaceMeasure d β γ`-integrable function `f`. -/
theorem surfaceCesaroMean_eq_sum_surfaceProj {d : ℕ} {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β)
    (hγ : -1 < γ) (δ : ℝ) (n : ℕ) {f : paraboloidSurface d → ℝ}
    (hf : Integrable f (paraboloidSurfaceMeasure d β γ)) (p : paraboloidSurface d) :
    surfaceCesaroMean d β γ δ n f p =
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) * surfaceProj d β γ k f p := by
  have hfn : (fun q ↦ f q * surfaceCesaroKernel d β γ δ n p q) = fun q ↦
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
          (f q * surfaceReprodKernel d β γ k p q) := by
    ext q; rw [surfaceCesaroKernel_eq_sum_reprodKernel, mul_left_comm, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [surfaceCesaroMean_def, hfn, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum (Finset.range (n + 1)) fun k _ ↦
      (integrable_mul_surfaceReprodKernel hβ hγ k hf p).const_mul _]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, ← surfaceProj_def]

private lemma tendsto_ring_choose_sub_div {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) / Ring.choose (δ + (n : ℝ)) n)
      Filter.atTop (nhds 1) := by
  have hstep : Filter.Tendsto
      (fun m : ℕ ↦ Ring.choose (δ + (m : ℝ)) m / Ring.choose (δ + ((m + 1 : ℕ) : ℝ)) (m + 1))
      Filter.atTop (nhds 1) := by
    have hval : (fun m : ℕ ↦
        Ring.choose (δ + (m : ℝ)) m / Ring.choose (δ + ((m + 1 : ℕ) : ℝ)) (m + 1)) =
        fun m : ℕ ↦ 1 - δ / ((m : ℝ) + δ + 1) := by
      ext m; rw [ring_choose_add_nat_eq_poch, ring_choose_add_nat_eq_poch,
        ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Nat.factorial_succ]
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hpoch := (ascPochhammer_pos m (δ + 1) (by linarith)).ne'
      have hden : (m : ℝ) + δ + 1 ≠ 0 := by positivity
      push_cast; field_simp [hm_fac, hpoch, hden]; ring
    have hden : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + δ + 1) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    rw [hval]; simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  induction k with
  | zero => simp [div_self (ring_choose_add_nat_pos (by linarith) _).ne']
  | succ k ih =>
    simpa only [one_mul] using ((hstep.comp (Filter.tendsto_sub_atTop_nat (k + 1))).mul ih).congr'
      (by filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
          have hsub : n - (k + 1) + 1 = n - k := by omega
          have hne := (ring_choose_add_nat_pos (by linarith) (n - k)).ne'
          change Ring.choose (δ + ((n - (k + 1) : ℕ) : ℝ)) (n - (k + 1)) /
              Ring.choose (δ + (((n - (k + 1) + 1 : ℕ) : ℝ))) (n - (k + 1) + 1) *
              (Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) / Ring.choose (δ + (n : ℝ)) n) = _
          rw [hsub, div_mul_div_cancel₀ hne])

/-- Uniform convergence of Cesàro `(C, δ)` means `surfaceCesaroMean d β γ δ n P` to `P` on
`paraboloidSurface d` for every `P ∈ surfacePolyLeSubmodule d deg` and every `0 < δ`. -/
theorem tendstoUniformly_surfaceCesaroMean_of_mem_surfacePolyLeSubmodule {d : ℕ} (hd : 2 ≤ d)
    {β γ δ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (hδ : 0 < δ) (deg : ℕ)
    {P : C(paraboloidSurface d, ℝ)} (hP : P ∈ surfacePolyLeSubmodule d deg) :
    TendstoUniformly (fun n p ↦ surfaceCesaroMean d β γ δ n P p) P Filter.atTop := by
  have : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  have hP_int : Integrable (P : paraboloidSurface d → ℝ) (paraboloidSurfaceMeasure d β γ) :=
    P.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hproj_zero : ∀ k > deg, ∀ p : paraboloidSurface d, surfaceProj d β γ k P p = 0 := by
    intro k hkd p
    refine mem_surfacePolyLeSubmodule_induction hd hβ hγ deg
      (motive := fun Q : C(paraboloidSurface d, ℝ) ↦ surfaceProj d β γ k Q p = 0) ?_ ?_ ?_ hP
    · intro j hj Q hQ
      rw [surfaceProj_of_mem_surfaceOrthSubmodule hd hβ hγ k hQ p,
        ite_eq_right_iff.mpr (fun h ↦ (by omega : False).elim)]
    · simp [surfaceProj_def]
    · intro Q₁ Q₂ h₁ h₂; rw [surfaceProj_add hβ hγ k Q₁ Q₂ p, h₁, h₂, add_zero]
  have hcont_proj (k : ℕ) : Continuous (fun p ↦ surfaceProj d β γ k P p) := by
    have hker : Continuous (fun pq : paraboloidSurface d × paraboloidSurface d ↦
        P pq.2 * surfaceReprodKernel d β γ k pq.1 pq.2) :=
      (P.continuous.comp continuous_snd).mul (continuous_surfaceReprodKernel d β γ k)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hker.continuousOn
    exact MeasureTheory.continuous_of_dominated (bound := fun _ ↦ C)
      (fun p ↦ (P.continuous.mul
        (continuous_surfaceReprodKernel_right d β γ k p)).aestronglyMeasurable)
      (fun p ↦ Filter.Eventually.of_forall fun q ↦ hC (p, q) (Set.mem_univ _))
      (integrable_const C)
      (Filter.Eventually.of_forall fun q ↦ hker.comp (continuous_id.prodMk continuous_const))
  choose Mk hMk using fun k ↦
    isCompact_univ.exists_bound_of_continuousOn (hcont_proj k).continuousOn
  let M : ℝ := 1 + ∑ k ∈ Finset.range (deg + 1), max (Mk k) 0
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg (s := Finset.range (deg + 1)) fun k _ ↦ le_max_right (Mk k) 0]
  have hM_le (k : ℕ) (hk : k ∈ Finset.range (deg + 1)) (p : paraboloidSurface d) :
      |surfaceProj d β γ k P p| ≤ M := by
    have hle : Mk k ≤ ∑ j ∈ Finset.range (deg + 1), max (Mk j) 0 :=
      (le_max_left (Mk k) 0).trans (Finset.single_le_sum (fun j _ ↦ le_max_right (Mk j) 0) hk)
    linarith [show |surfaceProj d β γ k P p| ≤ Mk k from
      by simpa [Real.norm_eq_abs] using hMk k p (Set.mem_univ _)]
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hall_ev : ∀ᶠ n : ℕ in Filter.atTop, ∀ k ∈ Finset.range (deg + 1),
      |Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) / Ring.choose (δ + (n : ℝ)) n - 1| <
        ε / (((deg + 1 : ℕ) : ℝ) * M) :=
    (Filter.eventually_all_finset (Finset.range (deg + 1))).mpr fun k _ ↦ by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (tendsto_ring_choose_sub_div hδ k))
        (ε / (((deg + 1 : ℕ) : ℝ) * M)) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop deg, hall_ev] with n hndeg hcoeff p
  have hmean_eq : surfaceCesaroMean d β γ δ n P p = ∑ k ∈ Finset.range (deg + 1),
      (Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) / Ring.choose (δ + (n : ℝ)) n) *
        surfaceProj d β γ k P p := by
    rw [surfaceCesaroMean_eq_sum_surfaceProj hβ hγ δ n hP_int p, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_mono (by omega : deg + 1 ≤ n + 1))]
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · intro k hk1 hk2; rw [Finset.mem_range] at hk1 hk2
      rw [hproj_zero k (by omega) p, mul_zero, mul_zero]
  have hP_eq := sum_surfaceProj_eq_of_mem_surfacePolyLeSubmodule hd hβ hγ deg hP p
  rw [Real.dist_eq, abs_sub_comm, hmean_eq]; conv_lhs => enter [1, 2]; rw [← hP_eq]
  rw [← Finset.sum_sub_distrib]; simp_rw [← sub_one_mul]
  calc |∑ k ∈ Finset.range (deg + 1),
        (Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) / Ring.choose (δ + (n : ℝ)) n - 1) *
          surfaceProj d β γ k P p|
      ≤ ∑ k ∈ Finset.range (deg + 1),
          |Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) / Ring.choose (δ + (n : ℝ)) n - 1| *
            |surfaceProj d β γ k P p| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ _k ∈ Finset.range (deg + 1),
          |Ring.choose (δ + ((n - _k : ℕ) : ℝ)) (n - _k) / Ring.choose (δ + (n : ℝ)) n - 1| * M :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hM_le k hk p) (abs_nonneg _)
    _ < ∑ _k ∈ Finset.range (deg + 1), (ε / (((deg + 1 : ℕ) : ℝ) * M)) * M :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos deg)⟩ fun k hk ↦
          mul_lt_mul_of_pos_right (hcoeff k hk) hM_pos
    _ = ε := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero deg), hM_pos.ne']

/-! ## 4. Reduction to the Parabolic Biangle (`(3.9)`, `(3.10)`, and Rim Partial Sum) -/

private lemma intervalIntegrable_zonalPoly_inner {σ : ℝ} (hσ : 0 < σ) (P : ℝ[X]) (t z₁ : ℝ) :
    IntervalIntegrable
      (fun z₂ ↦ P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2))
      volume (-1) 1 := by
  have hc : Continuous fun z₂ : ℝ ↦ P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) := by fun_prop
  exact (Polynomial.intervalIntegrable_jacobiWeight_mul (α := σ - 1 / 2) (β := σ - 1 / 2)
    (by linarith) (by linarith) hc.continuousOn).congr fun z₂ hz₂ ↦ by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz₂
    rw [show 1 - z₂ ^ 2 = (1 - z₂) * (1 + z₂) by ring,
      Real.mul_rpow (sub_nonneg.mpr hz₂.2) (by linarith [hz₂.1]), mul_comm]

private lemma continuous_integral_zonalPoly_inner {σ : ℝ} (hσ : 0 < σ) (P : ℝ[X]) (t : ℝ) :
    Continuous fun z₁ ↦ ∫ z₂ in (-1 : ℝ)..1,
      P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
  let term (k j : ℕ) (z₁ z₂ : ℝ) : ℝ :=
    P.coeff k * (k.choose j : ℝ) * (((1 - z₁) / 2 * t) ^ j * ((1 + z₁) / 2 * z₂) ^ (k - j)) *
      (1 - z₂ ^ 2) ^ (σ - 1 / 2)
  have hint (k j : ℕ) (z₁ : ℝ) : IntervalIntegrable (term k j z₁) volume (-1) 1 :=
    (Polynomial.intervalIntegrable_jacobiWeight_mul (α := σ - 1 / 2) (β := σ - 1 / 2)
      (by linarith) (by linarith) (by fun_prop : Continuous fun z₂ : ℝ ↦ P.coeff k *
        (k.choose j : ℝ) * (((1 - z₁) / 2 * t) ^ j * ((1 + z₁) / 2 * z₂) ^ (k - j))
      ).continuousOn).congr fun z₂ hz₂ ↦ by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz₂; dsimp only [term]
      rw [show 1 - z₂ ^ 2 = (1 - z₂) * (1 + z₂) by ring,
        Real.mul_rpow (sub_nonneg.mpr hz₂.2) (by linarith [hz₂.1]), mul_comm]
  have heq : (fun z₁ ↦ ∫ z₂ in (-1 : ℝ)..1,
        P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) =
      fun z₁ ↦ ∑ k ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (k + 1),
        (P.coeff k * (k.choose j : ℝ) * (((1 - z₁) / 2 * t) ^ j * ((1 + z₁) / 2) ^ (k - j))) *
          ∫ z₂ in (-1 : ℝ)..1, z₂ ^ (k - j) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
    ext z₁
    have hexp : (fun z₂ ↦ P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
          (1 - z₂ ^ 2) ^ (σ - 1 / 2)) = fun z₂ ↦
        ∑ k ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (k + 1), term k j z₁ z₂ :=
      funext fun z₂ ↦ by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_pow, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [term]; ring
    rw [hexp, intervalIntegral.integral_finsetSum fun k _ ↦ by
        convert (IntervalIntegrable.sum (Finset.range (k + 1)) fun j _ ↦ hint k j z₁) using 1
        ext z₂; simp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint k j z₁]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z₂ _ ↦ by simp only [term, mul_pow]; ring
  rw [heq]; fun_prop

private lemma intervalIntegrable_zonalPoly_outer {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (P : ℝ[X]) (t : ℝ) :
    IntervalIntegrable (fun z₁ ↦ (∫ z₂ in (-1 : ℝ)..1,
      P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) *
        (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) volume (-1) 1 :=
  (Polynomial.intervalIntegrable_jacobiWeight_mul (α := lam) (β := σ - 1) (by linarith)
    (by linarith) (continuous_integral_zonalPoly_inner hσ P t).continuousOn).congr fun _ _ ↦ by
    ring

private lemma sum_double_integral_poly_eval {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (t : ℝ) (N : ℕ) (P : ℕ → ℝ[X]) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), c k * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) =
      ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        (∑ k ∈ Finset.range (N + 1), c k *
          (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂)) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
  have hterm : ∀ k ∈ Finset.range (N + 1), c k * (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) =
      ∫ z₁ in (-1 : ℝ)..1, c k * ((∫ z₂ in (-1 : ℝ)..1,
        (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) := fun k _ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z₁ _ ↦ ?_
    rw [show (fun z₂ ↦ (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₁) ^ lam *
          (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) = fun z₂ ↦
        ((P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) *
          ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) from funext fun _ ↦ by ring,
      intervalIntegral.integral_mul_const]; ring
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum fun k _ ↦
    (intervalIntegrable_zonalPoly_outer hlam hσ (P k) t).const_mul (c k)]
  refine intervalIntegral.integral_congr fun z₁ _ ↦ ?_
  have h1 (k : ℕ) : c k * ((∫ z₂ in (-1 : ℝ)..1,
        (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) =
      (∫ z₂ in (-1 : ℝ)..1, c k * ((P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
        (1 - z₂ ^ 2) ^ (σ - 1 / 2))) * (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, ← Finset.sum_mul, ← Finset.sum_mul,
    ← intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_zonalPoly_inner hσ (P k) t z₁).const_mul (c k),
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun z₂ _ ↦ ?_
  simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_zonalGegenbauerPoly_eq_double_integral {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    (hβ : -1 / 2 < β) (t : ℝ) (N : ℕ) (c : ℕ → ℝ) :
    ∑ m ∈ Finset.range (N + 1),
        c m * (Polynomial.zonalGegenbauerPoly (((d : ℝ) - 2) / 2) m).eval t =
      Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
        Polynomial.gegenbauerWeightConst (β + 1 / 2) * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          (∑ m ∈ Finset.range (N + 1), c m *
            (Polynomial.zonalGegenbauerPoly (β + ((d : ℝ) - 1) / 2) m).eval
              ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂)) *
            (1 - z₁) ^ (((d : ℝ) - 2) / 2) * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 ≤ ((d : ℝ) - 2) / 2 := by linarith
  have hσ : 0 < β + 1 / 2 := by linarith
  have hterm : ∀ m ∈ Finset.range (N + 1),
      c m * (Polynomial.zonalGegenbauerPoly (((d : ℝ) - 2) / 2) m).eval t =
        Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
          Polynomial.gegenbauerWeightConst (β + 1 / 2) * (c m *
          ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            (Polynomial.zonalGegenbauerPoly (β + ((d : ℝ) - 1) / 2) m).eval
                ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
              (1 - z₁) ^ (((d : ℝ) - 2) / 2) * (1 + z₁) ^ (β - 1 / 2) *
              (1 - z₂ ^ 2) ^ β) := fun m _ ↦ by
    rw [Polynomial.zonalGegenbauerPoly_eq_double_integral hlam hσ m t,
      show β + 1 / 2 - 1 = β - 1 / 2 by ring, show β + 1 / 2 - 1 / 2 = β by ring,
      show ((d : ℝ) - 2) / 2 + (β + 1 / 2) = β + ((d : ℝ) - 1) / 2 by ring]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  have hsum := sum_double_integral_poly_eval hlam hσ t N
    (fun m ↦ Polynomial.zonalGegenbauerPoly (β + ((d : ℝ) - 1) / 2) m) c
  rwa [show β + 1 / 2 - 1 = β - 1 / 2 by ring, show β + 1 / 2 - 1 / 2 = β by ring] at hsum

private lemma surfaceBasisNormSq_inv_eq {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β)
    (hγ : -1 < γ) (m n : ℕ) :
    (surfaceBasisNormSq d β γ m n)⁻¹ =
      (Polynomial.jacobiBetaConst (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ /
          Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ) /
        Polynomial.normalizedJacobiNormSq (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine inv_eq_of_mul_eq_one_right ?_
  rw [surfaceBasisNormSq_def, show (m : ℝ) + β + ((d : ℝ) - 1) / 2 =
      β + (m : ℝ) + ((d : ℝ) - 1) / 2 by ring, show ∀ a b c : ℝ,
      (a / b * c) * ((b / a) / c) = (a / b * (b / a)) * (c / c) from fun _ _ _ ↦ by ring,
    div_mul_div_cancel₀ (Polynomial.jacobiBetaConst_pos (by linarith) hγ).ne',
    div_self (Polynomial.jacobiBetaConst_pos (by linarith) hγ).ne',
    div_self (Polynomial.normalizedJacobiNormSq_pos (by linarith) hγ (n - m)).ne', mul_one]

private lemma parabolicReprodKernel_polar_eq_sum_zonal {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : -1 / 2 < β) (hγ : -1 < γ) (n : ℕ) (t₀ s₀ : ℝ) (ht₀ : 0 ≤ t₀) (hs₀ : 0 ≤ s₀)
    (u : ℝ) :
    ParabolicBiangle.parabolicReprodKernel γ (β + ((d : ℝ) - 1) / 2) n (Real.sqrt t₀, t₀)
        (Real.sqrt s₀ * u, s₀) = ∑ m ∈ Finset.range (n + 1),
        ((Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * t₀) *
          (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval
            (1 - 2 * s₀) / surfaceBasisNormSq d β γ m n) *
          t₀ ^ ((m : ℝ) / 2) * s₀ ^ ((m : ℝ) / 2) *
          (Polynomial.zonalGegenbauerPoly (β + ((d : ℝ) - 1) / 2) m).eval u := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [ParabolicBiangle.parabolicReprodKernel_boundary_left γ (by linarith) n ht₀]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [div_eq_mul_inv _ (surfaceBasisNormSq d β γ m n), surfaceBasisNormSq_inv_eq hd hβ.le hγ m n,
    show β + ((d : ℝ) - 1) / 2 + (m : ℝ) = β + (m : ℝ) + ((d : ℝ) - 1) / 2 by ring]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Polynomial.zonalGegenbauerPoly_zero]; ring
  · rcases eq_or_lt_of_le hs₀ with rfl | hs_pos
    · simp [Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero)]
    · rw [mul_div_cancel_left₀ u (Real.sqrt_pos.mpr hs_pos).ne']; ring

/-- For `2 ≤ d`, `-1 / 2 < β`, and `-1 < γ`, the reproducing kernel on `paraboloidSurface d`
equals the index-raising double integral of
`ParabolicBiangle.parabolicReprodKernel γ (β + (d - 1) / 2) n`. -/
theorem surfaceReprodKernel_eq_double_integral {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 < β)
    (hγ : -1 < γ) (n : ℕ) (p q : paraboloidSurface d) :
    surfaceReprodKernel d β γ n p q =
      Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
        Polynomial.gegenbauerWeightConst (β + 1 / 2) * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          ParabolicBiangle.parabolicReprodKernel γ (β + ((d : ℝ) - 1) / 2) n
            (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * ((1 - z₁) / 2 *
              ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
                (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))⟫ +
              (1 + z₁) / 2 * z₂), q.1.2) *
            (1 - z₁) ^ (((d : ℝ) - 2) / 2) * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β := by
  rw [surfaceReprodKernel_eq_sum_zonalGegenbauerPoly hd β γ n p q,
    sum_zonalGegenbauerPoly_eq_double_integral hd hβ _ n]; congr 1
  refine intervalIntegral.integral_congr fun z₁ _ ↦ intervalIntegral.integral_congr fun z₂ _ ↦ ?_
  rw [parabolicReprodKernel_polar_eq_sum_zonal hd hβ hγ n p.1.2 q.1.2
    (paraboloidSurface_snd_nonneg d p) (paraboloidSurface_snd_nonneg d q) _]

/-- Polar `(ξ, t), (η, s)` index-raising double-integral representation of
`surfaceReprodKernel d β γ n` valid across all `t, s ∈ Set.Icc 0 1`. -/
theorem surfaceReprodKernel_paraboloidSurfaceMk_eq_double_integral {d : ℕ} (hd : 2 ≤ d)
    {β γ : ℝ} (hβ : -1 / 2 < β) (hγ : -1 < γ) (n : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    surfaceReprodKernel d β γ n (paraboloidSurfaceMk d ξ t ht) (paraboloidSurfaceMk d η s hs) =
      Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
        Polynomial.gegenbauerWeightConst (β + 1 / 2) * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          ParabolicBiangle.parabolicReprodKernel γ (β + ((d : ℝ) - 1) / 2) n (Real.sqrt t, t)
            (Real.sqrt s * ((1 - z₁) / 2 *
              ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫ +
              (1 + z₁) / 2 * z₂), s) *
            (1 - z₁) ^ (((d : ℝ) - 2) / 2) * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β := by
  rw [surfaceReprodKernel_paraboloidSurfaceMk hd β γ n ξ η ht hs,
    sum_zonalGegenbauerPoly_eq_double_integral hd hβ _ n]; congr 1
  refine intervalIntegral.integral_congr fun z₁ _ ↦ intervalIntegral.integral_congr fun z₂ _ ↦ ?_
  rw [parabolicReprodKernel_polar_eq_sum_zonal hd hβ hγ n t s ht.1 hs.1 _]

/-- At `β = -1 / 2`, `2 ≤ d`, and `-1 < γ`, `surfaceReprodKernel d (-1 / 2) γ n p q` reduces
directly to `ParabolicBiangle.parabolicReprodKernel γ (((d : ℝ) - 2) / 2) n`. -/
theorem surfaceReprodKernel_neg_half_eq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : -1 < γ) (n : ℕ)
    (p q : paraboloidSurface d) :
    surfaceReprodKernel d (-1 / 2) γ n p q =
      ParabolicBiangle.parabolicReprodKernel γ (((d : ℝ) - 2) / 2) n (Real.sqrt p.1.2, p.1.2)
        (⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [surfaceReprodKernel_eq_sum_zonalGegenbauerPoly hd (-1 / 2) γ n p q,
    ParabolicBiangle.parabolicReprodKernel_boundary_left γ (by linarith) n
      (paraboloidSurface_snd_nonneg d p)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [div_eq_mul_inv _ (surfaceBasisNormSq d (-1 / 2) γ m n),
    surfaceBasisNormSq_inv_eq hd le_rfl hγ m n,
    show -1 / 2 + (m : ℝ) + ((d : ℝ) - 1) / 2 = ((d : ℝ) - 2) / 2 + (m : ℝ) by ring,
    show -1 / 2 + ((d : ℝ) - 1) / 2 = ((d : ℝ) - 2) / 2 by ring]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Polynomial.zonalGegenbauerPoly_zero]; ring
  · rcases eq_or_lt_of_le (paraboloidSurface_snd_nonneg d q) with hq0 | hq0
    · rw [← hq0, Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero)]; ring
    · rw [← sqrt_smul_surfaceUnitDir d (by omega) q, inner_smul_right,
        mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hq0).ne']; ring

/-- Polar `(ξ, t), (η, s)` form of the `β = -1 / 2` reduction valid on all of `Set.Icc 0 1`. -/
theorem surfaceReprodKernel_neg_half_paraboloidSurfaceMk {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hγ : -1 < γ) (n : ℕ) (ξ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    surfaceReprodKernel d (-1 / 2) γ n
        (paraboloidSurfaceMk d ξ t ht) (paraboloidSurfaceMk d η s hs) =
      ParabolicBiangle.parabolicReprodKernel γ (((d : ℝ) - 2) / 2) n (Real.sqrt t, t)
        (⟪(ξ : EuclideanSpace ℝ (Fin d)),
          (paraboloidSurfaceMk d η s hs : EuclideanSpace ℝ (Fin d) × ℝ).1⟫, s) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb_gt : -1 / 2 < ((d : ℝ) - 2) / 2 := by linarith
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [surfaceReprodKernel_neg_half_eq hd hγ n,
      ParabolicBiangle.parabolicReprodKernel_boundary_left γ hb_gt n (by simp),
      ParabolicBiangle.parabolicReprodKernel_boundary_left γ hb_gt n le_rfl]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [coe_paraboloidSurfaceMk, paraboloidSurfaceMap_apply]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Polynomial.zonalGegenbauerPoly_zero]
    · simp [Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero)]
  · rw [surfaceReprodKernel_neg_half_eq hd hγ n,
      surfaceUnitDir_paraboloidSurfaceMk d (by omega) ξ ht ht0]
    simp only [coe_paraboloidSurfaceMk, paraboloidSurfaceMap_apply]

/-- Univariate Jacobi integral formula for the rim partial-sum kernel
`surfaceSumKernel d (-1 / 2) γ n (paraboloidSurfaceMk d ξ 1 _) q`. -/
theorem surfaceSumKernel_rim_neg_half_eq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : -1 < γ) (n : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (q : paraboloidSurface d) :
    surfaceSumKernel d (-1 / 2) γ n (paraboloidSurfaceMk d ξ 1 ⟨zero_le_one, le_rfl⟩) q =
      ((Polynomial.jacobiPoly ℝ (γ + (d : ℝ) / 2) (((d : ℝ) - 2) / 2) n).eval 1 /
          Polynomial.normalizedJacobiNormSq (γ + (d : ℝ) / 2) (((d : ℝ) - 2) / 2) n) *
        Polynomial.jacobiWeightNormConst (γ + (d : ℝ) / 2) (((d : ℝ) - 2) / 2) *
        ∫ v in (-1 : ℝ)..1,
          (Polynomial.jacobiPoly ℝ (γ + (d : ℝ) / 2) (((d : ℝ) - 2) / 2) n).eval
              (ParabolicBiangle.parabolicCornerArg
                (⟪(ξ : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2) v) *
            Polynomial.jacobiWeight (γ + (d : ℝ) / 2) (((d : ℝ) - 2) / 2) v := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hx_mem : (⟪(ξ : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2) ∈
      ParabolicBiangle.parabolicBiangle := by
    rw [ParabolicBiangle.mem_parabolicBiangle_iff]; dsimp only
    have hcs := abs_real_inner_le_norm (ξ : EuclideanSpace ℝ (Fin d)) q.1.1
    rw [norm_eq_of_mem_sphere ξ, one_mul] at hcs
    exact ⟨by rw [← sq_abs, ← paraboloidSurface_norm_sq d q]
              exact pow_le_pow_left₀ (abs_nonneg _) hcs 2, paraboloidSurface_snd_le_one d q⟩
  have h1 : (paraboloidSurfaceMk d ξ 1 ⟨zero_le_one, le_rfl⟩).1.2 = 1 :=
    (congrArg Prod.snd (coe_paraboloidSurfaceMk d ξ 1 _)).trans (by simp)
  have hsum_eq : surfaceSumKernel d (-1 / 2) γ n
        (paraboloidSurfaceMk d ξ 1 ⟨zero_le_one, le_rfl⟩) q =
      ParabolicBiangle.parabolicSumKernel γ (((d : ℝ) - 2) / 2) n
        ParabolicBiangle.parabolicCorner (⟪(ξ : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2) := by
    rw [surfaceSumKernel_def, ParabolicBiangle.parabolicSumKernel_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [surfaceReprodKernel_neg_half_eq hd hγ m,
      surfaceUnitDir_paraboloidSurfaceMk d (by omega) ξ ⟨zero_le_one, le_rfl⟩ one_pos,
      h1, Real.sqrt_one, ParabolicBiangle.parabolicCorner_def]
  rw [hsum_eq, ParabolicBiangle.parabolicSumKernel_corner_eq hγ (by linarith) hx_mem n,
    show γ + ((d : ℝ) - 2) / 2 + 1 = γ + (d : ℝ) / 2 by ring]

/-! ## 5. Translation Operator, Pseudo-Convolution, and Kernel Bridges -/

/-- Surface translation operator lifting kernels on the parabolic biangle to
`paraboloidSurface d`. -/
def surfaceTransOp (d : ℕ) (hd : 2 ≤ d) (β _γ : ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (p q : paraboloidSurface d) : ℝ :=
  if β = -1 / 2 then
    g (Real.sqrt p.1.2, p.1.2)
      (⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2)
  else
    Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
      Polynomial.gegenbauerWeightConst (β + 1 / 2) * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * ((1 - z₁) / 2 *
          ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
            (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))⟫ +
          (1 + z₁) / 2 * z₂), q.1.2) *
          (1 - z₁) ^ (((d : ℝ) - 2) / 2) * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β

/-- Definitional unfolding of `surfaceTransOp`. -/
theorem surfaceTransOp_def (d : ℕ) (hd : 2 ≤ d) (β γ : ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (p q : paraboloidSurface d) :
    surfaceTransOp d hd β γ g p q = if β = -1 / 2 then
      g (Real.sqrt p.1.2, p.1.2)
        (⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2)
    else Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
      Polynomial.gegenbauerWeightConst (β + 1 / 2) * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * ((1 - z₁) / 2 *
          ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
            (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))⟫ +
          (1 + z₁) / 2 * z₂), q.1.2) *
          (1 - z₁) ^ (((d : ℝ) - 2) / 2) * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β := by rfl

/-- Specialization of `surfaceTransOp` at `β = -1 / 2`. -/
@[simp]
theorem surfaceTransOp_neg_half (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (p q : paraboloidSurface d) :
    surfaceTransOp d hd (-1 / 2) γ g p q =
      g (Real.sqrt p.1.2, p.1.2)
        (⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2) := by
  rw [surfaceTransOp_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Specialization of `surfaceTransOp` for `β ≠ -1 / 2`. -/
theorem surfaceTransOp_of_ne (d : ℕ) (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ -1 / 2) (γ : ℝ)
    (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p q : paraboloidSurface d) :
    surfaceTransOp d hd β γ g p q =
      Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
        Polynomial.gegenbauerWeightConst (β + 1 / 2) * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * ((1 - z₁) / 2 *
            ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
              (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))⟫ +
            (1 + z₁) / 2 * z₂), q.1.2) *
            (1 - z₁) ^ (((d : ℝ) - 2) / 2) * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β := by
  rw [surfaceTransOp_def, ite_eq_right_iff.mpr (fun h ↦ (hβ h).elim)]

/-- Pseudo-convolution `(f *_{V₀} g) p` on `paraboloidSurfaceMeasure d β γ`. -/
def surfacePseudoConv (d : ℕ) (hd : 2 ≤ d) (β γ : ℝ) (f : paraboloidSurface d → ℝ)
    (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p : paraboloidSurface d) : ℝ :=
  ∫ q, f q * surfaceTransOp d hd β γ g q p ∂(paraboloidSurfaceMeasure d β γ)

/-- Definitional unfolding of `surfacePseudoConv`. -/
theorem surfacePseudoConv_def (d : ℕ) (hd : 2 ≤ d) (β γ : ℝ) (f : paraboloidSurface d → ℝ)
    (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p : paraboloidSurface d) :
    surfacePseudoConv d hd β γ f g p =
      ∫ q, f q * surfaceTransOp d hd β γ g q p ∂(paraboloidSurfaceMeasure d β γ) := by rfl

/-- `surfaceReprodKernel d β γ n` equals `surfaceTransOp` applied to
`ParabolicBiangle.parabolicReprodKernel γ (β + (d - 1) / 2) n` for `2 ≤ d`, `-1 / 2 ≤ β`, and
`-1 < γ`. -/
theorem surfaceReprodKernel_eq_surfaceTransOp {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β)
    (hγ : -1 < γ) (n : ℕ) (p q : paraboloidSurface d) :
    surfaceReprodKernel d β γ n p q =
      surfaceTransOp d hd β γ
        (ParabolicBiangle.parabolicReprodKernel γ (β + ((d : ℝ) - 1) / 2) n) p q := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_gt
  · rw [surfaceTransOp_neg_half, show -1 / 2 + ((d : ℝ) - 1) / 2 = ((d : ℝ) - 2) / 2 by ring]
    exact surfaceReprodKernel_neg_half_eq hd hγ n p q
  · rw [surfaceTransOp_of_ne d hd hβ_gt.ne']
    exact surfaceReprodKernel_eq_double_integral hd hβ_gt hγ n p q

/-- `surfaceProj d β γ n f` equals `surfacePseudoConv` with
`ParabolicBiangle.parabolicReprodKernel γ (β + (d - 1) / 2) n`. -/
theorem surfaceProj_eq_surfacePseudoConv {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β)
    (hγ : -1 < γ) (n : ℕ) (f : paraboloidSurface d → ℝ) (p : paraboloidSurface d) :
    surfaceProj d β γ n f p =
      surfacePseudoConv d hd β γ f
        (ParabolicBiangle.parabolicReprodKernel γ (β + ((d : ℝ) - 1) / 2) n) p := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  rw [surfaceReprodKernel_symm d β γ n p q, surfaceReprodKernel_eq_surfaceTransOp hd hβ hγ n q p]

/-- `surfaceCesaroKernel d β γ δ n` equals `surfaceTransOp` applied to
`ParabolicBiangle.parabolicCesaroKernel γ (β + (d - 1) / 2) δ n` for `2 ≤ d`, `-1 / 2 ≤ β`, and
`-1 < γ`. -/
theorem surfaceCesaroKernel_eq_surfaceTransOp {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β)
    (hγ : -1 < γ) (δ : ℝ) (n : ℕ) (p q : paraboloidSurface d) :
    surfaceCesaroKernel d β γ δ n p q =
      surfaceTransOp d hd β γ
        (ParabolicBiangle.parabolicCesaroKernel γ (β + ((d : ℝ) - 1) / 2) δ n) p q := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_gt
  · rw [surfaceTransOp_neg_half, show -1 / 2 + ((d : ℝ) - 1) / 2 = ((d : ℝ) - 2) / 2 by ring,
      surfaceCesaroKernel_eq_sum_reprodKernel,
      ParabolicBiangle.parabolicCesaroKernel_eq_sum_reprodKernel]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [surfaceReprodKernel_neg_half_eq hd hγ m]
  · rw [surfaceTransOp_of_ne d hd hβ_gt.ne', surfaceCesaroKernel_eq_sum_reprodKernel]
    let u := ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
      (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))⟫
    let ck (k : ℕ) : ℝ :=
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k)
    let coeff (k m : ℕ) : ℝ := ((Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ
        (k - m)).eval (1 - 2 * p.1.2) * (Polynomial.jacobiPoly ℝ
        (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (k - m)).eval (1 - 2 * q.1.2) /
        surfaceBasisNormSq d β γ m k) * p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2)
    let P (k : ℕ) : ℝ[X] := ∑ m ∈ Finset.range (k + 1),
      Polynomial.C (coeff k m) * Polynomial.zonalGegenbauerPoly (β + ((d : ℝ) - 1) / 2) m
    have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h_inner_eq (k : ℕ) (z₁ z₂ : ℝ) :
        ParabolicBiangle.parabolicReprodKernel γ (β + ((d : ℝ) - 1) / 2) k
          (Real.sqrt p.1.2, p.1.2)
          (Real.sqrt q.1.2 * ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂), q.1.2) =
          (P k).eval ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) := by
      rw [parabolicReprodKernel_polar_eq_sum_zonal hd hβ_gt hγ k p.1.2 q.1.2
        (paraboloidSurface_snd_nonneg d p) (paraboloidSurface_snd_nonneg d q),
        Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [coeff]
    have hlhs : (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) * surfaceReprodKernel d β γ k p q =
        Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
          Polynomial.gegenbauerWeightConst (β + 1 / 2) *
          ∑ k ∈ Finset.range (n + 1), ck k * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            (P k).eval ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) * (1 - z₁) ^ (((d : ℝ) - 2) / 2) *
              (1 + z₁) ^ ((β + 1 / 2) - 1) * (1 - z₂ ^ 2) ^ ((β + 1 / 2) - 1 / 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [surfaceReprodKernel_eq_double_integral hd hβ_gt hγ k p q]
      simp_rw [← h_inner_eq k, show β + 1 / 2 - 1 = β - 1 / 2 by ring,
        show β + 1 / 2 - 1 / 2 = β by ring]; dsimp only [ck, u]; ring
    rw [hlhs, sum_double_integral_poly_eval (by linarith) (by linarith : 0 < β + 1 / 2) u n P ck]
    congr 1; refine intervalIntegral.integral_congr fun z₁ _ ↦
      intervalIntegral.integral_congr fun z₂ _ ↦ ?_
    simp_rw [show β + 1 / 2 - 1 = β - 1 / 2 by ring, show β + 1 / 2 - 1 / 2 = β by ring,
      ← h_inner_eq, ParabolicBiangle.parabolicCesaroKernel_eq_sum_reprodKernel, Finset.mul_sum]
    congr 3; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [ck]; ring

/-- `surfaceCesaroMean d β γ δ n f` equals `surfacePseudoConv` with
`ParabolicBiangle.parabolicCesaroKernel γ (β + (d - 1) / 2) δ n`. -/
theorem surfaceCesaroMean_eq_surfacePseudoConv {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β)
    (hγ : -1 < γ) (δ : ℝ) (n : ℕ) (f : paraboloidSurface d → ℝ) (p : paraboloidSurface d) :
    surfaceCesaroMean d β γ δ n f p = surfacePseudoConv d hd β γ f
        (ParabolicBiangle.parabolicCesaroKernel γ (β + ((d : ℝ) - 1) / 2) δ n) p := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  rw [surfaceCesaroKernel_symm d β γ δ n p q,
    surfaceCesaroKernel_eq_surfaceTransOp hd hβ hγ δ n q p]

/-! ## 6. Compiled Normalization Discrepancy Witnesses (`d = 2, n = 0`) -/

/-- Normalization discrepancy witness at `d = 2, β = 1 / 2, γ = 0, n = 0`: the reproducing kernel
equals `1`, whereas replacing `jacobiWeightNormConst` with unprimed `jacobiBetaConst` in the
double-integral formula gives `2 ≠ 1`. -/
theorem erratum_reprodV1_unprimed_const_ne (p q : paraboloidSurface 2) :
    Polynomial.jacobiBetaConst ((((2 : ℕ) : ℝ) - 2) / 2) (1 / 2 - 1 / 2) *
        Polynomial.gegenbauerWeightConst (1 / 2 + 1 / 2) *
        ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          ParabolicBiangle.parabolicReprodKernel 0 (1 / 2 + ((2 : ℕ) - 1) / 2) 0
            (Real.sqrt p.1.2, p.1.2)
            (Real.sqrt q.1.2 * ((1 - z₁) / 2 *
              ⟪(surfaceUnitDir 2 (by omega) p : EuclideanSpace ℝ (Fin 2)),
                (surfaceUnitDir 2 (by omega) q : EuclideanSpace ℝ (Fin 2))⟫ +
              (1 + z₁) / 2 * z₂), q.1.2) *
            (1 - z₁) ^ ((((2 : ℕ) : ℝ) - 2) / 2) * (1 + z₁) ^ (1 / 2 - 1 / 2 : ℝ) *
            (1 - z₂ ^ 2) ^ (1 / 2 : ℝ) = 2 ∧
      surfaceReprodKernel 2 (1 / 2) 0 0 p q = 1 ∧ (2 : ℝ) ≠ 1 := by
  have hker (z₁ z₂ : ℝ) : ParabolicBiangle.parabolicReprodKernel 0 (1 / 2 + ((2 : ℕ) - 1) / 2) 0
      (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * ((1 - z₁) / 2 *
        ⟪(surfaceUnitDir 2 (by omega) p : EuclideanSpace ℝ (Fin 2)),
          (surfaceUnitDir 2 (by omega) q : EuclideanSpace ℝ (Fin 2))⟫ +
        (1 + z₁) / 2 * z₂), q.1.2) = 1 :=
    ParabolicBiangle.parabolicReprodKernel_zero (by norm_num) (by norm_num) _ _
  have hint_z₂ : ∫ z₂ in (-1 : ℝ)..1, (1 - z₂ ^ 2) ^ (1 / 2 : ℝ) =
      (Polynomial.gegenbauerWeightConst (1 : ℝ))⁻¹ := by
    rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
    exact Polynomial.intervalIntegral_one_sub_sq_rpow (lam := 1) (by norm_num)
  refine ⟨?_, surfaceReprodKernel_zero (by omega) (by norm_num) (by norm_num) p q, by norm_num⟩
  simp only [hker, show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num, Real.rpow_zero,
    show (1 / 2 - 1 / 2 : ℝ) = 0 by norm_num, one_mul, mul_one, hint_z₂,
    intervalIntegral.integral_const, smul_eq_mul]
  rw [Polynomial.jacobiBetaConst_def]
  norm_num [Real.Gamma_two, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
  field_simp [(Polynomial.gegenbauerWeightConst_pos (by norm_num : (-1 / 2 : ℝ) < 1)).ne']

/-- Normalization discrepancy witness at `d = 2, γ = 0, n = 0`: the rim partial-sum kernel
equals `1`, whereas replacing `jacobiWeightNormConst` with unprimed `jacobiBetaConst` gives
`4 ≠ 1`. -/
theorem erratum_rim_cor_unprimed_const_ne (ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (q : paraboloidSurface 2) :
    ((Polynomial.jacobiPoly ℝ (0 + (2 : ℝ) / 2) (((2 : ℝ) - 2) / 2) 0).eval 1 /
        Polynomial.normalizedJacobiNormSq (0 + (2 : ℝ) / 2) (((2 : ℝ) - 2) / 2) 0) *
      Polynomial.jacobiBetaConst (0 + (2 : ℝ) / 2) (((2 : ℝ) - 2) / 2) *
      ∫ v in (-1 : ℝ)..1, (Polynomial.jacobiPoly ℝ (0 + (2 : ℝ) / 2) (((2 : ℝ) - 2) / 2) 0).eval
            (ParabolicBiangle.parabolicCornerArg
              (⟪(ξ : EuclideanSpace ℝ (Fin 2)), q.1.1⟫, q.1.2) v) *
          Polynomial.jacobiWeight (0 + (2 : ℝ) / 2) (((2 : ℝ) - 2) / 2) v = 4 ∧
      surfaceSumKernel 2 (-1 / 2) 0 0 (paraboloidSurfaceMk 2 ξ 1 ⟨zero_le_one, le_rfl⟩) q = 1 ∧
      (4 : ℝ) ≠ 1 := by
  refine ⟨?_, surfaceSumKernel_zero (by omega) (by norm_num) (by norm_num) _ q, by norm_num⟩
  rw [show 0 + (2 : ℝ) / 2 = 1 by norm_num, show ((2 : ℝ) - 2) / 2 = 0 by norm_num,
    Polynomial.jacobiPoly_zero, Polynomial.eval_one,
    Polynomial.normalizedJacobiNormSq_zero (by norm_num) (by norm_num), div_one, one_mul]
  simp_rw [Polynomial.eval_one, one_mul]
  rw [Polynomial.intervalIntegral_jacobiWeight (by norm_num) (by norm_num),
    Polynomial.jacobiWeightNormConst_def]; norm_num
  field_simp [(Polynomial.jacobiBetaConst_pos (α := 1) (β := 0) (by norm_num)
    (by norm_num)).ne']

end Papers.arxiv_2108_00247

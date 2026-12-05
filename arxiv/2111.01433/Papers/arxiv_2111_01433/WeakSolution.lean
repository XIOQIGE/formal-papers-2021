module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2111_01433.Defs

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weak Solutions and Canonical Radial-Temporal Cutoff Test Function

Weak formulation of `u_{tt} - Δu - (1 + t)^{-β} Δu_t = |u|^p` on `(0, T) × ℝⁿ`, together with the
canonical smooth compactly supported radial-temporal test function `ψ(t, x) = ψ₁(x)^ℓ ψ₂(t)^η`
used in the blow-up test-function argument.

## Main declarations

* `IsWeakTestFun`, `weakTestDt`, `weakTestDtt`, `weakTestLap`, `weakTestLapDt`,
  and `weakTestLapDt_eq_deriv_weakTestLap`: `C³` compactly supported test functions vanishing with
  first time derivative at `t = T`, their derivative operators, regularity, compact support, and
  Schwarz commutation `Δ(ψ_t) = (Δψ)_t`.
* `IsWeakSolutionOn`, `IsGlobalWeakSolution`: weak solutions on
  `(0, T)` and global weak solutions on `(0, ∞)`, with termwise integrability for `p > 1`.
* `Papers.«arxiv-2111.01433».cutoffProfile`, `baseSpatialCutoff`, `spatialCutoff`, `temporalCutoff`,
  `blowUpTestFun`: canonical `C^∞` radial-temporal cutoff test function with regularity, `[0, 1]`
  bounds, derivative identities, uniform profile derivative bounds, and support inclusions.

## Source correspondence

* Weak solution definition, weak formulation, and canonical radial-temporal test function
  `ψ₁^ℓ ψ₂^η` (`arXiv:2111.01433v1`, Section 4).

## Formalization notes

* None.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian RealInnerProductSpace

namespace Papers.arxiv_2111_01433

/-! ### Weak test functions and derivative operators -/

/-- Admissible test function on `[0, T] × ℝⁿ`: globally `C³`, compactly supported, and vanishing
together with its first time derivative at `t = T`. -/
@[expose] def IsWeakTestFun (n : ℕ) (T : ℝ) (ψ : ℝ × Space n → ℝ) : Prop :=
  ContDiff ℝ 3 ψ ∧ HasCompactSupport ψ ∧
    (∀ x : Space n, ψ (T, x) = 0) ∧
    (∀ x : Space n, deriv (fun t ↦ ψ (t, x)) T = 0)

theorem isWeakTestFun_def (n : ℕ) (T : ℝ) (ψ : ℝ × Space n → ℝ) :
    IsWeakTestFun n T ψ =
      (ContDiff ℝ 3 ψ ∧ HasCompactSupport ψ ∧
        (∀ x : Space n, ψ (T, x) = 0) ∧
        (∀ x : Space n, deriv (fun t ↦ ψ (t, x)) T = 0)) := rfl

@[simp]
theorem isWeakTestFun_iff {n : ℕ} {T : ℝ} {ψ : ℝ × Space n → ℝ} :
    IsWeakTestFun n T ψ ↔ ContDiff ℝ 3 ψ ∧ HasCompactSupport ψ ∧
      (∀ x : Space n, ψ (T, x) = 0) ∧ (∀ x : Space n, deriv (fun t ↦ ψ (t, x)) T = 0) :=
  Iff.rfl

/-- First time derivative `ψ_t(t, x)`. -/
@[expose] def weakTestDt {n : ℕ} (ψ : ℝ × Space n → ℝ) (t : ℝ) (x : Space n) : ℝ :=
  deriv (fun s ↦ ψ (s, x)) t

/-- Second time derivative `ψ_{tt}(t, x)`. -/
@[expose] def weakTestDtt {n : ℕ} (ψ : ℝ × Space n → ℝ) (t : ℝ) (x : Space n) : ℝ :=
  iteratedDeriv 2 (fun s ↦ ψ (s, x)) t

/-- Spatial Laplacian `Δψ(t, x)`. -/
@[expose] def weakTestLap {n : ℕ} (ψ : ℝ × Space n → ℝ) (t : ℝ) (x : Space n) : ℝ :=
  Δ (fun y ↦ ψ (t, y)) x

/-- Spatial Laplacian of the time derivative `Δ(ψ_t)(t, x)`. -/
@[expose] def weakTestLapDt {n : ℕ} (ψ : ℝ × Space n → ℝ) (t : ℝ) (x : Space n) : ℝ :=
  Δ (fun y ↦ deriv (fun s ↦ ψ (s, y)) t) x

theorem weakTestDt_def {n : ℕ} (ψ : ℝ × Space n → ℝ) (t : ℝ) (x : Space n) :
    weakTestDt ψ t x = deriv (fun s ↦ ψ (s, x)) t := rfl

theorem weakTestDtt_def {n : ℕ} (ψ : ℝ × Space n → ℝ) (t : ℝ) (x : Space n) :
    weakTestDtt ψ t x = iteratedDeriv 2 (fun s ↦ ψ (s, x)) t := rfl

theorem weakTestLap_def {n : ℕ} (ψ : ℝ × Space n → ℝ) (t : ℝ) (x : Space n) :
    weakTestLap ψ t x = Δ (fun y ↦ ψ (t, y)) x := rfl

theorem weakTestLapDt_def {n : ℕ} (ψ : ℝ × Space n → ℝ) (t : ℝ) (x : Space n) :
    weakTestLapDt ψ t x = Δ (fun y ↦ deriv (fun s ↦ ψ (s, y)) t) x := rfl

section TestFunDeriv

variable {n : ℕ} {ψ : ℝ × Space n → ℝ}

private lemma hasDerivAt_slice_left {g : ℝ × Space n → ℝ} {t : ℝ} {x : Space n}
    (hg : DifferentiableAt ℝ g (t, x)) :
    HasDerivAt (fun s ↦ g (s, x)) (fderiv ℝ g (t, x) (1, 0)) t := by
  have hL : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ (Space n)) t := by
    simpa [add_comm] using
      ((ContinuousLinearMap.inl ℝ ℝ (Space n)).hasFDerivAt.const_add ((0 : ℝ), x))
  have hcomp := (hg.hasFDerivAt.comp t hL).hasDerivAt
  simpa [Function.comp_def] using hcomp

private lemma fderiv_apply_const_at {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : E → F →L[ℝ] G} {x : E} (hc : DifferentiableAt ℝ c x) (v : F) (w : E) :
    fderiv ℝ (fun y ↦ c y v) x w = fderiv ℝ c x w v := by
  rw [fderiv_clm_apply hc (differentiableAt_const v)]
  simp

private lemma iteratedFDeriv_two_slice_right {g : ℝ × Space n → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ)
    (x v : Space n) :
    iteratedFDeriv ℝ 2 (fun y ↦ g (t, y)) x ![v, v] =
      iteratedFDeriv ℝ 2 g (t, x) ![(0, v), (0, v)] := by
  have hslice : (fun y ↦ g (t, y)) =
      (fun z ↦ g ((t, (0 : Space n)) + z)) ∘ ContinuousLinearMap.inr ℝ ℝ (Space n) := by
    ext y; simp
  have hgshift : ContDiff ℝ 2 (fun z ↦ g ((t, (0 : Space n)) + z)) :=
    hg.comp (contDiff_const.add contDiff_id)
  rw [hslice, (ContinuousLinearMap.inr ℝ ℝ (Space n)).iteratedFDeriv_comp_right hgshift x le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.inr_apply]
  have hadd : iteratedFDeriv ℝ 2 (fun z ↦ g ((t, (0 : Space n)) + z)) (0, x) =
      iteratedFDeriv ℝ 2 g ((t, (0 : Space n)) + (0, x)) := by
    simpa [add_comm] using congrArg (fun f : ℝ × Space n → _ ↦ f (0, x))
      (iteratedFDeriv_comp_add_right' (f := g) 2 (t, (0 : Space n)))
  rw [hadd]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem weakTestDt_eq_fderiv (hψ : ContDiff ℝ 1 ψ) (t : ℝ) (x : Space n) :
    weakTestDt ψ t x = fderiv ℝ ψ (t, x) (1, 0) :=
  (hasDerivAt_slice_left (hψ.differentiable one_ne_zero (t, x))).deriv

theorem weakTestDtt_eq_iteratedFDeriv (hψ : ContDiff ℝ 2 ψ) (t : ℝ) (x : Space n) :
    weakTestDtt ψ t x = iteratedFDeriv ℝ 2 ψ (t, x) ![(1, 0), (1, 0)] := by
  have hdt : (fun s ↦ deriv (fun u ↦ ψ (u, x)) s) = fun s ↦ fderiv ℝ ψ (s, x) (1, 0) := by
    ext s; exact weakTestDt_eq_fderiv (hψ.of_le (by norm_num)) s x
  have hg : ContDiff ℝ 1 (fun p : ℝ × Space n ↦ fderiv ℝ ψ p (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space n))).contDiff.comp
      (hψ.fderiv_right (by norm_num))
  rw [weakTestDtt_def, iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (fun s ↦ deriv (fun u ↦ ψ (u, x)) s) t = _
  rw [hdt, (hasDerivAt_slice_left (hg.differentiable one_ne_zero (t, x))).deriv,
    fderiv_apply_const_at
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t, x)),
    iteratedFDeriv_two_apply]
  rfl

theorem weakTestLap_eq_sum_iteratedFDeriv (hψ : ContDiff ℝ 2 ψ) (t : ℝ) (x : Space n) :
    weakTestLap ψ t x =
      ∑ i, iteratedFDeriv ℝ 2 ψ (t, x)
        ![(0, stdOrthonormalBasis ℝ (Space n) i), (0, stdOrthonormalBasis ℝ (Space n) i)] := by
  rw [weakTestLap_def, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_congr rfl fun i _ ↦
    iteratedFDeriv_two_slice_right hψ t x (stdOrthonormalBasis ℝ (Space n) i)

theorem weakTestLapDt_eq_sum_iteratedFDeriv (hψ : ContDiff ℝ 3 ψ) (t : ℝ) (x : Space n) :
    weakTestLapDt ψ t x =
      ∑ i, iteratedFDeriv ℝ 2 (fun p : ℝ × Space n ↦ fderiv ℝ ψ p (1, 0)) (t, x)
        ![(0, stdOrthonormalBasis ℝ (Space n) i), (0, stdOrthonormalBasis ℝ (Space n) i)] := by
  have hg : ContDiff ℝ 2 (fun p : ℝ × Space n ↦ fderiv ℝ ψ p (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space n))).contDiff.comp
      (hψ.fderiv_right (by norm_num))
  have hfun : (fun y ↦ deriv (fun s ↦ ψ (s, y)) t) = fun y ↦ fderiv ℝ ψ (t, y) (1, 0) := by
    ext y; exact weakTestDt_eq_fderiv (hψ.of_le (by norm_num)) t y
  rw [weakTestLapDt_def, hfun, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_congr rfl fun i _ ↦
    iteratedFDeriv_two_slice_right hg t x (stdOrthonormalBasis ℝ (Space n) i)

/-- Schwarz commutation: `Δ(ψ_t)(t, x) = (Δψ)_t(t, x)` for `C³` test functions `ψ`. -/
theorem weakTestLapDt_eq_deriv_weakTestLap (hψ : ContDiff ℝ 3 ψ) (t : ℝ) (x : Space n) :
    weakTestLapDt ψ t x = deriv (fun s ↦ weakTestLap ψ s x) t := by
  let b := stdOrthonormalBasis ℝ (Space n)
  let T : ℝ × Space n := (1, 0)
  let g : ℝ × Space n → ℝ := fun p ↦ fderiv ℝ ψ p T
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hg : ContDiff ℝ 2 g :=
    (ContinuousLinearMap.apply ℝ ℝ T).contDiff.comp (hψ.fderiv_right (by norm_num))
  have hψ_diff : ∀ p, DifferentiableAt ℝ ψ p := fun p ↦ (hψ.differentiable (by decide)) p
  have hψ'_diff : ∀ p, DifferentiableAt ℝ (fderiv ℝ ψ) p :=
    fun p ↦ (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  have hterm (i : Fin (finrank ℝ (Space n))) :
      iteratedFDeriv ℝ 2 g (t, x) ![(0, b i), (0, b i)] =
        deriv (fun s ↦ iteratedFDeriv ℝ 2 ψ (s, x) ![(0, b i), (0, b i)]) t := by
    let V : ℝ × Space n := (0, b i)
    let h : ℝ × Space n → ℝ := fun p ↦ fderiv ℝ ψ p V
    have hh : ContDiff ℝ 2 h :=
      (ContinuousLinearMap.apply ℝ ℝ V).contDiff.comp (hψ.fderiv_right (by norm_num))
    have hh'_diff : DifferentiableAt ℝ (fderiv ℝ h) (t, x) :=
      (hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t, x)
    have hfg_eq : (fun p ↦ fderiv ℝ g p V) = fun p ↦ fderiv ℝ h p T := by
      ext p
      rw [fderiv_apply_const_at (hψ'_diff p) T V, fderiv_apply_const_at (hψ'_diff p) V T]
      exact second_derivative_symmetric (fun q ↦ (hψ_diff q).hasFDerivAt)
        (hψ'_diff p).hasFDerivAt V T
    have hL : iteratedFDeriv ℝ 2 g (t, x) ![V, V] = fderiv ℝ (fderiv ℝ h) (t, x) V T := by
      rw [iteratedFDeriv_two_apply]
      change fderiv ℝ (fderiv ℝ g) (t, x) V V = _
      have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) (t, x) :=
        (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t, x)
      rw [← fderiv_apply_const_at hg'_diff V V, hfg_eq, fderiv_apply_const_at hh'_diff T V]
    have hR : deriv (fun s ↦ iteratedFDeriv ℝ 2 ψ (s, x) ![V, V]) t =
        fderiv ℝ (fderiv ℝ h) (t, x) T V := by
      have hid : (fun s ↦ iteratedFDeriv ℝ 2 ψ (s, x) ![V, V]) =
          fun s ↦ fderiv ℝ h (s, x) V := by
        ext s
        rw [iteratedFDeriv_two_apply]
        exact (fderiv_apply_const_at (hψ'_diff (s, x)) V V).symm
      have hcd1 : ContDiff ℝ 1 (fun p : ℝ × Space n ↦ fderiv ℝ h p V) :=
        (ContinuousLinearMap.apply ℝ ℝ V).contDiff.comp (hh.fderiv_right (by norm_num))
      rw [hid, (hasDerivAt_slice_left (hcd1.differentiable one_ne_zero (t, x))).deriv,
        fderiv_apply_const_at hh'_diff V T]
    have hsymm_h : fderiv ℝ (fderiv ℝ h) (t, x) V T = fderiv ℝ (fderiv ℝ h) (t, x) T V :=
      second_derivative_symmetric (fun q ↦ ((hh.differentiable (by decide)) q).hasFDerivAt)
        hh'_diff.hasFDerivAt V T
    rw [hL, hsymm_h, hR]
  have hsum_deriv :
      deriv (fun s ↦ weakTestLap ψ s x) t =
        ∑ i, deriv (fun s ↦ iteratedFDeriv ℝ 2 ψ (s, x) ![(0, b i), (0, b i)]) t := by
    have hlap : (fun s ↦ weakTestLap ψ s x) =
        fun s ↦ ∑ i, iteratedFDeriv ℝ 2 ψ (s, x) ![(0, b i), (0, b i)] := by
      ext s; exact weakTestLap_eq_sum_iteratedFDeriv hψ2 s x
    have hdiff_term (i : Fin (finrank ℝ (Space n))) :
        DifferentiableAt ℝ (fun s ↦ iteratedFDeriv ℝ 2 ψ (s, x) ![(0, b i), (0, b i)]) t := by
      have h1 : ContDiff ℝ 1 (fun p : ℝ × Space n ↦
          iteratedFDeriv ℝ 2 ψ p ![(0, b i), (0, b i)]) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × Space n) ℝ
          ![(0, b i), (0, b i)]).contDiff.comp (hψ.iteratedFDeriv_right (m := 1) le_rfl)
      have hprod : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
        differentiableAt_id.prodMk (differentiableAt_const x)
      exact (h1.differentiable one_ne_zero (t, x)).comp t hprod
    rw [hlap, deriv_fun_sum (fun i _ ↦ hdiff_term i)]
  rw [weakTestLapDt_eq_sum_iteratedFDeriv hψ t x, hsum_deriv]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

theorem continuous_weakTestDt (hψ : ContDiff ℝ 3 ψ) :
    Continuous (Function.uncurry (weakTestDt ψ)) := by
  have hfun : Function.uncurry (weakTestDt ψ) = fun p ↦ fderiv ℝ ψ p (1, 0) := by
    ext p; exact weakTestDt_eq_fderiv (hψ.of_le (by norm_num)) p.1 p.2
  rw [hfun]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space n))).continuous).comp
    (hψ.continuous_fderiv (by decide))

theorem continuous_weakTestDtt (hψ : ContDiff ℝ 3 ψ) :
    Continuous (Function.uncurry (weakTestDtt ψ)) := by
  have hfun : Function.uncurry (weakTestDtt ψ) =
      fun p ↦ iteratedFDeriv ℝ 2 ψ p ![(1, 0), (1, 0)] := by
    ext p; exact weakTestDtt_eq_iteratedFDeriv (hψ.of_le (by norm_num)) p.1 p.2
  rw [hfun]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × Space n) ℝ
    ![(1, 0), (1, 0)]).continuous.comp ((hψ.iteratedFDeriv_right (m := 1) le_rfl).continuous)

theorem continuous_weakTestLap (hψ : ContDiff ℝ 3 ψ) :
    Continuous (Function.uncurry (weakTestLap ψ)) := by
  have hfun : Function.uncurry (weakTestLap ψ) =
      fun p ↦ ∑ i, iteratedFDeriv ℝ 2 ψ p
        ![(0, stdOrthonormalBasis ℝ (Space n) i), (0, stdOrthonormalBasis ℝ (Space n) i)] := by
    ext p; exact weakTestLap_eq_sum_iteratedFDeriv (hψ.of_le (by norm_num)) p.1 p.2
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × Space n) ℝ
    ![(0, stdOrthonormalBasis ℝ (Space n) i),
      (0, stdOrthonormalBasis ℝ (Space n) i)]).continuous.comp
    ((hψ.iteratedFDeriv_right (m := 1) le_rfl).continuous)

theorem continuous_weakTestLapDt (hψ : ContDiff ℝ 3 ψ) :
    Continuous (Function.uncurry (weakTestLapDt ψ)) := by
  have hg : ContDiff ℝ 2 (fun p : ℝ × Space n ↦ fderiv ℝ ψ p (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space n))).contDiff.comp
      (hψ.fderiv_right (by norm_num))
  have hfun : Function.uncurry (weakTestLapDt ψ) =
      fun p ↦ ∑ i, iteratedFDeriv ℝ 2 (fun q : ℝ × Space n ↦ fderiv ℝ ψ q (1, 0)) p
        ![(0, stdOrthonormalBasis ℝ (Space n) i), (0, stdOrthonormalBasis ℝ (Space n) i)] := by
    ext p; exact weakTestLapDt_eq_sum_iteratedFDeriv hψ p.1 p.2
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × Space n) ℝ
    ![(0, stdOrthonormalBasis ℝ (Space n) i),
      (0, stdOrthonormalBasis ℝ (Space n) i)]).continuous.comp
    ((hg.iteratedFDeriv_right (m := 0) le_rfl).continuous)

private lemma hasCompactSupport_of_vanish_off_tsupport {F G : ℝ × Space n → ℝ}
    (hF : HasCompactSupport F) (hG : ∀ p, p ∉ tsupport F → G p = 0) :
    HasCompactSupport G :=
  hF.mono' fun p hp ↦ by_contra fun hnot ↦ hp (hG p hnot)

theorem hasCompactSupport_weakTestDt (hψ : ContDiff ℝ 3 ψ) (hcpt : HasCompactSupport ψ) :
    HasCompactSupport (Function.uncurry (weakTestDt ψ)) := by
  refine hasCompactSupport_of_vanish_off_tsupport hcpt fun p hp ↦ ?_
  rw [Function.uncurry_apply_pair, weakTestDt_eq_fderiv (hψ.of_le (by norm_num)) p.1 p.2,
    fderiv_of_notMem_tsupport ℝ hp]
  simp

theorem hasCompactSupport_weakTestDtt (hψ : ContDiff ℝ 3 ψ) (hcpt : HasCompactSupport ψ) :
    HasCompactSupport (Function.uncurry (weakTestDtt ψ)) := by
  refine hasCompactSupport_of_vanish_off_tsupport hcpt fun p hp ↦ ?_
  have h0 : ψ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hp
  have hid : iteratedFDeriv ℝ 2 ψ p = 0 := by
    rw [(h0.iteratedFDeriv ℝ 2).eq_of_nhds]
    simp
  rw [Function.uncurry_apply_pair, weakTestDtt_eq_iteratedFDeriv (hψ.of_le (by norm_num)) p.1 p.2,
    hid]
  simp

theorem hasCompactSupport_weakTestLap (hψ : ContDiff ℝ 3 ψ) (hcpt : HasCompactSupport ψ) :
    HasCompactSupport (Function.uncurry (weakTestLap ψ)) := by
  refine hasCompactSupport_of_vanish_off_tsupport hcpt fun p hp ↦ ?_
  have h0 : ψ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hp
  have hid : iteratedFDeriv ℝ 2 ψ p = 0 := by
    rw [(h0.iteratedFDeriv ℝ 2).eq_of_nhds]
    simp
  rw [Function.uncurry_apply_pair,
    weakTestLap_eq_sum_iteratedFDeriv (hψ.of_le (by norm_num)) p.1 p.2, hid]
  simp

theorem hasCompactSupport_weakTestLapDt (hψ : ContDiff ℝ 3 ψ) (hcpt : HasCompactSupport ψ) :
    HasCompactSupport (Function.uncurry (weakTestLapDt ψ)) := by
  refine hasCompactSupport_of_vanish_off_tsupport hcpt fun p hp ↦ ?_
  have h0 : ψ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hp
  have hfd : (fun q ↦ fderiv ℝ ψ q (1, 0)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
    filter_upwards [h0.fderiv (𝕜 := ℝ)] with q hq
    simp [hq]
  have hid : iteratedFDeriv ℝ 2 (fun q : ℝ × Space n ↦ fderiv ℝ ψ q (1, 0)) p = 0 := by
    rw [(hfd.iteratedFDeriv ℝ 2).eq_of_nhds]
    simp
  rw [Function.uncurry_apply_pair, weakTestLapDt_eq_sum_iteratedFDeriv hψ p.1 p.2, hid]
  simp

theorem hasCompactSupport_uncurry_slice {F : ℝ × Space n → ℝ}
    (hF : HasCompactSupport F) (t : ℝ) : HasCompactSupport (fun x ↦ F (t, x)) :=
  HasCompactSupport.of_support_subset_isCompact (hF.isCompact.image continuous_snd)
    fun x hx ↦ ⟨(t, x), subset_tsupport F hx, rfl⟩

private lemma continuous_uncurry_slice {F : ℝ × Space n → ℝ} (hF : Continuous F) (t : ℝ) :
    Continuous (fun x ↦ F (t, x)) :=
  hF.comp ((continuous_const (y := t)).prodMk continuous_id)

theorem IsWeakTestFun.continuous_weakTestDt {T : ℝ} (h : IsWeakTestFun n T ψ) :
    Continuous (Function.uncurry (weakTestDt ψ)) :=
  Papers.arxiv_2111_01433.continuous_weakTestDt h.1

theorem IsWeakTestFun.continuous_weakTestDtt {T : ℝ} (h : IsWeakTestFun n T ψ) :
    Continuous (Function.uncurry (weakTestDtt ψ)) :=
  Papers.arxiv_2111_01433.continuous_weakTestDtt h.1

theorem IsWeakTestFun.continuous_weakTestLap {T : ℝ} (h : IsWeakTestFun n T ψ) :
    Continuous (Function.uncurry (weakTestLap ψ)) :=
  Papers.arxiv_2111_01433.continuous_weakTestLap h.1

theorem IsWeakTestFun.continuous_weakTestLapDt {T : ℝ} (h : IsWeakTestFun n T ψ) :
    Continuous (Function.uncurry (weakTestLapDt ψ)) :=
  Papers.arxiv_2111_01433.continuous_weakTestLapDt h.1

theorem IsWeakTestFun.hasCompactSupport_weakTestDt {T : ℝ} (h : IsWeakTestFun n T ψ) :
    HasCompactSupport (Function.uncurry (weakTestDt ψ)) :=
  Papers.arxiv_2111_01433.hasCompactSupport_weakTestDt h.1 h.2.1

theorem IsWeakTestFun.hasCompactSupport_weakTestDtt {T : ℝ} (h : IsWeakTestFun n T ψ) :
    HasCompactSupport (Function.uncurry (weakTestDtt ψ)) :=
  Papers.arxiv_2111_01433.hasCompactSupport_weakTestDtt h.1 h.2.1

theorem IsWeakTestFun.hasCompactSupport_weakTestLap {T : ℝ} (h : IsWeakTestFun n T ψ) :
    HasCompactSupport (Function.uncurry (weakTestLap ψ)) :=
  Papers.arxiv_2111_01433.hasCompactSupport_weakTestLap h.1 h.2.1

theorem IsWeakTestFun.hasCompactSupport_weakTestLapDt {T : ℝ} (h : IsWeakTestFun n T ψ) :
    HasCompactSupport (Function.uncurry (weakTestLapDt ψ)) :=
  Papers.arxiv_2111_01433.hasCompactSupport_weakTestLapDt h.1 h.2.1

end TestFunDeriv

/-! ### Weak solutions on `(0, T)` and global weak solutions -/

/-- Weak solution of `u_{tt} - Δu - (1 + t)^{-β} Δu_t = |u|^p` on `(0, T) × ℝⁿ`. -/
@[expose] def IsWeakSolutionOn (n : ℕ) (β p T : ℝ) (u₀ u₁ : Space n → ℝ)
    (u : ℝ → Space n → ℝ) : Prop :=
  0 < T ∧
    LocallyIntegrable u₀ (volume : Measure (Space n)) ∧
    LocallyIntegrable u₁ (volume : Measure (Space n)) ∧
    AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))) ∧
    (∀ K : Set (Space n), IsCompact K →
      IntegrableOn (fun tx : ℝ × Space n ↦ |u tx.1 tx.2| ^ p) (Ioo 0 T ×ˢ K)
        (volume.prod volume)) ∧
    (∀ ψ : ℝ × Space n → ℝ, IsWeakTestFun n T ψ →
      (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) +
          (∫ x : Space n, u₁ x * ψ (0, x)) -
          (∫ x : Space n, u₀ x * weakTestLap ψ 0 x) -
          (∫ x : Space n, u₀ x * weakTestDt ψ 0 x) =
        (∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestDtt ψ t x) +
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ x : Space n, u t x * weakTestLapDt ψ t x) -
          (∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestLap ψ t x) -
          (∫ t in (0 : ℝ)..T,
            β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u t x * weakTestLap ψ t x))

theorem isWeakSolutionOn_def (n : ℕ) (β p T : ℝ) (u₀ u₁ : Space n → ℝ)
    (u : ℝ → Space n → ℝ) :
    IsWeakSolutionOn n β p T u₀ u₁ u =
      (0 < T ∧ LocallyIntegrable u₀ volume ∧ LocallyIntegrable u₁ volume ∧
        AEStronglyMeasurable (Function.uncurry u)
          ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))) ∧
        (∀ K : Set (Space n), IsCompact K →
          IntegrableOn (fun tx : ℝ × Space n ↦ |u tx.1 tx.2| ^ p) (Ioo 0 T ×ˢ K)
            (volume.prod volume)) ∧
        (∀ ψ : ℝ × Space n → ℝ, IsWeakTestFun n T ψ →
          (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) +
              (∫ x : Space n, u₁ x * ψ (0, x)) -
              (∫ x : Space n, u₀ x * weakTestLap ψ 0 x) -
              (∫ x : Space n, u₀ x * weakTestDt ψ 0 x) =
            (∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestDtt ψ t x) +
              (∫ t in (0 : ℝ)..T,
                (1 + t) ^ (-β) * ∫ x : Space n, u t x * weakTestLapDt ψ t x) -
              (∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestLap ψ t x) -
              (∫ t in (0 : ℝ)..T,
                β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u t x * weakTestLap ψ t x))) := rfl

@[simp]
theorem isWeakSolutionOn_iff {n : ℕ} {β p T : ℝ} {u₀ u₁ : Space n → ℝ}
    {u : ℝ → Space n → ℝ} :
    IsWeakSolutionOn n β p T u₀ u₁ u ↔
      0 < T ∧ LocallyIntegrable u₀ volume ∧ LocallyIntegrable u₁ volume ∧
        AEStronglyMeasurable (Function.uncurry u)
          ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))) ∧
        (∀ K : Set (Space n), IsCompact K →
          IntegrableOn (fun tx : ℝ × Space n ↦ |u tx.1 tx.2| ^ p) (Ioo 0 T ×ˢ K)
            (volume.prod volume)) ∧
        (∀ ψ : ℝ × Space n → ℝ, IsWeakTestFun n T ψ →
          (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) +
              (∫ x : Space n, u₁ x * ψ (0, x)) -
              (∫ x : Space n, u₀ x * weakTestLap ψ 0 x) -
              (∫ x : Space n, u₀ x * weakTestDt ψ 0 x) =
            (∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestDtt ψ t x) +
              (∫ t in (0 : ℝ)..T,
                (1 + t) ^ (-β) * ∫ x : Space n, u t x * weakTestLapDt ψ t x) -
              (∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestLap ψ t x) -
              (∫ t in (0 : ℝ)..T,
                β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u t x * weakTestLap ψ t x)) := Iff.rfl

/-- Global weak solution on `(0, ∞) × ℝⁿ`. -/
@[expose] def IsGlobalWeakSolution (n : ℕ) (β p : ℝ) (u₀ u₁ : Space n → ℝ)
    (u : ℝ → Space n → ℝ) : Prop :=
  ∀ T > 0, IsWeakSolutionOn n β p T u₀ u₁ u

theorem isGlobalWeakSolution_def (n : ℕ) (β p : ℝ) (u₀ u₁ : Space n → ℝ)
    (u : ℝ → Space n → ℝ) :
    IsGlobalWeakSolution n β p u₀ u₁ u = (∀ T > 0, IsWeakSolutionOn n β p T u₀ u₁ u) := rfl

@[simp]
theorem isGlobalWeakSolution_iff {n : ℕ} {β p : ℝ} {u₀ u₁ : Space n → ℝ}
    {u : ℝ → Space n → ℝ} :
    IsGlobalWeakSolution n β p u₀ u₁ u ↔ ∀ T > 0, IsWeakSolutionOn n β p T u₀ u₁ u := Iff.rfl

theorem IsGlobalWeakSolution.on {n : ℕ} {β p T : ℝ} {u₀ u₁ : Space n → ℝ}
    {u : ℝ → Space n → ℝ} (hu : IsGlobalWeakSolution n β p u₀ u₁ u) (hT : 0 < T) :
    IsWeakSolutionOn n β p T u₀ u₁ u := hu T hT

section WeakIntegrability

variable {n : ℕ} {β p T : ℝ} {u₀ u₁ : Space n → ℝ} {u : ℝ → Space n → ℝ}

private lemma integrable_locallyIntegrable_mul {f g : Space n → ℝ}
    (hf : LocallyIntegrable f (volume : Measure (Space n)))
    (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    Integrable (fun x ↦ f x * g x) (volume : Measure (Space n)) := by
  have hmul : IntegrableOn (fun x ↦ f x * g x) (tsupport g) (volume : Measure (Space n)) := by
    simpa only [mul_comm] using
      (hf.integrableOn_isCompact hg_cpt).continuousOn_mul hg_cont.continuousOn hg_cpt
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp hmul
  intro x hx; by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])

private lemma integrableOn_uncurry_of_isWeakSolutionOn (hu : IsWeakSolutionOn n β p T u₀ u₁ u)
    (hp : 1 < p) {K : Set (Space n)} (hK : IsCompact K) :
    IntegrableOn (Function.uncurry u) (Ioo 0 T ×ˢ K) (volume.prod volume) := by
  rcases hu with ⟨_, _, _, hum, hup, -⟩
  have hmeas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.prod volume).restrict (Ioo 0 T ×ˢ K)) := by
    rw [← Measure.prod_restrict]
    exact hum.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hK_top : (volume.restrict K) univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  have : IsFiniteMeasure (volume.restrict K) := ⟨hK_top⟩
  have hfin : IsFiniteMeasure ((volume.prod volume).restrict (Ioo 0 T ×ˢ K)) := by
    rw [← Measure.prod_restrict]; infer_instance
  have hp_int : Integrable (fun tx : ℝ × Space n ↦ 1 + |u tx.1 tx.2| ^ p)
      ((volume.prod volume).restrict (Ioo 0 T ×ˢ K)) :=
    (integrable_const (1 : ℝ)).add (hup K hK)
  refine hp_int.mono hmeas (Eventually.of_forall fun tx ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Function.uncurry_apply_pair]
  rcases le_or_gt |u tx.1 tx.2| 1 with h1 | h1
  · linarith [Real.rpow_nonneg (abs_nonneg (u tx.1 tx.2)) p]
  · calc |u tx.1 tx.2| ≤ |u tx.1 tx.2| ^ p := Real.self_le_rpow_of_one_le h1.le hp.le
      _ ≤ 1 + |u tx.1 tx.2| ^ p := le_add_of_nonneg_left zero_le_one

private lemma integrable_prod_mul_of_hasCompactSupport
    {g φ : ℝ × Space n → ℝ} {w : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g ((volume.restrict (Ioo 0 T)).prod volume))
    (hg_int : ∀ K : Set (Space n), IsCompact K →
      IntegrableOn g (Ioo 0 T ×ˢ K) (volume.prod volume))
    (hφ_cont : Continuous φ) (hφ_cpt : HasCompactSupport φ)
    (hw_cont : ContinuousOn w (Icc 0 T)) :
    Integrable (fun tx : ℝ × Space n ↦ g tx * (w tx.1 * φ tx))
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let K : Set (Space n) := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ_cpt.isCompact.image continuous_snd
  obtain ⟨Mφ, hMφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_cpt
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  let M : ℝ := max 0 Mw * max 0 Mφ
  have hmeas : AEStronglyMeasurable (fun tx : ℝ × Space n ↦ g tx * (w tx.1 * φ tx))
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    have hw_meas : AEStronglyMeasurable (fun tx : ℝ × Space n ↦ w tx.1)
        ((volume.restrict (Ioo 0 T)).prod volume) :=
      ((hw_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).comp_fst
    exact hg_meas.mul (hw_meas.mul hφ_cont.aestronglyMeasurable)
  have hOn : IntegrableOn (fun tx : ℝ × Space n ↦ g tx * (w tx.1 * φ tx)) (univ ×ˢ K)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict]
    have hgK : Integrable (fun tx : ℝ × Space n ↦ M * ‖g tx‖)
        ((volume.prod volume).restrict (Ioo 0 T ×ˢ K)) := (hg_int K hK).norm.const_mul M
    have hmeas' : AEStronglyMeasurable (fun tx : ℝ × Space n ↦ g tx * (w tx.1 * φ tx))
        ((volume.prod volume).restrict (Ioo 0 T ×ˢ K)) := by
      rw [← Measure.prod_restrict]
      exact hmeas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    refine hgK.mono' hmeas' ((ae_restrict_iff' (measurableSet_Ioo.prod hK.measurableSet)).2
      (Eventually.of_forall fun tx htx ↦ ?_))
    have hw_le : ‖w tx.1‖ ≤ max 0 Mw :=
      (hMw tx.1 (Ioo_subset_Icc_self htx.1)).trans (le_max_right 0 Mw)
    have hφ_le : ‖φ tx‖ ≤ max 0 Mφ := (hMφ tx).trans (le_max_right 0 Mφ)
    calc ‖g tx * (w tx.1 * φ tx)‖ = ‖g tx‖ * (‖w tx.1‖ * ‖φ tx‖) := by rw [norm_mul, norm_mul]
      _ ≤ ‖g tx‖ * (max 0 Mw * max 0 Mφ) := by gcongr
      _ = M * ‖g tx‖ := by ring
  refine (integrableOn_iff_integrable_of_support_subset (s := univ ×ˢ K) ?_).mp hOn
  intro tx htx; refine ⟨mem_univ _, ?_⟩; by_contra hnot
  exact htx (by simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hnot ⟨tx, h, rfl⟩)])

private lemma intervalIntegrable_of_prod_integrable {T : ℝ} (hT : 0 < T)
    {F : ℝ × Space n → ℝ}
    (hint : Integrable F ((volume.restrict (Ioo 0 T)).prod volume)) :
    IntervalIntegrable (fun t ↦ ∫ x : Space n, F (t, x)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact hint.integral_prod_left

private lemma continuousOn_one_add_rpow (γ : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (1 + t) ^ γ) (Icc 0 T) :=
  ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
    fun _ ht ↦ Or.inl (by linarith [ht.1])

theorem IsWeakSolutionOn.integrable_u1_mul (hu : IsWeakSolutionOn n β p T u₀ u₁ u)
    {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    Integrable (fun x : Space n ↦ u₁ x * ψ (0, x)) volume :=
  integrable_locallyIntegrable_mul hu.2.2.1 (continuous_uncurry_slice hψ.1.continuous 0)
    (hasCompactSupport_uncurry_slice hψ.2.1 0)

theorem IsWeakSolutionOn.integrable_u0_mul_weakTestLap (hu : IsWeakSolutionOn n β p T u₀ u₁ u)
    {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    Integrable (fun x : Space n ↦ u₀ x * weakTestLap ψ 0 x) volume := by
  have hcont : Continuous (fun x : Space n ↦ weakTestLap ψ 0 x) := by
    simpa only [Function.uncurry_apply_pair] using
      continuous_uncurry_slice (continuous_weakTestLap hψ.1) 0
  have hcpt : HasCompactSupport (fun x : Space n ↦ weakTestLap ψ 0 x) := by
    simpa only [Function.uncurry_apply_pair] using
      hasCompactSupport_uncurry_slice (hasCompactSupport_weakTestLap hψ.1 hψ.2.1) 0
  exact integrable_locallyIntegrable_mul hu.2.1 hcont hcpt

theorem IsWeakSolutionOn.integrable_u0_mul_weakTestDt (hu : IsWeakSolutionOn n β p T u₀ u₁ u)
    {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    Integrable (fun x : Space n ↦ u₀ x * weakTestDt ψ 0 x) volume := by
  have hcont : Continuous (fun x : Space n ↦ weakTestDt ψ 0 x) := by
    simpa only [Function.uncurry_apply_pair] using
      continuous_uncurry_slice (continuous_weakTestDt hψ.1) 0
  have hcpt : HasCompactSupport (fun x : Space n ↦ weakTestDt ψ 0 x) := by
    simpa only [Function.uncurry_apply_pair] using
      hasCompactSupport_uncurry_slice (hasCompactSupport_weakTestDt hψ.1 hψ.2.1) 0
  exact integrable_locallyIntegrable_mul hu.2.1 hcont hcpt

theorem IsWeakSolutionOn.integrable_rpow_mul_test (hu : IsWeakSolutionOn n β p T u₀ u₁ u)
    {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    Integrable (fun tx : ℝ × Space n ↦ |u tx.1 tx.2| ^ p * ψ tx)
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))) := by
  rcases hu with ⟨_, _, _, hum, hup, -⟩
  have hmeas : AEStronglyMeasurable (fun tx : ℝ × Space n ↦ |u tx.1 tx.2| ^ p)
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    (hum.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
  have h := integrable_prod_mul_of_hasCompactSupport hmeas hup hψ.1.continuous hψ.2.1
    (continuousOn_const (c := (1 : ℝ)))
  refine h.congr (Eventually.of_forall fun tx ↦ ?_)
  dsimp only
  rw [one_mul]

theorem IsWeakSolutionOn.intervalIntegrable_rpow_mul_test
    (hu : IsWeakSolutionOn n β p T u₀ u₁ u) {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    IntervalIntegrable (fun t ↦ ∫ x : Space n, |u t x| ^ p * ψ (t, x)) volume 0 T :=
  intervalIntegrable_of_prod_integrable hu.1 (hu.integrable_rpow_mul_test hψ)

theorem IsWeakSolutionOn.integrable_u_mul_weakTestDtt (hu : IsWeakSolutionOn n β p T u₀ u₁ u)
    (hp : 1 < p) {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    Integrable (fun tx : ℝ × Space n ↦ u tx.1 tx.2 * weakTestDtt ψ tx.1 tx.2)
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))) := by
  have h := integrable_prod_mul_of_hasCompactSupport hu.2.2.2.1
    (fun _ hK ↦ integrableOn_uncurry_of_isWeakSolutionOn hu hp hK)
    (continuous_weakTestDtt hψ.1) (hasCompactSupport_weakTestDtt hψ.1 hψ.2.1)
    (continuousOn_const (c := (1 : ℝ)))
  refine h.congr (Eventually.of_forall fun tx ↦ ?_)
  dsimp only [Function.uncurry]
  rw [one_mul]

theorem IsWeakSolutionOn.intervalIntegrable_u_mul_weakTestDtt
    (hu : IsWeakSolutionOn n β p T u₀ u₁ u) (hp : 1 < p) {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) :
    IntervalIntegrable (fun t ↦ ∫ x : Space n, u t x * weakTestDtt ψ t x) volume 0 T :=
  intervalIntegrable_of_prod_integrable hu.1 (hu.integrable_u_mul_weakTestDtt hp hψ)

theorem IsWeakSolutionOn.integrable_u_mul_weakTestLap (hu : IsWeakSolutionOn n β p T u₀ u₁ u)
    (hp : 1 < p) {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    Integrable (fun tx : ℝ × Space n ↦ u tx.1 tx.2 * weakTestLap ψ tx.1 tx.2)
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))) := by
  have h := integrable_prod_mul_of_hasCompactSupport hu.2.2.2.1
    (fun _ hK ↦ integrableOn_uncurry_of_isWeakSolutionOn hu hp hK)
    (continuous_weakTestLap hψ.1) (hasCompactSupport_weakTestLap hψ.1 hψ.2.1)
    (continuousOn_const (c := (1 : ℝ)))
  refine h.congr (Eventually.of_forall fun tx ↦ ?_)
  dsimp only [Function.uncurry]
  rw [one_mul]

theorem IsWeakSolutionOn.intervalIntegrable_u_mul_weakTestLap
    (hu : IsWeakSolutionOn n β p T u₀ u₁ u) (hp : 1 < p) {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) :
    IntervalIntegrable (fun t ↦ ∫ x : Space n, u t x * weakTestLap ψ t x) volume 0 T :=
  intervalIntegrable_of_prod_integrable hu.1 (hu.integrable_u_mul_weakTestLap hp hψ)

theorem IsWeakSolutionOn.integrable_damping_mul_weakTestLapDt
    (hu : IsWeakSolutionOn n β p T u₀ u₁ u) (hp : 1 < p) {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) :
    Integrable
      (fun tx : ℝ × Space n ↦ u tx.1 tx.2 * ((1 + tx.1) ^ (-β) * weakTestLapDt ψ tx.1 tx.2))
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))) :=
  integrable_prod_mul_of_hasCompactSupport hu.2.2.2.1
    (fun _ hK ↦ integrableOn_uncurry_of_isWeakSolutionOn hu hp hK)
    (continuous_weakTestLapDt hψ.1) (hasCompactSupport_weakTestLapDt hψ.1 hψ.2.1)
    (continuousOn_one_add_rpow (-β))

theorem IsWeakSolutionOn.intervalIntegrable_damping_mul_weakTestLapDt
    (hu : IsWeakSolutionOn n β p T u₀ u₁ u) (hp : 1 < p) {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) :
    IntervalIntegrable
      (fun t ↦ (1 + t) ^ (-β) * ∫ x : Space n, u t x * weakTestLapDt ψ t x) volume 0 T := by
  have hint := intervalIntegrable_of_prod_integrable hu.1
    (hu.integrable_damping_mul_weakTestLapDt hp hψ)
  refine hint.congr fun t _ ↦ ?_
  rw [← integral_const_mul]; congr 1; ext x; ring

theorem IsWeakSolutionOn.integrable_damping_mul_weakTestLap
    (hu : IsWeakSolutionOn n β p T u₀ u₁ u) (hp : 1 < p) {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) :
    Integrable
      (fun tx : ℝ × Space n ↦
        u tx.1 tx.2 * (β * (1 + tx.1) ^ (-(β + 1)) * weakTestLap ψ tx.1 tx.2))
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))) :=
  integrable_prod_mul_of_hasCompactSupport hu.2.2.2.1
    (fun _ hK ↦ integrableOn_uncurry_of_isWeakSolutionOn hu hp hK)
    (continuous_weakTestLap hψ.1) (hasCompactSupport_weakTestLap hψ.1 hψ.2.1)
    (continuousOn_const.mul (continuousOn_one_add_rpow (-(β + 1))))

theorem IsWeakSolutionOn.intervalIntegrable_damping_mul_weakTestLap
    (hu : IsWeakSolutionOn n β p T u₀ u₁ u) (hp : 1 < p) {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) :
    IntervalIntegrable
      (fun t ↦ β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u t x * weakTestLap ψ t x)
      volume 0 T := by
  have hint := intervalIntegrable_of_prod_integrable hu.1
    (hu.integrable_damping_mul_weakTestLap hp hψ)
  refine hint.congr fun t _ ↦ ?_
  rw [← integral_const_mul]; congr 1; ext x; ring

end WeakIntegrability

/-! ### Canonical radial-temporal cutoff test function -/

/-- Smooth radial cutoff profile `Φ(r) = smoothTransition (4 / 3 * (1 - r^2))`. -/
@[expose] def cutoffProfile (r : ℝ) : ℝ := Real.smoothTransition (4 / 3 * (1 - r ^ 2))

theorem cutoffProfile_def (r : ℝ) :
    cutoffProfile r = Real.smoothTransition (4 / 3 * (1 - r ^ 2)) := rfl

/-- Smooth radial spatial cutoff `ψ₁⁰(x) = smoothTransition (4 / 3 * (1 - ‖x‖^2))`. -/
@[expose] def baseSpatialCutoff (n : ℕ) (x : Space n) : ℝ :=
  Real.smoothTransition (4 / 3 * (1 - ‖x‖ ^ 2))

theorem baseSpatialCutoff_def (n : ℕ) (x : Space n) :
    baseSpatialCutoff n x = Real.smoothTransition (4 / 3 * (1 - ‖x‖ ^ 2)) := rfl

theorem contDiff_cutoffProfile : ContDiff ℝ ∞ cutoffProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

theorem cutoffProfile_nonneg (r : ℝ) : 0 ≤ cutoffProfile r := Real.smoothTransition.nonneg _

theorem cutoffProfile_le_one (r : ℝ) : cutoffProfile r ≤ 1 := Real.smoothTransition.le_one _

theorem range_cutoffProfile_subset_Icc : range cutoffProfile ⊆ Icc 0 1 := by
  rintro _ ⟨r, rfl⟩; exact ⟨cutoffProfile_nonneg r, cutoffProfile_le_one r⟩

theorem cutoffProfile_eq_one_of_abs_le {r : ℝ} (hr : |r| ≤ 1 / 2) : cutoffProfile r = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hsq : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs r]; exact sq_le_sq' (by linarith [abs_nonneg r]) hr
  linarith

theorem cutoffProfile_eq_zero_of_one_le_abs {r : ℝ} (hr : 1 ≤ |r|) : cutoffProfile r = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hsq : 1 ≤ r ^ 2 := by rw [← sq_abs r]; nlinarith
  linarith

theorem antitoneOn_cutoffProfile : AntitoneOn cutoffProfile (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  refine Real.smoothTransition.monotone ?_
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith [mem_Ici.1 hr₁, mem_Ici.1 hr₂]) hle
  linarith

private lemma cutoffProfile_eventuallyEq_of_notMem {r : ℝ} (hr : ¬ (1 / 2 ≤ |r| ∧ |r| ≤ 1)) :
    (cutoffProfile =ᶠ[𝓝 r] fun _ ↦ 1) ∨ (cutoffProfile =ᶠ[𝓝 r] fun _ ↦ 0) := by
  rcases not_and_or.1 hr with h | h
  · left
    filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds (not_le.1 h)] with s hs
    exact cutoffProfile_eq_one_of_abs_le hs.le
  · right
    filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds (not_le.1 h)] with s hs
    exact cutoffProfile_eq_zero_of_one_le_abs hs.le

theorem deriv_cutoffProfile_eq_zero_of_notMem {r : ℝ} (hr : ¬ (1 / 2 ≤ |r| ∧ |r| ≤ 1)) :
    deriv cutoffProfile r = 0 := by
  rcases cutoffProfile_eventuallyEq_of_notMem hr with h | h <;> rw [h.deriv_eq, deriv_const]

theorem iteratedDeriv_two_cutoffProfile_eq_zero_of_notMem {r : ℝ}
    (hr : ¬ (1 / 2 ≤ |r| ∧ |r| ≤ 1)) : iteratedDeriv 2 cutoffProfile r = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rcases not_and_or.1 hr with h | h
  · have h0 : deriv cutoffProfile =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds (not_le.1 h)]
        with s hs
      exact deriv_cutoffProfile_eq_zero_of_notMem fun hm ↦ (not_le.2 hs) hm.1
    rw [h0.deriv_eq, deriv_const]
  · have h0 : deriv cutoffProfile =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds (not_le.1 h)]
        with s hs
      exact deriv_cutoffProfile_eq_zero_of_notMem fun hm ↦ (not_le.2 hs) hm.2
    rw [h0.deriv_eq, deriv_const]

theorem exists_bound_deriv_cutoffProfile :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ r : ℝ, |deriv cutoffProfile r| ≤ M₁ := by
  have hcpt : HasCompactSupport (deriv cutoffProfile) :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun r hr ↦
      deriv_cutoffProfile_eq_zero_of_notMem fun hm ↦ hr (abs_le.1 hm.2)
  obtain ⟨C, hC⟩ :=
    (contDiff_cutoffProfile.continuous_deriv (by simp)).bounded_above_of_compact_support hcpt
  exact ⟨max 0 C, le_max_left 0 C, fun r ↦ (hC r).trans (le_max_right 0 C)⟩

theorem exists_bound_iteratedDeriv_two_cutoffProfile :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ r : ℝ, |iteratedDeriv 2 cutoffProfile r| ≤ M₂ := by
  have hcpt : HasCompactSupport (iteratedDeriv 2 cutoffProfile) :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun r hr ↦
      iteratedDeriv_two_cutoffProfile_eq_zero_of_notMem fun hm ↦ hr (abs_le.1 hm.2)
  have hcont : Continuous (iteratedDeriv 2 cutoffProfile) :=
    contDiff_cutoffProfile.continuous_iteratedDeriv 2 (by simp)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcpt
  exact ⟨max 0 C, le_max_left 0 C, fun r ↦ (hC r).trans (le_max_right 0 C)⟩

theorem contDiff_baseSpatialCutoff (n : ℕ) : ContDiff ℝ ∞ (baseSpatialCutoff n) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_norm_sq ℝ).of_le le_top)))

theorem baseSpatialCutoff_nonneg (n : ℕ) (x : Space n) : 0 ≤ baseSpatialCutoff n x :=
  cutoffProfile_nonneg _

theorem baseSpatialCutoff_le_one (n : ℕ) (x : Space n) : baseSpatialCutoff n x ≤ 1 :=
  cutoffProfile_le_one _

theorem range_baseSpatialCutoff_subset_Icc (n : ℕ) : range (baseSpatialCutoff n) ⊆ Icc 0 1 := by
  rintro _ ⟨x, rfl⟩; exact ⟨baseSpatialCutoff_nonneg n x, baseSpatialCutoff_le_one n x⟩

theorem baseSpatialCutoff_eq_one_of_mem_closedBall {n : ℕ} {x : Space n}
    (hx : x ∈ Metric.closedBall 0 (1 / 2)) : baseSpatialCutoff n x = 1 :=
  cutoffProfile_eq_one_of_abs_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

theorem baseSpatialCutoff_eq_zero_of_notMem_ball {n : ℕ} {x : Space n}
    (hx : x ∉ Metric.ball 0 1) : baseSpatialCutoff n x = 0 := by
  refine cutoffProfile_eq_zero_of_one_le_abs ?_
  rw [abs_of_nonneg (norm_nonneg x)]
  simpa [Metric.mem_ball, dist_zero_right] using hx

theorem hasCompactSupport_baseSpatialCutoff (n : ℕ) : HasCompactSupport (baseSpatialCutoff n) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 1) fun _ hx ↦
    baseSpatialCutoff_eq_zero_of_notMem_ball fun hb ↦ hx (Metric.ball_subset_closedBall hb)

private lemma baseSpatialCutoff_eventuallyEq_of_notMem_annulus {n : ℕ} {x : Space n}
    (hx : ¬ (1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1)) :
    (baseSpatialCutoff n =ᶠ[𝓝 x] fun _ ↦ 1) ∨ (baseSpatialCutoff n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  rcases not_and_or.1 hx with h | h
  · left
    have hxball : x ∈ Metric.ball (0 : Space n) (1 / 2) := by
      simpa [Metric.mem_ball, dist_zero_right] using not_le.1 h
    filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
    exact baseSpatialCutoff_eq_one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  · right
    have hxout : x ∈ (Metric.closedBall (0 : Space n) 1)ᶜ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using not_le.1 h
    filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hxout] with y hy
    exact baseSpatialCutoff_eq_zero_of_notMem_ball fun hb ↦ hy (Metric.ball_subset_closedBall hb)

theorem gradient_baseSpatialCutoff_eq_zero_of_notMem_annulus {n : ℕ} {x : Space n}
    (hx : ¬ (1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1)) : ∇ (baseSpatialCutoff n) x = 0 := by
  rcases baseSpatialCutoff_eventuallyEq_of_notMem_annulus hx with h | h <;>
    simp [gradient, h.fderiv_eq]

theorem laplacian_baseSpatialCutoff_eq_zero_of_notMem_annulus {n : ℕ} {x : Space n}
    (hx : ¬ (1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1)) : Δ (baseSpatialCutoff n) x = 0 := by
  rcases baseSpatialCutoff_eventuallyEq_of_notMem_annulus hx with h | h <;>
    · rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]; simp

theorem exists_bound_gradient_baseSpatialCutoff (n : ℕ) :
    ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ x : Space n, ‖∇ (baseSpatialCutoff n) x‖ ≤ Mg := by
  obtain ⟨C, hC⟩ := ((contDiff_baseSpatialCutoff n).continuous_gradient
    (by simp)).bounded_above_of_compact_support (hasCompactSupport_baseSpatialCutoff n).gradient
  exact ⟨max 0 C, le_max_left 0 C, fun x ↦ (hC x).trans (le_max_right 0 C)⟩

theorem exists_bound_laplacian_baseSpatialCutoff (n : ℕ) :
    ∃ MΔ : ℝ, 0 ≤ MΔ ∧ ∀ x : Space n, |Δ (baseSpatialCutoff n) x| ≤ MΔ := by
  have hcont : Continuous (Δ (baseSpatialCutoff n)) :=
    ((contDiff_baseSpatialCutoff n).of_le (by simp)).continuous_laplacian
  obtain ⟨C, hC⟩ :=
    hcont.bounded_above_of_compact_support (hasCompactSupport_baseSpatialCutoff n).laplacian
  exact ⟨max 0 C, le_max_left 0 C, fun x ↦ (hC x).trans (le_max_right 0 C)⟩

/-- Rescaled spatial cutoff `ψ₁(x) = baseSpatialCutoff n (T ^ (-d) • x)`. -/
@[expose] def spatialCutoff (n : ℕ) (T d : ℝ) (x : Space n) : ℝ :=
  baseSpatialCutoff n (T ^ (-d) • x)

/-- Rescaled temporal cutoff `ψ₂(t) = cutoffProfile (T⁻¹ * t)`. -/
@[expose] def temporalCutoff (T t : ℝ) : ℝ := cutoffProfile (T⁻¹ * t)

/-- Canonical radial-temporal cutoff test function `ψ(t, x) = ψ₁(x)^ℓ ψ₂(t)^η`. -/
@[expose] def blowUpTestFun (n : ℕ) (T d : ℝ) (ℓ η : ℕ) (q : ℝ × Space n) : ℝ :=
  spatialCutoff n T d q.2 ^ ℓ * temporalCutoff T q.1 ^ η

theorem spatialCutoff_def (n : ℕ) (T d : ℝ) (x : Space n) :
    spatialCutoff n T d x = baseSpatialCutoff n (T ^ (-d) • x) := rfl

theorem temporalCutoff_def (T t : ℝ) : temporalCutoff T t = cutoffProfile (T⁻¹ * t) := rfl

theorem blowUpTestFun_def (n : ℕ) (T d : ℝ) (ℓ η : ℕ) (q : ℝ × Space n) :
    blowUpTestFun n T d ℓ η q = spatialCutoff n T d q.2 ^ ℓ * temporalCutoff T q.1 ^ η := rfl

theorem contDiff_spatialCutoff (n : ℕ) (T d : ℝ) : ContDiff ℝ ∞ (spatialCutoff n T d) :=
  (contDiff_baseSpatialCutoff n).comp (contDiff_id.const_smul (T ^ (-d)))

theorem contDiff_temporalCutoff (T : ℝ) : ContDiff ℝ ∞ (temporalCutoff T) :=
  contDiff_cutoffProfile.comp (contDiff_const.mul contDiff_id)

theorem contDiff_blowUpTestFun (n : ℕ) (T d : ℝ) (ℓ η : ℕ) :
    ContDiff ℝ ∞ (blowUpTestFun n T d ℓ η) :=
  ((contDiff_spatialCutoff n T d).comp contDiff_snd |>.pow ℓ).mul
    ((contDiff_temporalCutoff T).comp contDiff_fst |>.pow η)

theorem spatialCutoff_nonneg (n : ℕ) (T d : ℝ) (x : Space n) : 0 ≤ spatialCutoff n T d x :=
  baseSpatialCutoff_nonneg n _

theorem spatialCutoff_le_one (n : ℕ) (T d : ℝ) (x : Space n) : spatialCutoff n T d x ≤ 1 :=
  baseSpatialCutoff_le_one n _

theorem temporalCutoff_nonneg (T t : ℝ) : 0 ≤ temporalCutoff T t := cutoffProfile_nonneg _

theorem temporalCutoff_le_one (T t : ℝ) : temporalCutoff T t ≤ 1 := cutoffProfile_le_one _

theorem blowUpTestFun_nonneg (n : ℕ) (T d : ℝ) (ℓ η : ℕ) (q : ℝ × Space n) :
    0 ≤ blowUpTestFun n T d ℓ η q :=
  mul_nonneg (pow_nonneg (spatialCutoff_nonneg n T d q.2) ℓ)
    (pow_nonneg (temporalCutoff_nonneg T q.1) η)

theorem blowUpTestFun_le_one (n : ℕ) (T d : ℝ) (ℓ η : ℕ) (q : ℝ × Space n) :
    blowUpTestFun n T d ℓ η q ≤ 1 := by
  have h1 := pow_le_one₀ (spatialCutoff_nonneg n T d q.2) (spatialCutoff_le_one n T d q.2) (n := ℓ)
  have h2 := pow_le_one₀ (temporalCutoff_nonneg T q.1) (temporalCutoff_le_one T q.1) (n := η)
  exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg (spatialCutoff_nonneg n T d q.2) ℓ)).trans
    ((mul_one _).trans_le h1)

theorem spatialCutoff_eq_one_of_norm_le {n : ℕ} {T d : ℝ} (hT : 0 < T) {x : Space n}
    (hx : ‖x‖ ≤ T ^ d / 2) : spatialCutoff n T d x = 1 := by
  refine baseSpatialCutoff_eq_one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hT.le _)]
  calc T ^ (-d) * ‖x‖ ≤ T ^ (-d) * (T ^ d / 2) := by gcongr
    _ = (T ^ (-d) * T ^ d) / 2 := by ring
    _ = 1 / 2 := by rw [← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero]

theorem spatialCutoff_eq_zero_of_le_norm {n : ℕ} {T d : ℝ} (hT : 0 < T) {x : Space n}
    (hx : T ^ d ≤ ‖x‖) : spatialCutoff n T d x = 0 := by
  refine baseSpatialCutoff_eq_zero_of_notMem_ball ?_
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hT.le _),
    not_lt]
  calc (1 : ℝ) = T ^ (-d) * T ^ d := by rw [← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero]
    _ ≤ T ^ (-d) * ‖x‖ := by gcongr

theorem temporalCutoff_eq_one_of_abs_le {T t : ℝ} (hT : 0 < T) (ht : |t| ≤ T / 2) :
    temporalCutoff T t = 1 := by
  refine cutoffProfile_eq_one_of_abs_le ?_
  rw [abs_mul, abs_of_pos (inv_pos.2 hT)]
  calc T⁻¹ * |t| ≤ T⁻¹ * (T / 2) := by gcongr
    _ = 1 / 2 := by field_simp

theorem temporalCutoff_eq_zero_of_le_abs {T t : ℝ} (hT : 0 < T) (ht : T ≤ |t|) :
    temporalCutoff T t = 0 := by
  refine cutoffProfile_eq_zero_of_one_le_abs ?_
  rw [abs_mul, abs_of_pos (inv_pos.2 hT)]
  calc (1 : ℝ) = T⁻¹ * T := by field_simp
    _ ≤ T⁻¹ * |t| := by gcongr

theorem temporalCutoff_zero (T : ℝ) : temporalCutoff T 0 = 1 := by
  rw [temporalCutoff_def, mul_zero]; exact cutoffProfile_eq_one_of_abs_le (by norm_num)

theorem temporalCutoff_T {T : ℝ} (hT : 0 < T) : temporalCutoff T T = 0 :=
  temporalCutoff_eq_zero_of_le_abs hT (by rw [abs_of_pos hT])

theorem deriv_temporalCutoff (T t : ℝ) :
    deriv (temporalCutoff T) t = T⁻¹ * deriv cutoffProfile (T⁻¹ * t) := by
  have h1 : HasDerivAt (fun s ↦ T⁻¹ * s) T⁻¹ t := by simpa using (hasDerivAt_id t).const_mul T⁻¹
  have h2 : HasDerivAt cutoffProfile (deriv cutoffProfile (T⁻¹ * t)) (T⁻¹ * t) :=
    (contDiff_cutoffProfile.differentiable (by simp) _).hasDerivAt
  exact (h2.comp t h1).deriv.trans (mul_comm _ _)

theorem iteratedDeriv_two_temporalCutoff (T t : ℝ) :
    iteratedDeriv 2 (temporalCutoff T) t =
      T⁻¹ ^ 2 * iteratedDeriv 2 cutoffProfile (T⁻¹ * t) := by
  have hdt : deriv (temporalCutoff T) = fun s ↦ T⁻¹ * deriv cutoffProfile (T⁻¹ * s) :=
    funext (deriv_temporalCutoff T)
  have h1 : HasDerivAt (fun s ↦ T⁻¹ * s) T⁻¹ t := by simpa using (hasDerivAt_id t).const_mul T⁻¹
  have h2 : HasDerivAt (deriv cutoffProfile)
      (deriv (deriv cutoffProfile) (T⁻¹ * t)) (T⁻¹ * t) :=
    ((contDiff_cutoffProfile.iterate_deriv 1).differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (fun s ↦ T⁻¹ * deriv cutoffProfile (T⁻¹ * s))
      (T⁻¹ * (deriv (deriv cutoffProfile) (T⁻¹ * t) * T⁻¹)) t :=
    (h2.comp t h1).const_mul T⁻¹
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdt, h3.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  ring

private lemma inv_mul_notMem_unit_annulus {T t : ℝ} (hT : 0 < T)
    (ht : ¬ (T / 2 ≤ |t| ∧ |t| ≤ T)) : ¬ (1 / 2 ≤ |T⁻¹ * t| ∧ |T⁻¹ * t| ≤ 1) := by
  rw [abs_mul, abs_of_pos (inv_pos.2 hT)]
  intro ⟨h1, h2⟩; apply ht
  refine ⟨?_, ?_⟩
  · calc T / 2 = T * (1 / 2) := by ring
      _ ≤ T * (T⁻¹ * |t|) := by gcongr
      _ = |t| := by field_simp
  · calc |t| = T * (T⁻¹ * |t|) := by field_simp
      _ ≤ T * 1 := by gcongr
      _ = T := mul_one T

theorem deriv_temporalCutoff_eq_zero_of_notMem {T t : ℝ} (hT : 0 < T)
    (ht : ¬ (T / 2 ≤ |t| ∧ |t| ≤ T)) : deriv (temporalCutoff T) t = 0 := by
  rw [deriv_temporalCutoff,
    deriv_cutoffProfile_eq_zero_of_notMem (inv_mul_notMem_unit_annulus hT ht), mul_zero]

theorem iteratedDeriv_two_temporalCutoff_eq_zero_of_notMem {T t : ℝ} (hT : 0 < T)
    (ht : ¬ (T / 2 ≤ |t| ∧ |t| ≤ T)) : iteratedDeriv 2 (temporalCutoff T) t = 0 := by
  rw [iteratedDeriv_two_temporalCutoff,
    iteratedDeriv_two_cutoffProfile_eq_zero_of_notMem (inv_mul_notMem_unit_annulus hT ht), mul_zero]

theorem deriv_temporalCutoff_zero {T : ℝ} (hT : 0 < T) : deriv (temporalCutoff T) 0 = 0 :=
  deriv_temporalCutoff_eq_zero_of_notMem hT (by rw [abs_zero]; exact fun h ↦ by linarith)

theorem norm_gradient_spatialCutoff {n : ℕ} {T d : ℝ} (hT : 0 < T) (x : Space n) :
    ‖∇ (spatialCutoff n T d) x‖ = T ^ (-d) * ‖∇ (baseSpatialCutoff n) (T ^ (-d) • x)‖ := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv]
  have hc : HasFDerivAt (fun y : Space n ↦ T ^ (-d) • y)
      (T ^ (-d) • ContinuousLinearMap.id ℝ (Space n)) x :=
    (T ^ (-d) • ContinuousLinearMap.id ℝ (Space n)).hasFDerivAt
  have hb : HasFDerivAt (baseSpatialCutoff n)
      (fderiv ℝ (baseSpatialCutoff n) (T ^ (-d) • x)) (T ^ (-d) • x) :=
    ((contDiff_baseSpatialCutoff n).differentiable (by simp) _).hasFDerivAt
  have hcomp : fderiv ℝ (spatialCutoff n T d) x =
      T ^ (-d) • fderiv ℝ (baseSpatialCutoff n) (T ^ (-d) • x) := by
    have hfun : spatialCutoff n T d = baseSpatialCutoff n ∘ fun y : Space n ↦ T ^ (-d) • y := rfl
    rw [hfun, (hb.comp x hc).fderiv]
    ext v
    simp
  rw [hcomp, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hT.le _)]

theorem laplacian_spatialCutoff (n : ℕ) (T d : ℝ) (x : Space n) :
    Δ (spatialCutoff n T d) x = (T ^ (-d)) ^ 2 * Δ (baseSpatialCutoff n) (T ^ (-d) • x) := by
  have hfun : spatialCutoff n T d = fun y ↦ baseSpatialCutoff n (T ^ (-d) • y) := rfl
  have h := congrFun (TauCeti.laplacian_comp_smul_right (T ^ (-d)) (baseSpatialCutoff n)) x
  rw [hfun]
  simpa only [smul_eq_mul] using h

private lemma spatialCutoff_norm_iff {n : ℕ} {T d : ℝ} (hT : 0 < T) (x : Space n) :
    (1 / 2 ≤ ‖T ^ (-d) • x‖ ∧ ‖T ^ (-d) • x‖ ≤ 1) ↔ (T ^ d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ T ^ d) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hT.le _)]
  have hTd : 0 < T ^ d := Real.rpow_pos_of_pos hT d
  have hinv : T ^ (-d) * T ^ d = 1 := by rw [← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
    · calc T ^ d / 2 = T ^ d * (1 / 2) := by ring
        _ ≤ T ^ d * (T ^ (-d) * ‖x‖) := by gcongr
        _ = ‖x‖ := by rw [← mul_assoc, mul_comm (T ^ d), hinv, one_mul]
    · calc ‖x‖ = T ^ d * (T ^ (-d) * ‖x‖) := by rw [← mul_assoc, mul_comm (T ^ d), hinv, one_mul]
        _ ≤ T ^ d * 1 := by gcongr
        _ = T ^ d := mul_one _
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
    · calc 1 / 2 = T ^ (-d) * (T ^ d / 2) := by rw [← mul_div_assoc, hinv]
        _ ≤ T ^ (-d) * ‖x‖ := by gcongr
    · calc T ^ (-d) * ‖x‖ ≤ T ^ (-d) * T ^ d := by gcongr
        _ = 1 := hinv

theorem gradient_spatialCutoff_eq_zero_of_notMem {n : ℕ} {T d : ℝ} (hT : 0 < T) {x : Space n}
    (hx : ¬ (T ^ d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ T ^ d)) : ∇ (spatialCutoff n T d) x = 0 := by
  rw [← spatialCutoff_norm_iff hT] at hx
  exact norm_eq_zero.1 (by
    rw [norm_gradient_spatialCutoff hT, gradient_baseSpatialCutoff_eq_zero_of_notMem_annulus hx,
      norm_zero, mul_zero])

theorem laplacian_spatialCutoff_eq_zero_of_notMem {n : ℕ} {T d : ℝ} (hT : 0 < T) {x : Space n}
    (hx : ¬ (T ^ d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ T ^ d)) : Δ (spatialCutoff n T d) x = 0 := by
  rw [← spatialCutoff_norm_iff hT] at hx
  rw [laplacian_spatialCutoff, laplacian_baseSpatialCutoff_eq_zero_of_notMem_annulus hx, mul_zero]

theorem weakTestDt_blowUpTestFun_eq (n : ℕ) (T d : ℝ) (ℓ η : ℕ) (t : ℝ) (x : Space n) :
    weakTestDt (blowUpTestFun n T d ℓ η) t x =
      spatialCutoff n T d x ^ ℓ *
        ((η : ℝ) * temporalCutoff T t ^ (η - 1) * deriv (temporalCutoff T) t) := by
  have hd : HasDerivAt (temporalCutoff T) (deriv (temporalCutoff T) t) t :=
    ((contDiff_temporalCutoff T).differentiable (by simp) t).hasDerivAt
  exact ((hd.pow η).const_mul (spatialCutoff n T d x ^ ℓ)).deriv.trans (by ring)

theorem weakTestDt_blowUpTestFun_zero {n : ℕ} {T : ℝ} (hT : 0 < T) (d : ℝ) (ℓ η : ℕ)
    (x : Space n) : weakTestDt (blowUpTestFun n T d ℓ η) 0 x = 0 := by
  rw [weakTestDt_blowUpTestFun_eq, deriv_temporalCutoff_zero hT, mul_zero, mul_zero]

theorem blowUpTestFun_zero_left (n : ℕ) (T d : ℝ) (ℓ η : ℕ) (x : Space n) :
    blowUpTestFun n T d ℓ η (0, x) = spatialCutoff n T d x ^ ℓ := by
  rw [blowUpTestFun_def, temporalCutoff_zero, one_pow, mul_one]

theorem isWeakTestFun_blowUpTestFun {n : ℕ} {T : ℝ} (hT : 0 < T) (d : ℝ) {ℓ η : ℕ}
    (hℓ : 1 ≤ ℓ) (hη : 3 ≤ η) : IsWeakTestFun n T (blowUpTestFun n T d ℓ η) := by
  refine ⟨(contDiff_blowUpTestFun n T d ℓ η).of_le (by simp), ?_, ?_, ?_⟩
  · have hcpt : IsCompact (Icc (-T) T ×ˢ Metric.closedBall (0 : Space n) (T ^ d)) :=
      isCompact_Icc.prod (isCompact_closedBall 0 (T ^ d))
    refine HasCompactSupport.intro hcpt fun q hq ↦ ?_
    rw [mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right] at hq
    by_cases ht : |q.1| < T
    · have hnorm : T ^ d < ‖q.2‖ := by
        by_contra hle; exact hq ⟨abs_le.1 ht.le, not_lt.1 hle⟩
      rw [blowUpTestFun_def, spatialCutoff_eq_zero_of_le_norm hT hnorm.le, zero_pow (by omega),
        zero_mul]
    · rw [blowUpTestFun_def, temporalCutoff_eq_zero_of_le_abs hT (not_lt.1 ht),
        zero_pow (by omega), mul_zero]
  · intro x
    rw [blowUpTestFun_def, temporalCutoff_T hT, zero_pow (by omega), mul_zero]
  · intro x
    change weakTestDt (blowUpTestFun n T d ℓ η) T x = 0
    rw [weakTestDt_blowUpTestFun_eq, temporalCutoff_T hT, zero_pow (by omega), mul_zero,
      zero_mul, mul_zero]

theorem weakTestDtt_blowUpTestFun_eq {n : ℕ} (T d : ℝ) {ℓ η : ℕ} (hη : 2 ≤ η)
    (t : ℝ) (x : Space n) :
    weakTestDtt (blowUpTestFun n T d ℓ η) t x =
      spatialCutoff n T d x ^ ℓ *
        ((η : ℝ) * temporalCutoff T t ^ (η - 1) * iteratedDeriv 2 (temporalCutoff T) t +
          (η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) *
            deriv (temporalCutoff T) t ^ 2) := by
  have hdt : deriv (fun s ↦ blowUpTestFun n T d ℓ η (s, x)) =
      fun s ↦ spatialCutoff n T d x ^ ℓ *
        ((η : ℝ) * (temporalCutoff T s ^ (η - 1) * deriv (temporalCutoff T) s)) := by
    ext s; exact (weakTestDt_blowUpTestFun_eq n T d ℓ η s x).trans (by ring)
  have h1 : HasDerivAt (temporalCutoff T) (deriv (temporalCutoff T) t) t :=
    ((contDiff_temporalCutoff T).differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (deriv (temporalCutoff T)) (iteratedDeriv 2 (temporalCutoff T) t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((contDiff_temporalCutoff T).iterate_deriv 1).differentiable (by simp) t).hasDerivAt
  have hpow : HasDerivAt (fun s ↦ temporalCutoff T s ^ (η - 1))
      (((η - 1 : ℕ) : ℝ) * temporalCutoff T t ^ (η - 2) * deriv (temporalCutoff T) t) t := by
    have hpow' := h1.fun_pow (η - 1)
    rwa [show η - 1 - 1 = η - 2 by omega] at hpow'
  have hprod : HasDerivAt (fun s ↦ temporalCutoff T s ^ (η - 1) * deriv (temporalCutoff T) s)
      ((((η - 1 : ℕ) : ℝ) * temporalCutoff T t ^ (η - 2) * deriv (temporalCutoff T) t) *
          deriv (temporalCutoff T) t +
        temporalCutoff T t ^ (η - 1) * iteratedDeriv 2 (temporalCutoff T) t) t :=
    hpow.mul h2
  have hsc : HasDerivAt
      (fun s ↦ spatialCutoff n T d x ^ ℓ *
        ((η : ℝ) * (temporalCutoff T s ^ (η - 1) * deriv (temporalCutoff T) s)))
      (spatialCutoff n T d x ^ ℓ * ((η : ℝ) *
        ((((η - 1 : ℕ) : ℝ) * temporalCutoff T t ^ (η - 2) * deriv (temporalCutoff T) t) *
            deriv (temporalCutoff T) t +
          temporalCutoff T t ^ (η - 1) * iteratedDeriv 2 (temporalCutoff T) t))) t :=
    (hprod.const_mul (η : ℝ)).const_mul (spatialCutoff n T d x ^ ℓ)
  rw [weakTestDtt_def, iteratedDeriv_succ, iteratedDeriv_one, hdt, hsc.deriv,
    Nat.cast_sub (by omega), Nat.cast_one]
  ring

theorem weakTestLap_blowUpTestFun_eq {n : ℕ} (T d : ℝ) {ℓ η : ℕ} (hℓ : 2 ≤ ℓ)
    (t : ℝ) (x : Space n) :
    weakTestLap (blowUpTestFun n T d ℓ η) t x =
      temporalCutoff T t ^ η *
        ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
            ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
          (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * Δ (spatialCutoff n T d) x) := by
  let φ : Space n → ℝ := fun y ↦ spatialCutoff n T d y ^ ℓ
  have hφ : ContDiff ℝ 2 φ := ((contDiff_spatialCutoff n T d).pow ℓ).of_le (by simp)
  have hfun : (fun y ↦ blowUpTestFun n T d ℓ η (t, y)) = (temporalCutoff T t ^ η) • φ := by
    ext y; simp [blowUpTestFun_def, φ, mul_comm]
  rw [weakTestLap_def, hfun, InnerProductSpace.laplacian_smul _ (hφ.contDiffAt), smul_eq_mul]
  congr 1
  have hcomp :=
    ((contDiff_id.pow ℓ).contDiffAt (x := spatialCutoff n T d x)).laplacian_comp
      (((contDiff_spatialCutoff n T d).of_le (by simp)).contDiffAt (x := x))
  have hpow_d (u : ℝ) : deriv (fun z : ℝ ↦ z ^ ℓ) u = (ℓ : ℝ) * u ^ (ℓ - 1) := by
    have hd := (hasDerivAt_id u).fun_pow ℓ
    rw [mul_one] at hd
    exact hd.deriv
  have hd1 : deriv (fun z : ℝ ↦ z ^ ℓ) (spatialCutoff n T d x) =
      (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) := hpow_d _
  have hd2 : deriv (deriv (fun z : ℝ ↦ z ^ ℓ)) (spatialCutoff n T d x) =
      (ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) := by
    have hfun' : deriv (fun z : ℝ ↦ z ^ ℓ) = fun u ↦ (ℓ : ℝ) * u ^ (ℓ - 1) := funext hpow_d
    have hd : HasDerivAt (fun u : ℝ ↦ (ℓ : ℝ) * u ^ (ℓ - 1))
        ((ℓ : ℝ) * (((ℓ - 1 : ℕ) : ℝ) * spatialCutoff n T d x ^ (ℓ - 2)))
        (spatialCutoff n T d x) := by
      have h1 := ((hasDerivAt_id (spatialCutoff n T d x)).fun_pow (ℓ - 1)).const_mul (ℓ : ℝ)
      rwa [id_eq, mul_one, show ℓ - 1 - 1 = ℓ - 2 by omega] at h1
    rw [hfun', hd.deriv, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hcomp' : Δ (fun y ↦ spatialCutoff n T d y ^ ℓ) x =
      deriv (deriv (fun z : ℝ ↦ z ^ ℓ)) (spatialCutoff n T d x) *
          ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
        deriv (fun z : ℝ ↦ z ^ ℓ) (spatialCutoff n T d x) * Δ (spatialCutoff n T d) x := hcomp
  rw [hd1, hd2] at hcomp'
  exact hcomp'

theorem weakTestLapDt_blowUpTestFun_eq {n : ℕ} (T d : ℝ) {ℓ η : ℕ} (hℓ : 2 ≤ ℓ)
    (t : ℝ) (x : Space n) :
    weakTestLapDt (blowUpTestFun n T d ℓ η) t x =
      ((η : ℝ) * temporalCutoff T t ^ (η - 1) * deriv (temporalCutoff T) t) *
        ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
            ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
          (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * Δ (spatialCutoff n T d) x) := by
  have h1 : (fun y ↦ deriv (fun s ↦ blowUpTestFun n T d ℓ η (s, y)) t) =
      ((η : ℝ) * temporalCutoff T t ^ (η - 1) * deriv (temporalCutoff T) t) •
        fun y ↦ spatialCutoff n T d y ^ ℓ := by
    ext y; change weakTestDt (blowUpTestFun n T d ℓ η) t y = _
    rw [weakTestDt_blowUpTestFun_eq, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hφ : ContDiff ℝ 2 (fun y : Space n ↦ spatialCutoff n T d y ^ ℓ) :=
    ((contDiff_spatialCutoff n T d).pow ℓ).of_le (by simp)
  rw [weakTestLapDt_def, h1, InnerProductSpace.laplacian_smul _ (hφ.contDiffAt), smul_eq_mul]
  congr 1
  have h0 := weakTestLap_blowUpTestFun_eq (n := n) (η := 0) T d hℓ 0 x
  rw [pow_zero, one_mul] at h0
  have hfun : (fun y ↦ blowUpTestFun n T d ℓ 0 (0, y)) = fun y ↦ spatialCutoff n T d y ^ ℓ := by
    ext y; simp [blowUpTestFun_def]
  rwa [weakTestLap_def, hfun] at h0

theorem weakTestDtt_blowUpTestFun_eq_zero_of_notMem {n : ℕ} {T d : ℝ} (hT : 0 < T)
    {ℓ η : ℕ} (hℓ : 1 ≤ ℓ) (hη : 2 ≤ η) {t : ℝ} {x : Space n}
    (h : ¬ (T / 2 ≤ |t| ∧ |t| ≤ T) ∨ T ^ d ≤ ‖x‖) :
    weakTestDtt (blowUpTestFun n T d ℓ η) t x = 0 := by
  rw [weakTestDtt_blowUpTestFun_eq T d hη t x]
  rcases h with ht | hx
  · rw [deriv_temporalCutoff_eq_zero_of_notMem hT ht,
      iteratedDeriv_two_temporalCutoff_eq_zero_of_notMem hT ht]; simp
  · rw [spatialCutoff_eq_zero_of_le_norm hT hx, zero_pow (by omega), zero_mul]

theorem weakTestLap_blowUpTestFun_eq_zero_of_notMem {n : ℕ} {T d : ℝ} (hT : 0 < T)
    {ℓ η : ℕ} (hℓ : 2 ≤ ℓ) (hη : 1 ≤ η) {t : ℝ} {x : Space n}
    (h : T ≤ |t| ∨ ¬ (T ^ d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ T ^ d)) :
    weakTestLap (blowUpTestFun n T d ℓ η) t x = 0 := by
  rw [weakTestLap_blowUpTestFun_eq T d hℓ t x]
  rcases h with ht | hx
  · rw [temporalCutoff_eq_zero_of_le_abs hT ht, zero_pow (by omega), zero_mul]
  · rw [gradient_spatialCutoff_eq_zero_of_notMem hT hx,
      laplacian_spatialCutoff_eq_zero_of_notMem hT hx]; simp

theorem weakTestLapDt_blowUpTestFun_eq_zero_of_notMem {n : ℕ} {T d : ℝ} (hT : 0 < T)
    {ℓ η : ℕ} (hℓ : 2 ≤ ℓ) {t : ℝ} {x : Space n}
    (h : ¬ (T / 2 ≤ |t| ∧ |t| ≤ T) ∨ ¬ (T ^ d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ T ^ d)) :
    weakTestLapDt (blowUpTestFun n T d ℓ η) t x = 0 := by
  rw [weakTestLapDt_blowUpTestFun_eq T d hℓ t x]
  rcases h with ht | hx
  · rw [deriv_temporalCutoff_eq_zero_of_notMem hT ht, mul_zero, zero_mul]
  · rw [gradient_spatialCutoff_eq_zero_of_notMem hT hx,
      laplacian_spatialCutoff_eq_zero_of_notMem hT hx]; simp

end Papers.arxiv_2111_01433

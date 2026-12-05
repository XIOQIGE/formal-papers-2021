module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.UniformDoeblinGaussian

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.MarkovProcess.ErgodicAveraging
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Uniform-in-`N` Doeblin Lower Bound and Time-Step-Uniform Mixing Rate

Combines the torus-unwrapped lifted bound (`UniformDoeblinUnwrap`), the Gaussian bridge measure
factorization (`UniformDoeblinBridge`), tail exchangeability (`Equiv.swap`), Cauchy–Schwarz tail
bounds (`UniformDoeblinGaussian`), and Jensen's inequality (`convexOn_exp.map_integral_le`) to
establish an **`N`-independent** strictly positive Doeblin minorization bound on
`periodKernelDensity2D v σ N τ x y` and **`N`-independent** mixing constants `(C, ρ)` in
Theorem 4.3 (`thm:main-per`), enabling the uniform `Δt → 0` stability and error bound of Theorem 4.6
(`thm:disc-to-cont`).

## Main declarations

* `Papers.«arxiv-2106.00953».periodKernelDensity2D_ge_uniform`
* `Papers.«arxiv-2106.00953».periodKernel2D_isDoeblinMinorized_uniform`
* `Papers.«arxiv-2106.00953».theorem_4_1_a_uniform`
* `Papers.«arxiv-2106.00953».multiStepKernel2D_mixing_uniform`

## Source correspondence

Supporting uniform-in-`N` ergodicity and regularity foundation for Sections 4.2–4.3
(`thm:main-per`, `lem:existenceofcellpro`, `thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section UniformDoeblinBound

private lemma sum_inv_sqrt_sub_le (m : ℕ) :
    ∑ k : Fin (m + 1), (1 : ℝ) / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) ≤
      2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  have hbij : ∑ k : Fin (m + 1), (1 : ℝ) / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / Real.sqrt (j : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ m + 1 - k.1)
      (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ hab ↦ Fin.ext (by omega))
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    exact ⟨⟨m + 1 - j, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  rw [hbij]
  exact sum_inv_sqrt_le (m + 1)

/-- **Uniform-in-`N` Doeblin lower bound on `periodKernelDensity2D`**: for any 2D velocity field
`v : VelocityField 2` with `|v.val c p| ≤ M c`, any `σ ≠ 0`, any `N ≥ 1`, any `τ` and
`x, y ∈ UnitAddTorus (Fin 2)`, the 1-period transition density satisfies the strictly positive
`N`-independent lower bound `(2πσ²)⁻¹ exp(-(1 + (M 0 + M 1)(1 + 2|σ|) + (M 0² + M 1²)/2)/σ²)`.
-/
theorem periodKernelDensity2D_ge_uniform (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {M : Fin 2 → ℝ} (hM_nn : ∀ c, 0 ≤ M c) (hM : ∀ c p, |v.val c p| ≤ M c)
    {N : ℕ} (hN : 0 < N) (τ : UnitAddCircle) (x y : UnitAddTorus (Fin 2)) :
    (2 * π * σ ^ 2)⁻¹ * Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) +
        (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2) ≤
      periodKernelDensity2D v σ N τ x y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨τ₀, rfl⟩ := QuotientAddGroup.mk_surjective τ
  let x₀ : Fin 2 → ℝ := fun c ↦ (AddCircle.equivIco 1 0 (x c) : ℝ)
  let y₀ : Fin 2 → ℝ := fun c ↦ (AddCircle.equivIco 1 0 (y c) : ℝ)
  have hx₀_mem : ∀ c : Fin 2, x₀ c ∈ Ico (0 : ℝ) 1 := fun c ↦ by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (x c)).2
  have hy₀_mem : ∀ c : Fin 2, y₀ c ∈ Ico (0 : ℝ) 1 := fun c ↦ by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (y c)).2
  have hdiff_le : ∀ c : Fin 2, |y₀ c - x₀ c| ≤ 1 := fun c ↦
    abs_le.mpr ⟨by linarith [(hy₀_mem c).1, (hx₀_mem c).2],
      by linarith [(hy₀_mem c).2, (hx₀_mem c).1]⟩
  have hx_coe : (fun c : Fin 2 ↦ (x₀ c : UnitAddCircle)) = x := by
    ext c; exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x c)
  have hy_coe : (fun c : Fin 2 ↦ (y₀ c : UnitAddCircle)) = y := by
    ext c; exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := y c)
  let dt : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hdt : 0 < dt := by dsimp [dt]; positivity
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hs_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let vstep : ℝ≥0 := ⟨σ ^ 2 / ((m + 1 : ℕ) : ℝ), by positivity⟩
  let vtot : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvar_eq : (σ ^ 2 * dt).toNNReal = vstep := by
    have hpos : 0 ≤ σ ^ 2 * dt := by positivity
    rw [Real.toNNReal_of_nonneg hpos]
    exact NNReal.coe_injective (by
      change σ ^ 2 * dt = σ ^ 2 / ((m + 1 : ℕ) : ℝ)
      dsimp only [dt]; ring)
  let path : (Fin m → Fin 2 → ℝ) → ℕ → Fin 2 → ℝ := fun ξ i c ↦
    rawPath1D m (x₀ c) (y₀ c) (fun j ↦ ξ j c) i
  let drift : (Fin m → Fin 2 → ℝ) → Fin (m + 1) → Fin 2 → ℝ := fun ξ k c ↦
    match c with
    | 0 => v.val 0 (spaceTimeLift (τ₀ + (k.1 : ℝ) * dt + dt / 2) (path ξ k.1))
    | 1 => v.val 1 (spaceTimeLift (τ₀ + (k.1 : ℝ) * dt + dt / 2)
        ![path ξ k.1 0 + dt * v.val 0
            (spaceTimeLift (τ₀ + (k.1 : ℝ) * dt + dt / 2) (path ξ k.1)),
          path ξ k.1 1])
  have hdrift_bound : ∀ ξ k c, |drift ξ k c| ≤ M c := fun ξ k c ↦ by
    fin_cases c <;> exact hM _ _
  have hdet_drift : ∀ ξ (k : Fin (m + 1)) (c : Fin 2),
      liftStepDet2D v dt (τ₀ + (k.1 : ℝ) * dt) (path ξ k.1) c =
        path ξ k.1 c + dt * drift ξ k c := fun ξ k c ↦ by
    fin_cases c
    · dsimp; rw [liftStepDet2D_zero]
    · dsimp; rw [liftStepDet2D_one]
  let gExp : (Fin m → Fin 2 → ℝ) → ℝ := fun ξ ↦
    (1 / σ ^ 2) * ∑ k : Fin (m + 1), ∑ c : Fin 2,
      (path ξ (k.1 + 1) c - path ξ k.1 c) * drift ξ k c -
      (dt / (2 * σ ^ 2)) * ∑ k : Fin (m + 1), ∑ c : Fin 2, (drift ξ k c) ^ 2
  have hpath_cont : ∀ i : ℕ, i ≤ m + 1 →
      Continuous (fun ξ : Fin m → Fin 2 → ℝ ↦ path ξ i) := fun i hi ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · have heq : (fun ξ : Fin m → Fin 2 → ℝ ↦ path ξ 0) = fun _ ↦ x₀ := by
        ext ξ c; exact rawPath1D_zero m (x₀ c) (y₀ c) _
      rw [heq]; exact continuous_const
    · rcases eq_or_lt_of_le hi with rfl | hi_lt
      · have heq : (fun ξ : Fin m → Fin 2 → ℝ ↦ path ξ (m + 1)) = fun _ ↦ y₀ := by
          ext ξ c; exact rawPath1D_last m (x₀ c) (y₀ c) _
        rw [heq]; exact continuous_const
      · have hm_lt : i - 1 < m := by omega
        have hsucc : (⟨i - 1, hm_lt⟩ : Fin m).1 + 1 = i := by dsimp; omega
        have heq : (fun ξ : Fin m → Fin 2 → ℝ ↦ path ξ i) = fun ξ ↦ ξ ⟨i - 1, hm_lt⟩ := by
          ext ξ c
          have hp := rawPath1D_succ (x₀ c) (y₀ c) (fun j ↦ ξ j c) ⟨i - 1, hm_lt⟩
          dsimp only [path]
          rwa [hsucc] at hp
        rw [heq]; exact continuous_apply _
  have hdrift_cont : ∀ (k : Fin (m + 1)) (c : Fin 2),
      Continuous (fun ξ : Fin m → Fin 2 → ℝ ↦ drift ξ k c) := fun k c ↦ by
    fin_cases c
    · exact (v.smooth 0).continuous.comp
        (continuous_spaceTimeLift.comp (continuous_const.prodMk (hpath_cont k.1 k.isLt.le)))
    · have hmid : Continuous (fun ξ : Fin m → Fin 2 → ℝ ↦
          ![path ξ k.1 0 + dt * v.val 0
              (spaceTimeLift (τ₀ + (k.1 : ℝ) * dt + dt / 2) (path ξ k.1)),
            path ξ k.1 1]) := by
        rw [continuous_pi_iff]
        intro j
        fin_cases j
        · dsimp
          exact ((continuous_apply 0).comp (hpath_cont k.1 k.isLt.le)).add (continuous_const.mul
            ((v.smooth 0).continuous.comp
              (continuous_spaceTimeLift.comp (continuous_const.prodMk
                (hpath_cont k.1 k.isLt.le)))))
        · dsimp
          exact (continuous_apply 1).comp (hpath_cont k.1 k.isLt.le)
      exact (v.smooth 1).continuous.comp
        (continuous_spaceTimeLift.comp (continuous_const.prodMk hmid))
  have hg_cont : Continuous gExp := by
    refine (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_finsetSum _ fun c _ ↦
        (((continuous_apply c).comp (hpath_cont (k.1 + 1) k.isLt)).sub
          ((continuous_apply c).comp (hpath_cont k.1 k.isLt.le))).mul (hdrift_cont k c))).sub
      (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
        continuous_finsetSum _ fun c _ ↦ (hdrift_cont k c).pow 2))
  have hF_meas : Measurable (fun ξ : Fin m → Fin 2 → ℝ ↦ ENNReal.ofReal (Real.exp (gExp ξ))) :=
    (Real.continuous_exp.comp hg_cont).measurable.ennreal_ofReal
  have hfactor : ∀ ξ : Fin m → Fin 2 → ℝ,
      (∏ k : Fin (m + 1), ENNReal.ofReal
        (liftStepKernelDensity2D v σ dt (τ₀ + (k.1 : ℝ) * dt) (path ξ k.1) (path ξ (k.1 + 1)))) =
      ENNReal.ofReal (Real.exp (gExp ξ)) *
        ∏ k : Fin (m + 1), ∏ c : Fin 2, ENNReal.ofReal
          (gaussianPDFReal 0 vstep (path ξ (k.1 + 1) c - path ξ k.1 c)) := fun ξ ↦ by
    have hstep : ∀ k : Fin (m + 1),
        liftStepKernelDensity2D v σ dt (τ₀ + (k.1 : ℝ) * dt) (path ξ k.1) (path ξ (k.1 + 1)) =
          Real.exp ((1 / σ ^ 2) * ∑ c : Fin 2,
              (path ξ (k.1 + 1) c - path ξ k.1 c) * drift ξ k c -
              (dt / (2 * σ ^ 2)) * ∑ c : Fin 2, (drift ξ k c) ^ 2) *
          ∏ c : Fin 2, gaussianPDFReal 0 vstep (path ξ (k.1 + 1) c - path ξ k.1 c) := fun k ↦ by
      rw [liftStepKernelDensity2D_def, hvar_eq, Fin.prod_univ_two, hdet_drift, hdet_drift]
      have hvstep : (vstep : ℝ) = σ ^ 2 / ((m + 1 : ℕ) : ℝ) := rfl
      have hc : ∀ c : Fin 2,
          gaussianPDFReal 0 vstep (path ξ (k.1 + 1) c - (path ξ k.1 c + dt * drift ξ k c)) =
            Real.exp ((1 / σ ^ 2) * ((path ξ (k.1 + 1) c - path ξ k.1 c) * drift ξ k c) -
              (dt / (2 * σ ^ 2)) * (drift ξ k c) ^ 2) *
              gaussianPDFReal 0 vstep (path ξ (k.1 + 1) c - path ξ k.1 c) := fun c ↦ by
        simp only [gaussianPDFReal, sub_zero, hvstep]
        have hexp_c :
            -(path ξ (k.1 + 1) c - (path ξ k.1 c + dt * drift ξ k c)) ^ 2 /
                (2 * (σ ^ 2 / ((m + 1 : ℕ) : ℝ))) =
              ((1 / σ ^ 2) * ((path ξ (k.1 + 1) c - path ξ k.1 c) * drift ξ k c) -
                (dt / (2 * σ ^ 2)) * (drift ξ k c) ^ 2) +
                -(path ξ (k.1 + 1) c - path ξ k.1 c) ^ 2 /
                  (2 * (σ ^ 2 / ((m + 1 : ℕ) : ℝ))) := by
          dsimp only [dt]
          field_simp [hσ]
          ring
        rw [hexp_c, Real.exp_add]
        ring
      rw [hc 0, hc 1, Fin.sum_univ_two, Fin.sum_univ_two]
      have hmul :
          (Real.exp ((1 / σ ^ 2) * ((path ξ (k.1 + 1) 0 - path ξ k.1 0) * drift ξ k 0) -
                (dt / (2 * σ ^ 2)) * (drift ξ k 0) ^ 2) *
              gaussianPDFReal 0 vstep (path ξ (k.1 + 1) 0 - path ξ k.1 0)) *
            (Real.exp ((1 / σ ^ 2) * ((path ξ (k.1 + 1) 1 - path ξ k.1 1) * drift ξ k 1) -
                (dt / (2 * σ ^ 2)) * (drift ξ k 1) ^ 2) *
              gaussianPDFReal 0 vstep (path ξ (k.1 + 1) 1 - path ξ k.1 1)) =
          (Real.exp ((1 / σ ^ 2) * ((path ξ (k.1 + 1) 0 - path ξ k.1 0) * drift ξ k 0) -
                (dt / (2 * σ ^ 2)) * (drift ξ k 0) ^ 2) *
              Real.exp ((1 / σ ^ 2) * ((path ξ (k.1 + 1) 1 - path ξ k.1 1) * drift ξ k 1) -
                (dt / (2 * σ ^ 2)) * (drift ξ k 1) ^ 2)) *
            (gaussianPDFReal 0 vstep (path ξ (k.1 + 1) 0 - path ξ k.1 0) *
              gaussianPDFReal 0 vstep (path ξ (k.1 + 1) 1 - path ξ k.1 1)) := by ring
      rw [hmul, ← Real.exp_add]
      congr 2
      ring
    have hprod_real :
        (∏ k : Fin (m + 1),
          liftStepKernelDensity2D v σ dt (τ₀ + (k.1 : ℝ) * dt) (path ξ k.1) (path ξ (k.1 + 1))) =
        Real.exp (gExp ξ) *
          ∏ k : Fin (m + 1), ∏ c : Fin 2,
            gaussianPDFReal 0 vstep (path ξ (k.1 + 1) c - path ξ k.1 c) := by
      simp_rw [hstep, Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 1; congr 1
      dsimp only [gExp]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hleft :
        (∏ k : Fin (m + 1), ENNReal.ofReal
          (liftStepKernelDensity2D v σ dt (τ₀ + (k.1 : ℝ) * dt) (path ξ k.1) (path ξ (k.1 + 1)))) =
        ENNReal.ofReal (∏ k : Fin (m + 1),
          liftStepKernelDensity2D v σ dt (τ₀ + (k.1 : ℝ) * dt) (path ξ k.1) (path ξ (k.1 + 1))) :=
      (ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ liftStepKernelDensity2D_nonneg _ _ _ _ _ _)).symm
    have hright :
        (∏ k : Fin (m + 1), ∏ c : Fin 2, ENNReal.ofReal
          (gaussianPDFReal 0 vstep (path ξ (k.1 + 1) c - path ξ k.1 c))) =
        ENNReal.ofReal (∏ k : Fin (m + 1), ∏ c : Fin 2,
          gaussianPDFReal 0 vstep (path ξ (k.1 + 1) c - path ξ k.1 c)) := by
      simp_rw [← ENNReal.ofReal_prod_of_nonneg (fun c _ ↦ gaussianPDFReal_nonneg _ _ _)]
      exact (ENNReal.ofReal_prod_of_nonneg (fun k _ ↦
        Finset.prod_nonneg fun c _ ↦ gaussianPDFReal_nonneg _ _ _)).symm
    rw [hleft, hright, hprod_real, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hge_lift := periodKernelDensity2D_ge_lift v hσ m τ₀ x₀ y₀
  rw [← hx_coe, ← hy_coe]
  let μ1 := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
  let μ2 := Measure.pi fun _ : Fin 2 ↦ μ1
  let B : (Fin 2 → Fin (m + 1) → ℝ) → (Fin m → Fin 2 → ℝ) := fun u j c ↦
    bridgePath1D m (x₀ c) (y₀ c) (bridgeLin1DInv m σ (u c)) (j.1 + 1)
  let G : (Fin 2 → Fin (m + 1) → ℝ) → ℝ := fun u ↦ gExp (B u)
  have hB_meas : Measurable B := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun c ↦
    (measurable_bridgePath1D m (x₀ c) (y₀ c) (j.1 + 1)).comp
      ((measurable_bridgeLin1DInv m σ).comp (measurable_pi_apply c))
  have hlhs_bridge :
      (∫⁻ ξ : Fin m → Fin 2 → ℝ,
        ∏ k : Fin (m + 1), ENNReal.ofReal
          (liftStepKernelDensity2D v σ dt (τ₀ + (k.1 : ℝ) * dt) (path ξ k.1) (path ξ (k.1 + 1)))
        ∂volume) =
      ENNReal.ofReal (gaussianPDFReal 0 vtot (y₀ 0 - x₀ 0) * gaussianPDFReal 0 vtot (y₀ 1 - x₀ 1)) *
        ∫⁻ u : Fin 2 → Fin (m + 1) → ℝ, ENNReal.ofReal (Real.exp (G u)) ∂μ2 := by
    simp_rw [hfactor]
    exact lintegral_gaussian2D_bridge m hσ x₀ y₀ hF_meas
  have hG_meas : Measurable G := hg_cont.measurable.comp hB_meas
  have hB_diff : ∀ u (k : Fin (m + 1)) (c : Fin 2),
      path (B u) (k.1 + 1) c - path (B u) k.1 c =
        (y₀ c - x₀ c) / ((m + 1 : ℕ) : ℝ) +
          (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
            (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) := by
    intro u k c
    have hpt : ∀ i : ℕ, i ≤ m + 1 →
        path (B u) i c = bridgePath1D m (x₀ c) (y₀ c) (bridgeLin1DInv m σ (u c)) i := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp [path, rawPath1D_zero, bridgePath1D_zero]
      · rcases eq_or_lt_of_le hi with rfl | hi_lt
        · simp [path, rawPath1D_last, bridgePath1D_last]
        · have hm_lt : i - 1 < m := by omega
          have hsucc : (⟨i - 1, hm_lt⟩ : Fin m).1 + 1 = i := by dsimp; omega
          have hp := rawPath1D_succ (x₀ c) (y₀ c) (fun j ↦ B u j c) ⟨i - 1, hm_lt⟩
          dsimp only [path]
          rw [hsucc] at hp
          rw [hp]
          dsimp only [B]
          rw [hsucc]
    rw [hpt (k.1 + 1) k.isLt, hpt k.1 k.isLt.le]
    exact bridgePath1D_diff m hσ (x₀ c) (y₀ c) (u c) k
  let C₀ : ℝ := (M 0 + M 1) / σ ^ 2
  let α : ℝ := ((|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (M 0 + M 1)) / σ ^ 2
  have hterm2_bound : ∀ u : Fin 2 → Fin (m + 1) → ℝ,
      0 ≤ (dt / (2 * σ ^ 2)) * ∑ k : Fin (m + 1), ∑ c : Fin 2, (drift (B u) k c) ^ 2 ∧
      (dt / (2 * σ ^ 2)) * ∑ k : Fin (m + 1), ∑ c : Fin 2, (drift (B u) k c) ^ 2 ≤
        (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2) := fun u ↦ by
    have hnn : 0 ≤ (dt / (2 * σ ^ 2)) *
        ∑ k : Fin (m + 1), ∑ c : Fin 2, (drift (B u) k c) ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hs_le : ∑ k : Fin (m + 1), ∑ c : Fin 2, (drift (B u) k c) ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) * (M 0 ^ 2 + M 1 ^ 2) := by
      have hk : ∀ k : Fin (m + 1),
          ∑ c : Fin 2, (drift (B u) k c) ^ 2 ≤ M 0 ^ 2 + M 1 ^ 2 := fun k ↦ by
        rw [Fin.sum_univ_two]
        exact add_le_add
          (sq_le_sq' (abs_le.mp (hdrift_bound (B u) k 0)).1
            (abs_le.mp (hdrift_bound (B u) k 0)).2)
          (sq_le_sq' (abs_le.mp (hdrift_bound (B u) k 1)).1
            (abs_le.mp (hdrift_bound (B u) k 1)).2)
      refine (Finset.sum_le_sum fun k _ ↦ hk k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    refine ⟨hnn, (mul_le_mul_of_nonneg_left hs_le (by positivity)).trans_eq ?_⟩
    dsimp only [dt]; field_simp [hσ]
  have hG_bound : ∀ u : Fin 2 → Fin (m + 1) → ℝ,
      |G u| ≤ C₀ + (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2) +
        2 * α * ∑ c : Fin 2, ∑ j : Fin (m + 1), |u c j| := by
    intro u
    have hterm1 : |(1 / σ ^ 2) * ∑ k : Fin (m + 1), ∑ c : Fin 2,
        (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c| ≤
        C₀ + 2 * α * ∑ c : Fin 2, ∑ j : Fin (m + 1), |u c j| := by
      have hper : ∀ k : Fin (m + 1), ∀ c : Fin 2,
          |(path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c| ≤
            (1 / ((m + 1 : ℕ) : ℝ) + (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
              (|u c k| + (∑ l : Fin (m + 1), |u c l|) / ((m + 1 : ℕ) : ℝ))) * M c := by
        intro k c
        rw [abs_mul, hB_diff u k c]
        have h1 : |(y₀ c - x₀ c) / ((m + 1 : ℕ) : ℝ) + (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
            (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ))| ≤
            1 / ((m + 1 : ℕ) : ℝ) + (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
              (|u c k| + (∑ l : Fin (m + 1), |u c l|) / ((m + 1 : ℕ) : ℝ)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_div, Nat.abs_cast]
            exact div_le_div_of_nonneg_right (hdiff_le c) (by positivity)
          · rw [abs_mul, abs_div, abs_of_pos hs_pos]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
            rw [abs_div, Nat.abs_cast]
            exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        exact mul_le_mul h1 (hdrift_bound _ _ _) (abs_nonneg _) (by positivity)
      have hsum_kc :
          |∑ k : Fin (m + 1), ∑ c : Fin 2,
            (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c| ≤
          (M 0 + M 1) + (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (M 0 + M 1) *
            (2 * ∑ c : Fin 2, ∑ j : Fin (m + 1), |u c j|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hk_le : ∀ k : Fin (m + 1),
            |∑ c : Fin 2, (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c| ≤
              (M 0 + M 1) / ((m + 1 : ℕ) : ℝ) +
                (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (M 0 + M 1) *
                  ∑ c : Fin 2, (|u c k| + (∑ l : Fin (m + 1), |u c l|) / ((m + 1 : ℕ) : ℝ)) := by
          intro k
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have h01 : ∑ c : Fin 2, |(path (B u) (k.1 + 1) c - path (B u) k.1 c) *
              drift (B u) k c| ≤
              ∑ c : Fin 2, (1 / ((m + 1 : ℕ) : ℝ) + (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                (|u c k| + (∑ l : Fin (m + 1), |u c l|) / ((m + 1 : ℕ) : ℝ))) * M c :=
            Finset.sum_le_sum fun c _ ↦ hper k c
          refine h01.trans ?_
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          have h0_le : 0 ≤ M 0 := hM_nn 0
          have h1_le : 0 ≤ M 1 := hM_nn 1
          have hA : 0 ≤ (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
              (|u 0 k| + (∑ l : Fin (m + 1), |u 0 l|) / ((m + 1 : ℕ) : ℝ)) := by positivity
          have hB : 0 ≤ (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
              (|u 1 k| + (∑ l : Fin (m + 1), |u 1 l|) / ((m + 1 : ℕ) : ℝ)) := by positivity
          have hm01 := mul_nonneg h1_le hA
          have hm10 := mul_nonneg h0_le hB
          have hid :
              (1 / ((m + 1 : ℕ) : ℝ) + (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                  (|u 0 k| + (∑ l : Fin (m + 1), |u 0 l|) / ((m + 1 : ℕ) : ℝ))) * M 0 +
                (1 / ((m + 1 : ℕ) : ℝ) + (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                  (|u 1 k| + (∑ l : Fin (m + 1), |u 1 l|) / ((m + 1 : ℕ) : ℝ))) * M 1 +
                (M 1 * ((|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                    (|u 0 k| + (∑ l : Fin (m + 1), |u 0 l|) / ((m + 1 : ℕ) : ℝ))) +
                  M 0 * ((|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                    (|u 1 k| + (∑ l : Fin (m + 1), |u 1 l|) / ((m + 1 : ℕ) : ℝ)))) =
              (M 0 + M 1) / ((m + 1 : ℕ) : ℝ) +
                (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (M 0 + M 1) *
                  ((|u 0 k| + (∑ l : Fin (m + 1), |u 0 l|) / ((m + 1 : ℕ) : ℝ)) +
                    (|u 1 k| + (∑ l : Fin (m + 1), |u 1 l|) / ((m + 1 : ℕ) : ℝ))) := by
            ring
          linarith
        refine (Finset.sum_le_sum fun k _ ↦ hk_le k).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_comm]
        have hc_sum : ∀ c : Fin 2,
            ∑ k : Fin (m + 1), (|u c k| + (∑ l : Fin (m + 1), |u c l|) / ((m + 1 : ℕ) : ℝ)) =
              2 * ∑ j : Fin (m + 1), |u c j| := fun c ↦ by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hN0]; ring
        simp_rw [hc_sum, ← Finset.mul_sum]
        field_simp [hN0]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hσ2)]
      calc (1 / σ ^ 2) * |∑ k : Fin (m + 1), ∑ c : Fin 2,
            (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c|
          ≤ (1 / σ ^ 2) * ((M 0 + M 1) + (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (M 0 + M 1) *
              (2 * ∑ c : Fin 2, ∑ j : Fin (m + 1), |u c j|)) :=
            mul_le_mul_of_nonneg_left hsum_kc (by positivity)
        _ = C₀ + 2 * α * ∑ c : Fin 2, ∑ j : Fin (m + 1), |u c j| := by
            dsimp only [C₀, α]; ring
    have hterm2 : |(dt / (2 * σ ^ 2)) * ∑ k : Fin (m + 1), ∑ c : Fin 2, (drift (B u) k c) ^ 2| ≤
        (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2) := by
      rw [abs_of_nonneg (hterm2_bound u).1]
      exact (hterm2_bound u).2
    exact (abs_sub _ _).trans (by linarith)
  have hG_int : Integrable G μ2 := by
    have hbound_int : Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦
        C₀ + (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2) +
          2 * α * ∑ c : Fin 2, ∑ j : Fin (m + 1), |u c j|) μ2 :=
      (integrable_const _).add ((integrable_finsetSum _ fun c _ ↦
        integrable_finsetSum _ fun j _ ↦ (integrable_eval_gaussianReal m c j).abs).const_mul _)
    exact hbound_int.mono' hG_meas.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by simpa only [Real.norm_eq_abs] using hG_bound u)
  have hexp_int : Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦ Real.exp (G u)) μ2 := by
    have hprod_int : Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦
        Real.exp (C₀ + (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2)) *
          ∏ c : Fin 2, ∏ j : Fin (m + 1), Real.exp (2 * α * |u c j|)) μ2 := by
      have h1d : Integrable (fun r : ℝ ↦ Real.exp (2 * α * |r|)) (gaussianReal 0 1) := by
        have hsum_int : Integrable (fun r : ℝ ↦ Real.exp (2 * α * r) + Real.exp (-(2 * α) * r))
            (gaussianReal 0 1) :=
          (integrable_exp_mul_gaussianReal (2 * α)).add
            (integrable_exp_mul_gaussianReal (-(2 * α)))
        exact hsum_int.mono' (by fun_prop) (ae_of_all _ fun r ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          rcases le_total 0 r with hr | hr
          · rw [abs_of_nonneg hr]; exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [abs_of_nonpos hr, show 2 * α * -r = -(2 * α) * r by ring]
            exact le_add_of_nonneg_left (Real.exp_pos _).le)
      exact (integrable_pi2_gaussianReal_prod m (by fun_prop)
        (fun _ ↦ (Real.exp_pos _).le) h1d).const_mul _
    refine hprod_int.mono' (Real.continuous_exp.measurable.comp hG_meas).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_prod : Real.exp (C₀ + (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2)) *
        ∏ c : Fin 2, ∏ j : Fin (m + 1), Real.exp (2 * α * |u c j|) =
        Real.exp (C₀ + (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2) +
          2 * α * ∑ c : Fin 2, ∑ j : Fin (m + 1), |u c j|) := by
      simp_rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
    have hle_exp : Real.exp (G u) ≤ Real.exp (C₀ + (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2) +
        2 * α * ∑ c : Fin 2, ∑ j : Fin (m + 1), |u c j|) :=
      Real.exp_le_exp.mpr ((le_abs_self (G u)).trans (hG_bound u))
    simpa only [← hexp_prod] using hle_exp
  have hdrift_inv : ∀ (c : Fin 2) (k ℓ : Fin (m + 1)), k.1 ≤ ℓ.1 →
      ∀ u : Fin 2 → Fin (m + 1) → ℝ,
        let swapU : Fin 2 → Fin (m + 1) → ℝ := fun d j ↦
          if d = c then u d (Equiv.swap k ℓ j) else u d j
        drift (B swapU) k c = drift (B u) k c := by
    intro c k ℓ _hkℓ u
    let swapU : Fin 2 → Fin (m + 1) → ℝ := fun d j ↦
      if d = c then u d (Equiv.swap k ℓ j) else u d j
    have hpath_eq : path (B swapU) k.1 = path (B u) k.1 := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · ext d; simp [path, hk0, rawPath1D_zero]
      · have hm_lt : k.1 - 1 < m := by omega
        have hsucc : (⟨k.1 - 1, hm_lt⟩ : Fin m).1 + 1 = k.1 := by dsimp; omega
        ext d
        have hp1 := rawPath1D_succ (x₀ d) (y₀ d) (fun j ↦ B swapU j d) ⟨k.1 - 1, hm_lt⟩
        have hp2 := rawPath1D_succ (x₀ d) (y₀ d) (fun j ↦ B u j d) ⟨k.1 - 1, hm_lt⟩
        dsimp only [path]
        rw [hsucc] at hp1 hp2
        rw [hp1, hp2]
        dsimp only [B]
        rw [bridgePath1D_def, bridgePath1D_def]
        have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.isLt
        rw [hsucc, extBridgePt_pos _ hkpos hk_le, extBridgePt_pos _ hkpos hk_le]
        rw [bridgeLin1DInv_apply, bridgeLin1DInv_apply]
        simp only [hkpos.ne', ↓reduceIte]
        have hsum_eq : ∑ l : Fin (m + 1), swapU d l = ∑ l : Fin (m + 1), u d l := by
          by_cases hdc : d = c
          · subst hdc; simp only [swapU, ↓reduceIte]
            exact Equiv.sum_comp (Equiv.swap k ℓ) (fun j ↦ u d j)
          · simp [swapU, hdc]
        congr 2
        rw [hsum_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : j.1 < k.1
        · have hne_k : j ≠ k := fun h ↦ by subst h; omega
          have hne_l : j ≠ ℓ := fun h ↦ by subst h; omega
          have hswap_j : Equiv.swap k ℓ j = j := Equiv.swap_apply_of_ne_of_ne hne_k hne_l
          by_cases hdc : d = c <;> simp [swapU, hdc, hjk, hswap_j]
        · simp [hjk]
    fin_cases c
    · change drift (B swapU) k 0 = drift (B u) k 0
      dsimp only [drift]
      rw [hpath_eq]
    · change drift (B swapU) k 1 = drift (B u) k 1
      dsimp only [drift]
      rw [hpath_eq]
  let swapEquiv : Fin 2 → Fin (m + 1) → Fin (m + 1) →
      (Fin 2 → Fin (m + 1) → ℝ) ≃ᵐ (Fin 2 → Fin (m + 1) → ℝ) := fun c k ℓ ↦
    MeasurableEquiv.piCongrRight fun d ↦
      if d = c then MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) (Equiv.swap k ℓ)
      else MeasurableEquiv.refl _
  have hswapEquiv_apply : ∀ (c : Fin 2) (k ℓ : Fin (m + 1)) (u : Fin 2 → Fin (m + 1) → ℝ)
      (d : Fin 2) (j : Fin (m + 1)),
      swapEquiv c k ℓ u d j = if d = c then u d (Equiv.swap k ℓ j) else u d j := by
    intro c k ℓ u d j
    dsimp only [swapEquiv, MeasurableEquiv.piCongrRight]
    rw [MeasurableEquiv.coe_mk, Equiv.piCongrRight_apply, Pi.map_apply]
    by_cases hdc : d = c
    · subst hdc
      simp only [↓reduceIte]
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) (Equiv.swap k ℓ))
          (u d) j = u d (Equiv.swap k ℓ j)
      simpa only [Equiv.swap_apply_self] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (m + 1) ↦ ℝ)
          (Equiv.swap k ℓ) (u d) (Equiv.swap k ℓ j)
    · simp only [hdc, ↓reduceIte]; rfl
  have hswap_mp : ∀ (c : Fin 2) (k ℓ : Fin (m + 1)),
      MeasurePreserving (swapEquiv c k ℓ) μ2 μ2 := fun c k ℓ ↦
    measurePreserving_pi (fun _ ↦ μ1) (fun _ ↦ μ1) fun d ↦ by
      dsimp only
      by_cases hdc : d = c
      · simp only [hdc, ↓reduceIte]
        exact measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ gaussianReal 0 1)
          (Equiv.swap k ℓ)
      · simp only [hdc, ↓reduceIte]; exact MeasurePreserving.id μ1
  have hInt_drift : ∀ (k : Fin (m + 1)) (c : Fin 2),
      Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦ drift (B u) k c) μ2 := fun k c ↦
    Integrable.of_bound ((hdrift_cont k c).measurable.comp hB_meas).aestronglyMeasurable (M c)
      (ae_of_all _ fun u ↦ by simpa only [Real.norm_eq_abs] using hdrift_bound (B u) k c)
  have hInt_tail : ∀ (c : Fin 2) (k ℓ : Fin (m + 1)),
      Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦
        (u c ℓ - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c) μ2 := by
    intro c k ℓ
    have hm1 : Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦
        (|u c ℓ| + (∑ l : Fin (m + 1), |u c l|) / ((m + 1 : ℕ) : ℝ)) * M c) μ2 :=
      ((integrable_eval_gaussianReal m c ℓ).abs.add ((integrable_finsetSum _ fun l _ ↦
        (integrable_eval_gaussianReal m c l).abs).div_const _)).mul_const _
    have hm_eval : ∀ l : Fin (m + 1),
        Measurable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦ u c l) :=
      fun l ↦ (measurable_pi_apply l).comp (measurable_pi_apply c)
    have hmeas_u : Measurable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦
        (u c ℓ - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c) :=
      ((hm_eval ℓ).sub ((Finset.measurable_sum _ fun l _ ↦ hm_eval l).div_const _)).mul
        ((hdrift_cont k c).measurable.comp hB_meas)
    refine hm1.mono' hmeas_u.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl ?_)) (hdrift_bound _ _ _)
      (abs_nonneg _) (by positivity)
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hfluct_bound : ∀ (c : Fin 2) (k : Fin (m + 1)),
      |∫ u : Fin 2 → Fin (m + 1) → ℝ,
        (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2| ≤
      M c / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) := by
    intro c k
    let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ k.1 ≤ ℓ.1)
    have hswap_eq : ∀ ℓ ∈ S,
        (∫ u : Fin 2 → Fin (m + 1) → ℝ,
          (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2) =
        ∫ u : Fin 2 → Fin (m + 1) → ℝ,
          (u c ℓ - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2 := by
      intro ℓ hℓ
      have hkℓ : k.1 ≤ ℓ.1 := (Finset.mem_filter.mp hℓ).2
      let sw := swapEquiv c k ℓ
      have hcomp : ∫ u : Fin 2 → Fin (m + 1) → ℝ,
          (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2 =
          ∫ u : Fin 2 → Fin (m + 1) → ℝ,
            ((sw u c k - (∑ l : Fin (m + 1), sw u c l) / ((m + 1 : ℕ) : ℝ)) *
              drift (B (sw u)) k c) ∂μ2 :=
        ((hswap_mp c k ℓ).integral_comp' (g := fun u ↦
          (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c)).symm
      rw [hcomp]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      have hsw_fun : sw u = fun d j ↦ if d = c then u d (Equiv.swap k ℓ j) else u d j := by
        ext d j; exact hswapEquiv_apply c k ℓ u d j
      have huck : sw u c k = u c ℓ := by
        simp only [sw, hswapEquiv_apply, ↓reduceIte, Equiv.swap_apply_left]
      have hsum : ∑ l : Fin (m + 1), sw u c l = ∑ l : Fin (m + 1), u c l := by
        simp only [sw, hswapEquiv_apply, ↓reduceIte]
        exact Equiv.sum_comp (Equiv.swap k ℓ) (fun j ↦ u c j)
      rw [huck, hsum]
      congr 1
      rw [hsw_fun]
      exact hdrift_inv c k ℓ hkℓ u
    have hcard : S.card = m + 1 - k.1 := by
      have himg : S =
          (Finset.Ico k.1 (m + 1)).attachFin (fun x hx ↦ (Finset.mem_Ico.mp hx).2) := by
        ext ℓ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_Ico]
        exact ⟨fun h ↦ ⟨h, ℓ.isLt⟩, fun h ↦ h.1⟩
      rw [himg, Finset.card_attachFin, Nat.card_Ico]
    let tailU : (Fin 2 → Fin (m + 1) → ℝ) → ℝ := fun u ↦
      ∑ ℓ : Fin (m + 1), if k.1 ≤ ℓ.1 then
        u c ℓ - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ) else 0
    have htailU_eq : ∀ u : Fin 2 → Fin (m + 1) → ℝ,
        ∑ ℓ ∈ S, (u c ℓ - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c =
          tailU u * drift (B u) k c := fun u ↦ by
      rw [← Finset.sum_mul]
      congr 1
      dsimp only [S, tailU]
      rw [Finset.sum_filter]
    have hsum_int :
        ((m + 1 - k.1 : ℕ) : ℝ) *
          (∫ u : Fin 2 → Fin (m + 1) → ℝ,
            (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2) =
        ∫ u : Fin 2 → Fin (m + 1) → ℝ, tailU u * drift (B u) k c ∂μ2 := by
      calc ((m + 1 - k.1 : ℕ) : ℝ) * _
          = ∑ _ℓ ∈ S, ∫ u : Fin 2 → Fin (m + 1) → ℝ,
              (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ = ∑ ℓ ∈ S, ∫ u : Fin 2 → Fin (m + 1) → ℝ,
              (u c ℓ - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2 :=
            Finset.sum_congr rfl hswap_eq
        _ = ∫ u : Fin 2 → Fin (m + 1) → ℝ, ∑ ℓ ∈ S,
              (u c ℓ - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2 :=
            (integral_finsetSum S fun ℓ _ ↦ hInt_tail c k ℓ).symm
        _ = ∫ u : Fin 2 → Fin (m + 1) → ℝ, tailU u * drift (B u) k c ∂μ2 :=
            integral_congr_ae (ae_of_all _ htailU_eq)
    have htailU_int : Integrable (fun u ↦ |tailU u|) μ2 := by
      have hm_eval : ∀ l : Fin (m + 1),
          Measurable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦ u c l) :=
        fun l ↦ (measurable_pi_apply l).comp (measurable_pi_apply c)
      have hmeas_sum : Measurable tailU := Finset.measurable_sum _ fun (ℓ : Fin (m + 1)) _ ↦ by
        by_cases hℓ : k.1 ≤ ℓ.1
        · simp only [hℓ, ↓reduceIte]
          exact (hm_eval ℓ).sub ((Finset.measurable_sum _ fun l _ ↦ hm_eval l).div_const _)
        · simp only [hℓ, ↓reduceIte]; exact measurable_const
      have hmeas_t : Measurable (fun u ↦ |tailU u|) := continuous_abs.measurable.comp hmeas_sum
      have hdom : Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦
          ∑ ℓ : Fin (m + 1), (|u c ℓ| + (∑ l : Fin (m + 1), |u c l|) / ((m + 1 : ℕ) : ℝ))) μ2 :=
        integrable_finsetSum _ fun ℓ _ ↦ (integrable_eval_gaussianReal m c ℓ).abs.add
          ((integrable_finsetSum _ fun l _ ↦ (integrable_eval_gaussianReal m c l).abs).div_const _)
      refine hdom.mono' hmeas_t.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
      split_ifs
      · refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_div, Nat.abs_cast]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      · rw [abs_zero]; positivity
    have htail_le : ∫ u : Fin 2 → Fin (m + 1) → ℝ, |tailU u| ∂μ2 ≤
        Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) := by
      have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ μ1) c
      let tailW : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
        |∑ j : Fin (m + 1), if k.1 ≤ j.1 then
          w j - (∑ l : Fin (m + 1), w l) / ((m + 1 : ℕ) : ℝ) else 0|
      have hmeasW_sum : Measurable (fun w : Fin (m + 1) → ℝ ↦
          ∑ j : Fin (m + 1), if k.1 ≤ j.1 then
            w j - (∑ l : Fin (m + 1), w l) / ((m + 1 : ℕ) : ℝ) else 0) :=
        Finset.measurable_sum _ fun (j : Fin (m + 1)) _ ↦ by
          by_cases hj : k.1 ≤ j.1
          · simp only [hj, ↓reduceIte]
            exact (measurable_pi_apply j).sub
              ((Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l).div_const _)
          · simp only [hj, ↓reduceIte]; exact measurable_const
      have hmeasW : Measurable tailW := continuous_abs.measurable.comp hmeasW_sum
      have heq_comp : (fun u ↦ |tailU u|) = fun u ↦ tailW (Function.eval c u) := rfl
      rw [heq_comp, ← integral_map hmp.measurable.aemeasurable hmeasW.aestronglyMeasurable,
        hmp.map_eq]
      exact integral_abs_tail_centered_le m k.1
    have hsub_pos : (0 : ℝ) < ((m + 1 - k.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt k.isLt
    have hs_sub : 0 < Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hsub_pos
    have hmul_abs : ((m + 1 - k.1 : ℕ) : ℝ) *
        |∫ u : Fin 2 → Fin (m + 1) → ℝ,
          (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2| ≤
        Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) * M c := by
      calc ((m + 1 - k.1 : ℕ) : ℝ) *
            |∫ u : Fin 2 → Fin (m + 1) → ℝ,
              (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c ∂μ2|
          = |((m + 1 - k.1 : ℕ) : ℝ) *
              ∫ u : Fin 2 → Fin (m + 1) → ℝ,
                (u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) *
                  drift (B u) k c ∂μ2| := by
            rw [abs_mul, abs_of_pos hsub_pos]
        _ = |∫ u : Fin 2 → Fin (m + 1) → ℝ, tailU u * drift (B u) k c ∂μ2| := by rw [hsum_int]
        _ ≤ ∫ u : Fin 2 → Fin (m + 1) → ℝ, |tailU u * drift (B u) k c| ∂μ2 :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u : Fin 2 → Fin (m + 1) → ℝ, |tailU u| * M c ∂μ2 := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (htailU_int.mul_const _) (ae_of_all _ fun u ↦ ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hdrift_bound (B u) k c) (abs_nonneg _)
        _ = (∫ u : Fin 2 → Fin (m + 1) → ℝ, |tailU u| ∂μ2) * M c := integral_mul_const _ _
        _ ≤ Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) * M c :=
            mul_le_mul_of_nonneg_right htail_le (hM_nn c)
    have hdiv_eq : (Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) * M c) / ((m + 1 - k.1 : ℕ) : ℝ) =
        M c / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) := by
      have hsq : Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) ^ 2 = ((m + 1 - k.1 : ℕ) : ℝ) :=
        Real.sq_sqrt hsub_pos.le
      calc (Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) * M c) / ((m + 1 - k.1 : ℕ) : ℝ)
          = (Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) * M c) /
              (Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) ^ 2) := by rw [hsq]
        _ = M c / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ) := by field_simp [hs_sub.ne']
    exact (le_div_iff₀' hsub_pos).mpr hmul_abs |>.trans_eq hdiv_eq
  have hint_G_lb : -((M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2 ≤
      ∫ u : Fin 2 → Fin (m + 1) → ℝ, G u ∂μ2 := by
    let t1 : (Fin 2 → Fin (m + 1) → ℝ) → ℝ := fun u ↦
      (1 / σ ^ 2) * ∑ k : Fin (m + 1), ∑ c : Fin 2,
        (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c
    let t2 : (Fin 2 → Fin (m + 1) → ℝ) → ℝ := fun u ↦
      (dt / (2 * σ ^ 2)) * ∑ k : Fin (m + 1), ∑ c : Fin 2, (drift (B u) k c) ^ 2
    have hterm_int : ∀ (k : Fin (m + 1)) (c : Fin 2),
        Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦
          (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c) μ2 := fun k c ↦ by
      have heq : (fun u ↦ (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c) =
          fun u ↦ ((y₀ c - x₀ c) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c +
            (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
              ((u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c) := by
        ext u; rw [hB_diff u k c]; ring
      rw [heq]
      exact ((hInt_drift k c).const_mul _).add ((hInt_tail c k k).const_mul _)
    have ht1_int : Integrable t1 μ2 :=
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun c _ ↦
        hterm_int k c).const_mul _
    have ht2_meas : Measurable t2 :=
      measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun c _ ↦ ((hdrift_cont k c).measurable.comp hB_meas).pow_const 2)
    have ht2_int : Integrable t2 μ2 :=
      Integrable.of_bound ht2_meas.aestronglyMeasurable ((M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2))
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (hterm2_bound u).1]
          exact (hterm2_bound u).2)
    have hG_split : ∫ u, G u ∂μ2 = ∫ u, t1 u ∂μ2 - ∫ u, t2 u ∂μ2 := by
      change ∫ u, (t1 u - t2 u) ∂μ2 = _
      exact integral_sub ht1_int ht2_int
    have ht2_le : ∫ u, t2 u ∂μ2 ≤ (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2) := by
      calc ∫ u, t2 u ∂μ2
          ≤ ∫ _ : Fin 2 → Fin (m + 1) → ℝ, ((M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2)) ∂μ2 :=
            integral_mono ht2_int (integrable_const _) fun u ↦ (hterm2_bound u).2
        _ = (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2) := by
            rw [integral_const, probReal_univ, one_smul]
    have hper_kc : ∀ (k : Fin (m + 1)) (c : Fin 2),
        |∫ u, (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c ∂μ2| ≤
          M c / ((m + 1 : ℕ) : ℝ) +
            (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (M c / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ)) := by
      intro k c
      have heq : (fun u ↦ (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c) =
          fun u ↦ ((y₀ c - x₀ c) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c +
            (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
              ((u c k - (∑ l : Fin (m + 1), u c l) / ((m + 1 : ℕ) : ℝ)) * drift (B u) k c) := by
        ext u; rw [hB_diff u k c]; ring
      rw [heq, integral_add ((hInt_drift k c).const_mul _) ((hInt_tail c k k).const_mul _),
        integral_const_mul, integral_const_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, Nat.abs_cast]
        have hd_int : |∫ u, drift (B u) k c ∂μ2| ≤ M c := by
          calc |∫ u, drift (B u) k c ∂μ2|
              ≤ ∫ u, |drift (B u) k c| ∂μ2 := abs_integral_le_integral_abs
            _ ≤ ∫ _ : Fin 2 → Fin (m + 1) → ℝ, M c ∂μ2 :=
                integral_mono (hInt_drift k c).abs (integrable_const _) fun u ↦
                  hdrift_bound (B u) k c
            _ = M c := by rw [integral_const, probReal_univ, one_smul]
        calc (|y₀ c - x₀ c| / ((m + 1 : ℕ) : ℝ)) * |∫ u, drift (B u) k c ∂μ2|
            ≤ (1 / ((m + 1 : ℕ) : ℝ)) * M c :=
              mul_le_mul (div_le_div_of_nonneg_right (hdiff_le c) (by positivity)) hd_int
                (abs_nonneg _) (by positivity)
          _ = M c / ((m + 1 : ℕ) : ℝ) := by ring
      · rw [abs_mul, abs_div, abs_of_pos hs_pos]
        exact mul_le_mul_of_nonneg_left (hfluct_bound c k) (by positivity)
    have ht1_abs : |∫ u, t1 u ∂μ2| ≤ ((M 0 + M 1) * (1 + 2 * |σ|)) / σ ^ 2 := by
      have ht1_eq : ∫ u, t1 u ∂μ2 =
          (1 / σ ^ 2) * ∑ k : Fin (m + 1), ∑ c : Fin 2,
            ∫ u, (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c ∂μ2 := by
        dsimp only [t1]
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
          integrable_finsetSum _ fun c _ ↦ hterm_int k c]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact integral_finsetSum _ fun c _ ↦ hterm_int k c
      rw [ht1_eq, abs_mul, abs_of_pos (one_div_pos.mpr hσ2)]
      have hsum_le :
          |∑ k : Fin (m + 1), ∑ c : Fin 2,
            ∫ u, (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c ∂μ2| ≤
          (M 0 + M 1) * (1 + 2 * |σ|) := by
        calc |∑ k : Fin (m + 1), ∑ c : Fin 2,
              ∫ u, (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c ∂μ2|
            ≤ ∑ k : Fin (m + 1), ∑ c : Fin 2,
                |∫ u, (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c ∂μ2| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
                Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ k : Fin (m + 1), ∑ c : Fin 2, (M c / ((m + 1 : ℕ) : ℝ) +
                (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                  (M c / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun c _ ↦ hper_kc k c
          _ = (M 0 + M 1) + (M 0 + M 1) * |σ| *
                ((∑ k : Fin (m + 1), (1 : ℝ) / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ)) /
                  Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
              have hsep : ∀ k : Fin (m + 1),
                  (M 0 / ((m + 1 : ℕ) : ℝ) + (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                      (M 0 / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ))) +
                    (M 1 / ((m + 1 : ℕ) : ℝ) + (|σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                      (M 1 / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ))) =
                  ((M 0 + M 1) / ((m + 1 : ℕ) : ℝ)) +
                    ((M 0 + M 1) * |σ| / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                      ((1 : ℝ) / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ)) := fun k ↦ by ring
              simp_rw [Fin.sum_univ_two, hsep, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
              field_simp [hN0, hs_pos.ne']
          _ ≤ (M 0 + M 1) + (M 0 + M 1) * |σ| * 2 := by
              have hdiv_le : (∑ k : Fin (m + 1), (1 : ℝ) / Real.sqrt ((m + 1 - k.1 : ℕ) : ℝ)) /
                  Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 :=
                (div_le_iff₀ hs_pos).mpr (by simpa only [mul_comm 2] using sum_inv_sqrt_sub_le m)
              have h01_nn : 0 ≤ M 0 + M 1 := add_nonneg (hM_nn 0) (hM_nn 1)
              exact add_le_add_right (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) _
          _ = (M 0 + M 1) * (1 + 2 * |σ|) := by ring
      calc (1 / σ ^ 2) * |∑ k : Fin (m + 1), ∑ c : Fin 2,
            ∫ u, (path (B u) (k.1 + 1) c - path (B u) k.1 c) * drift (B u) k c ∂μ2|
          ≤ (1 / σ ^ 2) * ((M 0 + M 1) * (1 + 2 * |σ|)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((M 0 + M 1) * (1 + 2 * |σ|)) / σ ^ 2 := by ring
    have ht1_lb : -((M 0 + M 1) * (1 + 2 * |σ|)) / σ ^ 2 ≤ ∫ u, t1 u ∂μ2 := by
      have h := (abs_le.mp ht1_abs).1
      linarith [show -((M 0 + M 1) * (1 + 2 * |σ|) / σ ^ 2) =
        -((M 0 + M 1) * (1 + 2 * |σ|)) / σ ^ 2 by ring]
    rw [hG_split]
    linarith [ht1_lb, ht2_le,
      show -((M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2 =
        -((M 0 + M 1) * (1 + 2 * |σ|)) / σ ^ 2 - (M 0 ^ 2 + M 1 ^ 2) / (2 * σ ^ 2) by ring]
  have hjensen : Real.exp (∫ u : Fin 2 → Fin (m + 1) → ℝ, G u ∂μ2) ≤
      ∫ u : Fin 2 → Fin (m + 1) → ℝ, Real.exp (G u) ∂μ2 :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hG_int hexp_int
  have hpref_ge : (2 * π * σ ^ 2)⁻¹ * Real.exp (-1 / σ ^ 2) ≤
      gaussianPDFReal 0 vtot (y₀ 0 - x₀ 0) * gaussianPDFReal 0 vtot (y₀ 1 - x₀ 1) := by
    have hsq_le : (y₀ 0 - x₀ 0) ^ 2 + (y₀ 1 - x₀ 1) ^ 2 ≤ 2 := by
      have h0 : (y₀ 0 - x₀ 0) ^ 2 ≤ 1 := by
        simpa [sq_abs] using sq_le_sq' (abs_le.mp (hdiff_le 0)).1 (abs_le.mp (hdiff_le 0)).2
      have h1 : (y₀ 1 - x₀ 1) ^ 2 ≤ 1 := by
        simpa [sq_abs] using sq_le_sq' (abs_le.mp (hdiff_le 1)).1 (abs_le.mp (hdiff_le 1)).2
      linarith
    have hexp_ge : Real.exp (-1 / σ ^ 2) ≤
        Real.exp (-(y₀ 0 - x₀ 0) ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-(y₀ 1 - x₀ 1) ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hadd : -(y₀ 0 - x₀ 0) ^ 2 / (2 * σ ^ 2) + -(y₀ 1 - x₀ 1) ^ 2 / (2 * σ ^ 2) =
          -((y₀ 0 - x₀ 0) ^ 2 + (y₀ 1 - x₀ 1) ^ 2) / (2 * σ ^ 2) := by ring
      rw [hadd]
      calc -1 / σ ^ 2 = -(2 : ℝ) / (2 * σ ^ 2) := by ring
        _ ≤ -((y₀ 0 - x₀ 0) ^ 2 + (y₀ 1 - x₀ 1) ^ 2) / (2 * σ ^ 2) := by
            gcongr
    have hsqrt_sq : (Real.sqrt (2 * π * σ ^ 2))⁻¹ * (Real.sqrt (2 * π * σ ^ 2))⁻¹ =
        (2 * π * σ ^ 2)⁻¹ := by
      rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
    have hvtot : (vtot : ℝ) = σ ^ 2 := rfl
    simp only [gaussianPDFReal, sub_zero, hvtot]
    calc (2 * π * σ ^ 2)⁻¹ * Real.exp (-1 / σ ^ 2)
        = ((Real.sqrt (2 * π * σ ^ 2))⁻¹ * (Real.sqrt (2 * π * σ ^ 2))⁻¹) *
            Real.exp (-1 / σ ^ 2) := by rw [hsqrt_sq]
      _ ≤ ((Real.sqrt (2 * π * σ ^ 2))⁻¹ * (Real.sqrt (2 * π * σ ^ 2))⁻¹) *
            (Real.exp (-(y₀ 0 - x₀ 0) ^ 2 / (2 * σ ^ 2)) *
              Real.exp (-(y₀ 1 - x₀ 1) ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = (Real.sqrt (2 * π * σ ^ 2))⁻¹ * Real.exp (-(y₀ 0 - x₀ 0) ^ 2 / (2 * σ ^ 2)) *
            ((Real.sqrt (2 * π * σ ^ 2))⁻¹ * Real.exp (-(y₀ 1 - x₀ 1) ^ 2 / (2 * σ ^ 2))) := by
          ring
  have hreal_lb :
      (2 * π * σ ^ 2)⁻¹ * Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) +
          (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2) ≤
        (gaussianPDFReal 0 vtot (y₀ 0 - x₀ 0) * gaussianPDFReal 0 vtot (y₀ 1 - x₀ 1)) *
          ∫ u : Fin 2 → Fin (m + 1) → ℝ, Real.exp (G u) ∂μ2 := by
    have hexp_split :
        Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2) =
        Real.exp (-1 / σ ^ 2) *
          Real.exp (-((M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hj_ge : Real.exp (-((M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2) ≤
        ∫ u : Fin 2 → Fin (m + 1) → ℝ, Real.exp (G u) ∂μ2 :=
      (Real.exp_le_exp.mpr hint_G_lb).trans hjensen
    calc (2 * π * σ ^ 2)⁻¹ * Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) +
            (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2)
        = ((2 * π * σ ^ 2)⁻¹ * Real.exp (-1 / σ ^ 2)) *
            Real.exp (-((M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2) := by
          rw [hexp_split]; ring
      _ ≤ (gaussianPDFReal 0 vtot (y₀ 0 - x₀ 0) * gaussianPDFReal 0 vtot (y₀ 1 - x₀ 1)) *
            ∫ u : Fin 2 → Fin (m + 1) → ℝ, Real.exp (G u) ∂μ2 :=
          mul_le_mul hpref_ge hj_ge (Real.exp_pos _).le
            (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
  have henn_eq : ENNReal.ofReal
      ((gaussianPDFReal 0 vtot (y₀ 0 - x₀ 0) * gaussianPDFReal 0 vtot (y₀ 1 - x₀ 1)) *
        ∫ u : Fin 2 → Fin (m + 1) → ℝ, Real.exp (G u) ∂μ2) ≤
      ENNReal.ofReal (periodKernelDensity2D v σ (m + 1) (τ₀ : UnitAddCircle)
        (fun c ↦ (x₀ c : UnitAddCircle)) (fun c ↦ (y₀ c : UnitAddCircle))) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
          (gaussianPDFReal_nonneg _ _ _)),
      ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← hlhs_bridge]
    exact hge_lift
  exact (ENNReal.ofReal_le_ofReal_iff (periodKernelDensity2D_nonneg _ _ _ _ _ _)).mp
    ((ENNReal.ofReal_le_ofReal hreal_lb).trans henn_eq)

/-- **Uniform-in-`N` Doeblin minorization** for `periodKernel2D v σ N τ`: the minorization
constant `δ` depends only on `σ` and the sup-norm bounds `M 0, M 1` of `v`, not on `N` or `τ`.
-/
theorem periodKernel2D_isDoeblinMinorized_uniform (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {M : Fin 2 → ℝ} (hM_nn : ∀ c, 0 ≤ M c) (hM : ∀ c p, |v.val c p| ≤ M c)
    {N : ℕ} (hN : 0 < N) (τ : UnitAddCircle) :
    let δ : ℝ := (2 * π * σ ^ 2)⁻¹ *
      Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2)
    0 < δ ∧ δ < 1 ∧
      IsDoeblinMinorized (periodKernel2D v σ N τ) δ (volume : Measure (UnitAddTorus (Fin 2))) := by
  dsimp only
  set δ : ℝ := (2 * π * σ ^ 2)⁻¹ *
    Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    have hle_exp : -(1 + (M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2 ≤
        -1 / σ ^ 2 := by
      have h01 : 0 ≤ (M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2 := by
        have h0 : 0 ≤ M 0 := hM_nn 0
        have h1 : 0 ≤ M 1 := hM_nn 1
        positivity
      rw [div_le_div_iff_of_pos_right hσ2]
      linarith
    have hle1 : δ ≤ (2 * π * σ ^ 2)⁻¹ * Real.exp (-1 / σ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_exp) (by positivity)
    exact hle1.trans_lt (periodKernelDensity2D_lower_lt_one hσ2)
  refine ⟨hδ_pos, hδ_lt, ?_⟩
  set r : ℝ := Metric.diam (Set.univ : Set (UnitAddTorus (Fin 2))) + 1
  have hU₀ : Metric.ball (0 : UnitAddTorus (Fin 2)) r = Set.univ := by
    ext y
    simp only [Metric.mem_ball, mem_univ, iff_true]
    exact lt_of_le_of_lt
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ 0))
      (lt_add_one _)
  have hμ_real : (volume : Measure (UnitAddTorus (Fin 2))).real
      (Metric.ball (0 : UnitAddTorus (Fin 2)) r) = 1 := by
    rw [hU₀, Measure.real, measure_univ, ENNReal.toReal_one]
  have hp_meas : ∀ x, Measurable (periodKernelDensity2D v σ N τ x) := fun x ↦
    ((continuous_periodKernelDensity2D v σ hN).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
  have hP_dens : ∀ x (E : Set (UnitAddTorus (Fin 2))), MeasurableSet E →
      periodKernel2D v σ N τ x E =
        ∫⁻ y in E, ENNReal.ofReal (periodKernelDensity2D v σ N τ x y) ∂volume := fun x E hE ↦ by
    rw [periodKernel2D_eq_withDensity v hσ hN τ x, withDensity_apply _ hE]
  have hmin := doeblinMinorized_of_density_ball hp_meas hP_dens
    (by rw [hμ_real]; exact zero_lt_one) hδ_pos
    (fun x y _ ↦ periodKernelDensity2D_ge_uniform v hσ hM_nn hM hN τ x y)
  simpa only [hU₀, measure_univ, inv_one, one_smul, Measure.restrict_univ,
    Measure.real, ENNReal.toReal_one, mul_one] using hmin

/-- **Uniform-in-`N` Theorem 4.3(a) (`thm:main-per`)**: geometric convergence of `(I_{1/N}^N)^n`
with rate `ρ` and prefactor `C` completely independent of `(N, τ, φ)`. -/
theorem theorem_4_1_a_uniform (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {M : Fin 2 → ℝ} (hM_nn : ∀ c, 0 ≤ M c) (hM : ∀ c p, |v.val c p| ≤ M c) :
    let δ : ℝ := (2 * π * σ ^ 2)⁻¹ *
      Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2)
    let ρ : ℝ := Real.log (1 / (1 - δ))
    let C : ℝ := 2 / (1 - δ)
    0 < ρ ∧ 0 < C ∧
    ∀ {N : ℕ}, 0 < N → ∀ (φ : SpaceTimeTorus 2 → ℝ) {B : ℝ}, 0 ≤ B → StronglyMeasurable φ →
      (∀ p, |φ p| ≤ B) → ∀ (n : ℕ) (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)),
        |(flowOp2D v σ (1 / (N : ℝ)))^[N * n] φ (τ, x) - ∫ y, φ (τ, y) ∂volume| ≤
          C * B * Real.exp (-ρ * n) := by
  dsimp only
  set δ : ℝ := (2 * π * σ ^ 2)⁻¹ *
    Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ))
  set C : ℝ := 2 / (1 - δ)
  obtain ⟨hδ_pos, hδ_lt, _⟩ :=
    periodKernel2D_isDoeblinMinorized_uniform v hσ hM_nn hM Nat.one_pos 0
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hρ_pos : 0 < ρ := Real.log_pos (one_lt_one_div h1δ_pos (by linarith))
  have hC_pos : 0 < C := div_pos zero_lt_two h1δ_pos
  refine ⟨hρ_pos, hC_pos, fun {N} hN φ {B} hB hφm hφb n τ x ↦ ?_⟩
  have hdoeb := (periodKernel2D_isDoeblinMinorized_uniform v hσ hM_nn hM hN τ).2.2
  have hslice_m : Measurable (fun y : UnitAddTorus (Fin 2) ↦ φ (τ, y)) :=
    hφm.measurable.comp (measurable_const.prodMk measurable_id)
  have hpow : ((periodKernel2D v σ N τ ^ n :
      Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))) x) =
      (periodKernel2D v σ N τ ^ n) ∘ₘ Measure.dirac x :=
    (Measure.dirac_bind (periodKernel2D v σ N τ ^ n).measurable x).symm
  have htv : tvDist ((periodKernel2D v σ N τ ^ n) x) volume ≤ 2 * (1 - δ) ^ n := by
    have h1 := hdoeb.tvDist_pow_comp_invariant_le (μ := Measure.dirac x)
      (periodKernel2D_invariant_volume v σ N τ) n
    rw [← hpow] at h1
    have htv2 : tvDist (Measure.dirac x) volume ≤ 2 :=
      tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
    exact h1.trans ((mul_le_mul_of_nonneg_left htv2 (pow_nonneg h1δ_pos.le n)).trans_eq
      (mul_comm _ 2))
  have hexp_eq : Real.exp (-ρ * n) = (1 - δ) ^ n := by
    have hlog : -ρ = Real.log (1 - δ) := by simp only [ρ, one_div, Real.log_inv, neg_neg]
    rw [show -ρ * n = (n : ℝ) * (-ρ) by ring, Real.exp_nat_mul, hlog, Real.exp_log h1δ_pos]
  rw [flowOp2D_pow_N_iterate_eq_periodOp2D v σ hN hφm hφb n τ x,
    periodOp2D_iterate_eq_pow v σ N τ hslice_m (fun y ↦ hφb (τ, y)) n x]
  calc |∫ y, φ (τ, y) ∂((periodKernel2D v σ N τ ^ n) x) - ∫ y, φ (τ, y) ∂volume|
      ≤ B * tvDist ((periodKernel2D v σ N τ ^ n) x) volume :=
        abs_integral_sub_le_mul_tvDist hB hslice_m (fun y ↦ hφb (τ, y))
    _ ≤ B * (2 * (1 - δ) ^ n) := mul_le_mul_of_nonneg_left htv hB
    _ = 2 * B * Real.exp (-ρ * n) := by rw [hexp_eq]; ring
    _ ≤ C * B * Real.exp (-ρ * n) := by
        have h2C : 2 ≤ C := by rw [le_div_iff₀ h1δ_pos]; nlinarith
        gcongr

/-- **Uniform-in-`N` multi-step exponential mixing**: intermediate-step decay for
`multiStepKernel2D` with `N`-independent constants `(C, ρ)` at time step `Δt = 1 / N`. -/
theorem multiStepKernel2D_mixing_uniform (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {M : Fin 2 → ℝ} (hM_nn : ∀ c, 0 ≤ M c) (hM : ∀ c p, |v.val c p| ≤ M c) :
    let δ : ℝ := (2 * π * σ ^ 2)⁻¹ *
      Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2)
    let ρ : ℝ := Real.log (1 / (1 - δ))
    let C : ℝ := 2 / (1 - δ)
    0 < ρ ∧ 0 < C ∧
    ∀ {N : ℕ}, 0 < N → ∀ {ψ : UnitAddTorus (Fin 2) → ℝ} {B : ℝ}, 0 ≤ B → Measurable ψ →
      (∀ y, |ψ y| ≤ B) → (∫ y, ψ y ∂volume = 0) →
      ∀ (τ : UnitAddCircle) (k : ℕ) (x : UnitAddTorus (Fin 2)),
        |∫ y, ψ y ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)| ≤
          C * B * Real.exp (-(ρ / (N : ℝ)) * k) := by
  dsimp only
  set δ : ℝ := (2 * π * σ ^ 2)⁻¹ *
    Real.exp (-(1 + (M 0 + M 1) * (1 + 2 * |σ|) + (M 0 ^ 2 + M 1 ^ 2) / 2) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ))
  set C : ℝ := 2 / (1 - δ)
  obtain ⟨hδ_pos, hδ_lt, _⟩ :=
    periodKernel2D_isDoeblinMinorized_uniform v hσ hM_nn hM Nat.one_pos 0
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have h1δ_le : 1 - δ ≤ 1 := sub_le_self 1 hδ_pos.le
  have hρ_pos : 0 < ρ := Real.log_pos (one_lt_one_div h1δ_pos (by linarith))
  have hC_pos : 0 < C := div_pos zero_lt_two h1δ_pos
  refine ⟨hρ_pos, hC_pos, fun {N} hN {ψ} {B} hB hψm hψb hmean τ k x ↦ ?_⟩
  set τr : UnitAddCircle := τ + (((k % N : ℕ) : ℝ) * (1 / (N : ℝ)) : UnitAddCircle)
  have hdoeb := (periodKernel2D_isDoeblinMinorized_uniform v hσ hM_nn hM hN τr).2.2
  set μr : Measure (UnitAddTorus (Fin 2)) := multiStepKernel2D v σ (1 / (N : ℝ)) τ (k % N) x
  have htv : tvDist ((periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr) volume ≤ 2 * (1 - δ) ^ (k / N) := by
    have h1 := hdoeb.tvDist_pow_comp_invariant_le (μ := μr)
      (periodKernel2D_invariant_volume v σ N τr) (k / N)
    have htv_le : tvDist μr volume ≤ 2 :=
      tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
    exact h1.trans ((mul_le_mul_of_nonneg_left htv_le
      (pow_nonneg h1δ_pos.le (k / N))).trans_eq (mul_comm _ 2))
  have hcomp_eq : multiStepKernel2D v σ (1 / (N : ℝ)) τ k x =
      (periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr := by
    rw [multiStepKernel2D_mod_add_div v σ hN τ k, Kernel.comp_apply, Measure.bind]
  have hmain : |∫ y, ψ y ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)| ≤
      2 * B * (1 - δ) ^ (k / N) := by
    rw [hcomp_eq, ← sub_zero (∫ y, ψ y ∂((periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr)), ← hmean]
    calc |∫ y, ψ y ∂((periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr) - ∫ y, ψ y ∂volume|
        ≤ B * tvDist ((periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr) volume :=
          abs_integral_sub_le_mul_tvDist hB hψm hψb
      _ ≤ B * (2 * (1 - δ) ^ (k / N)) := mul_le_mul_of_nonneg_left htv hB
      _ = 2 * B * (1 - δ) ^ (k / N) := by ring
  have hexp_bound : (1 - δ) ^ (k / N) ≤ (1 - δ)⁻¹ * Real.exp (-(ρ / (N : ℝ)) * k) := by
    have hdiv_le : ((k : ℝ) / (N : ℝ)) - 1 ≤ ((k / N : ℕ) : ℝ) := by
      have hk_eq : k = (k / N) * N + k % N := by
        rw [add_comm, Nat.mul_comm, Nat.mod_add_div]
      have hrem : (k % N : ℕ) < N := Nat.mod_lt k hN
      have hk_real : (k : ℝ) = ((k / N : ℕ) : ℝ) * (N : ℝ) + ((k % N : ℕ) : ℝ) := by
        exact_mod_cast hk_eq
      have h2 : ((k % N : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hrem
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [sub_le_iff_le_add, div_le_iff₀ hNpos]
      nlinarith
    have hlog_neg : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h1δ_pos.le h1δ_le
    have hexp_mul : Real.exp (((k / N : ℕ) : ℝ) * Real.log (1 - δ)) = (1 - δ) ^ (k / N) := by
      rw [Real.exp_nat_mul, Real.exp_log h1δ_pos]
    have hlin_le : ((k : ℝ) / (N : ℝ) - 1) * Real.log (1 - δ) ≥
        ((k / N : ℕ) : ℝ) * Real.log (1 - δ) :=
      mul_le_mul_of_nonpos_right hdiv_le hlog_neg
    have hlog_eq : -(ρ / (N : ℝ)) * (k : ℝ) - Real.log (1 - δ) =
        ((k : ℝ) / (N : ℝ) - 1) * Real.log (1 - δ) := by
      have hρ_eq : ρ = -Real.log (1 - δ) := by simp only [ρ, one_div, Real.log_inv]
      rw [hρ_eq]
      ring
    have hexp_le :
        (1 - δ) ^ (k / N) ≤ Real.exp (-(ρ / (N : ℝ)) * (k : ℝ) - Real.log (1 - δ)) := by
      rw [← hexp_mul, hlog_eq]
      exact Real.exp_le_exp.mpr hlin_le
    rw [Real.exp_sub, Real.exp_log h1δ_pos, div_eq_mul_inv, mul_comm] at hexp_le
    exact hexp_le
  refine hmain.trans ?_
  calc 2 * B * (1 - δ) ^ (k / N)
      ≤ 2 * B * ((1 - δ)⁻¹ * Real.exp (-(ρ / (N : ℝ)) * k)) :=
        mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = C * B * Real.exp (-(ρ / (N : ℝ)) * k) := by simp only [C, div_eq_mul_inv]; ring

end UniformDoeblinBound

end Papers.arxiv_2106_00953

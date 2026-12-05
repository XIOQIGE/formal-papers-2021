module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.DiscreteSwitching
public import Papers.arxiv_2107_06330.ContinuousIBP
public import Papers.arxiv_2107_06330.IbpMoments
public import Papers.arxiv_2107_06330.ShiftFiltration
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.ParabolicSPDE.WalshCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Gaussian Laws, Characteristic-Function Identification, and Probability Bounds

Exact Gaussian distributional laws on `MultiWienerSpace` and `ReLDSpace d` for discrete linear
combinations of Brownian increments and for the discounted integration-by-parts primitive
`ibpPrim`, together with explicit interval lower bounds for `gaussianReal`, `expMeasure`, and the
no-residual-flip event (`discResRatio`).

## Main declarations

* `Papers.«arxiv-2107.06330».measurable_linearComb_multiWienerCoord`,
  `Papers.«arxiv-2107.06330».hasLaw_linearComb_multiWienerCoord`: exact measurability and Gaussian
  law of discrete linear combinations of Brownian increments.
* `Papers.«arxiv-2107.06330».hasLaw_ibpPrimW_sub_gaussianReal`,
  `Papers.«arxiv-2107.06330».hasLaw_exp_neg_ibpPrimW_sub_gaussianReal`,
  `Papers.«arxiv-2107.06330».hasLaw_exp_neg_ibpPrim_sub_gaussianReal`: exact centered Gaussian
  law of `ibpPrim` increments via Riemann-sum characteristic-function convergence.
* `Papers.«arxiv-2107.06330».gaussianReal_Icc_ge`,
  `Papers.«arxiv-2107.06330».expMeasure_Ioc_ge`,
  `Papers.«arxiv-2107.06330».discResRatio_one_le_sq`: elementary probability lower/upper bounds
  used in the $\Omega(\sqrt{\eta})$ state-disagreement estimate.

## Source correspondence

* `main26.tex`:
  Subsection 4.1 (`\label{strong_form}`, `\label{full_discretization}`, lines 337–390).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped Complex ENNReal NNReal Topology

/-! ### 1. Gaussian Laws of Discrete Brownian Increment Sums -/

section LinearCombGaussian

/-- A finite linear combination `∑ m ∈ range n, c m * (W_j(u(m+1)) - W_j(u m))` over a
nondecreasing time grid `u` is `multiWienerFiltration κ (u n)`-measurable. -/
theorem measurable_linearComb_multiWienerCoord {κ : Type*} (j : κ) {u : ℕ → ℝ≥0}
    (hu : Monotone u) (c : ℕ → ℝ) (n : ℕ) :
    Measurable[multiWienerFiltration κ (u n)]
      (fun ω₁ : MultiWienerSpace κ ↦
        ∑ m ∈ Finset.range n,
          c m * (multiWienerCoord j (u (m + 1)) ω₁ - multiWienerCoord j (u m) ω₁)) := by
  let _ : MeasurableSpace (MultiWienerSpace κ) := multiWienerFiltration κ (u n)
  refine Finset.measurable_fun_sum (Finset.range n) fun m hm ↦ ?_
  have hm_lt : m < n := Finset.mem_range.mp hm
  have h1 : Measurable[multiWienerFiltration κ (u n)] (multiWienerCoord j (u (m + 1))) :=
    (adapted_multiWienerCoord j (u (m + 1))).mono
      ((multiWienerFiltration κ).mono (hu hm_lt)) le_rfl
  have h0 : Measurable[multiWienerFiltration κ (u n)] (multiWienerCoord j (u m)) :=
    (adapted_multiWienerCoord j (u m)).mono
      ((multiWienerFiltration κ).mono (hu (Nat.le_of_lt hm_lt))) le_rfl
  exact measurable_const.mul (h1.sub h0)

/-- Exact centered Gaussian law of a finite linear combination of Brownian increments along a
nondecreasing grid `u`. -/
theorem hasLaw_linearComb_multiWienerCoord {κ : Type*} [Fintype κ] (j : κ) {u : ℕ → ℝ≥0}
    (hu : Monotone u) (c : ℕ → ℝ) (n : ℕ) :
    HasLaw
      (fun ω₁ : MultiWienerSpace κ ↦
        ∑ m ∈ Finset.range n,
          c m * (multiWienerCoord j (u (m + 1)) ω₁ - multiWienerCoord j (u m) ω₁))
      (gaussianReal 0
        (∑ m ∈ Finset.range n, (c m ^ 2 * ((u (m + 1) : ℝ) - (u m : ℝ))).toNNReal))
      (multiWienerMeasure κ) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  | succ n ih =>
    let S : MultiWienerSpace κ → ℝ := fun ω₁ ↦
      ∑ m ∈ Finset.range n,
        c m * (multiWienerCoord j (u (m + 1)) ω₁ - multiWienerCoord j (u m) ω₁)
    let ΔW : MultiWienerSpace κ → ℝ := fun ω₁ ↦
      multiWienerCoord j (u (n + 1)) ω₁ - multiWienerCoord j (u n) ω₁
    let Z : MultiWienerSpace κ → ℝ := fun ω₁ ↦ c n * ΔW ω₁
    have hSn_m : Measurable[multiWienerFiltration κ (u n)] S :=
      measurable_linearComb_multiWienerCoord j hu c n
    have hΔ_law : HasLaw ΔW (gaussianReal 0 (u (n + 1) - u n)) (multiWienerMeasure κ) :=
      hasLaw_sub_multiWienerCoord j (hu (Nat.le_succ n))
    have hZ_law : HasLaw Z
        (gaussianReal 0 ((c n ^ 2 * ((u (n + 1) : ℝ) - (u n : ℝ))).toNNReal))
        (multiWienerMeasure κ) := by
      have hmul := gaussianReal_const_mul hΔ_law (c n)
      rw [mul_zero] at hmul
      have hv : NNReal.mk (c n ^ 2) (sq_nonneg (c n)) * (u (n + 1) - u n) =
          (c n ^ 2 * ((u (n + 1) : ℝ) - (u n : ℝ))).toNNReal := by
        apply NNReal.coe_injective
        rw [NNReal.coe_mul, NNReal.coe_sub (hu (Nat.le_succ n)), Real.coe_toNNReal _
          (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hu (Nat.le_succ n)))))]
        rfl
      rwa [hv] at hmul
    have hind_all := indep_iSup_comap_sub_multiWienerFiltration (κ := κ) (hu (Nat.le_succ n))
    have hind_Δ : Indep (MeasurableSpace.comap ΔW inferInstance)
        (multiWienerFiltration κ (u n)) (multiWienerMeasure κ) :=
      indep_of_indep_of_le_left hind_all (le_iSup (fun k : κ ↦ MeasurableSpace.comap
        (multiWienerCoord k (u (n + 1)) - multiWienerCoord k (u n)) inferInstance) j)
    have hZ_le : MeasurableSpace.comap Z inferInstance ≤ MeasurableSpace.comap ΔW inferInstance :=
      ((measurable_const.mul (comap_measurable ΔW)).mono le_rfl le_rfl).comap_le
    have hS_le : MeasurableSpace.comap S inferInstance ≤ multiWienerFiltration κ (u n) :=
      hSn_m.comap_le
    have hind_SZ : IndepFun S Z (multiWienerMeasure κ) := by
      rw [IndepFun_iff_Indep]
      exact (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_Δ hS_le) hZ_le).symm
    have hsum_eq : (fun ω₁ : MultiWienerSpace κ ↦
        ∑ m ∈ Finset.range (n + 1),
          c m * (multiWienerCoord j (u (m + 1)) ω₁ - multiWienerCoord j (u m) ω₁)) = S + Z := by
      ext ω₁; simp only [Pi.add_apply, S, Z, ΔW, Finset.sum_range_succ]
    rw [hsum_eq, Finset.sum_range_succ, ← zero_add (0 : ℝ)]
    exact ih.add_gaussianReal_of_indepFun hZ_law hind_SZ

end LinearCombGaussian

/-! ### 2. Gaussian Law of Discounted `ibpPrim` Increments -/

section IbpPrimGaussian

private lemma sum_Ico_sub_eq {f : ℕ → ℝ} {m N : ℕ} (hm : m ≤ N) :
    ∑ k ∈ Finset.Ico m N, (f (k + 1) - f k) = f N - f m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m r),
      ih (Nat.le_add_right m r)]
    ring

private lemma exp_sub_exp_bounds {x y : ℝ} (_ : x ≤ y) :
    (y - x) * Real.exp x ≤ Real.exp y - Real.exp x ∧
      Real.exp y - Real.exp x ≤ (y - x) * Real.exp y := by
  have h1 : (y - x) + 1 ≤ Real.exp (y - x) := Real.add_one_le_exp (y - x)
  have h2 : -(y - x) + 1 ≤ Real.exp (-(y - x)) := Real.add_one_le_exp (-(y - x))
  constructor
  · have hm : (y - x) * Real.exp x ≤ (Real.exp (y - x) - 1) * Real.exp x :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos x).le
    calc (y - x) * Real.exp x ≤ (Real.exp (y - x) - 1) * Real.exp x := hm
      _ = Real.exp y - Real.exp x := by rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel]
  · have hm : (1 - Real.exp (-(y - x))) * Real.exp y ≤ (y - x) * Real.exp y :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos y).le
    calc Real.exp y - Real.exp x = (1 - Real.exp (-(y - x))) * Real.exp y := by
          rw [sub_mul, one_mul, ← Real.exp_add, show -(y - x) + y = x by ring]
      _ ≤ (y - x) * Real.exp y := hm

/-- Exact centered Gaussian law of `ibpPrimW j t - ibpPrimW j s` for `s ≤ t`. -/
theorem hasLaw_ibpPrimW_sub_gaussianReal {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) :
    HasLaw (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦ ibpPrimW j t ω₁ - ibpPrimW j s ω₁)
      (gaussianReal 0 (((Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2).toNNReal))
      (multiWienerMeasure (Fin 2 × Fin d)) := by
  let P := multiWienerMeasure (Fin 2 × Fin d)
  let Z : MultiWienerSpace (Fin 2 × Fin d) → ℝ := fun ω₁ ↦ ibpPrimW j t ω₁ - ibpPrimW j s ω₁
  let vstar : ℝ≥0 := ((Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2).toNNReal
  have hZ_meas : Measurable Z :=
    ((measurable_ibpPrimW_of_le j le_rfl).mono ((multiWienerFiltration _).le t) le_rfl).sub
      ((measurable_ibpPrimW_of_le j hst).mono ((multiWienerFiltration _).le t) le_rfl)
  refine ⟨hZ_meas.aemeasurable, ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · have hZ0 : (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦
        ibpPrimW j s ω₁ - ibpPrimW j s ω₁) = fun _ ↦ (0 : ℝ) := funext fun ω₁ ↦ sub_self _
    have hv0 : ((Real.exp (2 * (s : ℝ)) - Real.exp (2 * (s : ℝ))) / 2).toNNReal = 0 := by simp
    rw [hZ0, hv0, gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
  · let L : ℝ := (t : ℝ) - (s : ℝ)
    have hL_pos : 0 < L := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst_lt)
    let u (n k : ℕ) : ℝ≥0 := s + ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) * (t - s)
    have hu_mono (n : ℕ) : Monotone (u n) := fun a b hab ↦
      add_le_add_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) bot_le) bot_le) s
    have hu_zero (n : ℕ) : u n 0 = s := by simp [u]
    have hu_top (n : ℕ) : u n (n + 1) = t := by
      dsimp only [u]; push_cast
      rw [div_self (by positivity), one_mul, add_tsub_cancel_of_le hst]
    have hu_coe (n k : ℕ) : (u n k : ℝ) = (s : ℝ) + (k : ℝ) * (L / ((n : ℝ) + 1)) := by
      dsimp only [u, L]; push_cast [NNReal.coe_sub hst]; ring
    have hu_step (n k : ℕ) : (u n (k + 1) : ℝ) - (u n k : ℝ) = L / ((n : ℝ) + 1) := by
      rw [hu_coe, hu_coe]; push_cast; ring
    let δ (n : ℕ) : ℝ := L / ((n : ℝ) + 1)
    have hδ_pos (n : ℕ) : 0 < δ n := div_pos hL_pos (by positivity)
    let c (n m : ℕ) : ℝ :=
      Real.exp (t : ℝ) - ∑ k ∈ Finset.Ico m (n + 1), δ n * Real.exp (u n (k + 1) : ℝ)
    let R (n : ℕ) (ω₁ : MultiWienerSpace (Fin 2 × Fin d)) : ℝ :=
      ∑ m ∈ Finset.range (n + 1),
        c n m * (multiWienerCoord j (u n (m + 1)) ω₁ - multiWienerCoord j (u n m) ω₁)
    let v (n : ℕ) : ℝ≥0 :=
      ∑ m ∈ Finset.range (n + 1), (c n m ^ 2 * ((u n (m + 1) : ℝ) - (u n m : ℝ))).toNNReal
    have hR_law (n : ℕ) : HasLaw (R n) (gaussianReal 0 (v n)) P :=
      hasLaw_linearComb_multiWienerCoord j (hu_mono n) (c n) (n + 1)
    have hR_lim : ∀ ω₁, Tendsto (fun n ↦ R n ω₁) atTop (𝓝 (Z ω₁)) := by
      intro ω₁
      let ΔW (n m : ℕ) : ℝ := multiWienerCoord j (u n (m + 1)) ω₁ - multiWienerCoord j (u n m) ω₁
      have hR_rewrite (n : ℕ) :
          R n ω₁ = Real.exp (t : ℝ) * (multiWienerCoord j t ω₁ - multiWienerCoord j s ω₁) -
            ∑ k ∈ Finset.range (n + 1), δ n * Real.exp ((s : ℝ) + ((k : ℝ) + 1) * δ n) *
              (multiWienerCoord j (u n (k + 1)) ω₁ - multiWienerCoord j s ω₁) := by
        have hW_full :
            ∑ m ∈ Finset.range (n + 1), ΔW n m =
              multiWienerCoord j t ω₁ - multiWienerCoord j s ω₁ := by
          rw [Finset.sum_range_sub (fun k ↦ multiWienerCoord j (u n k) ω₁) (n + 1), hu_top,
            hu_zero]
        have hW_part (k : ℕ) :
            ∑ m ∈ Finset.range (k + 1), ΔW n m =
              multiWienerCoord j (u n (k + 1)) ω₁ - multiWienerCoord j s ω₁ := by
          rw [Finset.sum_range_sub (fun m ↦ multiWienerCoord j (u n m) ω₁) (k + 1), hu_zero]
        have hswap :
            ∑ k ∈ Finset.range (n + 1), δ n * Real.exp (u n (k + 1) : ℝ) *
                (multiWienerCoord j (u n (k + 1)) ω₁ - multiWienerCoord j s ω₁) =
              ∑ m ∈ Finset.range (n + 1),
                (∑ k ∈ Finset.Ico m (n + 1), δ n * Real.exp (u n (k + 1) : ℝ)) * ΔW n m := by
          simp_rw [← hW_part, Finset.mul_sum]
          rw [show (∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (k + 1),
                δ n * Real.exp (u n (k + 1) : ℝ) * ΔW n m) =
              ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
                if m ≤ k then δ n * Real.exp (u n (k + 1) : ℝ) * ΔW n m else 0 from
            Finset.sum_congr rfl fun k hk ↦ by
              have hkn : k + 1 ≤ n + 1 := Finset.mem_range.mp hk
              rw [← Finset.sum_filter, show (Finset.range (n + 1)).filter (· ≤ k) =
                Finset.range (k + 1) by ext m; simp; omega]]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        have hcoe_k (k : ℕ) : (u n (k + 1) : ℝ) = (s : ℝ) + ((k : ℝ) + 1) * δ n := by
          rw [hu_coe]; push_cast; rfl
        simp_rw [← hcoe_k]
        rw [hswap, ← hW_full, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [c, ΔW]; ring
      let g : ℝ → ℝ := fun x ↦
        Real.exp x * (multiWienerCoord j x.toNNReal ω₁ - multiWienerCoord j s ω₁)
      have hg_cont : Continuous g :=
        Real.continuous_exp.mul
          (((continuous_multiWienerCoord j ω₁).comp continuous_real_toNNReal).sub continuous_const)
      have hZ_eq : Z ω₁ = Real.exp (t : ℝ) * (multiWienerCoord j t ω₁ - multiWienerCoord j s ω₁) -
          ∫ u_r in Set.Ioc s t, g (u_r : ℝ) ∂nnvolume := by
        have hraw := ibpPrim_sub_eq_increment_integral j hst (ω₁, (0 : ClockMarkSpace))
        simp only [ibpPrim_eq_ibpPrimW, reLDBrownian_apply] at hraw
        rw [show Z ω₁ = ibpPrimW j t ω₁ - ibpPrimW j s ω₁ from rfl, hraw]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioc fun u_r _ ↦ by
          dsimp only [g]; rw [Real.toNNReal_coe]
      rw [hZ_eq]
      simp_rw [hR_rewrite]
      refine tendsto_const_nhds.sub ?_
      have hterm_eq (n : ℕ) :
          (∑ k ∈ Finset.range (n + 1), δ n * Real.exp ((s : ℝ) + ((k : ℝ) + 1) * δ n) *
              (multiWienerCoord j (u n (k + 1)) ω₁ - multiWienerCoord j s ω₁)) =
            ∑ k ∈ Finset.range (n + 1), δ n * g ((s : ℝ) + ((k : ℝ) + 1) * δ n) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnn : 0 ≤ (s : ℝ) + ((k : ℝ) + 1) * δ n := by
          have := (hδ_pos n).le; positivity
        have hto : ((s : ℝ) + ((k : ℝ) + 1) * δ n).toNNReal = u n (k + 1) := by
          rw [← NNReal.coe_inj, Real.coe_toNNReal _ hnn, hu_coe]; push_cast; rfl
        dsimp only [g]; rw [hto]; ring
      simp_rw [hterm_eq]
      exact riemannSum_tendsto_integral_Ioc_nnvolume hst hg_cont
    have hc_bound (n m : ℕ) (hm : m ≤ n + 1) :
        0 ≤ Real.exp (u n m : ℝ) - c n m ∧
          Real.exp (u n m : ℝ) - c n m ≤ δ n * Real.exp (t : ℝ) := by
      have htel : Real.exp (t : ℝ) - Real.exp (u n m : ℝ) =
          ∑ k ∈ Finset.Ico m (n + 1),
            (Real.exp (u n (k + 1) : ℝ) - Real.exp (u n k : ℝ)) := by
        rw [← hu_top n, ← sum_Ico_sub_eq (f := fun k ↦ Real.exp (u n k : ℝ)) hm]
      have h1 (k : ℕ) :
          Real.exp (u n (k + 1) : ℝ) - Real.exp (u n k : ℝ) ≤
            δ n * Real.exp (u n (k + 1) : ℝ) := by
        have hstep := (exp_sub_exp_bounds (NNReal.coe_le_coe.mpr (hu_mono n (Nat.le_succ k)))).2
        rwa [hu_step n k] at hstep
      have h2 (k : ℕ) :
          δ n * Real.exp (u n k : ℝ) ≤
            Real.exp (u n (k + 1) : ℝ) - Real.exp (u n k : ℝ) := by
        have hstep := (exp_sub_exp_bounds (NNReal.coe_le_coe.mpr (hu_mono n (Nat.le_succ k)))).1
        rwa [hu_step n k] at hstep
      have hdiff : Real.exp (u n m : ℝ) - c n m =
          (∑ k ∈ Finset.Ico m (n + 1), δ n * Real.exp (u n (k + 1) : ℝ)) -
            (Real.exp (t : ℝ) - Real.exp (u n m : ℝ)) := by
        dsimp only [c]; ring
      rw [hdiff]
      constructor
      · rw [sub_nonneg, htel]
        exact Finset.sum_le_sum fun k _ ↦ h1 k
      · rw [htel, ← Finset.sum_sub_distrib]
        calc ∑ k ∈ Finset.Ico m (n + 1),
              (δ n * Real.exp (u n (k + 1) : ℝ) -
                (Real.exp (u n (k + 1) : ℝ) - Real.exp (u n k : ℝ)))
            ≤ ∑ k ∈ Finset.Ico m (n + 1),
                δ n * (Real.exp (u n (k + 1) : ℝ) - Real.exp (u n k : ℝ)) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hk := h2 k; linarith
          _ = δ n * (Real.exp (t : ℝ) - Real.exp (u n m : ℝ)) := by
              rw [← Finset.mul_sum, ← htel]
          _ ≤ δ n * Real.exp (t : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (hδ_pos n).le
              linarith [Real.exp_pos (u n m : ℝ)]
    have hv_lim : Tendsto (fun n ↦ (v n : ℝ)) atTop
        (𝓝 ((Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2)) := by
      have hv_coe (n : ℕ) : (v n : ℝ) = ∑ m ∈ Finset.range (n + 1), c n m ^ 2 * δ n := by
        simp only [v, NNReal.coe_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hu_step n m, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hδ_pos n).le)]
      let Wsum (n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), Real.exp (2 * (u n (m + 1) : ℝ)) * δ n
      have hW_diff (n : ℕ) :
          0 ≤ Wsum n - (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2 ∧
            Wsum n - (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2 ≤
              δ n * (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) := by
        have htel2 : (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2 =
            ∑ m ∈ Finset.range (n + 1),
              (Real.exp (2 * (u n (m + 1) : ℝ)) - Real.exp (2 * (u n m : ℝ))) / 2 := by
          rw [← Finset.sum_div, Finset.sum_range_sub
            (fun m ↦ Real.exp (2 * (u n m : ℝ))) (n + 1), hu_top, hu_zero]
        have hlo (m : ℕ) :
            (Real.exp (2 * (u n (m + 1) : ℝ)) - Real.exp (2 * (u n m : ℝ))) / 2 ≤
              Real.exp (2 * (u n (m + 1) : ℝ)) * δ n := by
          have hb := (exp_sub_exp_bounds
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hu_mono n (Nat.le_succ m)))
              zero_le_two)).2
          have h2step : 2 * (u n (m + 1) : ℝ) - 2 * (u n m : ℝ) = 2 * δ n := by
            rw [← mul_sub, hu_step n m]
          rw [h2step] at hb; linarith
        have hhi (m : ℕ) :
            Real.exp (2 * (u n m : ℝ)) * δ n ≤
              (Real.exp (2 * (u n (m + 1) : ℝ)) - Real.exp (2 * (u n m : ℝ))) / 2 := by
          have hb := (exp_sub_exp_bounds
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hu_mono n (Nat.le_succ m)))
              zero_le_two)).1
          have h2step : 2 * (u n (m + 1) : ℝ) - 2 * (u n m : ℝ) = 2 * δ n := by
            rw [← mul_sub, hu_step n m]
          rw [h2step] at hb; linarith
        constructor
        · rw [sub_nonneg, htel2]; exact Finset.sum_le_sum fun m _ ↦ hlo m
        · rw [htel2, show Wsum n = ∑ m ∈ Finset.range (n + 1),
            Real.exp (2 * (u n (m + 1) : ℝ)) * δ n from rfl, ← Finset.sum_sub_distrib]
          calc ∑ m ∈ Finset.range (n + 1),
                (Real.exp (2 * (u n (m + 1) : ℝ)) * δ n -
                  (Real.exp (2 * (u n (m + 1) : ℝ)) - Real.exp (2 * (u n m : ℝ))) / 2)
              ≤ ∑ m ∈ Finset.range (n + 1),
                  δ n * (Real.exp (2 * (u n (m + 1) : ℝ)) - Real.exp (2 * (u n m : ℝ))) := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                have h1 := hhi m; linarith
            _ = δ n * (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) := by
                rw [← Finset.mul_sum, Finset.sum_range_sub
                  (fun m ↦ Real.exp (2 * (u n m : ℝ))) (n + 1), hu_top, hu_zero]
      let E := Real.exp (t : ℝ)
      let C : ℝ := 2 * E * (2 * E + L * E)
      have hv_W (n : ℕ) : |(v n : ℝ) - Wsum n| ≤ C * L * δ n := by
        rw [hv_coe, show Wsum n = ∑ m ∈ Finset.range (n + 1),
          Real.exp (2 * (u n (m + 1) : ℝ)) * δ n from rfl, ← Finset.sum_sub_distrib]
        have hterm (m : ℕ) (hm : m ∈ Finset.range (n + 1)) :
            |c n m ^ 2 * δ n - Real.exp (2 * (u n (m + 1) : ℝ)) * δ n| ≤ C * δ n ^ 2 := by
          have hm_le : m ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hm)
          have hcm := hc_bound n m hm_le
          have hm1_le : u n (m + 1) ≤ t := by
            rw [← hu_top n]; exact hu_mono n (Finset.mem_range.mp hm)
          have hm0_le : u n m ≤ t := by
            rw [← hu_top n]; exact hu_mono n hm_le
          have hexp_diff :
              |Real.exp (u n (m + 1) : ℝ) - Real.exp (u n m : ℝ)| ≤ δ n * E := by
            have hnn := sub_nonneg.mpr (Real.exp_le_exp.mpr
              (NNReal.coe_le_coe.mpr (hu_mono n (Nat.le_succ m))))
            rw [abs_of_nonneg hnn]
            have hup := (exp_sub_exp_bounds
              (NNReal.coe_le_coe.mpr (hu_mono n (Nat.le_succ m)))).2
            rw [hu_step n m] at hup
            exact hup.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm1_le)
              (hδ_pos n).le)
          have hc_diff : |c n m - Real.exp (u n (m + 1) : ℝ)| ≤ 2 * δ n * E := by
            calc |c n m - Real.exp (u n (m + 1) : ℝ)|
                = |(c n m - Real.exp (u n m : ℝ)) +
                    (Real.exp (u n m : ℝ) - Real.exp (u n (m + 1) : ℝ))| := by ring_nf
              _ ≤ |c n m - Real.exp (u n m : ℝ)| +
                    |Real.exp (u n m : ℝ) - Real.exp (u n (m + 1) : ℝ)| := abs_add_le _ _
              _ ≤ δ n * E + δ n * E := by
                  rw [abs_sub_comm (c n m), abs_of_nonneg hcm.1, abs_sub_comm]
                  exact add_le_add hcm.2 hexp_diff
              _ = 2 * δ n * E := by ring
          have hsum_abs : |c n m + Real.exp (u n (m + 1) : ℝ)| ≤ 2 * E + L * E := by
            have hc_abs : |c n m| ≤ E + δ n * E := by
              have h1 := abs_add_le (c n m - Real.exp (u n m : ℝ)) (Real.exp (u n m : ℝ))
              have h2 : |c n m - Real.exp (u n m : ℝ)| ≤ δ n * E := by
                rw [abs_sub_comm, abs_of_nonneg hcm.1]; exact hcm.2
              have h3 : |Real.exp (u n m : ℝ)| ≤ E := by
                rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr hm0_le
              simpa [sub_add_cancel, add_comm] using h1.trans (add_le_add h2 h3)
            have hδL : δ n ≤ L := div_le_self hL_pos.le (by linarith)
            have he1 : |Real.exp (u n (m + 1) : ℝ)| ≤ E := by
              rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr hm1_le
            calc |c n m + Real.exp (u n (m + 1) : ℝ)|
                ≤ |c n m| + |Real.exp (u n (m + 1) : ℝ)| := abs_add_le _ _
              _ ≤ (E + δ n * E) + E := add_le_add hc_abs he1
              _ ≤ (E + L * E) + E := by
                  linarith [mul_le_mul_of_nonneg_right hδL (Real.exp_pos (t : ℝ)).le]
              _ = 2 * E + L * E := by ring
          have hexp2 : Real.exp (2 * (u n (m + 1) : ℝ)) = Real.exp (u n (m + 1) : ℝ) ^ 2 := by
            rw [← Real.exp_nat_mul]; ring_nf
          rw [show c n m ^ 2 * δ n - Real.exp (2 * (u n (m + 1) : ℝ)) * δ n =
              (c n m - Real.exp (u n (m + 1) : ℝ)) * (c n m + Real.exp (u n (m + 1) : ℝ)) *
                δ n by rw [hexp2]; ring]
          rw [abs_mul, abs_mul, abs_of_pos (hδ_pos n)]
          calc |c n m - Real.exp (u n (m + 1) : ℝ)| * |c n m + Real.exp (u n (m + 1) : ℝ)| * δ n
              ≤ (2 * δ n * E) * (2 * E + L * E) * δ n :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hc_diff hsum_abs (abs_nonneg _) (by positivity)) (hδ_pos n).le
            _ = C * δ n ^ 2 := by dsimp only [C]; ring
        calc |∑ m ∈ Finset.range (n + 1),
                (c n m ^ 2 * δ n - Real.exp (2 * (u n (m + 1) : ℝ)) * δ n)|
            ≤ ∑ m ∈ Finset.range (n + 1),
                |c n m ^ 2 * δ n - Real.exp (2 * (u n (m + 1) : ℝ)) * δ n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ Finset.range (n + 1), C * δ n ^ 2 := Finset.sum_le_sum hterm
          _ = C * L * δ n := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              dsimp only [δ]; push_cast
              have hnz : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hnz]
      have hδ_lim : Tendsto δ atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hW_lim :
          Tendsto Wsum atTop (𝓝 ((Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
          (f := fun n ↦ ‖Wsum n - (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2‖)
          (g := fun n ↦ δ n * (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))))
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
        · rw [Real.norm_eq_abs, abs_of_nonneg (hW_diff n).1]; exact (hW_diff n).2
        · simpa using hδ_lim.mul_const (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ)))
      have hdiff_lim : Tendsto (fun n ↦ (v n : ℝ) - Wsum n) atTop (𝓝 0) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
          (f := fun n ↦ ‖(v n : ℝ) - Wsum n - 0‖)
          (g := fun n ↦ C * L * δ n)
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
        · simpa [Real.norm_eq_abs] using hv_W n
        · simpa using (tendsto_const_nhds (x := C * L)).mul hδ_lim
      simpa using hdiff_lim.add hW_lim
    refine Measure.ext_of_charFun ?_
    ext ξ
    have hZ_char : charFun (P.map Z) ξ = ∫ ω₁, Complex.exp (ξ * Z ω₁ * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hZ_meas.aemeasurable (by fun_prop)]
    have hR_char (n : ℕ) :
        charFun (gaussianReal 0 (v n)) ξ = ∫ ω₁, Complex.exp (ξ * R n ω₁ * Complex.I) ∂P := by
      rw [← (hR_law n).map_eq, charFun_apply_real,
        integral_map (hR_law n).aemeasurable (by fun_prop)]
    have hdom : Tendsto (fun n ↦ ∫ ω₁, Complex.exp (ξ * R n ω₁ * Complex.I) ∂P) atTop
        (𝓝 (∫ ω₁, Complex.exp (ξ * Z ω₁ * Complex.I) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp ((ξ : ℂ) * x * Complex.I)).measurable.comp_aemeasurable
          (hR_law n).aemeasurable).aestronglyMeasurable)
        (integrable_const 1) (fun n ↦ .of_forall fun ω₁ ↦ ?_)
        (.of_forall fun ω₁ ↦ ?_)
      · rw [show (ξ : ℂ) * (R n ω₁ : ℂ) * Complex.I = ((ξ * R n ω₁ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      · exact ((Continuous.cexp ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).tendsto _).comp (hR_lim ω₁)
    have hchar_lim : Tendsto (fun n ↦ charFun (gaussianReal 0 (v n)) ξ) atTop
        (𝓝 (charFun (gaussianReal 0 vstar) ξ)) := by
      simp_rw [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      have hvstar_coe : (vstar : ℝ) = (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2 :=
        Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) zero_le_two))) zero_le_two)
      have harg : Tendsto (fun n : ℕ ↦ -(((v n : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / 2)) atTop
          (𝓝 (-(((vstar : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / 2))) := by
        rw [hvstar_coe]
        exact ((((Complex.continuous_ofReal.tendsto _).comp hv_lim).mul_const _).div_const _).neg
      exact (Complex.continuous_exp.tendsto _).comp harg
    simp_rw [← hR_char] at hdom
    rw [hZ_char]
    exact tendsto_nhds_unique hdom hchar_lim

/-- Exact centered Gaussian law of the discounted primitive
`e^{-t} (ibpPrimW j t - ibpPrimW j s)` for `s ≤ t`. -/
theorem hasLaw_exp_neg_ibpPrimW_sub_gaussianReal {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) :
    HasLaw (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦
        Real.exp (-(t : ℝ)) * (ibpPrimW j t ω₁ - ibpPrimW j s ω₁))
      (gaussianReal 0 (((1 - Real.exp (-2 * ((t : ℝ) - (s : ℝ)))) / 2).toNNReal))
      (multiWienerMeasure (Fin 2 × Fin d)) := by
  have hmul := gaussianReal_const_mul (hasLaw_ibpPrimW_sub_gaussianReal j hst) (Real.exp (-(t : ℝ)))
  rw [mul_zero] at hmul
  have hv : NNReal.mk (Real.exp (-(t : ℝ)) ^ 2) (sq_nonneg _) *
        ((Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2).toNNReal =
      ((1 - Real.exp (-2 * ((t : ℝ) - (s : ℝ)))) / 2).toNNReal := by
    apply NNReal.coe_injective
    have hnn1 : 0 ≤ (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2 :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) zero_le_two))) zero_le_two
    have hnn2 : 0 ≤ (1 - Real.exp (-2 * ((t : ℝ) - (s : ℝ)))) / 2 := by
      refine div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) zero_le_two
      nlinarith [NNReal.coe_le_coe.mpr hst]
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2]
    change Real.exp (-(t : ℝ)) ^ 2 * ((Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2) = _
    rw [← Real.exp_nat_mul, mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp only [Nat.cast_ofNat, mul_neg, neg_add_cancel, Real.exp_zero]; congr 1; ring_nf
  rwa [hv] at hmul

/-- Exact centered Gaussian law of `e^{-t} (ibpPrim j t - ibpPrim j s)` under `reLDMeasure d`. -/
theorem hasLaw_exp_neg_ibpPrim_sub_gaussianReal {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) :
    HasLaw (fun ω : ReLDSpace d ↦ Real.exp (-(t : ℝ)) * (ibpPrim j t ω - ibpPrim j s ω))
      (gaussianReal 0 (((1 - Real.exp (-2 * ((t : ℝ) - (s : ℝ)))) / 2).toNNReal))
      (reLDMeasure d) := by
  have hmp : MeasurePreserving (Prod.fst : ReLDSpace d → MultiWienerSpace (Fin 2 × Fin d))
      (reLDMeasure d) (multiWienerMeasure (Fin 2 × Fin d)) := by
    rw [reLDMeasure_def]; exact measurePreserving_fst
  have heq : (fun ω : ReLDSpace d ↦ Real.exp (-(t : ℝ)) * (ibpPrim j t ω - ibpPrim j s ω)) =
      (fun ω₁ ↦ Real.exp (-(t : ℝ)) * (ibpPrimW j t ω₁ - ibpPrimW j s ω₁)) ∘ Prod.fst := by
    ext ω; simp only [Function.comp_apply, ibpPrim_eq_ibpPrimW]
  rw [heq]
  exact (hasLaw_exp_neg_ibpPrimW_sub_gaussianReal j hst).comp hmp.hasLaw

end IbpPrimGaussian

/-! ### 3. Elementary Interval Lower Bounds and Residual Mark Ratio Bound -/

section MeasureBounds

/-- Explicit uniform lower bound on the probability of a compact interval `[a, b]` under a
centered Gaussian `gaussianReal 0 v` with `0 < v_min ≤ v ≤ v_max`. -/
theorem gaussianReal_Icc_ge {a b v_min v_max : ℝ} {v : ℝ≥0} (hab : a ≤ b) (hv_min : 0 < v_min)
    (hv1 : v_min ≤ (v : ℝ)) (hv2 : (v : ℝ) ≤ v_max) :
    (b - a) * (Real.sqrt (2 * Real.pi * v_max))⁻¹ *
        Real.exp (-((max |a| |b|) ^ 2) / (2 * v_min)) ≤
      (gaussianReal 0 v).real (Set.Icc a b) := by
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, NNReal.coe_zero] at hv1; exact absurd (hv_min.trans_le hv1) (lt_irrefl 0)
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv_ne, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  let M : ℝ := max |a| |b|
  let c : ℝ := (Real.sqrt (2 * Real.pi * v_max))⁻¹ * Real.exp (-(M ^ 2) / (2 * v_min))
  have hc_le : ∀ x ∈ Set.Icc a b, c ≤ gaussianPDFReal 0 v x := by
    intro x hx
    rw [gaussianPDFReal_def]
    dsimp only
    rw [sub_zero]
    have hx_abs : |x| ≤ M := abs_le.mpr ⟨by
      have := (abs_le.mp (le_max_left |a| |b| : |a| ≤ M)).1
      exact this.trans hx.1, by
      have := (abs_le.mp (le_max_right |a| |b| : |b| ≤ M)).2
      exact hx.2.trans this⟩
    have hx_sq : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ Real.sqrt (2 * Real.pi * v_max) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv2 (by positivity))
    have hinv : (Real.sqrt (2 * Real.pi * v_max))⁻¹ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (by positivity) (hv_min.trans_le hv1))) hsqrt
    have hexp : Real.exp (-(M ^ 2) / (2 * v_min)) ≤ Real.exp (-(x ^ 2) / (2 * (v : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      calc x ^ 2 / (2 * (v : ℝ)) ≤ M ^ 2 / (2 * (v : ℝ)) :=
            div_le_div_of_nonneg_right hx_sq (by positivity)
        _ ≤ M ^ 2 / (2 * v_min) :=
            div_le_div_of_nonneg_left (sq_nonneg M) (by positivity)
              (mul_le_mul_of_nonneg_left hv1 zero_le_two)
    exact mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity)
  have hconst : (b - a) * c = ∫ _ in Set.Icc a b, c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
  calc (b - a) * (Real.sqrt (2 * Real.pi * v_max))⁻¹ * Real.exp (-(M ^ 2) / (2 * v_min))
      = (b - a) * c := by dsimp only [c]; ring
    _ = ∫ _ in Set.Icc a b, c := hconst
    _ ≤ ∫ x in Set.Icc a b, gaussianPDFReal 0 v x :=
        setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Icc]; simp))
          (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Icc hc_le

/-- Explicit lower bound `(expMeasure 1).real (Set.Ioc a b) ≥ exp (-b) * (b - a)` for
`0 ≤ a ≤ b`. -/
theorem expMeasure_Ioc_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-b) * (b - a) ≤ (expMeasure (1 : ℝ)).real (Set.Ioc a b) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hb : 0 ≤ b := ha.trans hab
  have hsub : Set.Ioc a b = Set.Ioi a \ Set.Ioi b := by
    ext x; simp [Set.mem_Ioc]
  have hm : (expMeasure (1 : ℝ)).real (Set.Ioc a b) = Real.exp (-a) - Real.exp (-b) := by
    rw [hsub, measureReal_sdiff (Set.Ioi_subset_Ioi hab) measurableSet_Ioi (measure_ne_top _ _),
      measureReal_Ioi_expMeasure one_pos a, measureReal_Ioi_expMeasure one_pos b,
      ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
      one_mul, one_mul]
  rw [hm]
  calc Real.exp (-b) * (b - a)
      ≤ Real.exp (-b) * (Real.exp (b - a) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b - a)]) (Real.exp_pos (-b)).le
    _ = Real.exp (-a) - Real.exp (-b) := by
        rw [mul_sub, mul_one, ← Real.exp_add, show -b + (b - a) = -a by ring]

/-- For `0 ≤ η ≤ 1 / 2`, the residual mark threshold `discResRatio 1 η` satisfies
`discResRatio 1 η ≤ η ^ 2`. -/
theorem discResRatio_one_le_sq {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    discResRatio 1 η ≤ η ^ 2 := by
  rw [discResRatio_def, one_mul]
  split_ifs with hη_pos
  · have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ t ^ 2 / 2 - t + 1 - Real.exp (-t))
        (x - 1 + Real.exp (-x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t + 1) (x - 1) x := by
        simpa using ((((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_id x)).add_const 1)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      convert h1.sub h2 using 1
      ring
    have hmono : MonotoneOn (fun t ↦ t ^ 2 / 2 - t + 1 - Real.exp (-t)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 / 2 - t + 1 - Real.exp (-t)).continuousOn
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [(hderiv x).deriv]
      linarith [Real.add_one_le_exp (-x)]
    have hnum : η - (1 - Real.exp (-η)) ≤ η ^ 2 / 2 := by
      have h0 : (0 : ℝ) ^ 2 / 2 - 0 + 1 - Real.exp (-0) ≤ η ^ 2 / 2 - η + 1 - Real.exp (-η) :=
        hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hη0) hη0
      norm_num at h0
      linarith
    have hden : (1 / 2 : ℝ) ≤ Real.exp (-η) := by
      linarith [Real.add_one_le_exp (-η)]
    calc (η - (1 - Real.exp (-η))) / Real.exp (-η)
        ≤ (η ^ 2 / 2) / Real.exp (-η) :=
          div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
      _ ≤ (η ^ 2 / 2) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = η ^ 2 := by ring
  · positivity

end MeasureBounds

end

end

end Papers.arxiv_2107_06330

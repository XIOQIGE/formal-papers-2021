module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import «Papers».arxiv_2110_15539.Defs

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Relaxation of Epidemic States in the SIR-Flock Model

Formalizes Section 4 (`\label{sec:4}`, Lemma `\ref{L4.1}`, Theorem `\ref{T4.1}`, Corollary 4.1
`\eqref{New-2}`, and Remark 4.1) of Ha, Park, and Yang (`arXiv:2110.15539v1`):

- `mem_epidemicSimplex_on_Icc`: forward invariance of `epidemicSimplex` along coupled SIR-flock
  epidemic trajectories on any compact interval `[0, T]`.
- `lemma_4_1`: global forward invariance `W t i ∈ epidemicSimplex` on `[0, ∞)` and conservation of
  the spatial center of mass `∑ i, x t i = ∑ i, x₀ i` (`\eqref{NNN-0}`).
- `theorem_4_1_relaxation`, `theorem_4_1_exp_decay`, `theorem_4_1`: monotonicity of `S_i` and `R_i`,
  finite-horizon infection integral bound `∫ t in 0..T, (W t i).I ≤ 1 / P.b i`, convergence of
  `W t i` to `(S_inf i, 0, R_inf i) ∈ epidemicSimplex`, and exponential decay of total infection
  under recovery threshold `\eqref{New-1}`.
- `corollary_4_1` and `remark_4_1`: sharper exponential decay under `\eqref{New-2}` and proof that
  `\eqref{New-1}` implies `\eqref{New-2}`.

## Main declarations

- `Papers.arxiv_2110_15539.mem_epidemicSimplex_on_Icc`
- `Papers.arxiv_2110_15539.IsSIRFlockSolution.mem_simplex`, `Papers.arxiv_2110_15539.lemma_4_1`
- `Papers.arxiv_2110_15539.FlockInteraction.univ_nonempty`,
  `Papers.arxiv_2110_15539.sum_erase_S_le_pred`
- `Papers.arxiv_2110_15539.IsSIRFlockSolution.antitoneOn_S`,
  `Papers.arxiv_2110_15539.IsSIRFlockSolution.monotoneOn_R`,
  `Papers.arxiv_2110_15539.IsSIRFlockSolution.mul_integral_I_eq_R_sub`,
  `Papers.arxiv_2110_15539.IsSIRFlockSolution.integral_I_le_one_div_b`
- `Papers.arxiv_2110_15539.theorem_4_1_relaxation`,
  `Papers.arxiv_2110_15539.theorem_4_1_exp_decay`, `Papers.arxiv_2110_15539.theorem_4_1`
- `Papers.arxiv_2110_15539.corollary_4_1`, `Papers.arxiv_2110_15539.remark_4_1`
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators

/-! ### Smooth Negative-Part Penalty and Simplex Forward Invariance on `[0, T]` -/

private noncomputable def negPartSq (u : ℝ) : ℝ :=
  if u < 0 then u ^ 2 else 0

private lemma negPartSq_eq_min_sq (u : ℝ) : negPartSq u = (min 0 u) ^ 2 := by
  by_cases hu : u < 0
  · simp only [negPartSq, hu, ↓reduceIte, min_eq_right hu.le]
  · simp only [negPartSq, hu, ↓reduceIte, min_eq_left (not_lt.mp hu), sq, mul_zero]

private lemma negPartSq_nonneg (u : ℝ) : 0 ≤ negPartSq u := by
  rw [negPartSq_eq_min_sq]; exact sq_nonneg _

private lemma min_zero_mul_self (u : ℝ) : min 0 u * u = negPartSq u := by
  by_cases hu : u < 0
  · simp only [negPartSq, hu, ↓reduceIte, min_eq_right hu.le, sq]
  · simp only [negPartSq, hu, ↓reduceIte, min_eq_left (not_lt.mp hu), zero_mul]

private lemma nonneg_iff_negPartSq_le_zero {u : ℝ} : 0 ≤ u ↔ negPartSq u ≤ 0 := by
  refine ⟨fun hu ↦ ?_, fun hle ↦ ?_⟩
  · simp only [negPartSq, not_lt.mpr hu, ↓reduceIte, le_rfl]
  · by_contra hlt
    have hlt' : u < 0 := not_le.mp hlt
    simp only [negPartSq, hlt', ↓reduceIte] at hle
    linarith [sq_pos_of_neg hlt']

private lemma hasDerivAt_negPartSq (u : ℝ) : HasDerivAt negPartSq (2 * min 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * min 0 u) u := by
      have hm := (hasDerivAt_id u).mul (hasDerivAt_id u)
      simp_rw [id_eq, ← sq] at hm
      exact hm.congr_deriv (by rw [min_eq_right hu.le]; ring)
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with v (hv : v < 0)
    simp only [negPartSq, hv, ↓reduceIte]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (negPartSq (0 + t) - negPartSq 0)) = fun t ↦ min 0 t := by
      ext t
      have h0 : negPartSq 0 = 0 := by simp [negPartSq]
      rw [zero_add, h0, sub_zero, smul_eq_mul]
      by_cases ht : t < 0
      · simp only [negPartSq, ht, ↓reduceIte, min_eq_right ht.le, sq, ← mul_assoc,
          inv_mul_cancel₀ ht.ne, one_mul]
      · simp only [negPartSq, ht, ↓reduceIte, mul_zero, min_eq_left (not_lt.mp ht)]
    rw [hslope, show (2 : ℝ) * min 0 0 = min 0 (0 : ℝ) by simp]
    exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.min continuous_id).continuousAt
  · have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * min 0 u) u := by
      simpa [min_eq_left hu.le] using hasDerivAt_const u (0 : ℝ)
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with v (hv : 0 < v)
    simp only [negPartSq, not_lt.mpr hv.le, ↓reduceIte]

private lemma continuous_negPartSq : Continuous negPartSq := by
  exact continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_negPartSq u).continuousAt

private lemma hasDerivWithinAt_negPartSq_comp {f : ℝ → ℝ} {f' : ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun u ↦ negPartSq (f u)) (2 * min 0 (f t) * f') s t := by
  exact (hasDerivAt_negPartSq (f t)).comp_hasDerivWithinAt t hf

private lemma continuousOn_sum {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) : ContinuousOn (fun t ↦ ∑ i ∈ u, f i t) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a u)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma Icc_zero_mem_nhdsGE {T t : ℝ} (ht : t ∈ Ico 0 T) : Icc 0 T ∈ 𝓝[Ici t] t := by
  refine mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds ht.2))) ?_
  rintro s ⟨hts, hsT⟩
  exact ⟨ht.1.trans hts, hsT⟩

private lemma continuousOn_interactionWeight {N d : ℕ} {L : ℝ} (hL : 0 < L) (γ : ℝ)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {s : Set ℝ} (hx : ContinuousOn x s)
    (i j : Fin N) : ContinuousOn (fun t ↦ interactionWeight L γ (x t) i j) s := by
  by_cases hij : i = j
  · subst hij; simp only [interactionWeight_self]; exact continuousOn_const
  · simp_rw [interactionWeight_of_ne_rpow L γ _ hij]
    have hxi : ContinuousOn (fun t ↦ x t i) s := (continuous_apply i).comp_continuousOn hx
    have hxj : ContinuousOn (fun t ↦ x t j) s := (continuous_apply j).comp_continuousOn hx
    exact (((hxi.sub hxj).norm).add continuousOn_const).rpow_const fun _ _ ↦
      Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hL))

/-- Forward invariance of `epidemicSimplex` on any compact interval `[0, T]` (`0 ≤ T`) along any
trajectory `(W, x)` whose epidemic state satisfies `W' = epidemicDeriv P W x` on `[0, T)`. -/
theorem mem_epidemicSimplex_on_Icc {N d : ℕ} {P : FlockInteraction N}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hW₀ : ∀ i, W 0 i ∈ epidemicSimplex)
    (hW_cont : ContinuousOn W (Icc 0 T)) (hx_cont : ContinuousOn x (Icc 0 T))
    (hW_deriv : ∀ t ∈ Ico 0 T, ∀ i,
      HasDerivWithinAt (fun s ↦ W s i) (epidemicDeriv P (W t) (x t) i) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ i, W t i ∈ epidemicSimplex := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · intro t ht i; simp only [Icc_self, mem_singleton_iff] at ht; subst ht; exact hW₀ i
  · have hW_d : ∀ t ∈ Ico 0 T, ∀ i,
        HasDerivWithinAt (fun s ↦ W s i) (epidemicDeriv P (W t) (x t) i) (Ici t) t :=
      fun t ht i ↦ (hW_deriv t ht i).mono_of_mem_nhdsWithin (Icc_zero_mem_nhdsGE ht)
    have hS_d : ∀ t ∈ Ico 0 T, ∀ i,
        HasDerivWithinAt (fun s ↦ (W s i).S) (epidemicDeriv P (W t) (x t) i).S (Ici t) t :=
      fun t ht i ↦ (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
        (hW_d t ht i)
    have hI_d : ∀ t ∈ Ico 0 T, ∀ i,
        HasDerivWithinAt (fun s ↦ (W s i).I) (epidemicDeriv P (W t) (x t) i).I (Ici t) t :=
      fun t ht i ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t (hW_d t ht i)
    have hR_d : ∀ t ∈ Ico 0 T, ∀ i,
        HasDerivWithinAt (fun s ↦ (W s i).R) (epidemicDeriv P (W t) (x t) i).R (Ici t) t :=
      fun t ht i ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t (hW_d t ht i)
    have hS_cont : ∀ i, ContinuousOn (fun s ↦ (W s i).S) (Icc 0 T) := fun i ↦
      continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn hW_cont)
    have hI_cont : ∀ i, ContinuousOn (fun s ↦ (W s i).I) (Icc 0 T) := fun i ↦
      (continuous_fst.comp continuous_snd).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hW_cont)
    have hR_cont : ∀ i, ContinuousOn (fun s ↦ (W s i).R) (Icc 0 T) := fun i ↦
      (continuous_snd.comp continuous_snd).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hW_cont)
    have hsum : ∀ t ∈ Icc 0 T, ∀ i, (W t i).S + (W t i).I + (W t i).R = 1 := fun t ht i ↦ by
      let f : ℝ → ℝ := fun s ↦ (W s i).S + (W s i).I + (W s i).R
      have hf_cont : ContinuousOn f (Icc 0 T) := ((hS_cont i).add (hI_cont i)).add (hR_cont i)
      have hf_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt f 0 (Ici s) s := fun s hs ↦
        (((hS_d s hs i).add (hI_d s hs i)).add (hR_d s hs i)).congr_deriv
          (by simp only [epidemicDeriv_S, epidemicDeriv_I, epidemicDeriv_R]; ring)
      have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hf_cont hf_d
        (fun _ _ ↦ by simp) ht
      have hge := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hf_cont.neg
        (fun s hs ↦ by simpa using (hf_d s hs).neg) (fun _ _ ↦ by simp) ht
      simp only [Pi.neg_apply, zero_mul, neg_zero, Real.exp_zero, mul_one] at hle hge
      have hf0 : f 0 = 1 := (mem_epidemicSimplex_iff.mp (hW₀ i)).2.2.2.2.2.2
      linarith
    have hS_nn : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ (W t i).S := fun t ht i ↦ by
      let r : ℝ → ℝ := fun s ↦ P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ (x s) i j * (W s j).I
      have hr_cont : ContinuousOn r (Icc 0 T) :=
        continuousOn_const.mul <| continuousOn_sum _ fun j _ ↦
          (continuousOn_interactionWeight P.hL P.γ hx_cont i j).mul (hI_cont j)
      have hM_bdd : BddAbove ((fun s ↦ |r s|) '' Icc 0 T) :=
        (isCompact_Icc.image_of_continuousOn hr_cont.abs).bddAbove
      let M : ℝ := sSup ((fun s ↦ |r s|) '' Icc 0 T)
      have hM_le : ∀ s ∈ Icc 0 T, |r s| ≤ M := fun s hs ↦ le_csSup hM_bdd ⟨s, hs, rfl⟩
      let V : ℝ → ℝ := fun s ↦ negPartSq ((W s i).S)
      let V' : ℝ → ℝ := fun s ↦ 2 * min 0 ((W s i).S) * (epidemicDeriv P (W s) (x s) i).S
      have hV_cont : ContinuousOn V (Icc 0 T) :=
        continuous_negPartSq.comp_continuousOn (hS_cont i)
      have hV_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
        hasDerivWithinAt_negPartSq_comp (hS_d s hs i)
      have hV_le : ∀ s ∈ Ico 0 T, V' s ≤ -(-(2 * M)) * V s := fun s hs ↦ by
        have hderiv_eq : (epidemicDeriv P (W s) (x s) i).S = -(r s * (W s i).S) := by
          simp only [epidemicDeriv_S, r, mul_assoc, Finset.mul_sum, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
        dsimp only [V', V]
        rw [hderiv_eq, show 2 * min 0 (W s i).S * -(r s * (W s i).S) =
            (-2 * r s) * (min 0 (W s i).S * (W s i).S) by ring, min_zero_mul_self, neg_neg]
        have hrs : -r s ≤ M := (neg_le_abs _).trans (hM_le s (Ico_subset_Icc_self hs))
        exact mul_le_mul_of_nonneg_right (by linarith) (negPartSq_nonneg _)
      have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le ht
      have hV0 : V 0 = 0 := le_antisymm
        (nonneg_iff_negPartSq_le_zero.mp (mem_epidemicSimplex_iff.mp (hW₀ i)).1)
        (negPartSq_nonneg _)
      rw [hV0, zero_mul] at hVt
      exact nonneg_iff_negPartSq_le_zero.mpr hVt
    have hI_nn : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ (W t i).I := fun t ht i ↦ by
      have hBS_bdd : ∀ k : Fin N, BddAbove ((fun s ↦ |(W s k).S|) '' Icc 0 T) := fun k ↦
        (isCompact_Icc.image_of_continuousOn (hS_cont k).abs).bddAbove
      let BS : ℝ := ∑ k : Fin N, sSup ((fun s ↦ |(W s k).S|) '' Icc 0 T)
      have hsup_nn : ∀ k : Fin N, 0 ≤ sSup ((fun s ↦ |(W s k).S|) '' Icc 0 T) := fun k ↦
        (abs_nonneg _).trans (le_csSup (hBS_bdd k) ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩)
      have hK₀_nn : 0 ≤ P.κ₁ * P.L ^ (-P.γ) * BS :=
        mul_nonneg (mul_nonneg P.hκ₁ (Real.rpow_nonneg P.hL.le _))
          (Finset.sum_nonneg fun k _ ↦ hsup_nn k)
      let K₀ : ℝ := P.κ₁ * P.L ^ (-P.γ) * BS
      have hS_ub : ∀ s ∈ Icc 0 T, ∀ k : Fin N, (W s k).S ≤ BS := fun s hs k ↦
        (le_abs_self _).trans <| (le_csSup (hBS_bdd k) ⟨s, hs, rfl⟩).trans <|
          Finset.single_le_sum (fun m _ ↦ hsup_nn m) (Finset.mem_univ k)
      let V : ℝ → ℝ := fun s ↦ ∑ k : Fin N, negPartSq ((W s k).I)
      let V' : ℝ → ℝ :=
        fun s ↦ ∑ k : Fin N, 2 * min 0 ((W s k).I) * (epidemicDeriv P (W s) (x s) k).I
      have hV_cont : ContinuousOn V (Icc 0 T) :=
        continuousOn_sum _ fun k _ ↦ continuous_negPartSq.comp_continuousOn (hI_cont k)
      have hV_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
        HasDerivWithinAt.fun_sum fun k _ ↦ hasDerivWithinAt_negPartSq_comp (hI_d s hs k)
      have hV_le : ∀ s ∈ Ico 0 T, V' s ≤ -(-(2 * (N : ℝ) * K₀)) * V s := fun s hs ↦ by
        have hs_icc : s ∈ Icc 0 T := Ico_subset_Icc_self hs
        have hterm : ∀ k : Fin N,
            2 * min 0 ((W s k).I) * (epidemicDeriv P (W s) (x s) k).I ≤
              ∑ j : Fin N, K₀ * (negPartSq ((W s k).I) + negPartSq ((W s j).I)) := fun k ↦ by
          rw [epidemicDeriv_I, mul_sub, Finset.mul_sum, Finset.mul_sum]
          have hb_nn : 0 ≤ 2 * min 0 ((W s k).I) * (P.b k * (W s k).I) := by
            rw [show 2 * min 0 (W s k).I * (P.b k * (W s k).I) =
              2 * P.b k * (min 0 (W s k).I * (W s k).I) by ring, min_zero_mul_self]
            exact mul_nonneg (by linarith [P.hb k]) (negPartSq_nonneg _)
          have hsum_j : ∑ j : Fin N, 2 * min 0 ((W s k).I) *
              (P.κ₁ * (interactionWeight P.L P.γ (x s) k j * (W s k).S * (W s j).I)) ≤
              ∑ j : Fin N, K₀ * (negPartSq ((W s k).I) + negPartSq ((W s j).I)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            let c := P.κ₁ * interactionWeight P.L P.γ (x s) k j * (W s k).S
            have hc_nn : 0 ≤ c := mul_nonneg
              (mul_nonneg P.hκ₁ (interactionWeight_nonneg P.hL P.γ (x s) k j))
              (hS_nn s hs_icc k)
            have hc_le : c ≤ K₀ := mul_le_mul
              (mul_le_mul_of_nonneg_left (interactionWeight_le P.hL P.hγ (x s) k j) P.hκ₁)
              (hS_ub s hs_icc k) (hS_nn s hs_icc k)
              (mul_nonneg P.hκ₁ (Real.rpow_nonneg P.hL.le _))
            let mk := -min 0 ((W s k).I)
            let mj := -min 0 ((W s j).I)
            have hmk : 0 ≤ mk := neg_nonneg.mpr (min_le_left 0 _)
            have hmj : 0 ≤ mj := neg_nonneg.mpr (min_le_left 0 _)
            have hij_lb : -mj ≤ (W s j).I := by simp only [mj, neg_neg]; exact min_le_right 0 _
            have hstep1 : 2 * min 0 ((W s k).I) *
                (P.κ₁ * (interactionWeight P.L P.γ (x s) k j * (W s k).S * (W s j).I)) ≤
                c * (2 * mk * mj) := by
              have hmul := mul_le_mul_of_nonpos_left hij_lb
                (mul_nonpos_of_nonpos_of_nonneg (show -2 * mk ≤ 0 by linarith) hc_nn)
              dsimp only [c, mk] at hmul ⊢
              linarith
            have hstep2 : c * (2 * mk * mj) ≤ K₀ * (mk ^ 2 + mj ^ 2) :=
              (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans
                (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (mk - mj)]) hK₀_nn)
            have hsq_eq : mk ^ 2 + mj ^ 2 = negPartSq ((W s k).I) + negPartSq ((W s j).I) := by
              simp only [mk, mj, negPartSq_eq_min_sq]; ring
            exact hstep1.trans (hsq_eq ▸ hstep2)
          linarith
        refine (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).trans_eq ?_
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, V]
        ring
      have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le ht
      have hV0 : V 0 = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm
        (nonneg_iff_negPartSq_le_zero.mp (mem_epidemicSimplex_iff.mp (hW₀ k)).2.2.1)
        (negPartSq_nonneg _)
      rw [hV0, zero_mul] at hVt
      have hi_le : negPartSq ((W t i).I) ≤ V t := Finset.single_le_sum
        (f := fun k ↦ negPartSq ((W t k).I)) (fun _ _ ↦ negPartSq_nonneg _) (Finset.mem_univ i)
      exact nonneg_iff_negPartSq_le_zero.mpr (hi_le.trans hVt)
    have hR_nn : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ (W t i).R := fun t ht i ↦ by
      have hneg_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        (hR_cont i).neg (fun s hs ↦ (hR_d s hs i).neg)
        (fun s hs ↦ by
          simp only [epidemicDeriv_R, zero_mul, neg_zero, neg_nonpos]
          exact mul_nonneg (P.hb i).le (hI_nn s (Ico_subset_Icc_self hs) i)) ht
      simp only [Pi.neg_apply, zero_mul, neg_zero, Real.exp_zero, mul_one,
        neg_le_neg_iff] at hneg_le
      exact (mem_epidemicSimplex_iff.mp (hW₀ i)).2.2.2.2.1.trans hneg_le
    intro t ht i
    exact mem_epidemicSimplex_of_nonneg (hS_nn t ht i) (hI_nn t ht i) (hR_nn t ht i) (hsum t ht i)

/-! ### Lemma 4.1, Theorem 4.1, Corollary 4.1, and Remark 4.1 -/

private lemma is_const_on_Ici_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  have hdiff : DifferentiableOn ℝ f (Ici 0) := fun s hs ↦ (hf s hs).differentiableWithinAt
  have hfd : ∀ s ∈ Ici (0 : ℝ), fderivWithin ℝ f (Ici 0) s = 0 := fun s hs ↦ by
    have hud := (uniqueDiffOn_Ici (0 : ℝ)) s hs
    rw [ContinuousLinearMap.ext_iff]
    intro v
    rw [(hf s hs).hasFDerivWithinAt.fderivWithin hud, ContinuousLinearMap.toSpanSingleton_apply,
      smul_zero, zero_apply]
  exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hdiff hfd ht le_rfl

/-- Nonemptiness of `Finset.univ : Finset (Fin N)` from `P.hN : 2 ≤ N`. -/
lemma FlockInteraction.univ_nonempty {N : ℕ} (P : FlockInteraction N) :
    (Finset.univ : Finset (Fin N)).Nonempty := by
  exact ⟨⟨0, lt_of_lt_of_le zero_lt_two P.hN⟩, Finset.mem_univ _⟩

/-- Sum of initial susceptible probabilities excluding particle `i` is at most `N - 1`. -/
lemma sum_erase_S_le_pred {N : ℕ} {W₀ : Fin N → SIRCompartment}
    (hW₀ : ∀ i, W₀ i ∈ epidemicSimplex) (i : Fin N) :
    (∑ j ∈ Finset.univ.erase i, (W₀ j).S) ≤ (N : ℝ) - 1 := by
  have h1 : (∑ j ∈ Finset.univ.erase i, (W₀ j).S) ≤ ∑ _ ∈ Finset.univ.erase i, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ (mem_epidemicSimplex_iff.mp (hW₀ j)).2.1
  have hcard : (∑ _ ∈ Finset.univ.erase i, (1 : ℝ)) = (N : ℝ) - 1 := by
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.one_le_of_lt i.isLt), Nat.cast_one]
  exact h1.trans_eq hcard

section RelaxationDynamics

variable {N d : ℕ} {P : FlockInteraction N} {W₀ : Fin N → SIRCompartment}
  {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {W : ℝ → Fin N → SIRCompartment}
  {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}

/-- Every particle's epidemic vector `W t i` remains in `epidemicSimplex` for all `t ≥ 0`. -/
lemma IsSIRFlockSolution.mem_simplex (hSol : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin N) : W t i ∈ epidemicSimplex := by
  exact mem_epidemicSimplex_on_Icc ht
    (fun k ↦ by rw [hSol.W_zero]; exact hSol.init_mem_simplex k)
    (hSol.continuousOn_W.mono Icc_subset_Ici_self)
    (hSol.continuousOn_x.mono Icc_subset_Ici_self)
    (fun s hs k ↦ (hSol.hasDerivWithinAt_W hs.1 k).mono Icc_subset_Ici_self)
    t ⟨ht, le_rfl⟩ i

/-- **Lemma 4.1 (`\label{L4.1}`, `\eqref{NNN-0}`)**: Along any global classical solution `(W, x)` of
the SIR-flock system `\eqref{A-1}`, `W t i ∈ epidemicSimplex` holds for all `t ≥ 0` and `i`,
`(d/dt) ∑ i, x t i = 0` holds for all `t > 0`, and `∑ i, x t i = ∑ i, x₀ i` holds for all
`t ≥ 0`. -/
theorem lemma_4_1 (hSol : IsSIRFlockSolution P W₀ x₀ W x) :
    (∀ t ≥ 0, ∀ i : Fin N, W t i ∈ epidemicSimplex) ∧
      (∀ t > 0, HasDerivAt (fun s ↦ ∑ i : Fin N, x s i) 0 t) ∧
      (∀ t ≥ 0, ∑ i : Fin N, x t i = ∑ i : Fin N, x₀ i) := by
  refine ⟨fun t ht i ↦ hSol.mem_simplex ht i, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (HasDerivAt.fun_sum fun i _ ↦ hSol.hasDerivAt_x ht i).congr_deriv
      (sum_posDeriv_eq_zero P (W t) (x t))
  · have hderiv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ ∑ i : Fin N, x u i) 0 (Ici 0) s := fun s hs ↦
      (HasDerivWithinAt.fun_sum fun i _ ↦ hSol.hasDerivWithinAt_x hs i).congr_deriv
        (sum_posDeriv_eq_zero P (W s) (x s))
    rw [is_const_on_Ici_of_hasDerivWithinAt_zero hderiv ht, hSol.x_zero]

/-- Susceptible probability `(W t i).S` is non-increasing on `[0, ∞)`. -/
lemma IsSIRFlockSolution.antitoneOn_S (hSol : IsSIRFlockSolution P W₀ x₀ W x) (i : Fin N) :
    AntitoneOn (fun t ↦ (W t i).S) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hSol.continuousOn_S i)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [interior_Ici] at hs; exact (hSol.hasDerivAt_S hs i).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hs
    rw [(hSol.hasDerivAt_S hs i).deriv, neg_nonpos]
    refine mul_nonneg P.hκ₁ (Finset.sum_nonneg fun j _ ↦ ?_)
    have hi := mem_epidemicSimplex_iff.mp (hSol.mem_simplex hs.le i)
    have hj := mem_epidemicSimplex_iff.mp (hSol.mem_simplex hs.le j)
    exact mul_nonneg (mul_nonneg (interactionWeight_nonneg P.hL P.γ (x s) i j) hi.1) hj.2.2.1

/-- Recovered probability `(W t i).R` is non-decreasing on `[0, ∞)`. -/
lemma IsSIRFlockSolution.monotoneOn_R (hSol : IsSIRFlockSolution P W₀ x₀ W x) (i : Fin N) :
    MonotoneOn (fun t ↦ (W t i).R) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hSol.continuousOn_R i)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [interior_Ici] at hs; exact (hSol.hasDerivAt_R hs i).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hs
    rw [(hSol.hasDerivAt_R hs i).deriv]
    exact mul_nonneg (P.hb i).le (mem_epidemicSimplex_iff.mp (hSol.mem_simplex hs.le i)).2.2.1

/-- Interval integrability of `(W · i).I` on `[0, T]` for `0 ≤ T`. -/
lemma IsSIRFlockSolution.intervalIntegrable_I (hSol : IsSIRFlockSolution P W₀ x₀ W x) {T : ℝ}
    (hT : 0 ≤ T) (i : Fin N) : IntervalIntegrable (fun t ↦ (W t i).I) MeasureTheory.volume 0 T := by
  refine ((hSol.continuousOn_I i).mono ?_).intervalIntegrable
  rw [uIcc_of_le hT]; exact Icc_subset_Ici_self

/-- Recovery integral identity `P.b i * ∫ t in 0..T, (W t i).I = (W T i).R - (W₀ i).R`. -/
lemma IsSIRFlockSolution.mul_integral_I_eq_R_sub (hSol : IsSIRFlockSolution P W₀ x₀ W x) {T : ℝ}
    (hT : 0 ≤ T) (i : Fin N) : P.b i * (∫ t in 0..T, (W t i).I) = (W T i).R - (W₀ i).R := by
  have hint := (hSol.intervalIntegrable_I hT i).const_mul (P.b i)
  have hftc : (∫ t in 0..T, P.b i * (W t i).I) = (W T i).R - (W 0 i).R := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun t ↦ (W t i).R)
      (f' := fun t ↦ P.b i * (W t i).I) ?_ ?_ hint
    · rw [uIcc_of_le hT]; exact (hSol.continuousOn_R i).mono Icc_subset_Ici_self
    · intro t ht; rw [min_eq_left hT, max_eq_right hT] at ht
      exact (hSol.hasDerivAt_R ht.1 i).hasDerivWithinAt
  rw [← intervalIntegral.integral_const_mul, hftc, hSol.W_zero]

/-- Finite-horizon infection integral bound `∫ t in 0..T, (W t i).I ≤ 1 / P.b i` for `0 ≤ T`. -/
lemma IsSIRFlockSolution.integral_I_le_one_div_b (hSol : IsSIRFlockSolution P W₀ x₀ W x) {T : ℝ}
    (hT : 0 ≤ T) (i : Fin N) : (∫ t in 0..T, (W t i).I) ≤ 1 / P.b i := by
  rw [le_div_iff₀' (P.hb i), hSol.mul_integral_I_eq_R_sub hT i]
  have hWT := mem_epidemicSimplex_iff.mp (hSol.mem_simplex hT i)
  have hW₀ := mem_epidemicSimplex_iff.mp (hSol.init_mem_simplex i)
  linarith [hWT.2.2.2.2.2.1, hW₀.2.2.2.2.1]

/-- **Theorem 4.1, Part 1**: Along any global classical solution `(W, x)` of
`\eqref{A-1}`, each `S_i` is antitone on `[0, ∞)`, each `R_i` is monotone on `[0, ∞)`,
`∫ t in 0..T, (W t i).I ≤ 1 / P.b i` holds for all `T ≥ 0`, and there exist asymptotic constants
`S_inf, R_inf : Fin N → ℝ` such that `(S_inf i, 0, R_inf i) ∈ epidemicSimplex` and
`W t i → (S_inf i, 0, R_inf i)` as `t → +∞` for all `i`. -/
theorem theorem_4_1_relaxation (hSol : IsSIRFlockSolution P W₀ x₀ W x) :
    (∀ i, AntitoneOn (fun t ↦ (W t i).S) (Ici 0)) ∧
      (∀ i, MonotoneOn (fun t ↦ (W t i).R) (Ici 0)) ∧
      (∀ T ≥ 0, ∀ i, IntervalIntegrable (fun t ↦ (W t i).I) MeasureTheory.volume 0 T ∧
        (∫ t in 0..T, (W t i).I) ≤ 1 / P.b i) ∧
      ∃ S_inf R_inf : Fin N → ℝ,
        (∀ i, (S_inf i, (0 : ℝ), R_inf i) ∈ epidemicSimplex) ∧
        ∀ i, Tendsto (fun t ↦ W t i) atTop (𝓝 (S_inf i, 0, R_inf i)) := by
  refine ⟨hSol.antitoneOn_S, hSol.monotoneOn_R,
    fun T hT i ↦ ⟨hSol.intervalIntegrable_I hT i, hSol.integral_I_le_one_div_b hT i⟩, ?_⟩
  let S_inf : Fin N → ℝ := fun i ↦ ⨅ t : ↥(Ici (0 : ℝ)), (W t i).S
  let R_inf : Fin N → ℝ := fun i ↦ ⨆ t : ↥(Ici (0 : ℝ)), (W t i).R
  have hS_lim : ∀ i, Tendsto (fun t ↦ (W t i).S) atTop (𝓝 (S_inf i)) := fun i ↦
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici (hSol.antitoneOn_S i)
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht i)).1⟩
  have hR_lim : ∀ i, Tendsto (fun t ↦ (W t i).R) atTop (𝓝 (R_inf i)) := fun i ↦
    TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici (hSol.monotoneOn_R i)
      ⟨1, by
        rintro _ ⟨t, ht, rfl⟩
        exact (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht i)).2.2.2.2.2.1⟩
  have hI_lim : ∀ i, Tendsto (fun t ↦ (W t i).I) atTop (𝓝 0) := fun i ↦ by
    let C : ℝ := P.κ₁ * (N : ℝ) * P.L ^ (-P.γ) + P.b i
    have hC_nn : 0 ≤ C := add_nonneg
      (mul_nonneg (mul_nonneg P.hκ₁ (Nat.cast_nonneg N)) (Real.rpow_nonneg P.hL.le _)) (P.hb i).le
    have hI_uc : UniformContinuousOn (fun t ↦ (W t i).I) (Ici 0) := by
      refine ((convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (C := Real.toNNReal C)
        (f' := fun t ↦ P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ (x t) i j *
          (W t i).S * (W t j).I - P.b i * (W t i).I)
        (fun t ht ↦ hSol.hasDerivWithinAt_I ht i) (fun t ht ↦ ?_)).uniformContinuousOn
      refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnNorm, Real.coe_toNNReal C hC_nn, Real.norm_eq_abs, abs_le]
      have hi := mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht i)
      have hflux_nn : 0 ≤ P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ (x t) i j *
          (W t i).S * (W t j).I :=
        mul_nonneg P.hκ₁ <| Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (mul_nonneg (interactionWeight_nonneg P.hL P.γ (x t) i j) hi.1)
          (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht j)).2.2.1
      have hflux_le : P.κ₁ * (∑ j : Fin N, interactionWeight P.L P.γ (x t) i j *
          (W t i).S * (W t j).I) ≤ P.κ₁ * (N : ℝ) * P.L ^ (-P.γ) := by
        have hsum_le : (∑ j : Fin N, interactionWeight P.L P.γ (x t) i j *
            (W t i).S * (W t j).I) ≤ ∑ _ : Fin N, P.L ^ (-P.γ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht j)
          exact (mul_le_of_le_one_right
            (mul_nonneg (interactionWeight_nonneg P.hL P.γ (x t) i j) hi.1) hj.2.2.2.1).trans
            ((mul_le_of_le_one_right (interactionWeight_nonneg P.hL P.γ (x t) i j) hi.2.1).trans
              (interactionWeight_le P.hL P.hγ (x t) i j))
        exact (mul_le_mul_of_nonneg_left (hsum_le.trans_eq (by simp)) P.hκ₁).trans_eq
          (mul_assoc _ _ _).symm
      have hbI_nn : 0 ≤ P.b i * (W t i).I := mul_nonneg (P.hb i).le hi.2.2.1
      have hbI_le : P.b i * (W t i).I ≤ P.b i := mul_le_of_le_one_right (P.hb i).le hi.2.2.2.1
      dsimp only [C]; exact ⟨by linarith, by linarith⟩
    have hbI_uc : UniformContinuousOn (fun t ↦ P.b i * (W t i).I) (Ici 0) :=
      (ContinuousLinearMap.lsmul ℝ ℝ (P.b i)).uniformContinuous.comp_uniformContinuousOn hI_uc
    have hbI_lim : Tendsto (fun t ↦ P.b i * (W t i).I) atTop (𝓝 0) :=
      ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt (hSol.continuousOn_R i)
        (hR_lim i) (fun t ht ↦ (hSol.hasDerivWithinAt_R ht i).mono (Ici_subset_Ici.mpr ht))
        hbI_uc
    have hmul := hbI_lim.const_mul (P.b i)⁻¹
    simp only [mul_zero] at hmul
    exact hmul.congr fun t ↦ by rw [← mul_assoc, inv_mul_cancel₀ (P.hb i).ne', one_mul]
  refine ⟨S_inf, R_inf, fun i ↦ ?_,
    fun i ↦ (hS_lim i).prodMk_nhds ((hI_lim i).prodMk_nhds (hR_lim i))⟩
  have hS_nn : 0 ≤ S_inf i := ge_of_tendsto (hS_lim i) <| eventually_atTop.mpr
    ⟨0, fun t ht ↦ (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht i)).1⟩
  have hR_nn : 0 ≤ R_inf i := ge_of_tendsto (hR_lim i) <| eventually_atTop.mpr
    ⟨0, fun t ht ↦ (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht i)).2.2.2.2.1⟩
  have hsum_lim : Tendsto (fun t ↦ (W t i).S + (W t i).I + (W t i).R) atTop
      (𝓝 (S_inf i + 0 + R_inf i)) := ((hS_lim i).add (hI_lim i)).add (hR_lim i)
  have hsum_const : Tendsto (fun t ↦ (W t i).S + (W t i).I + (W t i).R) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| eventually_atTop.mpr
      ⟨0, fun t ht ↦ ((mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht i)).2.2.2.2.2.2).symm⟩
  exact mem_epidemicSimplex_of_nonneg hS_nn le_rfl hR_nn (tendsto_nhds_unique hsum_lim hsum_const)

private lemma sum_epidemicDeriv_I_le (hSol : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i : Fin N, (epidemicDeriv P (W t) (x t) i).I) ≤
      ∑ i : Fin N, ((P.κ₁ / P.L ^ P.γ) * (∑ j ∈ Finset.univ.erase i, (W₀ j).S) - P.b i) *
        (W t i).I := by
  simp_rw [epidemicDeriv_I]
  rw [Finset.sum_sub_distrib]
  have hflux : (∑ k : Fin N, P.κ₁ * ∑ j : Fin N,
      interactionWeight P.L P.γ (x t) k j * (W t k).S * (W t j).I) ≤
      ∑ i : Fin N, (P.κ₁ / P.L ^ P.γ) * (∑ k ∈ Finset.univ.erase i, (W₀ k).S) * (W t i).I := by
    have hstep1 : (∑ k : Fin N, P.κ₁ * ∑ j : Fin N,
        interactionWeight P.L P.γ (x t) k j * (W t k).S * (W t j).I) ≤
        ∑ k : Fin N, P.κ₁ * ∑ j ∈ Finset.univ.erase k,
          (P.L ^ P.γ)⁻¹ * (W₀ k).S * (W t j).I := by
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ P.hκ₁
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        interactionWeight_self, zero_mul, zero_mul, zero_add]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hk_nn : 0 ≤ (W t k).S := (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht k)).1
      have hj_nn : 0 ≤ (W t j).I := (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht j)).2.2.1
      have hk_le : (W t k).S ≤ (W₀ k).S := by
        have hmono := hSol.antitoneOn_S k (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
        dsimp only at hmono; rwa [hSol.W_zero] at hmono
      have ha_le : interactionWeight P.L P.γ (x t) k j ≤ (P.L ^ P.γ)⁻¹ := by
        rw [← Real.rpow_neg P.hL.le]; exact interactionWeight_le P.hL P.hγ (x t) k j
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ha_le hk_le hk_nn (inv_nonneg.mpr (Real.rpow_nonneg P.hL.le _))) hj_nn
    refine hstep1.trans_eq ?_
    have hite_L : ∀ k : Fin N, (∑ j ∈ Finset.univ.erase k,
        (P.L ^ P.γ)⁻¹ * (W₀ k).S * (W t j).I) =
        ∑ j : Fin N, if j = k then 0 else (P.L ^ P.γ)⁻¹ * (W₀ k).S * (W t j).I := fun k ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
    simp_rw [hite_L, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, mul_zero, zero_add, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [(Finset.ne_of_mem_erase hk).symm, ↓reduceIte]; ring
  have hrhs : (∑ i : Fin N, (P.κ₁ / P.L ^ P.γ) * (∑ k ∈ Finset.univ.erase i, (W₀ k).S) *
      (W t i).I) - (∑ i : Fin N, P.b i * (W t i).I) =
      ∑ i : Fin N, ((P.κ₁ / P.L ^ P.γ) * (∑ j ∈ Finset.univ.erase i, (W₀ j).S) - P.b i) *
        (W t i).I := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Corollary 4.1 (`\eqref{New-2}`)**: Under the relaxed recovery condition
`∀ i, (P.κ₁ / P.L ^ P.γ) * (∑ j ∈ Finset.univ.erase i, (W₀ j).S) < P.b i`, the rate
`lam' := min_i (b^i - (κ₁ / L^γ) ∑_{j ≠ i} S_j^0)` is strictly positive and the total infection
`∑ i, (W t i).I` decays exponentially at rate `lam'`. -/
theorem corollary_4_1 (hSol : IsSIRFlockSolution P W₀ x₀ W x)
    (hb : ∀ i : Fin N, (P.κ₁ / P.L ^ P.γ) * (∑ j ∈ Finset.univ.erase i, (W₀ j).S) < P.b i) :
    let lam' := Finset.univ.inf' P.univ_nonempty
      (fun i ↦ P.b i - (P.κ₁ / P.L ^ P.γ) * ∑ j ∈ Finset.univ.erase i, (W₀ j).S)
    0 < lam' ∧
      ∀ t ≥ 0, (∑ i : Fin N, (W t i).I) ≤ (∑ i : Fin N, (W₀ i).I) * Real.exp (-lam' * t) := by
  intro lam'
  have hlam'_pos : 0 < lam' := (Finset.lt_inf'_iff P.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (hb i)
  refine ⟨hlam'_pos, fun t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ ∑ i : Fin N, (W s i).I
  let V' : ℝ → ℝ := fun s ↦ ∑ i : Fin N, (epidemicDeriv P (W s) (x s) i).I
  have hV_cont : ContinuousOn V (Ici 0) := continuousOn_sum _ fun i _ ↦ hSol.continuousOn_I i
  have hV_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    HasDerivWithinAt.fun_sum fun i _ ↦
      ((hSol.hasDerivWithinAt_I hs i).mono (Ici_subset_Ici.mpr hs)).congr_deriv
        (epidemicDeriv_I P (W s) (x s) i).symm
  have hV_le : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -lam' * V s := fun s hs ↦ by
    refine (sum_epidemicDeriv_I_le hSol hs).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinf_le : lam' ≤ P.b i - (P.κ₁ / P.L ^ P.γ) * ∑ j ∈ Finset.univ.erase i, (W₀ j).S :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hI_nn : 0 ≤ (W s i).I := (mem_epidemicSimplex_iff.mp (hSol.mem_simplex hs i)).2.2.1
    exact mul_le_mul_of_nonneg_right (by linarith) hI_nn
  simpa only [V, hSol.W_zero, sub_zero] using
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_d hV_le ht

/-- **Theorem 4.1, Part 2 (`\label{T4.1}`, `\eqref{New-1}`)**: Under the recovery threshold
`∀ i, P.κ₁ * (N - 1) / P.L ^ P.γ < P.b i`, the decay rate
`lam := min_i b^i - κ₁ (N - 1) / L^γ` is strictly positive, the sharper bound
`∑ i, (W t i).I ≤ (∑ i, (W₀ i).I) * exp (-lam * t)` holds for all `t ≥ 0`, and consequently
`|(1 / N) * ∑ i, (W t i).I| ≤ exp (-lam * t)` holds for all `t ≥ 0`. -/
theorem theorem_4_1_exp_decay (hSol : IsSIRFlockSolution P W₀ x₀ W x)
    (hb : ∀ i : Fin N, P.κ₁ * ((N : ℝ) - 1) / P.L ^ P.γ < P.b i) :
    let lam := Finset.univ.inf' P.univ_nonempty P.b - P.κ₁ * ((N : ℝ) - 1) / P.L ^ P.γ
    0 < lam ∧
      (∀ t ≥ 0, |(1 / (N : ℝ)) * ∑ i : Fin N, (W t i).I| ≤ Real.exp (-lam * t)) ∧
      (∀ t ≥ 0, (∑ i : Fin N, (W t i).I) ≤ (∑ i : Fin N, (W₀ i).I) * Real.exp (-lam * t)) := by
  intro lam
  have hlam_pos : 0 < lam :=
    sub_pos.mpr ((Finset.lt_inf'_iff P.univ_nonempty).mpr fun i _ ↦ hb i)
  have hcoef_nn : 0 ≤ P.κ₁ / P.L ^ P.γ := div_nonneg P.hκ₁ (Real.rpow_pos_of_pos P.hL P.γ).le
  have hSi_le : ∀ i : Fin N,
      (P.κ₁ / P.L ^ P.γ) * (∑ j ∈ Finset.univ.erase i, (W₀ j).S) ≤
        P.κ₁ * ((N : ℝ) - 1) / P.L ^ P.γ := fun i ↦
    (mul_le_mul_of_nonneg_left (sum_erase_S_le_pred hSol.init_mem_simplex i) hcoef_nn).trans_eq
      (div_mul_eq_mul_div _ _ _)
  have hb_relax :
      ∀ i : Fin N, (P.κ₁ / P.L ^ P.γ) * (∑ j ∈ Finset.univ.erase i, (W₀ j).S) < P.b i :=
    fun i ↦ (hSi_le i).trans_lt (hb i)
  have hcor := (corollary_4_1 hSol hb_relax).2
  have hlam_le : lam ≤ Finset.univ.inf' P.univ_nonempty
      (fun i ↦ P.b i - (P.κ₁ / P.L ^ P.γ) * ∑ j ∈ Finset.univ.erase i, (W₀ j).S) := by
    rw [Finset.le_inf'_iff]
    intro i _
    have hbi : Finset.univ.inf' P.univ_nonempty P.b ≤ P.b i :=
      Finset.inf'_le P.b (Finset.mem_univ i)
    have hSi := hSi_le i
    dsimp only [lam]; linarith
  have hsum_decay : ∀ t ≥ 0,
      (∑ i : Fin N, (W t i).I) ≤ (∑ i : Fin N, (W₀ i).I) * Real.exp (-lam * t) := fun t ht ↦ by
    have hinit_nn : 0 ≤ ∑ i : Fin N, (W₀ i).I :=
      Finset.sum_nonneg fun i _ ↦ (mem_epidemicSimplex_iff.mp (hSol.init_mem_simplex i)).2.2.1
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlam_le) ht)
    exact (hcor t ht).trans (mul_le_mul_of_nonneg_left hexp_le hinit_nn)
  refine ⟨hlam_pos, fun t ht ↦ ?_, hsum_decay⟩
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  have hsum_nn : 0 ≤ ∑ i : Fin N, (W t i).I :=
    Finset.sum_nonneg fun i _ ↦ (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht i)).2.2.1
  have hinit_le_N : (∑ i : Fin N, (W₀ i).I) ≤ (N : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦
      (mem_epidemicSimplex_iff.mp (hSol.init_mem_simplex i)).2.2.2.1).trans_eq (by simp)
  rw [abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hN_pos.le) hsum_nn)]
  calc (1 / (N : ℝ)) * (∑ i : Fin N, (W t i).I)
      ≤ (1 / (N : ℝ)) * ((∑ i : Fin N, (W₀ i).I) * Real.exp (-lam * t)) :=
        mul_le_mul_of_nonneg_left (hsum_decay t ht) (one_div_nonneg.mpr hN_pos.le)
    _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * Real.exp (-lam * t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hinit_le_N (Real.exp_pos _).le)
          (one_div_nonneg.mpr hN_pos.le)
    _ = Real.exp (-lam * t) := by field_simp [hN_pos.ne']

/-- **Theorem 4.1**: Complete Section 4 epidemic relaxation theorem combining
unconditional convergence to a disease-free state `(S_inf i, 0, R_inf i) ∈ epidemicSimplex` (with
monotonicity of `S_i`, `R_i` and integral bound `∫ t in 0..T, (W t i).I ≤ 1 / P.b i`) and
exponential decay under condition `\eqref{New-1}`. -/
theorem theorem_4_1 (hSol : IsSIRFlockSolution P W₀ x₀ W x) :
    ((∀ i, AntitoneOn (fun t ↦ (W t i).S) (Ici 0)) ∧
      (∀ i, MonotoneOn (fun t ↦ (W t i).R) (Ici 0)) ∧
      (∀ T ≥ 0, ∀ i, IntervalIntegrable (fun t ↦ (W t i).I) MeasureTheory.volume 0 T ∧
        (∫ t in 0..T, (W t i).I) ≤ 1 / P.b i) ∧
      ∃ S_inf R_inf : Fin N → ℝ,
        (∀ i, (S_inf i, (0 : ℝ), R_inf i) ∈ epidemicSimplex) ∧
        ∀ i, Tendsto (fun t ↦ W t i) atTop (𝓝 (S_inf i, 0, R_inf i))) ∧
    ((∀ i : Fin N, P.κ₁ * ((N : ℝ) - 1) / P.L ^ P.γ < P.b i) →
      let lam := Finset.univ.inf' P.univ_nonempty P.b - P.κ₁ * ((N : ℝ) - 1) / P.L ^ P.γ
      0 < lam ∧
        (∀ t ≥ 0, |(1 / (N : ℝ)) * ∑ i : Fin N, (W t i).I| ≤ Real.exp (-lam * t)) ∧
        (∀ t ≥ 0, (∑ i : Fin N, (W t i).I) ≤ (∑ i : Fin N, (W₀ i).I) * Real.exp (-lam * t))) := by
  exact ⟨theorem_4_1_relaxation hSol, theorem_4_1_exp_decay hSol⟩

end RelaxationDynamics

/-- **Remark 4.1 (`SIR.tex` lines 827–831)**: For any initial epidemic configuration
`W₀ : Fin N → SIRCompartment` in `epidemicSimplex`, `∑ j ≠ i, (W₀ j).S ≤ N - 1` holds for all `i`,
`max_i ∑ j ≠ i, (W₀ j).S ≤ N - 1`, and therefore recovery condition `\eqref{New-1}` implies both
the uniform `\eqref{New-2}` inequality `min_i b^i > (κ₁ / L^γ) max_i ∑_{j ≠ i} S_j^0` and the
pointwise condition of `corollary_4_1`. -/
theorem remark_4_1 {N : ℕ} (P : FlockInteraction N) {W₀ : Fin N → SIRCompartment}
    (hW₀ : ∀ i, W₀ i ∈ epidemicSimplex) :
    (∀ i : Fin N, (∑ j ∈ Finset.univ.erase i, (W₀ j).S) ≤ (N : ℝ) - 1) ∧
      Finset.univ.sup' P.univ_nonempty (fun i ↦ ∑ j ∈ Finset.univ.erase i, (W₀ j).S) ≤
        (N : ℝ) - 1 ∧
      ((∀ i : Fin N, P.κ₁ * ((N : ℝ) - 1) / P.L ^ P.γ < P.b i) →
        (P.κ₁ / P.L ^ P.γ) * Finset.univ.sup' P.univ_nonempty
            (fun i ↦ ∑ j ∈ Finset.univ.erase i, (W₀ j).S) <
          Finset.univ.inf' P.univ_nonempty P.b ∧
          ∀ i : Fin N, (P.κ₁ / P.L ^ P.γ) * (∑ j ∈ Finset.univ.erase i, (W₀ j).S) < P.b i) := by
  have hpt : ∀ i : Fin N, (∑ j ∈ Finset.univ.erase i, (W₀ j).S) ≤ (N : ℝ) - 1 :=
    sum_erase_S_le_pred hW₀
  have hsup : Finset.univ.sup' P.univ_nonempty (fun i ↦ ∑ j ∈ Finset.univ.erase i, (W₀ j).S) ≤
      (N : ℝ) - 1 := Finset.sup'_le P.univ_nonempty _ fun i _ ↦ hpt i
  refine ⟨hpt, hsup, fun hNew1 ↦ ?_⟩
  have hcoef_nn : 0 ≤ P.κ₁ / P.L ^ P.γ := div_nonneg P.hκ₁ (Real.rpow_pos_of_pos P.hL P.γ).le
  have hinf : P.κ₁ * ((N : ℝ) - 1) / P.L ^ P.γ < Finset.univ.inf' P.univ_nonempty P.b :=
    (Finset.lt_inf'_iff P.univ_nonempty).mpr fun i _ ↦ hNew1 i
  have hsup_mul : (P.κ₁ / P.L ^ P.γ) * Finset.univ.sup' P.univ_nonempty
      (fun i ↦ ∑ j ∈ Finset.univ.erase i, (W₀ j).S) ≤ P.κ₁ * ((N : ℝ) - 1) / P.L ^ P.γ :=
    (mul_le_mul_of_nonneg_left hsup hcoef_nn).trans_eq (div_mul_eq_mul_div _ _ _)
  refine ⟨hsup_mul.trans_lt hinf, fun i ↦ ?_⟩
  exact ((mul_le_mul_of_nonneg_left (hpt i) hcoef_nn).trans_eq
    (div_mul_eq_mul_div _ _ _)).trans_lt (hNew1 i)

end Papers.arxiv_2110_15539

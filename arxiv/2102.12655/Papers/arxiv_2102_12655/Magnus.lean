module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12655.MatrixLog
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# Magnus Expansion and Effective Hamiltonian Bounds (Lemma 2)

This module proves Lemma 2 (Magnus expansion bounds on the effective Hamiltonian $\widetilde{H}(s)$
and its derivative $\widetilde{H}'(s)$), sharp asymptotic constants from Appendix B, and the
single-step and multi-step Lie–Trotter operator error bounds from Changhao Yi and Elizabeth
Crosson, *Spectral Analysis of Product Formulas for Quantum Simulation* (`arXiv:2102.12655`),
unconditionally under standard Lean axioms.

## Main results

* `effectiveHamiltonian_props`: Hermiticity and generator identity $\exp(-i s \widetilde{H}(s))
  = T(s)$ for small steps.
* `magnus_effectiveHamiltonian_bounds` and `magnus_effectiveHamiltonian_sharp`: Lemma 2
  (`main.tex:147-155`, Appendix B `main.tex:472-512`), proving the second-order expansion of
  $\widetilde{H}(s)$ and explicit bounds on $\|\widetilde{H}(s) - H\|$ and $\|\widetilde{H}'(s)\|$.
* `singleStepOpError_le_magnus` and `trotterOpError_le_magnus`: operator-norm Trotter error
  bounds $\delta = \|T(\delta t) - U(\delta t)\| \le \frac{4}{3} h \delta t^2$ and
  $\Delta = \|T(\delta t)^L - U(L \delta t)\| \le \frac{4}{3} L h \delta t^2$.
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator ContDiff

section Lemma2Magnus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable local instance instL2OpNormedAlgebraRealMagnus :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private noncomputable local instance instL2OpNormedAlgebraRatMagnus :
    NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  TauCeti.normedAlgebraRatOfReal

/-- For small `s ≥ 0`, `effectiveHamiltonian H s` is Hermitian and satisfies
`exp(-i s H̃(s)) = T(s)`. -/
theorem effectiveHamiltonian_props {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {s : ℝ} (hs0 : 0 ≤ s)
    (hsmall : s * (‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2) < 2 / 5) :
    (effectiveHamiltonian H s).IsHermitian ∧
    exactEvolution (effectiveHamiltonian H s) s = trotterStep H s := by
  by_cases hs : s = 0
  · subst hs
    refine ⟨?_, ?_⟩
    · rw [effectiveHamiltonian_zero]; exact isHermitian_hamiltonianSum hH
    · simp
  · have hT_norm : ‖trotterStep H s - 1‖ < 2 / 5 := by
      have h1 := norm_trotterStep_sub_one_le hH s
      rw [abs_of_nonneg hs0] at h1
      linarith
    have hlt1 : ‖trotterStep H s - 1‖ < 1 := by linarith
    have hskew := skewHermitian_log_of_unitary (trotterStep_mem_unitaryGroup hH s) hT_norm
    refine ⟨?_, ?_⟩
    · rw [effectiveHamiltonian_of_ne_zero H hs, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        hskew, smul_neg, ← neg_smul]
      congr 1
      simp [div_eq_mul_inv]
    · rw [exactEvolution_eq, effectiveHamiltonian_of_ne_zero H hs, smul_smul]
      have hc : (-Complex.I * (s : ℂ)) * (Complex.I / (s : ℂ)) = 1 := by
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
        field_simp [hsc]
        simp [Complex.I_sq]
      rw [hc, one_smul]
      exact exp_log_of_norm_sub_one_lt_one hlt1

private theorem magnus_log_deriv_bounds {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁)
    (hδ₁_small : δ₁ * (‖hamiltonianSum H‖ + alphaParam H * δ₁ + betaParam H * δ₁ ^ 2) ≤ 1 / 32) :
    NormedSpace.log (trotterStep H 0) = 0 ∧
    (∀ s : ℝ, |s| ≤ δ₁ → DifferentiableAt ℝ (fun u => NormedSpace.log (trotterStep H u)) s) ∧
    ContinuousOn (deriv (fun u => NormedSpace.log (trotterStep H u))) (Set.Icc (-δ₁) δ₁) ∧
    (∀ s : ℝ, |s| ≤ δ₁ →
      ‖deriv (fun u => NormedSpace.log (trotterStep H u)) s -
        (-Complex.I • ∑ m : Fin Γ,
          (trotterSuffix H (m + 1) s)ᴴ * H m * trotterSuffix H (m + 1) s)‖ ≤
      4 * |s| * (‖hamiltonianSum H‖ + alphaParam H * |s| + betaParam H * s ^ 2) *
        (alphaParam H * |s| + betaParam H * s ^ 2)) := by
  set Hsum := hamiltonianSum H
  set α := alphaParam H
  set β := betaParam H
  have hα0 : 0 ≤ α := alphaParam_nonneg H
  have hβ0 : 0 ≤ β := betaParam_nonneg H
  set X : ℝ → Matrix ι ι ℂ := fun s => NormedSpace.log (trotterStep H s)
  set E_R : ℝ → Matrix ι ι ℂ := fun u =>
    ∑ m : Fin Γ, (trotterSuffix H (m + 1) u)ᴴ * H m * trotterSuffix H (m + 1) u
  set A : ℝ → Matrix ι ι ℂ := fun u => -Complex.I • E_R u
  have hT_bound : ∀ s : ℝ, |s| ≤ δ₁ →
      ‖trotterStep H s - 1‖ ≤ |s| * (‖Hsum‖ + α * |s| + β * s ^ 2) := fun s _ =>
    norm_trotterStep_sub_one_le hH s
  have hT_le_32 : ∀ s : ℝ, |s| ≤ δ₁ → ‖trotterStep H s - 1‖ ≤ 1 / 32 := by
    intro s hs
    have hs2 : s ^ 2 ≤ δ₁ ^ 2 := by
      rw [← sq_abs s, ← sq_abs δ₁, abs_of_pos hδ₁_pos]
      exact pow_le_pow_left₀ (abs_nonneg s) hs 2
    calc
      ‖trotterStep H s - 1‖ ≤ |s| * (‖Hsum‖ + α * |s| + β * s ^ 2) := hT_bound s hs
      _ ≤ δ₁ * (‖Hsum‖ + α * δ₁ + β * δ₁ ^ 2) :=
          mul_le_mul hs (by nlinarith) (by positivity) hδ₁_pos.le
      _ ≤ 1 / 32 := hδ₁_small
  have hT_lt1 : ∀ s : ℝ, |s| ≤ δ₁ → ‖trotterStep H s - 1‖ < 1 := fun s hs => by
    linarith [hT_le_32 s hs]
  have hX_norm : ∀ s : ℝ, |s| ≤ δ₁ →
      ‖X s‖ ≤ (32 / 31 : ℝ) * |s| * (‖Hsum‖ + α * |s| + β * s ^ 2) := by
    intro s hs
    have h1 := norm_log_le_of_norm_sub_one_lt_one (hT_lt1 s hs)
    have h32 := hT_le_32 s hs
    have hden : (31 / 32 : ℝ) ≤ 1 - ‖trotterStep H s - 1‖ := by linarith
    calc
      ‖X s‖ ≤ ‖trotterStep H s - 1‖ / (1 - ‖trotterStep H s - 1‖) := h1
      _ ≤ ‖trotterStep H s - 1‖ / (31 / 32 : ℝ) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
      _ = (32 / 31 : ℝ) * ‖trotterStep H s - 1‖ := by ring
      _ ≤ (32 / 31 : ℝ) * (|s| * (‖Hsum‖ + α * |s| + β * s ^ 2)) :=
          mul_le_mul_of_nonneg_left (hT_bound s hs) (by positivity)
      _ = (32 / 31 : ℝ) * |s| * (‖Hsum‖ + α * |s| + β * s ^ 2) := by ring
  have hX_le_31 : ∀ s : ℝ, |s| ≤ δ₁ → ‖X s‖ ≤ 1 / 31 := by
    intro s hs
    have hs2 : s ^ 2 ≤ δ₁ ^ 2 := by
      rw [← sq_abs s, ← sq_abs δ₁, abs_of_pos hδ₁_pos]
      exact pow_le_pow_left₀ (abs_nonneg s) hs 2
    have h1 := hX_norm s hs
    have h2 : |s| * (‖Hsum‖ + α * |s| + β * s ^ 2) ≤ 1 / 32 :=
      (mul_le_mul hs (by nlinarith) (by positivity) hδ₁_pos.le).trans hδ₁_small
    linarith
  have hT_diff : ∀ s : ℝ, DifferentiableAt ℝ (trotterStep H) s := fun s =>
    (hasDerivAt_trotterStep_right_ode hH s).differentiableAt
  have hX_diff : ∀ s : ℝ, |s| ≤ δ₁ → DifferentiableAt ℝ X s := by
    intro s hs
    have hlog_d : DifferentiableAt ℝ (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (trotterStep H s) :=
      (contDiffAt_log_of_norm_sub_one_lt_one (k := 1) (hT_lt1 s hs)).differentiableAt (by norm_num)
    exact hlog_d.comp s (hT_diff s)
  have hX_ode : ∀ s : ℝ, |s| ≤ δ₁ →
      oneSubExpNegDivSelf ℝ (adCLM (X s)) (deriv X s) = A s := by
    intro s hs
    have h1 := oneSubExpNegDivSelf_ad_deriv_log (trotterStep_mem_unitaryGroup hH s)
      (hT_lt1 s hs) (hasDerivAt_trotterStep_right_ode hH s) (hX_diff s hs).hasDerivAt
    have hUl : (trotterStep H s)ᴴ * trotterStep H s = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (trotterStep_mem_unitaryGroup hH s)
    rw [← Matrix.mul_assoc, hUl, Matrix.one_mul] at h1
    exact h1
  have hT_cont_deriv : Continuous (deriv (trotterStep H)) := by
    have heq : deriv (trotterStep H) = fun u => trotterStep H u * A u :=
      funext fun u => (hasDerivAt_trotterStep_right_ode hH u).deriv
    rw [heq]
    have hE_cont : Continuous E_R := by
      have hsum : ∀ (s : Finset (Fin Γ)),
          Continuous (fun u => ∑ m ∈ s,
            (trotterSuffix H (m + 1) u)ᴴ * H m * trotterSuffix H (m + 1) u) := by
        intro s
        refine Finset.induction_on s (by simpa using continuous_const) fun m s' hm ih => ?_
        simp only [Finset.sum_insert hm]
        have hconj : Continuous (fun u => (trotterSuffix H (m + 1) u)ᴴ) :=
          continuous_conjTranspose.comp (continuous_trotterSuffix H (m + 1))
        exact ((hconj.mul continuous_const).mul (continuous_trotterSuffix H (m + 1))).add ih
      exact hsum Finset.univ
    exact (continuous_trotterStep H).mul (hE_cont.const_smul (-Complex.I))
  have hX'_cont : ContinuousOn (deriv X) (Set.Icc (-δ₁) δ₁) := by
    intro s hs
    have hs_abs : |s| ≤ δ₁ := abs_le.mpr hs
    have hlog_cd : ContDiffAt ℝ 1 (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (trotterStep H s) :=
      contDiffAt_log_of_norm_sub_one_lt_one (hT_lt1 s hs_abs)
    have hT_cd : ContDiffAt ℝ 1 (trotterStep H) s :=
      contDiffAt_one_iff.mpr
        ⟨fun u => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (trotterStep H) u),
          Set.univ, Filter.univ_mem,
          ((ContinuousLinearMap.smulRightL ℝ ℝ (Matrix ι ι ℂ) 1).continuous.comp
            hT_cont_deriv).continuousOn,
          fun u _ => (hT_diff u).hasDerivAt.hasFDerivAt⟩
    have hX_cd : ContDiffAt ℝ 1 X s := hlog_cd.comp s hT_cd
    exact (hX_cd.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  set R : ℝ → Matrix ι ι ℂ := fun s => X s - (-Complex.I * (s : ℂ)) • Hsum
  set R' : ℝ → Matrix ι ι ℂ := fun s => deriv X s - (-Complex.I • Hsum)
  have hR0 : R 0 = 0 := by
    have hlog1 : NormedSpace.log (1 : Matrix ι ι ℂ) = 0 := by
      have h := NormedSpace.log_hasFPowerSeriesOnBall (𝕂 := ℂ) (A := Matrix ι ι ℂ)
      have h0 := h.coeff_zero 1
      have hs0 : NormedSpace.logSeries ℂ (Matrix ι ι ℂ) 0 1 = 0 := by
        rw [NormedSpace.logSeries_apply]; simp
      rw [← h0, hs0]
    simp [R, X, hlog1]
  have hR_deriv := fun s (hs : |s| ≤ δ₁) => by
    have h1 := ((hasDerivAt_id s).smul_const (-Complex.I • Hsum)).congr_deriv
      (one_smul ℝ (-Complex.I • Hsum))
    have hlin := h1.congr_of_eventuallyEq
      (show (fun u : ℝ => (-Complex.I * (u : ℂ)) • Hsum) =ᶠ[nhds s]
          (fun u : ℝ => id u • (-Complex.I • Hsum)) from
        Filter.Eventually.of_forall fun u => by
          dsimp only [id_eq]
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
          rfl)
    exact (hX_diff s hs).hasDerivAt.sub hlin
  have hR'_cont : ContinuousOn R' (Set.Icc (-δ₁) δ₁) := hX'_cont.sub continuousOn_const
  have hcomm_XX' : ∀ s : ℝ,
      comm (X s) (deriv X s) = comm (X s) (R' s) + comm (R s) (-Complex.I • Hsum) := by
    intro s
    have hX_eq : X s = (-Complex.I * (s : ℂ)) • Hsum + R s := by simp [R]
    have hX'_eq : deriv X s = (-Complex.I • Hsum) + R' s := by simp [R']
    have hcomm0 : comm ((-Complex.I * (s : ℂ)) • Hsum) (-Complex.I • Hsum) = 0 := by
      rw [comm_smul_left, comm_smul_right, comm_self, smul_zero, smul_zero]
    calc
      comm (X s) (deriv X s) = comm (X s) ((-Complex.I • Hsum) + R' s) := by rw [← hX'_eq]
      _ = comm (X s) (-Complex.I • Hsum) + comm (X s) (R' s) := comm_add_right _ _ _
      _ = comm ((-Complex.I * (s : ℂ)) • Hsum + R s) (-Complex.I • Hsum) + comm (X s) (R' s) := by
          rw [← hX_eq]
      _ = comm (X s) (R' s) + comm (R s) (-Complex.I • Hsum) := by
          rw [comm_add_left, hcomm0, zero_add, add_comm]
  have hA_sub_bound : ∀ u : ℝ, ‖A u - (-Complex.I • Hsum)‖ ≤ α * |u| + β * u ^ 2 := by
    intro u
    have hrem := trotterRightGen_second_order_bound hH u
    have hcomm_sum : ‖∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0‖ ≤ α := by
      dsimp only [α]
      rw [alphaParam_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      split_ifs <;> simp
    have hEq : A u - (-Complex.I • Hsum) = -Complex.I • (E_R u - Hsum) := by
      simp [A, smul_sub]
    rw [hEq, norm_smul, norm_neg, Complex.norm_I, one_mul]
    set Scomm := (Complex.I * (u : ℂ)) •
      ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0
    have hsplit : E_R u - Hsum = (E_R u - (Hsum + Scomm)) + Scomm := by abel
    rw [hsplit]
    calc
      ‖(E_R u - (Hsum + Scomm)) + Scomm‖ ≤ ‖E_R u - (Hsum + Scomm)‖ + ‖Scomm‖ := norm_add_le _ _
      _ ≤ u ^ 2 * β + |u| * α := by
          refine add_le_add hrem ?_
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hcomm_sum (abs_nonneg u)
      _ = α * |u| + β * u ^ 2 := by ring
  have hR'_bound : ∀ s : ℝ, 0 ≤ s → s ≤ δ₁ → ∀ u ∈ Set.Icc (-s) s,
      ‖R' u‖ ≤ (10 / 9 : ℝ) * (α * s + β * s ^ 2) := by
    intro s hs0 hsδ
    have hI_nonempty : (Set.Icc (-s) s).Nonempty := ⟨0, by linarith, hs0⟩
    have hsubI : Set.Icc (-s) s ⊆ Set.Icc (-δ₁) δ₁ := Set.Icc_subset_Icc (by linarith) hsδ
    have hnorm_cont : ContinuousOn (fun u => ‖R' u‖) (Set.Icc (-s) s) :=
      (hR'_cont.mono hsubI).norm
    rcases isCompact_Icc.exists_isMaxOn hI_nonempty hnorm_cont with ⟨u₀, hu₀_mem, hu₀_max⟩
    set M := ‖R' u₀‖
    have hM_ge : ∀ u ∈ Set.Icc (-s) s, ‖R' u‖ ≤ M := fun u hu => hu₀_max hu
    have hu₀_abs : |u₀| ≤ s := abs_le.mpr hu₀_mem
    have hu₀_δ : |u₀| ≤ δ₁ := hu₀_abs.trans hsδ
    have hRu₀_le : ‖R u₀‖ ≤ s * M := by
      have hmvt := (convex_Icc (-s) s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := R) (f' := R') (C := M)
        (fun u hu => (hR_deriv u ((abs_le.mpr hu).trans hsδ)).hasDerivWithinAt)
        hM_ge ⟨by linarith, hs0⟩ hu₀_mem
      rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      have hM0 : 0 ≤ M := norm_nonneg _
      exact (hmvt.trans (mul_le_mul_of_nonneg_left hu₀_abs hM0)).trans_eq (mul_comm _ _)
    have had_lt1 : ‖adCLM (X u₀)‖ < 1 := by linarith [norm_adCLM_le (X u₀), hX_le_31 u₀ hu₀_δ]
    have hrem_ad := norm_oneSubExpNegDivSelf_sub_apply_le had_lt1 (deriv X u₀)
    have hfac_le : 1 / (2 * (1 - ‖adCLM (X u₀)‖)) ≤ 3 / 5 := by
      have hden : (29 / 31 : ℝ) ≤ 1 - ‖adCLM (X u₀)‖ := by
        linarith [norm_adCLM_le (X u₀), hX_le_31 u₀ hu₀_δ]
      calc
        1 / (2 * (1 - ‖adCLM (X u₀)‖)) ≤ 1 / (2 * (29 / 31 : ℝ)) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ ≤ 3 / 5 := by norm_num
    have hcomm_le : ‖adCLM (X u₀) (deriv X u₀)‖ ≤ (2 / 31 + 2 / 32) * M := by
      rw [adCLM_apply, hcomm_XX']
      have hc1 : ‖comm (X u₀) (R' u₀)‖ ≤ 2 * ‖X u₀‖ * ‖R' u₀‖ := by
        rw [comm_eq]
        calc
          ‖X u₀ * R' u₀ - R' u₀ * X u₀‖ ≤ ‖X u₀ * R' u₀‖ + ‖R' u₀ * X u₀‖ := norm_sub_le _ _
          _ ≤ ‖X u₀‖ * ‖R' u₀‖ + ‖R' u₀‖ * ‖X u₀‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
          _ = 2 * ‖X u₀‖ * ‖R' u₀‖ := by ring
      have hc2 : ‖comm (R u₀) (-Complex.I • Hsum)‖ ≤ 2 * ‖R u₀‖ * ‖Hsum‖ := by
        rw [comm_eq]
        have hn : ‖-Complex.I • Hsum‖ = ‖Hsum‖ := by
          rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
        calc
          ‖R u₀ * (-Complex.I • Hsum) - (-Complex.I • Hsum) * R u₀‖
              ≤ ‖R u₀ * (-Complex.I • Hsum)‖ + ‖(-Complex.I • Hsum) * R u₀‖ := norm_sub_le _ _
          _ ≤ ‖R u₀‖ * ‖-Complex.I • Hsum‖ + ‖-Complex.I • Hsum‖ * ‖R u₀‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
          _ = 2 * ‖R u₀‖ * ‖Hsum‖ := by rw [hn]; ring
      have hsH : s * ‖Hsum‖ ≤ 1 / 32 := by
        have h1 : s * ‖Hsum‖ ≤ δ₁ * (‖Hsum‖ + α * δ₁ + β * δ₁ ^ 2) := by
          have : 0 ≤ α * δ₁ + β * δ₁ ^ 2 := by positivity
          nlinarith [norm_nonneg Hsum]
        linarith
      have hM0 : 0 ≤ M := norm_nonneg _
      have hX31 := hX_le_31 u₀ hu₀_δ
      calc
        ‖comm (X u₀) (R' u₀) + comm (R u₀) (-Complex.I • Hsum)‖
            ≤ ‖comm (X u₀) (R' u₀)‖ + ‖comm (R u₀) (-Complex.I • Hsum)‖ := norm_add_le _ _
        _ ≤ 2 * ‖X u₀‖ * M + 2 * (s * M) * ‖Hsum‖ := by
            have h2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hRu₀_le zero_le_two) (norm_nonneg Hsum)
            exact add_le_add hc1 (hc2.trans h2)
        _ ≤ 2 * (1 / 31 : ℝ) * M + 2 * (1 / 32 : ℝ) * M := by nlinarith
        _ = (2 / 31 + 2 / 32) * M := by ring
    have hM_ineq : M ≤ (α * s + β * s ^ 2) + (1 / 10 : ℝ) * M := by
      have hode := hX_ode u₀ hu₀_δ
      have hR'u₀ : R' u₀ = (A u₀ - (-Complex.I • Hsum)) -
          (oneSubExpNegDivSelf ℝ (adCLM (X u₀)) (deriv X u₀) - deriv X u₀) := by
        rw [hode]; simp only [R']; abel
      have hAu₀ : ‖A u₀ - (-Complex.I • Hsum)‖ ≤ α * s + β * s ^ 2 := by
        have h1 := hA_sub_bound u₀
        have hu2 : u₀ ^ 2 ≤ s ^ 2 := by
          rw [← sq_abs u₀, ← sq_abs s, abs_of_nonneg hs0]
          exact pow_le_pow_left₀ (abs_nonneg u₀) hu₀_abs 2
        nlinarith
      have hrem_le : ‖oneSubExpNegDivSelf ℝ (adCLM (X u₀)) (deriv X u₀) - deriv X u₀‖ ≤
          (1 / 10 : ℝ) * M := by
        have hM0 : 0 ≤ M := norm_nonneg _
        calc
          ‖oneSubExpNegDivSelf ℝ (adCLM (X u₀)) (deriv X u₀) - deriv X u₀‖
              ≤ (3 / 5 : ℝ) * ‖adCLM (X u₀) (deriv X u₀)‖ :=
                hrem_ad.trans (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _))
          _ ≤ (3 / 5 : ℝ) * ((2 / 31 + 2 / 32) * M) :=
                mul_le_mul_of_nonneg_left hcomm_le (by norm_num)
          _ ≤ (1 / 10 : ℝ) * M := by nlinarith
      calc
        M = ‖R' u₀‖ := rfl
        _ ≤ ‖A u₀ - (-Complex.I • Hsum)‖ +
            ‖oneSubExpNegDivSelf ℝ (adCLM (X u₀)) (deriv X u₀) - deriv X u₀‖ := by
            rw [hR'u₀]; exact norm_sub_le _ _
        _ ≤ (α * s + β * s ^ 2) + (1 / 10 : ℝ) * M := add_le_add hAu₀ hrem_le
    intro u hu
    have hM_le : M ≤ (10 / 9 : ℝ) * (α * s + β * s ^ 2) := by linarith
    exact (hM_ge u hu).trans hM_le
  have hX'_sub_A : ∀ s : ℝ, |s| ≤ δ₁ →
      ‖deriv X s - A s‖ ≤
        4 * |s| * (‖Hsum‖ + α * |s| + β * s ^ 2) * (α * |s| + β * s ^ 2) := by
    intro s hs
    have hode := hX_ode s hs
    rw [← hode, norm_sub_rev]
    have had_lt1 : ‖adCLM (X s)‖ < 1 := by linarith [norm_adCLM_le (X s), hX_le_31 s hs]
    have hrem := norm_oneSubExpNegDivSelf_sub_apply_le had_lt1 (deriv X s)
    have hfac_le : 1 / (2 * (1 - ‖adCLM (X s)‖)) ≤ 3 / 5 := by
      have hden : (29 / 31 : ℝ) ≤ 1 - ‖adCLM (X s)‖ := by
        linarith [norm_adCLM_le (X s), hX_le_31 s hs]
      calc
        1 / (2 * (1 - ‖adCLM (X s)‖)) ≤ 1 / (2 * (29 / 31 : ℝ)) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ ≤ 3 / 5 := by norm_num
    set a := |s|
    have ha0 : 0 ≤ a := abs_nonneg s
    have haδ : a ≤ δ₁ := hs
    have hR'_s : ‖R' s‖ ≤ (10 / 9 : ℝ) * (α * a + β * a ^ 2) :=
      hR'_bound a ha0 haδ s (abs_le.mp (le_refl a))
    have hR_s : ‖R s‖ ≤ a * ((10 / 9 : ℝ) * (α * a + β * a ^ 2)) := by
      have hmvt := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := R) (f' := R') (C := (10 / 9 : ℝ) * (α * a + β * a ^ 2))
        (fun u hu => (hR_deriv u ((abs_le.mpr hu).trans haδ)).hasDerivWithinAt)
        (hR'_bound a ha0 haδ) ⟨by linarith, ha0⟩ (abs_le.mp (le_refl a))
      rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs, mul_comm] at hmvt
      exact hmvt
    have hcomm_le : ‖adCLM (X s) (deriv X s)‖ ≤
        (5 * a * (‖Hsum‖ + α * a + β * a ^ 2)) * ((10 / 9 : ℝ) * (α * a + β * a ^ 2)) := by
      rw [adCLM_apply, hcomm_XX']
      have hc1 : ‖comm (X s) (R' s)‖ ≤ 2 * ‖X s‖ * ‖R' s‖ := by
        rw [comm_eq]
        calc
          ‖X s * R' s - R' s * X s‖ ≤ ‖X s * R' s‖ + ‖R' s * X s‖ := norm_sub_le _ _
          _ ≤ ‖X s‖ * ‖R' s‖ + ‖R' s‖ * ‖X s‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
          _ = 2 * ‖X s‖ * ‖R' s‖ := by ring
      have hc2 : ‖comm (R s) (-Complex.I • Hsum)‖ ≤ 2 * ‖R s‖ * ‖Hsum‖ := by
        rw [comm_eq]
        have hn : ‖-Complex.I • Hsum‖ = ‖Hsum‖ := by
          rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
        calc
          ‖R s * (-Complex.I • Hsum) - (-Complex.I • Hsum) * R s‖
              ≤ ‖R s * (-Complex.I • Hsum)‖ + ‖(-Complex.I • Hsum) * R s‖ := norm_sub_le _ _
          _ ≤ ‖R s‖ * ‖-Complex.I • Hsum‖ + ‖-Complex.I • Hsum‖ * ‖R s‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
          _ = 2 * ‖R s‖ * ‖Hsum‖ := by rw [hn]; ring
      have hXs := hX_norm s hs
      rw [← sq_abs s] at hXs
      have hM_nonneg : 0 ≤ (10 / 9 : ℝ) * (α * a + β * a ^ 2) := by positivity
      calc
        ‖comm (X s) (R' s) + comm (R s) (-Complex.I • Hsum)‖
            ≤ ‖comm (X s) (R' s)‖ + ‖comm (R s) (-Complex.I • Hsum)‖ := norm_add_le _ _
        _ ≤ 2 * ((32 / 31 : ℝ) * a * (‖Hsum‖ + α * a + β * a ^ 2)) *
              ((10 / 9 : ℝ) * (α * a + β * a ^ 2)) +
            2 * (a * ((10 / 9 : ℝ) * (α * a + β * a ^ 2))) * ‖Hsum‖ := by
            refine add_le_add ?_ ?_
            · exact hc1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hXs zero_le_two) hR'_s
                (norm_nonneg _) (by positivity))
            · exact hc2.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hR_s zero_le_two) (norm_nonneg Hsum))
        _ ≤ (5 * a * (‖Hsum‖ + α * a + β * a ^ 2)) * ((10 / 9 : ℝ) * (α * a + β * a ^ 2)) := by
            have h1 : 0 ≤ α * a + β * a ^ 2 := by positivity
            have hHle : ‖Hsum‖ ≤ ‖Hsum‖ + α * a + β * a ^ 2 := by linarith
            have hterm2 : 2 * (a * ((10 / 9 : ℝ) * (α * a + β * a ^ 2))) * ‖Hsum‖ ≤
                2 * (a * ((10 / 9 : ℝ) * (α * a + β * a ^ 2))) *
                  (‖Hsum‖ + α * a + β * a ^ 2) :=
              mul_le_mul_of_nonneg_left hHle (by positivity)
            have hprod_nn : 0 ≤ a * (‖Hsum‖ + α * a + β * a ^ 2) *
                ((10 / 9 : ℝ) * (α * a + β * a ^ 2)) := by positivity
            linarith [hterm2, hprod_nn]
    have hfinal : (3 / 5 : ℝ) * ((5 * a * (‖Hsum‖ + α * a + β * a ^ 2)) *
        ((10 / 9 : ℝ) * (α * a + β * a ^ 2))) ≤
        4 * a * (‖Hsum‖ + α * a + β * a ^ 2) * (α * a + β * a ^ 2) := by
      have h1 : 0 ≤ a * (‖Hsum‖ + α * a + β * a ^ 2) * (α * a + β * a ^ 2) := by positivity
      nlinarith
    have hbound := (hrem.trans (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left hcomm_le (by norm_num)).trans hfinal)
    simpa [a, sq_abs] using hbound
  have hX0 : X 0 = 0 := by
    have h1 := hR0; simp only [R, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero] at h1
    exact h1
  exact ⟨hX0, hX_diff, hX'_cont, hX'_sub_A⟩

/-- **Lemma 2 (Magnus expansion, `main.tex:147-155`, Appendix B `main.tex:472-512`)**:
Under the small-step condition `0 ≤ δt` and `δt * (‖H‖ + α δt + β δt²) ≤ 1 / 32`, for all
`s ∈ [0, δt]`:
1. `effectiveHamiltonian H` is differentiable at every `s ∈ [0, δt]`.
2. Second-order perturbation bound:
   `‖H̃(s) - (H + s V)‖ ≤ s² * ((1/3) β + (4/3) (α + β s) (‖H‖ + α s + β s²))`.
3. Effective Hamiltonian deviation: `‖H̃(s) - H‖ ≤ (4/3) * magnusHParam H δt * s`.
4. Effective Hamiltonian derivative:
   `‖deriv (effectiveHamiltonian H) s‖ ≤ (4/3) * magnusHParam H δt`.
-/
theorem magnus_effectiveHamiltonian_bounds {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {δt : ℝ} (hδt0 : 0 ≤ δt)
    (hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32) :
    (∀ s ∈ Set.Icc (0 : ℝ) δt, DifferentiableAt ℝ (effectiveHamiltonian H) s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) δt,
      ‖effectiveHamiltonian H s - (hamiltonianSum H + (s : ℂ) • firstOrderPerturb H)‖ ≤
        s ^ 2 * ((1 / 3 : ℝ) * betaParam H +
          (4 / 3 : ℝ) * (alphaParam H + betaParam H * s) *
            (‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2))) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) δt,
      ‖effectiveHamiltonian H s - hamiltonianSum H‖ ≤
        (4 / 3 : ℝ) * magnusHParam H δt * s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) δt,
      ‖deriv (effectiveHamiltonian H) s‖ ≤ (4 / 3 : ℝ) * magnusHParam H δt) := by
  set Hsum := hamiltonianSum H
  set α := alphaParam H
  set β := betaParam H
  have hα0 : 0 ≤ α := alphaParam_nonneg H
  have hβ0 : 0 ≤ β := betaParam_nonneg H
  set δ₀ : ℝ := min 1 (1 / (32 * (‖Hsum‖ + α + β + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hδ₀_small : δ₀ * (‖Hsum‖ + α * δ₀ + β * δ₀ ^ 2) ≤ 1 / 32 := by
    have h1 : δ₀ ≤ 1 := min_le_left _ _
    have h2 : δ₀ ≤ 1 / (32 * (‖Hsum‖ + α + β + 1)) := min_le_right _ _
    have hsum_le : ‖Hsum‖ + α * δ₀ + β * δ₀ ^ 2 ≤ ‖Hsum‖ + α + β + 1 := by
      have hsq : δ₀ ^ 2 ≤ 1 := by nlinarith [hδ₀_pos]
      nlinarith
    have hden_pos : 0 < 32 * (‖Hsum‖ + α + β + 1) := by positivity
    calc
      δ₀ * (‖Hsum‖ + α * δ₀ + β * δ₀ ^ 2)
          ≤ (1 / (32 * (‖Hsum‖ + α + β + 1))) * (‖Hsum‖ + α + β + 1) :=
            mul_le_mul h2 hsum_le (by positivity) (by positivity)
      _ = 1 / 32 := by field_simp [hden_pos.ne']
  set δ₁ : ℝ := max δt δ₀
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le hδ₀_pos (le_max_right _ _)
  have hδ₁_ge : δt ≤ δ₁ := le_max_left _ _
  have hδ₁_small : δ₁ * (‖Hsum‖ + α * δ₁ + β * δ₁ ^ 2) ≤ 1 / 32 := by
    rcases le_total δt δ₀ with h | h
    · rw [show δ₁ = δ₀ from max_eq_right h]; exact hδ₀_small
    · rw [show δ₁ = δt from max_eq_left h]; exact hsmall
  set X : ℝ → Matrix ι ι ℂ := fun s => NormedSpace.log (trotterStep H s)
  set E_R : ℝ → Matrix ι ι ℂ := fun u =>
    ∑ m : Fin Γ, (trotterSuffix H (m + 1) u)ᴴ * H m * trotterSuffix H (m + 1) u
  set A : ℝ → Matrix ι ι ℂ := fun u => -Complex.I • E_R u
  obtain ⟨hX0, hX_diff, hX'_cont, hX'_sub_A⟩ := magnus_log_deriv_bounds hH hδ₁_pos hδ₁_small
  have hR_deriv := fun s (hs : |s| ≤ δ₁) => by
    have h1 := ((hasDerivAt_id s).smul_const (-Complex.I • Hsum)).congr_deriv
      (one_smul ℝ (-Complex.I • Hsum))
    have hlin := h1.congr_of_eventuallyEq
      (show (fun u : ℝ => (-Complex.I * (u : ℂ)) • Hsum) =ᶠ[nhds s]
          (fun u : ℝ => id u • (-Complex.I • Hsum)) from
        Filter.Eventually.of_forall fun u => by
          dsimp only [id_eq]
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
          rfl)
    exact (hX_diff s hs).hasDerivAt.sub hlin
  set V := firstOrderPerturb H
  set Δ : ℝ → Matrix ι ι ℂ := fun s =>
    X s - (-Complex.I * (s : ℂ)) • Hsum - (-Complex.I * ((s ^ 2 : ℝ) : ℂ)) • V
  set Δ' : ℝ → Matrix ι ι ℂ := fun s =>
    deriv X s - (-Complex.I • Hsum) - (-Complex.I * ((2 * s : ℝ) : ℂ)) • V
  have hΔ0 : Δ 0 = 0 := by
    simp [Δ, X]
  have hΔ_deriv := fun s (hs : |s| ≤ δ₁) => by
    have h1 := hR_deriv s hs
    have hsq0 := (hasDerivAt_pow 2 s).smul_const (-Complex.I • V)
    have hsq1 := hsq0.congr_deriv (show (((2 : ℕ) : ℝ) * s ^ (2 - 1)) • (-Complex.I • V) =
        (-Complex.I * ((2 * s : ℝ) : ℂ)) • V by
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat,
        RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
      rfl)
    have h2 := hsq1.congr_of_eventuallyEq
      (show (fun u : ℝ => (-Complex.I * ((u ^ 2 : ℝ) : ℂ)) • V) =ᶠ[nhds s]
          (fun u : ℝ => (u ^ 2 : ℝ) • (-Complex.I • V)) from
        Filter.Eventually.of_forall fun u => by
          dsimp only
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
          rfl)
    exact h1.sub h2
  have hΔ'_bound : ∀ s : ℝ, |s| ≤ δ₁ →
      ‖Δ' s‖ ≤ s ^ 2 * β + 4 * s ^ 2 * (α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2) := by
    intro s hs
    have hlin_eq : (-Complex.I • Hsum) + (-Complex.I * ((2 * s : ℝ) : ℂ)) • V =
        -Complex.I • (Hsum + (Complex.I * (s : ℂ)) •
          ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0) := by
      rw [smul_add, smul_smul]
      congr 1
      rw [show V = firstOrderPerturb H from rfl, firstOrderPerturb_eq, smul_smul]
      congr 1
      push_cast; ring
    have hsplit : Δ' s = (deriv X s - A s) +
        (A s - ((-Complex.I • Hsum) + (-Complex.I * ((2 * s : ℝ) : ℂ)) • V)) := by
      simp only [Δ']; abel
    rw [hsplit]
    have hp1 := hX'_sub_A s hs
    have hp2 :
        ‖A s - ((-Complex.I • Hsum) + (-Complex.I * ((2 * s : ℝ) : ℂ)) • V)‖ ≤ s ^ 2 * β := by
      rw [hlin_eq]
      have hsub : A s - (-Complex.I • (Hsum + (Complex.I * (s : ℂ)) •
          ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0)) =
          -Complex.I • (E_R s - (Hsum + (Complex.I * (s : ℂ)) •
            ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0)) := by
        simp only [A, smul_sub]
      rw [hsub, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact trotterRightGen_second_order_bound hH s
    calc
      ‖(deriv X s - A s) + _‖ ≤ ‖deriv X s - A s‖ + ‖_‖ := norm_add_le _ _
      _ ≤ 4 * |s| * (‖Hsum‖ + α * |s| + β * s ^ 2) * (α * |s| + β * s ^ 2) + s ^ 2 * β :=
          add_le_add hp1 hp2
      _ = s ^ 2 * β + 4 * s ^ 2 * (α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2) := by
          have hs2 : |s| * |s| = s ^ 2 := by rw [← sq, sq_abs]
          rw [← hs2]; ring
  have hΔ_bound : ∀ s : ℝ, |s| ≤ δ₁ →
      ‖Δ s‖ ≤ |s| ^ 3 * ((1 / 3 : ℝ) * β +
        (4 / 3 : ℝ) * (α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2)) := by
    intro s hs
    set C : ℝ := β + 4 * (α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2)
    have hΔ'_cont : ContinuousOn Δ' (Set.Icc (-δ₁) δ₁) := by
      have hlin : ContinuousOn (fun u : ℝ => (-Complex.I * ((2 * u : ℝ) : ℂ)) • V)
          (Set.Icc (-δ₁) δ₁) := by
        have h : (fun u : ℝ => (-Complex.I * ((2 * u : ℝ) : ℂ)) • V) =
            fun u : ℝ => (2 * u) • (-Complex.I • V) := funext fun u => by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]; rfl
        rw [h]
        exact (continuous_const.mul continuous_id).continuousOn.smul continuousOn_const
      exact (hX'_cont.sub continuousOn_const).sub hlin
    have hint : IntervalIntegrable Δ' MeasureTheory.volume 0 s :=
      (hΔ'_cont.mono (Set.uIcc_subset_Icc (by constructor <;> linarith [abs_le.mp hs])
        (abs_le.mp hs))).intervalIntegrable
    have hftc : ∫ u in (0 : ℝ)..s, Δ' u = Δ s - Δ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) hint
      have hu_abs : |u| ≤ |s| := by
        rw [Set.uIcc] at hu
        by_cases hs0 : 0 ≤ s
        · rw [min_eq_left hs0, max_eq_right hs0] at hu
          rw [abs_of_nonneg hu.1, abs_of_nonneg hs0]; exact hu.2
        · push Not at hs0
          rw [min_eq_right hs0.le, max_eq_left hs0.le] at hu
          rw [abs_of_nonpos hu.2, abs_of_neg hs0]; linarith [hu.1]
      exact hΔ_deriv u (hu_abs.trans hs)
    rw [hΔ0, sub_zero] at hftc
    rw [← hftc]
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) s, ‖Δ' u‖ ≤ u ^ 2 * C := by
      intro u hu
      have hu_abs : |u| ≤ |s| := by
        by_cases hs0 : 0 ≤ s
        · rw [Set.uIoc_of_le hs0] at hu
          rw [abs_of_pos hu.1, abs_of_nonneg hs0]; exact hu.2
        · push Not at hs0
          rw [Set.uIoc_of_ge hs0.le] at hu
          rw [abs_of_nonpos hu.2, abs_of_neg hs0]; linarith [hu.1]
      have hu2 : u ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs u, ← sq_abs s]
        exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
      have h1 := hΔ'_bound u (hu_abs.trans hs)
      have h2 : (α + β * |u|) * (‖Hsum‖ + α * |u| + β * u ^ 2) ≤
          (α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2) :=
        mul_le_mul
          (add_le_add (le_refl α) (mul_le_mul_of_nonneg_left hu_abs hβ0))
          (add_le_add
            (add_le_add (le_refl ‖Hsum‖) (mul_le_mul_of_nonneg_left hu_abs hα0))
            (mul_le_mul_of_nonneg_left hu2 hβ0))
          (add_nonneg (add_nonneg (norm_nonneg Hsum) (mul_nonneg hα0 (abs_nonneg u)))
            (mul_nonneg hβ0 (sq_nonneg u)))
          (add_nonneg hα0 (mul_nonneg hβ0 (abs_nonneg s)))
      calc
        ‖Δ' u‖ ≤ u ^ 2 * β + 4 * u ^ 2 * (α + β * |u|) * (‖Hsum‖ + α * |u| + β * u ^ 2) := h1
        _ ≤ u ^ 2 * β + 4 * u ^ 2 * ((α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2)) := by
            have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * u ^ 2 by positivity)
            linarith
        _ = u ^ 2 * C := by simp only [C]; ring
    by_cases hs0 : 0 ≤ s
    · have hintC : IntervalIntegrable (fun u : ℝ => u ^ 2 * C) MeasureTheory.volume 0 s :=
        ((continuous_pow 2).mul continuous_const).intervalIntegrable 0 s
      have hpt0 : ∀ u ∈ Set.Ioc (0 : ℝ) s, ‖Δ' u‖ ≤ u ^ 2 * C := fun u hu =>
        hpt u (by rw [Set.uIoc_of_le hs0]; exact hu)
      have hle := intervalIntegral.norm_integral_le_of_norm_le hs0
        (Filter.Eventually.of_forall hpt0) hintC
      have heval : ∫ u in (0 : ℝ)..s, u ^ 2 * C = s ^ 3 / 3 * C := by
        rw [intervalIntegral.integral_mul_const, integral_pow]; ring
      rw [heval] at hle
      rw [abs_of_nonneg hs0]
      exact hle.trans_eq (by simp only [C, abs_of_nonneg hs0]; ring)
    · push Not at hs0
      have hrev : ∫ u in (0 : ℝ)..s, Δ' u = -(∫ u in s..0, Δ' u) :=
        intervalIntegral.integral_symm s 0
      rw [hrev, norm_neg]
      have hintC : IntervalIntegrable (fun u : ℝ => u ^ 2 * C) MeasureTheory.volume s 0 :=
        ((continuous_pow 2).mul continuous_const).intervalIntegrable s 0
      have hpt' : ∀ u ∈ Set.Ioc s 0, ‖Δ' u‖ ≤ u ^ 2 * C := fun u hu =>
        hpt u (by rw [Set.uIoc_of_ge hs0.le]; exact hu)
      have hle := intervalIntegral.norm_integral_le_of_norm_le hs0.le
        (Filter.Eventually.of_forall hpt') hintC
      have heval : ∫ u in s..0, u ^ 2 * C = (-s) ^ 3 / 3 * C := by
        rw [intervalIntegral.integral_mul_const, integral_pow]; ring
      rw [heval] at hle
      rw [abs_of_neg hs0]
      exact hle.trans_eq (by simp only [C, abs_of_neg hs0]; ring)
  have hHeff_eq : ∀ s : ℝ, s ≠ 0 →
      effectiveHamiltonian H s = Hsum + (s : ℂ) • V + (Complex.I / (s : ℂ)) • Δ s := by
    intro s hs
    rw [effectiveHamiltonian_of_ne_zero H hs]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    simp only [Δ, smul_sub, smul_smul]
    have hc1 : Complex.I / (s : ℂ) * (-Complex.I * (s : ℂ)) = 1 := by
      field_simp [hsc]; simp [Complex.I_sq]
    have hc2 : Complex.I / (s : ℂ) * (-Complex.I * ((s ^ 2 : ℝ) : ℂ)) = (s : ℂ) := by
      push_cast; field_simp [hsc]; simp [Complex.I_sq]
    rw [hc1, hc2, one_smul]
    abel
  have hHeff_deriv0 : HasDerivAt (effectiveHamiltonian H) V 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K := (1 / 3 : ℝ) * β + (4 / 3 : ℝ) * (α + β * δ₁) * (‖Hsum‖ + α * δ₁ + β * δ₁ ^ 2) + 1
    have hKpos : 0 < K := by positivity
    set r := min δ₁ (ε / K)
    have hrpos : 0 < r := lt_min hδ₁_pos (div_pos hε hKpos)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨r, hrpos, fun s ⟨hsball, hsne⟩ => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hsne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hsball
    have hsδ : |s| ≤ δ₁ := le_trans hsball.le (min_le_left _ _)
    have hs2 : s ^ 2 ≤ δ₁ ^ 2 := by
      rw [← sq_abs s, ← sq_abs δ₁, abs_of_pos hδ₁_pos]
      exact pow_le_pow_left₀ (abs_nonneg s) hsδ 2
    change dist (slope (effectiveHamiltonian H) 0 s) V < ε
    dsimp only [slope, vsub_eq_sub]
    rw [sub_zero, effectiveHamiltonian_zero, hHeff_eq s hsne, dist_eq_norm]
    have h1 : s⁻¹ • (Hsum + (s : ℂ) • V + (Complex.I / (s : ℂ)) • Δ s - Hsum) - V =
        (Complex.I / ((s : ℂ) ^ 2)) • Δ s := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsne
      have hsub : Hsum + (s : ℂ) • V + (Complex.I / (s : ℂ)) • Δ s - Hsum =
          (s : ℂ) • V + (Complex.I / (s : ℂ)) • Δ s := by abel
      rw [hsub, smul_add, smul_smul, smul_smul]
      simp only [map_inv₀, Complex.coe_algebraMap, inv_mul_cancel₀ hsc, one_smul,
        add_sub_cancel_left]
      congr 1; field_simp [hsc]
    rw [h1, norm_smul, norm_div, Complex.norm_I, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hspos : 0 < |s| := abs_pos.mpr hsne
    have h2 : (1 / 3 : ℝ) * β +
        (4 / 3 : ℝ) * (α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2) ≤ K := by
      have hmul : (α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2) ≤
          (α + β * δ₁) * (‖Hsum‖ + α * δ₁ + β * δ₁ ^ 2) :=
        mul_le_mul
          (add_le_add (le_refl α) (mul_le_mul_of_nonneg_left hsδ hβ0))
          (add_le_add
            (add_le_add (le_refl ‖Hsum‖) (mul_le_mul_of_nonneg_left hsδ hα0))
            (mul_le_mul_of_nonneg_left hs2 hβ0))
          (add_nonneg (add_nonneg (norm_nonneg Hsum) (mul_nonneg hα0 (abs_nonneg s)))
            (mul_nonneg hβ0 (sq_nonneg s)))
          (add_nonneg hα0 (mul_nonneg hβ0 hδ₁_pos.le))
      simp only [K]; linarith
    calc
      1 / |s| ^ 2 * ‖Δ s‖ ≤ 1 / |s| ^ 2 * (|s| ^ 3 * ((1 / 3 : ℝ) * β +
          (4 / 3 : ℝ) * (α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2))) :=
          mul_le_mul_of_nonneg_left (hΔ_bound s hsδ) (by positivity)
      _ = |s| * ((1 / 3 : ℝ) * β +
          (4 / 3 : ℝ) * (α + β * |s|) * (‖Hsum‖ + α * |s| + β * s ^ 2)) := by
          field_simp [hspos.ne']
      _ ≤ |s| * K := mul_le_mul_of_nonneg_left h2 (abs_nonneg s)
      _ < (ε / K) * K := mul_lt_mul_of_pos_right (lt_of_lt_of_le hsball (min_le_right _ _)) hKpos
      _ = ε := div_mul_cancel₀ ε hKpos.ne'
  have hHeff_deriv_ne := fun s (hs : s ≠ 0) (hle : |s| ≤ δ₁) => by
    have hV_d := ((hasDerivAt_id s).smul_const V).congr_deriv (one_smul ℝ V)
    have hV_d' := hV_d.congr_of_eventuallyEq (f₁ := fun u : ℝ => (u : ℂ) • V)
      (Filter.Eventually.of_forall fun u => by
        dsimp only [id_eq]
        exact (RCLike.real_smul_eq_coe_smul (K := ℂ) u V).symm)
    have hinv_d := hasDerivAt_inv hs
    have hterm_d := hinv_d.smul ((hΔ_deriv s hle).const_smul Complex.I)
    have hsum_d := (((hasDerivAt_const s Hsum).add hV_d').add hterm_d).congr_deriv
      (show _ = V + (Complex.I / (s : ℂ)) • Δ' s - (Complex.I / ((s : ℂ) ^ 2)) • Δ s by
        dsimp only [Pi.smul_apply, Pi.sub_apply]
        change 0 + V + (s⁻¹ • (Complex.I • Δ' s) + (-(s ^ 2)⁻¹) • (Complex.I • Δ s)) = _
        rw [zero_add, RCLike.real_smul_eq_coe_smul (K := ℂ),
          RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul]
        have hc1 : algebraMap ℝ ℂ (-(s ^ 2)⁻¹) * Complex.I = -(Complex.I / ((s : ℂ) ^ 2)) := by
          simp only [map_neg, map_inv₀, map_pow, Complex.coe_algebraMap, div_eq_mul_inv]; ring
        have hc2 : algebraMap ℝ ℂ s⁻¹ * Complex.I = Complex.I / (s : ℂ) := by
          simp only [map_inv₀, Complex.coe_algebraMap, div_eq_mul_inv]; ring
        rw [hc1, hc2, neg_smul]
        abel)
    exact hsum_d.congr_of_eventuallyEq (f₁ := effectiveHamiltonian H) (by
      filter_upwards [isOpen_ne.mem_nhds hs] with u hu
      rw [hHeff_eq u hu]
      dsimp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      change Hsum + (u : ℂ) • V + (Complex.I / (u : ℂ)) • Δ u =
        Hsum + (u : ℂ) • V + u⁻¹ • (Complex.I • Δ u)
      congr 1
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      congr 1
      simp only [map_inv₀, Complex.coe_algebraMap, div_eq_mul_inv, mul_comm])
  have h1_diff : ∀ s ∈ Set.Icc (0 : ℝ) δt, DifferentiableAt ℝ (effectiveHamiltonian H) s := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; exact hHeff_deriv0.differentiableAt
    · have hle : |s| ≤ δ₁ := by rw [abs_of_nonneg hs.1]; exact hs.2.trans hδ₁_ge
      exact (hHeff_deriv_ne s hs0 hle).differentiableAt
  have h2_second : ∀ s ∈ Set.Icc (0 : ℝ) δt,
      ‖effectiveHamiltonian H s - (Hsum + (s : ℂ) • V)‖ ≤
        s ^ 2 * ((1 / 3 : ℝ) * β +
          (4 / 3 : ℝ) * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2)) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [Hsum, effectiveHamiltonian_zero]
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hle : |s| ≤ δ₁ := by rw [abs_of_nonneg hs.1]; exact hs.2.trans hδ₁_ge
      rw [hHeff_eq s hs0, add_sub_cancel_left, norm_smul, norm_div, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
      have hΔs := hΔ_bound s hle
      rw [abs_of_pos hspos] at hΔs
      calc
        1 / s * ‖Δ s‖ ≤ 1 / s * (s ^ 3 * ((1 / 3 : ℝ) * β +
            (4 / 3 : ℝ) * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2))) :=
            mul_le_mul_of_nonneg_left hΔs (by positivity)
        _ = s ^ 2 * ((1 / 3 : ℝ) * β +
            (4 / 3 : ℝ) * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2)) := by
            field_simp [hspos.ne']
  have hV_norm : ‖V‖ ≤ α / 2 := norm_firstOrderPerturb_le H
  have halg_split : ∀ s ∈ Set.Icc (0 : ℝ) δt,
      s * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2) ≤
        (1 / 32 : ℝ) * α + (1 / 16 : ℝ) * β * s + α * ‖Hsum‖ * s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs_small : s * (‖Hsum‖ + α * s + β * s ^ 2) ≤ 1 / 32 := by
      have hs2 : s ^ 2 ≤ δt ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
      have hsum_le : ‖Hsum‖ + α * s + β * s ^ 2 ≤ ‖Hsum‖ + α * δt + β * δt ^ 2 :=
        add_le_add
          (add_le_add (le_refl ‖Hsum‖) (mul_le_mul_of_nonneg_left hs.2 hα0))
          (mul_le_mul_of_nonneg_left hs2 hβ0)
      exact (mul_le_mul hs.2 hsum_le
        (add_nonneg (add_nonneg (norm_nonneg Hsum) (mul_nonneg hα0 hs0))
          (mul_nonneg hβ0 (sq_nonneg s))) hδt0).trans hsmall
    have h1 : s * (α * s + β * s ^ 2) ≤ 1 / 32 := by nlinarith [norm_nonneg Hsum, hs0]
    have h2 : s * ‖Hsum‖ ≤ 1 / 32 := by
      have : 0 ≤ α * s + β * s ^ 2 := by positivity
      nlinarith [hs0]
    calc
      s * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2)
          = (α + β * s) * (s * (α * s + β * s ^ 2)) + α * ‖Hsum‖ * s + β * s * (s * ‖Hsum‖) := by
            ring
      _ ≤ (α + β * s) * (1 / 32 : ℝ) + α * ‖Hsum‖ * s + β * s * (1 / 32 : ℝ) := by
            have ha := mul_le_mul_of_nonneg_left h1 (show 0 ≤ α + β * s by positivity)
            have hb := mul_le_mul_of_nonneg_left h2 (show 0 ≤ β * s by positivity)
            linarith
      _ = (1 / 32 : ℝ) * α + (1 / 16 : ℝ) * β * s + α * ‖Hsum‖ * s := by ring
  have h4_deriv : ∀ s ∈ Set.Icc (0 : ℝ) δt,
      ‖deriv (effectiveHamiltonian H) s‖ ≤ (4 / 3 : ℝ) * magnusHParam H δt := by
    intro s hs
    have hmono : magnusHParam H s ≤ magnusHParam H δt := by
      rw [magnusHParam_eq, magnusHParam_eq]
      have hpos : 0 ≤ (4 / 3 : ℝ) * (β + 128 * α * ‖Hsum‖) := by positivity
      nlinarith [hs.2]
    by_cases hs0 : s = 0
    · subst hs0
      rw [hHeff_deriv0.deriv, magnusHParam_eq]
      have hterm : 0 ≤ (4 / 3 : ℝ) * (β + 128 * α * ‖Hsum‖) * δt := by positivity
      linarith
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hle : |s| ≤ δ₁ := by rw [abs_of_pos hspos]; exact hs.2.trans hδ₁_ge
      rw [(hHeff_deriv_ne s hs0 hle).deriv]
      have hΔs := hΔ_bound s hle
      have hΔ's := hΔ'_bound s hle
      rw [abs_of_pos hspos] at hΔs hΔ's
      have hp1 : ‖(Complex.I / (s : ℂ)) • Δ' s‖ ≤
          s * β + 4 * s * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2) := by
        rw [norm_smul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hspos]
        calc
          1 / s * ‖Δ' s‖ ≤ 1 / s * (s ^ 2 * β +
              4 * s ^ 2 * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2)) :=
              mul_le_mul_of_nonneg_left hΔ's (by positivity)
          _ = s * β + 4 * s * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2) := by
              field_simp [hspos.ne']
      have hp2 : ‖(Complex.I / ((s : ℂ) ^ 2)) • Δ s‖ ≤
          (1 / 3 : ℝ) * s * β + (4 / 3 : ℝ) * s * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2) := by
        rw [norm_smul, norm_div, Complex.norm_I, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hspos]
        calc
          1 / s ^ 2 * ‖Δ s‖ ≤ 1 / s ^ 2 * (s ^ 3 * ((1 / 3 : ℝ) * β +
              (4 / 3 : ℝ) * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2))) :=
              mul_le_mul_of_nonneg_left hΔs (by positivity)
          _ = (1 / 3 : ℝ) * s * β +
              (4 / 3 : ℝ) * s * (α + β * s) * (‖Hsum‖ + α * s + β * s ^ 2) := by
              field_simp [hspos.ne']
      have hsplit := halg_split s hs
      have htot : ‖V + (Complex.I / (s : ℂ)) • Δ' s - (Complex.I / ((s : ℂ) ^ 2)) • Δ s‖ ≤
          (4 / 3 : ℝ) * magnusHParam H s := by
        rw [magnusHParam_eq]
        have htri : ‖V + (Complex.I / (s : ℂ)) • Δ' s - (Complex.I / ((s : ℂ) ^ 2)) • Δ s‖ ≤
            ‖V‖ + ‖(Complex.I / (s : ℂ)) • Δ' s‖ + ‖(Complex.I / ((s : ℂ) ^ 2)) • Δ s‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
        have hαH : 0 ≤ α * ‖Hsum‖ * s := by positivity
        have hβs : 0 ≤ β * s := by positivity
        linarith
      exact htot.trans (by linarith)
  have h3_dev : ∀ s ∈ Set.Icc (0 : ℝ) δt,
      ‖effectiveHamiltonian H s - Hsum‖ ≤ (4 / 3 : ℝ) * magnusHParam H δt * s := by
    intro s hs
    have hmvt := (convex_Icc (0 : ℝ) δt).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := effectiveHamiltonian H) (f' := deriv (effectiveHamiltonian H))
      (C := (4 / 3 : ℝ) * magnusHParam H δt)
      (fun u hu => (h1_diff u hu).hasDerivAt.hasDerivWithinAt)
      h4_deriv ⟨le_refl 0, hδt0⟩ hs
    rw [effectiveHamiltonian_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmvt
    exact hmvt
  exact ⟨h1_diff, h2_second, h3_dev, h4_deriv⟩

/-- Sharp Lemma 2 constants (`main.tex:483` and `511`) under the asymptotic small-step regime
`β δt ≤ α` and `α δt + β δt² ≤ ‖H‖`. -/
theorem magnus_effectiveHamiltonian_sharp {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {δt : ℝ} (hδt0 : 0 ≤ δt)
    (hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32)
    (hβ_le : betaParam H * δt ≤ alphaParam H)
    (hα_le : alphaParam H * δt + betaParam H * δt ^ 2 ≤ ‖hamiltonianSum H‖) :
    (∀ s ∈ Set.Icc (0 : ℝ) δt,
      ‖effectiveHamiltonian H s - (hamiltonianSum H + (s : ℂ) • firstOrderPerturb H)‖ ≤
        s ^ 2 * (betaParam H + 32 * alphaParam H * ‖hamiltonianSum H‖)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) δt,
      ‖effectiveHamiltonian H s - hamiltonianSum H‖ ≤
        alphaParam H * s / 2 + s ^ 2 * (betaParam H + 32 * alphaParam H * ‖hamiltonianSum H‖)) := by
  have ⟨_, h2, _, _⟩ := magnus_effectiveHamiltonian_bounds hH hδt0 hsmall
  have hα0 : 0 ≤ alphaParam H := alphaParam_nonneg H
  have hβ0 : 0 ≤ betaParam H := betaParam_nonneg H
  have hsharp : ∀ s ∈ Set.Icc (0 : ℝ) δt,
      ‖effectiveHamiltonian H s - (hamiltonianSum H + (s : ℂ) • firstOrderPerturb H)‖ ≤
        s ^ 2 * (betaParam H + 32 * alphaParam H * ‖hamiltonianSum H‖) := by
    intro s hs
    have h2s := h2 s hs
    have hs2 : s ^ 2 ≤ δt ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
    have hfac1 : alphaParam H + betaParam H * s ≤ 2 * alphaParam H := by nlinarith [hs.2]
    have hfac2 : ‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2 ≤
        2 * ‖hamiltonianSum H‖ := by nlinarith [hs.2]
    have hprod : (alphaParam H + betaParam H * s) *
        (‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2) ≤
        4 * alphaParam H * ‖hamiltonianSum H‖ := by
      calc
        _ ≤ (2 * alphaParam H) * (2 * ‖hamiltonianSum H‖) :=
            mul_le_mul hfac1 hfac2
              (by nlinarith [norm_nonneg (hamiltonianSum H), hα0, hβ0, hs.1])
              (by linarith)
        _ = 4 * alphaParam H * ‖hamiltonianSum H‖ := by ring
    have hcoef : (1 / 3 : ℝ) * betaParam H +
        (4 / 3 : ℝ) * (alphaParam H + betaParam H * s) *
          (‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2) ≤
        betaParam H + 32 * alphaParam H * ‖hamiltonianSum H‖ := by
      have hαH : 0 ≤ alphaParam H * ‖hamiltonianSum H‖ := by positivity
      linarith
    exact h2s.trans (mul_le_mul_of_nonneg_left hcoef (sq_nonneg s))
  refine ⟨hsharp, fun s hs => ?_⟩
  have hsplit : effectiveHamiltonian H s - hamiltonianSum H =
      (s : ℂ) • firstOrderPerturb H +
        (effectiveHamiltonian H s - (hamiltonianSum H + (s : ℂ) • firstOrderPerturb H)) := by abel
  rw [hsplit]
  have hV := norm_firstOrderPerturb_le H
  calc
    ‖(s : ℂ) • firstOrderPerturb H + _‖
        ≤ ‖(s : ℂ) • firstOrderPerturb H‖ +
            ‖effectiveHamiltonian H s - (hamiltonianSum H + (s : ℂ) • firstOrderPerturb H)‖ :=
          norm_add_le _ _
    _ ≤ alphaParam H * s / 2 + s ^ 2 * (betaParam H + 32 * alphaParam H * ‖hamiltonianSum H‖) := by
          refine add_le_add ?_ (hsharp s hs)
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
          nlinarith [hs.1]

/-- Single-step operator error bound `δ = ‖T(δt) - U(δt)‖ ≤ (4/3) h δt²` via Lemma 2 and Duhamel.
-/
theorem singleStepOpError_le_magnus {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {δt : ℝ} (hδt0 : 0 ≤ δt)
    (hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32) :
    singleStepOpError H δt ≤ (4 / 3 : ℝ) * magnusHParam H δt * δt ^ 2 := by
  have ⟨hHeff_herm, hHeff_gen⟩ := effectiveHamiltonian_props hH hδt0 (by linarith)
  have ⟨_, _, hdev, _⟩ := magnus_effectiveHamiltonian_bounds hH hδt0 hsmall
  rw [singleStepOpError_eq, ← hHeff_gen]
  have hduh := norm_exactEvolution_sub_le hHeff_herm (isHermitian_hamiltonianSum hH) δt
  rw [abs_of_nonneg hδt0] at hduh
  have hdev_δt := hdev δt ⟨hδt0, le_refl δt⟩
  calc
    ‖exactEvolution (effectiveHamiltonian H δt) δt - exactEvolution (hamiltonianSum H) δt‖
        ≤ δt * ‖effectiveHamiltonian H δt - hamiltonianSum H‖ := hduh
    _ ≤ δt * ((4 / 3 : ℝ) * magnusHParam H δt * δt) :=
        mul_le_mul_of_nonneg_left hdev_δt hδt0
    _ = (4 / 3 : ℝ) * magnusHParam H δt * δt ^ 2 := by ring

/-- Multi-step operator error bound `Δ = ‖T(δt)^L - U(L δt)‖ ≤ (4/3) L h δt²`. -/
theorem trotterOpError_le_magnus {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {δt : ℝ} (hδt0 : 0 ≤ δt)
    (hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32)
    (L : ℕ) :
    trotterOpError H δt L ≤ (4 / 3 : ℝ) * (L : ℝ) * magnusHParam H δt * δt ^ 2 := by
  have h1 := trotterOpError_le_mul_singleStep hH δt L
  have h2 := singleStepOpError_le_magnus hH hδt0 hsmall
  calc
    trotterOpError H δt L ≤ (L : ℝ) * singleStepOpError H δt := h1
    _ ≤ (L : ℝ) * ((4 / 3 : ℝ) * magnusHParam H δt * δt ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)
    _ = (4 / 3 : ℝ) * (L : ℝ) * magnusHParam H δt * δt ^ 2 := by ring

end Lemma2Magnus

end Papers.arxiv_2102_12655

end

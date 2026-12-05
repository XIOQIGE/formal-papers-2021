module

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2112_14876.Defs

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic SIRS COVID-19 Model: Positivity, Equilibria, and Stability

This module formalizes Sections 2 and 3 of `arXiv:2112.14876` for the deterministic SIRS COVID-19
model (`\label{CV-deter}`), together with the global forward flow `sirFlowWith` used between Poisson
jumps in the stochastic model.

## Main declarations

* **Total population, positivity, and global flow (`Theorem 1`)**:
  `totalPop_eq_of_sirFieldWith`, `mem_nonnegOrthant3_of_sirFieldWith`,
  `mem_posOrthant3_of_sirFieldWith`, `sirFlowWith`, `sirFlow`, `sirFlow_mem_nonnegOrthant3`,
  `sirFlow_mem_posOrthant3`, `existsUnique_global_sirFlow`.
* **Equilibria and next-generation matrix (`Section 3.1`, `Theorem 2`)**:
  `SIRParams.sirField_dfe_eq_zero`, `SIRParams.ngmF_mul_ngmV_inv`,
  `SIRParams.ngmF_mul_ngmV_inv_charpoly`, `SIRParams.sirField_endemicEquil_eq_zero`,
  `SIRParams.endemicEquil_mem_posOrthant3`,
  `SIRParams.existsUnique_endemicEquil_of_one_lt_basicRepro`.
* **Local and global stability of the DFE (`Theorem 3`, repaired `Theorem 4`)**:
  `SIRParams.hasFDerivAt_sirField_dfe`, `SIRParams.dfeJacobian_charpoly`,
  `SIRParams.isHurwitzStable_dfeJacobian_of_basicRepro_lt_one`,
  `SIRParams.exists_ball_localExpDecay_dfe_of_basicRepro_lt_one`,
  `SIRParams.not_lyapunovStable_dfe_of_one_lt_basicRepro`,
  `SIRParams.tendsto_sirFlow_dfe_of_basicRepro_lt_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped Matrix

namespace Papers.arxiv_2112_14876

/-! ### 1. Regularity, Total Population Law, and Orthant Invariance -/

section FieldRegularity

/-- Smoothness (`C¹`) of `sirFieldWith p ξEff` on `Fin 3 → ℝ`. -/
theorem contDiff_sirFieldWith (p : SIRParams) (ξEff : ℝ) :
    ContDiff ℝ 1 (sirFieldWith p ξEff) := by
  refine contDiff_pi' fun i ↦ ?_
  have h0 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x 0) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
  have h1 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x 1) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
  have h2 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x 2) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2
  fin_cases i
  · simpa [sirFieldWith_zero] using
      (((contDiff_const.sub ((contDiff_const.mul h0).mul h1)).sub
        (contDiff_const.mul h0)).add (contDiff_const.mul h2))
  · simpa [sirFieldWith_one] using
      ((contDiff_const.mul h0).mul h1).sub (contDiff_const.mul h1)
  · simpa [sirFieldWith_two] using
      (contDiff_const.mul h1).sub (contDiff_const.mul h2)

/-- Smoothness (`C¹`) of the deterministic SIRS vector field `sirField p`. -/
theorem contDiff_sirField (p : SIRParams) : ContDiff ℝ 1 (sirField p) :=
  contDiff_sirFieldWith p p.ξ

private lemma const_of_hasDerivWithinAt_zero_Ico {f : ℝ → ℝ} {T : ℝ}
    (hf : ∀ s ∈ Ico 0 T, HasDerivWithinAt f 0 (Ici 0) s) {t : ℝ} (ht : t ∈ Ico 0 T) :
    f t = f 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · rfl
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont : ContinuousOn f (Icc 0 t) := fun s hs ↦
    (hf s (hsub hs)).continuousWithinAt.mono Icc_subset_Ici_self
  have hdr : ∀ s ∈ Ico 0 t, HasDerivWithinAt f 0 (Ici s) s := fun s hs ↦
    (hf s ⟨hs.1, hs.2.trans ht.2⟩).mono (Ici_subset_Ici.mpr hs.1)
  exact constant_of_has_deriv_right_zero hcont hdr t ⟨ht.1, le_rfl⟩

private lemma exp_antideriv_nonneg_bound {y a g : ℝ → ℝ} {T : ℝ}
    (ha : ContinuousOn a (Ico 0 T))
    (hy : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (a s * y s + g s) (Ici 0) s)
    (hg : ∀ s ∈ Ico 0 T, 0 ≤ g s) {t : ℝ} (ht : t ∈ Ico 0 T) :
    y 0 * Real.exp (∫ r in 0..t, a r) ≤ y t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont_a : ContinuousOn a (Icc 0 t) := ha.mono hsub
  have hint_a_Icc : IntegrableOn a (Icc 0 t) volume := hcont_a.integrableOn_Icc
  have hint_a : ∀ s ∈ Icc 0 t, IntervalIntegrable a volume 0 s := fun s hs ↦
    (hcont_a.mono (uIcc_subset_Icc ⟨le_rfl, ht.1⟩ hs)).intervalIntegrable
  let A : ℝ → ℝ := fun s ↦ ∫ r in 0..s, a r
  let w : ℝ → ℝ := fun s ↦ Real.exp (-A s) * y s
  have hcont_A : ContinuousOn A (Icc 0 t) :=
    (intervalIntegral.continuousOn_primitive_Icc hint_a_Icc).congr fun s hs ↦ by
      dsimp only [A]
      rw [intervalIntegral.integral_of_le hs.1, integral_Icc_eq_integral_Ioc]
  have hcont_y : ContinuousOn y (Icc 0 t) := fun s hs ↦
    (hy s (hsub hs)).continuousWithinAt.mono Icc_subset_Ici_self
  have hcont_w : ContinuousOn w (Icc 0 t) :=
    (ContinuousOn.comp Real.continuous_exp.continuousOn hcont_A.neg (mapsTo_univ _ _)).mul hcont_y
  have hw_deriv : ∀ s ∈ interior (Icc 0 t),
      HasDerivWithinAt w (Real.exp (-A s) * g s) (interior (Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_T : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hca : ContinuousAt a s := (hcont_a s ⟨hs.1.le, hs.2.le⟩).continuousAt
      (Icc_mem_nhds hs.1 hs.2)
    have hA_d : HasDerivAt A (a s) s :=
      intervalIntegral.integral_hasDerivAt_right (hint_a s ⟨hs.1.le, hs.2.le⟩)
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
          (fun r hr ↦ (hcont_a r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2))
          s hs)
        hca
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (-A r)) (Real.exp (-A s) * -(a s)) s :=
      hA_d.neg.exp
    have hy_d : HasDerivAt y (a s * y s + g s) s := (hy s hs_T).hasDerivAt (Ici_mem_nhds hs.1)
    exact ((hexp_d.mul hy_d).congr_deriv (by ring)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont_w hw_deriv
    fun s hs ↦ by
      rw [interior_Icc] at hs
      exact mul_nonneg (Real.exp_pos _).le (hg s ⟨hs.1.le, hs.2.trans ht.2⟩)
  have hw0t : w 0 ≤ w t := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  dsimp only [w, A] at hw0t
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at hw0t
  have hexp_pos : 0 < Real.exp (∫ r in 0..t, a r) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hw0t hexp_pos.le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    mul_comm (Real.exp _)] at hmul
  exact hmul

/-- Closed-form total population `N(t) = θ / η + (N(0) - θ / η) * exp (-η t)` along any solution
of `sirFieldWith p ξEff` on `[0, T)` (with `η ≠ 0`). -/
theorem totalPop_eq_of_sirFieldWith {p : SIRParams} {ξEff T : ℝ} (hη : p.η ≠ 0)
    {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (sirFieldWith p ξEff (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    totalPop (x t) = p.θ / p.η + (totalPop (x 0) - p.θ / p.η) * Real.exp (-p.η * t) := by
  let N : ℝ → ℝ := fun s ↦ totalPop (x s)
  let u : ℝ → ℝ := fun s ↦ Real.exp (p.η * s) * (N s - p.θ / p.η)
  have hN : ∀ s ∈ Ico 0 T, HasDerivWithinAt N (p.θ - p.η * N s) (Ici 0) s := by
    intro s hs
    have hc := hasDerivWithinAt_pi.mp (hx s hs)
    exact (((hc 0).add (hc 1)).add (hc 2)).congr_deriv (by
      simp only [N, totalPop_def, sirFieldWith_zero, sirFieldWith_one, sirFieldWith_two]; ring)
  have hu : ∀ s ∈ Ico 0 T, HasDerivWithinAt u 0 (Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (p.η * r)) (Real.exp (p.η * s) * p.η)
        (Ici 0) s :=
      (((hasDerivWithinAt_id s (Ici 0)).const_mul p.η).congr_deriv (by ring)).exp
    refine (hexp.mul ((hN s hs).sub_const (p.θ / p.η))).congr_deriv ?_
    have hcancel : p.η * (p.θ / p.η) = p.θ := mul_div_cancel₀ p.θ hη
    calc
      Real.exp (p.η * s) * p.η * (N s - p.θ / p.η) +
          Real.exp (p.η * s) * (p.θ - p.η * N s)
        = Real.exp (p.η * s) * (p.θ - p.η * (p.θ / p.η)) := by ring
      _ = 0 := by rw [hcancel, sub_self, mul_zero]
  have hu_const := const_of_hasDerivWithinAt_zero_Ico hu ht
  dsimp only [u] at hu_const
  rw [mul_zero, Real.exp_zero, one_mul] at hu_const
  have hmul : N t - p.θ / p.η = (N 0 - p.θ / p.η) * Real.exp (-p.η * t) := by
    have hinv := congrArg (fun z ↦ Real.exp (-p.η * t) * z) hu_const
    rw [← mul_assoc, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_comm,
      ← neg_mul] at hinv
    exact hinv
  change N t = p.θ / p.η + (N 0 - p.θ / p.η) * Real.exp (-p.η * t)
  linarith

/-- Total population along any solution of `sirFieldWith p ξEff` on `[0, T)` is bounded above by
`max (totalPop (x 0)) (p.θ / p.η)` when `0 < p.η`. -/
theorem totalPop_le_of_sirFieldWith {p : SIRParams} {ξEff T : ℝ} (hη : 0 < p.η)
    {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (sirFieldWith p ξEff (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    totalPop (x t) ≤ max (totalPop (x 0)) (p.θ / p.η) := by
  rw [totalPop_eq_of_sirFieldWith hη.ne' hx ht]
  have hexp_pos : 0 < Real.exp (-p.η * t) := Real.exp_pos _
  have hexp_le : Real.exp (-p.η * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  set M := max (totalPop (x 0)) (p.θ / p.η)
  have hdiff : totalPop (x 0) - p.θ / p.η ≤ M - p.θ / p.η := sub_le_sub_right (le_max_left _ _) _
  have hnn : 0 ≤ M - p.θ / p.η := sub_nonneg.mpr (le_max_right _ _)
  calc
    p.θ / p.η + (totalPop (x 0) - p.θ / p.η) * Real.exp (-p.η * t)
      ≤ p.θ / p.η + (M - p.θ / p.η) * Real.exp (-p.η * t) := by gcongr
    _ ≤ p.θ / p.η + (M - p.θ / p.η) * 1 := by gcongr
    _ = M := by ring

private lemma nonneg_components_of_sirFieldWith {p : SIRParams} {ξEff T : ℝ}
    (hθ : 0 ≤ p.θ) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x : ℝ → Fin 3 → ℝ} (hx0 : x 0 ∈ nonnegOrthant3)
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (sirFieldWith p ξEff (x t)) (Ici 0) t) :
    (∀ s ∈ Ico 0 T, 0 ≤ x s 1) ∧ (∀ s ∈ Ico 0 T, 0 ≤ x s 2) ∧ (∀ s ∈ Ico 0 T, 0 ≤ x s 0) := by
  have hcont : ∀ i, ContinuousOn (fun s ↦ x s i) (Ico 0 T) := fun i s hs ↦
    ((hasDerivWithinAt_pi.mp (hx s hs) i).continuousWithinAt).mono Ico_subset_Ici_self
  have h1 : ∀ s ∈ Ico 0 T, 0 ≤ x s 1 := fun s hs ↦ by
    have hbound := exp_antideriv_nonneg_bound
      (y := fun r ↦ x r 1) (a := fun r ↦ ξEff * x r 0 - (p.η + p.γ)) (g := fun _ ↦ 0)
      ((continuousOn_const.mul (hcont 0)).sub continuousOn_const)
      (fun r hr ↦ by
        have hxi := hasDerivWithinAt_pi.mp (hx r hr) 1
        rw [sirFieldWith_one] at hxi
        exact hxi.congr_deriv (by ring))
      (fun _ _ ↦ le_rfl) hs
    exact (mul_nonneg (hx0 1) (Real.exp_pos _).le).trans hbound
  have h2 : ∀ s ∈ Ico 0 T, 0 ≤ x s 2 := fun s hs ↦ by
    have hbound := exp_antideriv_nonneg_bound
      (y := fun r ↦ x r 2) (a := fun _ ↦ -(p.η + p.ρ)) (g := fun r ↦ p.γ * x r 1)
      continuousOn_const
      (fun r hr ↦ by
        have hxr := hasDerivWithinAt_pi.mp (hx r hr) 2
        rw [sirFieldWith_two] at hxr
        exact hxr.congr_deriv (by ring))
      (fun r hr ↦ mul_nonneg hγ (h1 r hr)) hs
    exact (mul_nonneg (hx0 2) (Real.exp_pos _).le).trans hbound
  have h0 : ∀ s ∈ Ico 0 T, 0 ≤ x s 0 := fun s hs ↦ by
    have hbound := exp_antideriv_nonneg_bound
      (y := fun r ↦ x r 0) (a := fun r ↦ -(ξEff * x r 1 + p.η)) (g := fun r ↦ p.θ + p.ρ * x r 2)
      (((continuousOn_const.mul (hcont 1)).add continuousOn_const).neg)
      (fun r hr ↦ by
        have hxs := hasDerivWithinAt_pi.mp (hx r hr) 0
        rw [sirFieldWith_zero] at hxs
        exact hxs.congr_deriv (by ring))
      (fun r hr ↦ add_nonneg hθ (mul_nonneg hρ (h2 r hr))) hs
    exact (mul_nonneg (hx0 0) (Real.exp_pos _).le).trans hbound
  exact ⟨h1, h2, h0⟩

/-- Forward invariance of `nonnegOrthant3` along any solution of `sirFieldWith p ξEff` on
`[0, T)`, valid for arbitrary `ξEff : ℝ`. -/
theorem mem_nonnegOrthant3_of_sirFieldWith {p : SIRParams} {ξEff T : ℝ}
    (hθ : 0 ≤ p.θ) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x : ℝ → Fin 3 → ℝ} (hx0 : x 0 ∈ nonnegOrthant3)
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (sirFieldWith p ξEff (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    x t ∈ nonnegOrthant3 := by
  obtain ⟨h1, h2, h0⟩ := nonneg_components_of_sirFieldWith hθ hγ hρ hx0 hx
  intro i
  fin_cases i
  · exact h0 t ht
  · exact h1 t ht
  · exact h2 t ht

/-- Forward invariance of the open positive orthant `posOrthant3` along any solution of
`sirFieldWith p ξEff` on `[0, T)`. -/
theorem mem_posOrthant3_of_sirFieldWith {p : SIRParams} {ξEff T : ℝ}
    (hθ : 0 ≤ p.θ) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x : ℝ → Fin 3 → ℝ} (hx0 : x 0 ∈ posOrthant3)
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (sirFieldWith p ξEff (x t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    x t ∈ posOrthant3 := by
  have hx0_nn : x 0 ∈ nonnegOrthant3 := posOrthant3_subset_nonnegOrthant3 hx0
  obtain ⟨h1, h2, h0⟩ := nonneg_components_of_sirFieldWith hθ hγ hρ hx0_nn hx
  have hcont : ∀ i, ContinuousOn (fun s ↦ x s i) (Ico 0 T) := fun i s hs ↦
    ((hasDerivWithinAt_pi.mp (hx s hs) i).continuousWithinAt).mono Ico_subset_Ici_self
  have hp1 : 0 < x t 1 := by
    have hbound := exp_antideriv_nonneg_bound
      (y := fun r ↦ x r 1) (a := fun r ↦ ξEff * x r 0 - (p.η + p.γ)) (g := fun _ ↦ 0)
      ((continuousOn_const.mul (hcont 0)).sub continuousOn_const)
      (fun r hr ↦ by
        have hxi := hasDerivWithinAt_pi.mp (hx r hr) 1
        rw [sirFieldWith_one] at hxi
        exact hxi.congr_deriv (by ring))
      (fun _ _ ↦ le_rfl) ht
    exact lt_of_lt_of_le (mul_pos (hx0 1) (Real.exp_pos _)) hbound
  have hp2 : 0 < x t 2 := by
    have hbound := exp_antideriv_nonneg_bound
      (y := fun r ↦ x r 2) (a := fun _ ↦ -(p.η + p.ρ)) (g := fun r ↦ p.γ * x r 1)
      continuousOn_const
      (fun r hr ↦ by
        have hxr := hasDerivWithinAt_pi.mp (hx r hr) 2
        rw [sirFieldWith_two] at hxr
        exact hxr.congr_deriv (by ring))
      (fun r hr ↦ mul_nonneg hγ (h1 r hr)) ht
    exact lt_of_lt_of_le (mul_pos (hx0 2) (Real.exp_pos _)) hbound
  have hp0 : 0 < x t 0 := by
    have hbound := exp_antideriv_nonneg_bound
      (y := fun r ↦ x r 0) (a := fun r ↦ -(ξEff * x r 1 + p.η)) (g := fun r ↦ p.θ + p.ρ * x r 2)
      (((continuousOn_const.mul (hcont 1)).add continuousOn_const).neg)
      (fun r hr ↦ by
        have hxs := hasDerivWithinAt_pi.mp (hx r hr) 0
        rw [sirFieldWith_zero] at hxs
        exact hxs.congr_deriv (by ring))
      (fun r hr ↦ add_nonneg hθ (mul_nonneg hρ (h2 r hr))) ht
    exact lt_of_lt_of_le (mul_pos (hx0 0) (Real.exp_pos _)) hbound
  intro i
  fin_cases i <;> assumption

end FieldRegularity

/-! ### 2. Global Forward Flow for `sirFieldWith` and Theorem 1 (Positivity) -/

section GlobalFlow

private lemma isCompact_orthantCap (M : ℝ) :
    IsCompact {x : Fin 3 → ℝ | x ∈ nonnegOrthant3 ∧ totalPop x ≤ M} := by
  let K : Set (Fin 3 → ℝ) := {x | x ∈ nonnegOrthant3 ∧ totalPop x ≤ M}
  have hK_closed : IsClosed K := by
    refine isClosed_nonnegOrthant3.inter (isClosed_le (f := totalPop) (g := fun _ ↦ M) ?_
      continuous_const)
    exact ((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)
  refine Metric.isCompact_of_isClosed_isBounded hK_closed ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max M 0, fun x hx ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (le_max_right M 0)]
  intro i
  rw [Real.norm_of_nonneg (hx.1 i)]
  exact (coord_le_totalPop_of_mem_nonnegOrthant3 hx.1 i).trans (hx.2.trans (le_max_left M 0))

/-- Global forward existence and uniqueness on `[0, ∞)` for `sirFieldWith p ξEff` starting from
any `x₀ ∈ nonnegOrthant3`. -/
theorem existsUnique_globalForward_sirFieldWith {p : SIRParams} {ξEff : ℝ}
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) :
    ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ nonnegOrthant3 ∧ totalPop (x t) ≤ max (totalPop x₀) (p.θ / p.η) ∧
          HasDerivAt x (sirFieldWith p ξEff (x t)) t) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (sirFieldWith p ξEff (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  let M : ℝ := max (totalPop x₀) (p.θ / p.η)
  let K : Set (Fin 3 → ℝ) := {x | x ∈ nonnegOrthant3 ∧ totalPop x ≤ M}
  have htrap : ∀ (T : ℝ) (γ : ℝ → Fin 3 → ℝ), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set (Fin 3 → ℝ)) ∧
        HasDerivWithinAt γ (sirFieldWith p ξEff (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ_sol t ht
    have hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt γ (sirFieldWith p ξEff (γ s)) (Ici 0) s :=
      fun s hs ↦ (hγ_sol s hs).2
    refine ⟨mem_nonnegOrthant3_of_sirFieldWith hθ hγ hρ (hγ0 ▸ hx₀) hderiv ht, ?_⟩
    simpa only [M, hγ0] using totalPop_le_of_sirFieldWith hη hderiv ht
  obtain ⟨x, hx0_eq, hx_sol, hx_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
      (contDiff_sirFieldWith p ξEff).contDiffOn (mem_univ x₀) (isCompact_orthantCap M)
      (subset_univ K) htrap
  exact ⟨x, hx0_eq, fun t ht ↦ ⟨(hx_sol t ht).2.1.1, (hx_sol t ht).2.1.2, (hx_sol t ht).2.2⟩,
    fun y hy0 hy ↦ hx_uniq y hy0 fun t ht ↦ ⟨mem_univ _, hy t ht⟩⟩

/-- Canonical global forward solution `sirFlowWith p ξEff x₀ : ℝ → Fin 3 → ℝ` of the SIRS ODE
with effective contact rate `ξEff` starting at `x₀`. -/
def sirFlowWith (p : SIRParams) (ξEff : ℝ) (x₀ : Fin 3 → ℝ) : ℝ → Fin 3 → ℝ := by
  classical
  exact if h : 0 ≤ p.θ ∧ 0 < p.η ∧ 0 ≤ p.γ ∧ 0 ≤ p.ρ ∧ x₀ ∈ nonnegOrthant3 then
    (existsUnique_globalForward_sirFieldWith (p := p) (ξEff := ξEff)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else
    fun _ ↦ x₀

private lemma sirFlowWith_eq_choose {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) :
    sirFlowWith p ξEff x₀ =
      (existsUnique_globalForward_sirFieldWith (p := p) (ξEff := ξEff) hθ hη hγ hρ hx₀).choose := by
  classical
  have h : 0 ≤ p.θ ∧ 0 < p.η ∧ 0 ≤ p.γ ∧ 0 ≤ p.ρ ∧ x₀ ∈ nonnegOrthant3 :=
    ⟨hθ, hη, hγ, hρ, hx₀⟩
  change (if h' : 0 ≤ p.θ ∧ 0 < p.η ∧ 0 ≤ p.γ ∧ 0 ≤ p.ρ ∧ x₀ ∈ nonnegOrthant3 then
    (existsUnique_globalForward_sirFieldWith (p := p) (ξEff := ξEff)
      h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2).choose
    else fun _ ↦ x₀) = _
  split_ifs
  rfl

/-- Initial condition `sirFlowWith p ξEff x₀ 0 = x₀`. -/
@[simp]
theorem sirFlowWith_zero (p : SIRParams) (ξEff : ℝ) (x₀ : Fin 3 → ℝ) :
    sirFlowWith p ξEff x₀ 0 = x₀ := by
  classical
  change (if h : 0 ≤ p.θ ∧ 0 < p.η ∧ 0 ≤ p.γ ∧ 0 ≤ p.ρ ∧ x₀ ∈ nonnegOrthant3 then
    (existsUnique_globalForward_sirFieldWith (p := p) (ξEff := ξEff)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
    else fun _ ↦ x₀) 0 = x₀
  split_ifs with h
  · exact (existsUnique_globalForward_sirFieldWith (p := p) (ξEff := ξEff)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose_spec.1
  · rfl

/-- Exact ODE derivative `HasDerivAt` for `sirFlowWith p ξEff x₀` on `[0, ∞)`. -/
theorem hasDerivAt_sirFlowWith {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (sirFlowWith p ξEff x₀) (sirFieldWith p ξEff (sirFlowWith p ξEff x₀ t)) t := by
  have heq := sirFlowWith_eq_choose (p := p) ξEff hθ hη hγ hρ hx₀
  have hspec := (existsUnique_globalForward_sirFieldWith (p := p) (ξEff := ξEff)
    hθ hη hγ hρ hx₀).choose_spec
  simpa only [heq] using (hspec.2.1 t ht).2.2

/-- Continuity of `sirFlowWith p ξEff x₀` on `[0, ∞)`. -/
theorem continuousOn_sirFlowWith {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) :
    ContinuousOn (sirFlowWith p ξEff x₀) (Ici 0) := fun _ ht ↦
  (hasDerivAt_sirFlowWith ξEff hθ hη hγ hρ hx₀ ht).continuousAt.continuousWithinAt

/-- Forward invariance of `nonnegOrthant3` under `sirFlowWith p ξEff`. -/
theorem sirFlowWith_mem_nonnegOrthant3 {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    sirFlowWith p ξEff x₀ t ∈ nonnegOrthant3 := by
  have heq := sirFlowWith_eq_choose (p := p) ξEff hθ hη hγ hρ hx₀
  have hspec := (existsUnique_globalForward_sirFieldWith (p := p) (ξEff := ξEff)
    hθ hη hγ hρ hx₀).choose_spec
  simpa only [heq] using (hspec.2.1 t ht).1

/-- Forward invariance of the open positive orthant `posOrthant3` under `sirFlowWith p ξEff`. -/
theorem sirFlowWith_mem_posOrthant3 {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    sirFlowWith p ξEff x₀ t ∈ posOrthant3 :=
  mem_posOrthant3_of_sirFieldWith hθ hγ hρ ((sirFlowWith_zero p ξEff x₀).symm ▸ hx₀)
    (fun _ hs ↦ (hasDerivAt_sirFlowWith ξEff hθ hη hγ hρ
      (posOrthant3_subset_nonnegOrthant3 hx₀) hs.1).hasDerivWithinAt)
    ⟨ht, lt_add_one t⟩

/-- Closed-form total population along `sirFlowWith p ξEff x₀`. -/
theorem totalPop_sirFlowWith_eq {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    totalPop (sirFlowWith p ξEff x₀ t) =
      p.θ / p.η + (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * t) := by
  have heq := totalPop_eq_of_sirFieldWith hη.ne'
    (fun _ hs ↦ (hasDerivAt_sirFlowWith ξEff hθ hη hγ hρ hx₀ hs.1).hasDerivWithinAt)
    ⟨ht, lt_add_one t⟩
  simpa only [sirFlowWith_zero] using heq

/-- Uniform upper bound `totalPop (sirFlowWith p ξEff x₀ t) ≤ max (totalPop x₀) (p.θ / p.η)`. -/
theorem totalPop_sirFlowWith_le {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    totalPop (sirFlowWith p ξEff x₀ t) ≤ max (totalPop x₀) (p.θ / p.η) := by
  have hle := totalPop_le_of_sirFieldWith hη
    (fun _ hs ↦ (hasDerivAt_sirFlowWith ξEff hθ hη hγ hρ hx₀ hs.1).hasDerivWithinAt)
    ⟨ht, lt_add_one t⟩
  simpa only [sirFlowWith_zero] using hle

/-- Global uniqueness of any solution on `[0, ∞)` agreeing with `sirFlowWith p ξEff x₀`. -/
theorem sirFlowWith_unique {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) {y : ℝ → Fin 3 → ℝ} (hy0 : y 0 = x₀)
    (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (sirFieldWith p ξEff (y t)) (Ici 0) t) :
    EqOn y (sirFlowWith p ξEff x₀) (Ici 0) := by
  have heq := sirFlowWith_eq_choose (p := p) ξEff hθ hη hγ hρ hx₀
  have hspec := (existsUnique_globalForward_sirFieldWith (p := p) (ξEff := ξEff)
    hθ hη hγ hρ hx₀).choose_spec
  simpa only [heq] using hspec.2.2 y hy0 hy

/-- Forward uniqueness on `[0, T)` for `sirFieldWith p ξEff`. -/
theorem eqOn_Ico_sirFlowWith {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin 3 → ℝ} (hy0 : y 0 = x₀)
    (hy : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (sirFieldWith p ξEff (y t)) (Ici 0) t) :
    EqOn y (sirFlowWith p ξEff x₀) (Ico 0 T) := by
  obtain ⟨J, γ, _, _, _, _, _, -, huniq_Ico, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ (contDiff_sirFieldWith p ξEff).contDiffOn
      (mem_univ x₀)
  have h1 := huniq_Ico T y hT hy0 fun t ht ↦ ⟨mem_univ _, hy t ht⟩
  have h2 := huniq_Ico T (sirFlowWith p ξEff x₀) hT (sirFlowWith_zero p ξEff x₀)
    fun _ ht ↦ ⟨mem_univ _, (hasDerivAt_sirFlowWith ξEff hθ hη hγ hρ hx₀ ht.1).hasDerivWithinAt⟩
  intro t ht
  exact (h1.2 ht).trans (h2.2 ht).symm

/-- Semigroup flow property
`sirFlowWith p ξEff (sirFlowWith p ξEff x₀ s) t = sirFlowWith p ξEff x₀ (s + t)` for `0 ≤ s` and
`0 ≤ t`. -/
theorem sirFlowWith_add {p : SIRParams} (ξEff : ℝ)
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sirFlowWith p ξEff (sirFlowWith p ξEff x₀ s) t = sirFlowWith p ξEff x₀ (s + t) := by
  let y : ℝ → Fin 3 → ℝ := fun r ↦ sirFlowWith p ξEff x₀ (s + r)
  have hxs : sirFlowWith p ξEff x₀ s ∈ nonnegOrthant3 :=
    sirFlowWith_mem_nonnegOrthant3 ξEff hθ hη hγ hρ hx₀ hs
  have hy0 : y 0 = sirFlowWith p ξEff x₀ s := by simp [y]
  have hy : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt y (sirFieldWith p ξEff (y r)) (Ici 0) r := by
    intro r hr
    have hd := hasDerivAt_sirFlowWith ξEff hθ hη hγ hρ hx₀ (add_nonneg hs hr)
    have hcomp : HasDerivAt (fun u ↦ s + u) 1 r := (hasDerivAt_id r).const_add s
    exact ((HasDerivAt.scomp r hd hcomp).congr_deriv (one_smul _ _)).hasDerivWithinAt
  exact (sirFlowWith_unique ξEff hθ hη hγ hρ hxs hy0 hy ht).symm

/-- Canonical global forward solution `sirFlow p x₀` of the deterministic COVID-19 SIRS ODE
`\label{CV-deter}`. -/
def sirFlow (p : SIRParams) (x₀ : Fin 3 → ℝ) : ℝ → Fin 3 → ℝ :=
  sirFlowWith p p.ξ x₀

/-- Defining equation for `sirFlow`. -/
theorem sirFlow_def (p : SIRParams) (x₀ : Fin 3 → ℝ) : sirFlow p x₀ = sirFlowWith p p.ξ x₀ := rfl

@[simp]
theorem sirFlow_zero (p : SIRParams) (x₀ : Fin 3 → ℝ) : sirFlow p x₀ 0 = x₀ :=
  sirFlowWith_zero p p.ξ x₀

/-- **Theorem 1 (Positivity, nonnegative orthant)**: `nonnegOrthant3` is positively invariant under
the deterministic SIRS model `\label{CV-deter}`. -/
theorem sirFlow_mem_nonnegOrthant3 {p : SIRParams}
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    sirFlow p x₀ t ∈ nonnegOrthant3 :=
  sirFlowWith_mem_nonnegOrthant3 p.ξ hθ hη hγ hρ hx₀ ht

/-- **Theorem 1 (Positivity, open positive orthant)**: `posOrthant3` is positively invariant under
the deterministic SIRS model `\label{CV-deter}`. -/
theorem sirFlow_mem_posOrthant3 {p : SIRParams}
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    sirFlow p x₀ t ∈ posOrthant3 :=
  sirFlowWith_mem_posOrthant3 p.ξ hθ hη hγ hρ hx₀ ht

/-- **Theorem 1 (Global existence, uniqueness, and positivity)**: for any initial state
`x₀ ∈ nonnegOrthant3`, `sirFlow p x₀` is the unique global solution on `[0, ∞)` and stays in
`nonnegOrthant3` (and in `posOrthant3` whenever `x₀ ∈ posOrthant3`). -/
theorem existsUnique_global_sirFlow {p : SIRParams}
    (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) :
    (∀ t ≥ 0, sirFlow p x₀ t ∈ nonnegOrthant3 ∧
        HasDerivAt (sirFlow p x₀) (sirField p (sirFlow p x₀ t)) t) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = x₀ →
        (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (sirField p (y s)) (Ici 0) s) →
        EqOn y (sirFlow p x₀) (Ici 0) :=
  ⟨fun _ ht ↦ ⟨sirFlow_mem_nonnegOrthant3 hθ hη hγ hρ hx₀ ht,
      hasDerivAt_sirFlowWith p.ξ hθ hη hγ hρ hx₀ ht⟩,
    fun _ hy0 hy ↦ sirFlowWith_unique p.ξ hθ hη hγ hρ hx₀ hy0 hy⟩

end GlobalFlow

/-! ### 3. Equilibria, Next-Generation Matrix, and Endemic Equilibrium (Section 3.1 & Theorem 2) -/

namespace SIRParams

/-- `p.dfe = (θ / η, 0, 0)` is an equilibrium of `sirField p` whenever `η ≠ 0`. -/
@[simp]
theorem sirField_dfe_eq_zero {p : SIRParams} (hη : p.η ≠ 0) :
    sirField p p.dfe = 0 := by
  ext i
  fin_cases i
  · change sirField p p.dfe 0 = 0
    simp only [sirField_zero, dfe_zero, dfe_one, dfe_two, mul_zero, sub_zero,
      add_zero, mul_div_cancel₀ _ hη, sub_self]
  · change sirField p p.dfe 1 = 0
    simp only [sirField_one, dfe_one, mul_zero, sub_self]
  · change sirField p p.dfe 2 = 0
    simp only [sirField_two, dfe_one, dfe_two, mul_zero, sub_self]

/-- Any equilibrium `(S, 0, R)` with zero infectious population equals `p.dfe` (for `η > 0`,
`ρ ≥ 0`). -/
theorem eq_dfe_of_sirField_eq_zero_of_one_eq_zero {p : SIRParams} (hη : 0 < p.η) (hρ : 0 ≤ p.ρ)
    {x : Fin 3 → ℝ} (heq : sirField p x = 0) (hx1 : x 1 = 0) : x = p.dfe := by
  have h0 : p.θ - p.ξ * x 0 * x 1 - p.η * x 0 + p.ρ * x 2 = 0 := by
    simpa [sirField_zero] using congrFun heq 0
  have h2 : p.γ * x 1 - (p.η + p.ρ) * x 2 = 0 := by
    simpa [sirField_two] using congrFun heq 2
  rw [hx1, mul_zero, zero_sub] at h2
  have hx2 : x 2 = 0 := by
    have hηρ : p.η + p.ρ ≠ 0 := by linarith
    exact (mul_eq_zero.mp (by linarith : (p.η + p.ρ) * x 2 = 0)).resolve_left hηρ
  rw [hx1, hx2, mul_zero, sub_zero, mul_zero, add_zero] at h0
  have hx0 : x 0 = p.θ / p.η := by
    rw [eq_div_iff hη.ne']
    linarith
  ext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2

/-- Next-generation transition Jacobian `V` is nonsingular with determinant `(η + γ) * η`. -/
theorem ngmV_det {p : SIRParams} : p.ngmV.det = (p.η + p.γ) * p.η := by
  rw [Matrix.det_fin_two]
  simp [ngmV_def]

/-- Exact formula for `F * V⁻¹` at the disease-free equilibrium (`\label{eq:11}`), showing
its `(0, 0)` entry equals `p.basicRepro = ξ θ / (η (γ + η))` and all other entries vanish. -/
theorem ngmF_mul_ngmV_inv {p : SIRParams} (hη : 0 < p.η) (hηγ : 0 < p.η + p.γ) :
    p.ngmF * p.ngmV⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => p.basicRepro
        | _, _ => 0 := by
  let Vinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (p.η + p.γ)⁻¹
      | 0, 1 => 0
      | 1, 0 => -(p.ξ * p.θ / (p.η ^ 2 * (p.η + p.γ)))
      | 1, 1 => p.η⁻¹
  have hinv : p.ngmV⁻¹ = Vinv := Matrix.inv_eq_left_inv (A := p.ngmV) (B := Vinv) (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Vinv, ngmV_def, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hηγ.ne']
    · field_simp [hη.ne', hηγ.ne']; ring
    · field_simp [hη.ne'])
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Vinv, ngmF_def, Matrix.mul_apply, Fin.sum_univ_two, basicRepro_def]
  field_simp [hη.ne', hηγ.ne']

/-- Characteristic polynomial of the next-generation matrix `F * V⁻¹`: `X * (X - C ψ₀)`. -/
theorem ngmF_mul_ngmV_inv_charpoly {p : SIRParams} (hη : 0 < p.η) (hηγ : 0 < p.η + p.γ) :
    (p.ngmF * p.ngmV⁻¹).charpoly = X * (X - C p.basicRepro) := by
  rw [ngmF_mul_ngmV_inv hη hηγ, Matrix.charpoly_fin_two]
  simp only [Matrix.of_apply, Matrix.trace_fin_two, Matrix.det_fin_two, mul_zero, sub_zero,
    add_zero, map_zero]
  ring

/-- `p.endemicEquil` is an equilibrium of `sirField p` whenever `ξ ≠ 0`, `η ≠ 0`, `η + γ ≠ 0`,
and `η + ρ + γ ≠ 0`. -/
@[simp]
theorem sirField_endemicEquil_eq_zero {p : SIRParams}
    (hξ : p.ξ ≠ 0) (hη : p.η ≠ 0) (hηγ : p.η + p.γ ≠ 0) (hηργ : p.η + p.ρ + p.γ ≠ 0) :
    sirField p p.endemicEquil = 0 := by
  have hden1 : p.ξ * (p.η + p.ρ + p.γ) ≠ 0 := mul_ne_zero hξ hηργ
  have hden2 : p.η * (p.η + p.γ) ≠ 0 := mul_ne_zero hη hηγ
  ext i
  fin_cases i
  · change sirField p p.endemicEquil 0 = 0
    simp only [sirField_zero, endemicEquil_zero, endemicEquil_one, endemicEquil_two,
      basicRepro_def]
    field_simp
    ring
  · change sirField p p.endemicEquil 1 = 0
    simp only [sirField_one, endemicEquil_zero, endemicEquil_one]
    field_simp
    ring
  · change sirField p p.endemicEquil 2 = 0
    simp only [sirField_two, endemicEquil_one, endemicEquil_two]
    field_simp
    ring

/-- When `p.IsPos` and `1 < p.basicRepro`, `p.endemicEquil` lies in the open positive orthant
`posOrthant3`. -/
theorem endemicEquil_mem_posOrthant3 {p : SIRParams} (hp : p.IsPos) (hpsi : 1 < p.basicRepro) :
    p.endemicEquil ∈ posOrthant3 := by
  have hθ := hp.θ_pos; have hξ := hp.ξ_pos; have hη := hp.η_pos
  have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  rw [endemicEquil_def, sirVec_mem_posOrthant3_iff]
  refine ⟨by positivity, mul_pos (div_pos (by positivity) (by positivity)) (sub_pos.mpr hpsi),
    mul_pos (div_pos (by positivity) (by positivity)) (sub_pos.mpr hpsi)⟩

/-- **Theorem 2 (Endemic Equilibrium)**: under `p.IsPos` and `ψ₀ > 1`, `p.endemicEquil` is the
unique equilibrium of `\label{CV-deter}` in `posOrthant3`. -/
theorem existsUnique_endemicEquil_of_one_lt_basicRepro {p : SIRParams} (hp : p.IsPos)
    (hpsi : 1 < p.basicRepro) :
    ∃! x : Fin 3 → ℝ, x ∈ posOrthant3 ∧ sirField p x = 0 := by
  have hξ := hp.ξ_pos; have hη := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  refine ⟨p.endemicEquil, ⟨endemicEquil_mem_posOrthant3 hp hpsi,
      sirField_endemicEquil_eq_zero hξ.ne' hη.ne' (by positivity) (by positivity)⟩, ?_⟩
  rintro x ⟨hx_pos, heq⟩
  have hx1_ne : x 1 ≠ 0 := (hx_pos 1).ne'
  have h0 : p.θ - p.ξ * x 0 * x 1 - p.η * x 0 + p.ρ * x 2 = 0 := by
    simpa [sirField_zero] using congrFun heq 0
  have h1 : p.ξ * x 0 * x 1 - (p.η + p.γ) * x 1 = 0 := by
    simpa [sirField_one] using congrFun heq 1
  have h2 : p.γ * x 1 - (p.η + p.ρ) * x 2 = 0 := by
    simpa [sirField_two] using congrFun heq 2
  have hx0 : x 0 = (p.η + p.γ) / p.ξ := by
    have hfac : (p.ξ * x 0 - (p.η + p.γ)) * x 1 = 0 := by linarith
    have hlin : p.ξ * x 0 - (p.η + p.γ) = 0 := (mul_eq_zero.mp hfac).resolve_right hx1_ne
    rw [eq_div_iff hξ.ne']
    linarith
  have hx2 : x 2 = p.γ / (p.η + p.ρ) * x 1 := by
    have hηρ : p.η + p.ρ ≠ 0 := by positivity
    field_simp [hηρ]
    linarith
  have hx1 : x 1 =
      (p.η + p.ρ) * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (p.basicRepro - 1) := by
    have hηργ : p.η + p.ρ + p.γ ≠ 0 := by positivity
    have hηρ : p.η + p.ρ ≠ 0 := by positivity
    rw [hx0, hx2] at h0
    rw [basicRepro_def]
    field_simp [hξ.ne', hη.ne', hηρ, hηργ] at h0 ⊢
    linarith
  ext i
  fin_cases i
  · exact hx0
  · exact hx1
  · change x 2 = p.endemicEquil 2
    rw [hx2, hx1, endemicEquil_two]
    field_simp [show p.η + p.ρ ≠ 0 by positivity]

/-- Nonexistence of positive-infection equilibria when `ψ₀ ≤ 1`. -/
theorem not_exists_sirField_eq_zero_of_basicRepro_le_one {p : SIRParams}
    (hξ : 0 < p.ξ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    (hpsi : p.basicRepro ≤ 1) :
    ¬ ∃ x : Fin 3 → ℝ, 0 < x 1 ∧ sirField p x = 0 := by
  rintro ⟨x, hx1, heq⟩
  have h0 : p.θ - p.ξ * x 0 * x 1 - p.η * x 0 + p.ρ * x 2 = 0 := by
    simpa [sirField_zero] using congrFun heq 0
  have h1 : p.ξ * x 0 * x 1 - (p.η + p.γ) * x 1 = 0 := by
    simpa [sirField_one] using congrFun heq 1
  have h2 : p.γ * x 1 - (p.η + p.ρ) * x 2 = 0 := by
    simpa [sirField_two] using congrFun heq 2
  have hx0 : p.ξ * x 0 = p.η + p.γ := by
    have hfac : (p.ξ * x 0 - (p.η + p.γ)) * x 1 = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_right hx1.ne']
  have hηρ : 0 < p.η + p.ρ := by linarith
  have hx2 : (p.η + p.ρ) * x 2 = p.γ * x 1 := by linarith
  have hsum : p.θ - p.η * (x 0 + x 1 + x 2) = 0 := by linarith
  have hN : x 0 + x 1 + x 2 = p.θ / p.η := by rw [eq_div_iff hη.ne']; linarith
  have hle_θ : p.ξ * p.θ / p.η ≤ p.η + p.γ := by
    rw [basicRepro_def, div_le_one (mul_pos hη (by linarith))] at hpsi
    rw [div_le_iff₀ hη]
    linarith
  have hx2_nn : 0 ≤ x 2 := by
    have : 0 ≤ (p.η + p.ρ) * x 2 := by rw [hx2]; exact mul_nonneg hγ hx1.le
    exact nonneg_of_mul_nonneg_right this hηρ
  have hx0_lt : x 0 < p.θ / p.η := by linarith
  have hmul : p.ξ * x 0 < p.ξ * (p.θ / p.η) := mul_lt_mul_of_pos_left hx0_lt hξ
  linarith [show p.ξ * (p.θ / p.η) = p.ξ * p.θ / p.η by ring]

end SIRParams

/-! ### 4. Local Stability and Instability of the DFE (Theorem 3, `\label{maintheorem1}`) -/

namespace SIRParams

/-- Exact Fréchet derivative `HasFDerivAt` of `sirField p` at `x : Fin 3 → ℝ`, represented by the
Jacobian matrix `p.jacobian x` (`\label{eq:j1}`). -/
theorem hasFDerivAt_sirField (p : SIRParams) (x : Fin 3 → ℝ) :
    HasFDerivAt (sirField p) (LinearMap.toContinuousLinearMap (p.jacobian x).mulVecLin) x := by
  refine hasFDerivAt_pi'.2 fun i ↦ ?_
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2).hasFDerivAt
  fin_cases i
  · have hd :=
      (((hasFDerivAt_const p.θ x).sub ((h0.const_mul p.ξ).mul h1)).sub
        (h0.const_mul p.η)).add (h2.const_mul p.ρ)
    refine hd.congr_fderiv ?_
    ext v
    simp [jacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have hd := ((h0.const_mul p.ξ).mul h1).sub (h1.const_mul (p.η + p.γ))
    refine hd.congr_fderiv ?_
    ext v
    simp [jacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have hd := (h1.const_mul p.γ).sub (h2.const_mul (p.η + p.ρ))
    refine hd.congr_fderiv ?_
    ext v
    simp [jacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- Exact Fréchet derivative `HasFDerivAt` of `sirField p` at `p.dfe`, given by `p.dfeJacobian`. -/
theorem hasFDerivAt_sirField_dfe (p : SIRParams) :
    HasFDerivAt (sirField p) (LinearMap.toContinuousLinearMap p.dfeJacobian.mulVecLin) p.dfe :=
  hasFDerivAt_sirField p p.dfe

/-- Exact factorization of the characteristic polynomial of `J(E₀)`:
`(X + C η) * (X - C (ξ θ / η - (η + γ))) * (X + C (ρ + η))`. -/
theorem dfeJacobian_charpoly (p : SIRParams) :
    p.dfeJacobian.charpoly =
      (X + C p.η) * (X - C (p.ξ * p.θ / p.η - (p.η + p.γ))) * (X + C (p.ρ + p.η)) := by
  rw [show p.ξ * p.θ / p.η = p.ξ * (p.θ / p.η) by ring, Matrix.charpoly, Matrix.det_fin_three]
  simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
    dfeJacobian_def, jacobian_def, dfe_zero, dfe_one]
  ring

/-- When `η > 0`, `η + γ > 0`, `ρ + η > 0`, and `ψ₀ < 1`, the Jacobian `J(E₀)` is Hurwitz
stable (`IsHurwitzStable`). -/
theorem isHurwitzStable_dfeJacobian_of_basicRepro_lt_one {p : SIRParams}
    (hη : 0 < p.η) (hηγ : 0 < p.η + p.γ) (hηρ : 0 < p.ρ + p.η)
    (hpsi : p.basicRepro < 1) :
    p.dfeJacobian.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [dfeJacobian_charpoly] at hz
  simp only [map_mul, map_add, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap] at hz
  have h2 : p.ξ * p.θ / p.η - (p.η + p.γ) < 0 := by
    rw [basicRepro_def, div_lt_one (mul_pos hη hηγ)] at hpsi
    rw [sub_lt_zero, div_lt_iff₀ hη]
    linarith
  rcases mul_eq_zero.mp hz with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2eq
    · rw [eq_neg_of_add_eq_zero_left h1, Complex.neg_re, Complex.ofReal_re]
      linarith
    · rw [sub_eq_zero.mp h2eq]
      simpa using h2
  · rw [eq_neg_of_add_eq_zero_left h3]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith

/-- **Theorem 3 (Local Asymptotic Stability of DFE for `ψ₀ < 1`, `\label{maintheorem1}`)**:
for every radius `r > 0`, solutions starting sufficiently close to `E₀` stay in the `r`-ball around
`E₀` and converge exponentially to `E₀`. -/
theorem exists_ball_localExpDecay_dfe_of_basicRepro_lt_one {p : SIRParams}
    (hη : 0 < p.η) (hηγ : 0 < p.η + p.γ) (hηρ : 0 < p.ρ + p.η)
    (hpsi : p.basicRepro < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (sirField p (x t)) (Ici 0) t) →
        ‖x 0 - p.dfe‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - p.dfe‖ < r ∧
          ‖x t - p.dfe‖ ≤ K * Real.exp (-α * t) * ‖x 0 - p.dfe‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (sirField_dfe_eq_zero hη.ne') (hasFDerivAt_sirField_dfe p)
    (isHurwitzStable_dfeJacobian_of_basicRepro_lt_one hη hηγ hηρ hpsi)

/-- When `1 < ψ₀`, the Jacobian `J(E₀)` has the strictly positive eigenvalue
`λ₂ = (η + γ)(ψ₀ - 1) > 0` (so `J(E₀)` is not Hurwitz stable). -/
theorem exists_pos_eigenvalue_dfeJacobian_of_one_lt_basicRepro {p : SIRParams}
    (hη : 0 < p.η) (hηγ : 0 < p.η + p.γ) (hpsi : 1 < p.basicRepro) :
    ∃ lam > (0 : ℝ), aeval (lam : ℂ) p.dfeJacobian.charpoly = 0 := by
  refine ⟨p.ξ * p.θ / p.η - (p.η + p.γ), ?_, ?_⟩
  · rw [basicRepro_def, one_lt_div (mul_pos hη hηγ)] at hpsi
    rw [gt_iff_lt, sub_pos, lt_div_iff₀ hη]
    linarith
  · rw [dfeJacobian_charpoly]
    simp

/-- **Theorem 3 (Instability of DFE for `ψ₀ > 1`, `\label{maintheorem1}`)**: when `ψ₀ > 1`, the
disease-free equilibrium `p.dfe` is nonlinearly Lyapunov unstable in `posOrthant3`: there exists a
fixed radius `r > 0` such that for every `δ > 0`, there is a positive state `x₀ ∈ posOrthant3`
with `‖x₀ - p.dfe‖ < δ` whose trajectory `sirFlow p x₀` leaves the `r`-ball around `p.dfe` in
finite time. -/
theorem not_lyapunovStable_dfe_of_one_lt_basicRepro {p : SIRParams}
    (hθ : 0 < p.θ) (hξ : 0 < p.ξ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    (hpsi : 1 < p.basicRepro) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x₀ ∈ posOrthant3,
      ‖x₀ - p.dfe‖ < δ ∧ ∃ t ≥ (0 : ℝ), r ≤ ‖sirFlow p x₀ t - p.dfe‖ := by
  have hηγ : 0 < p.η + p.γ := by linarith
  have hgap : 0 < p.ξ * (p.θ / p.η) - (p.η + p.γ) := by
    rw [basicRepro_def, one_lt_div (mul_pos hη hηγ)] at hpsi
    have h1 : p.η + p.γ < p.ξ * p.θ / p.η := (lt_div_iff₀ hη).mpr (by linarith)
    linarith [show p.ξ * (p.θ / p.η) = p.ξ * p.θ / p.η by ring]
  let c : ℝ := (p.ξ * (p.θ / p.η) - (p.η + p.γ)) / 2
  have hc : 0 < c := half_pos hgap
  let r : ℝ := min (c / p.ξ) (p.θ / (2 * p.η))
  have hr : 0 < r := lt_min (div_pos hc hξ) (div_pos hθ (by positivity))
  refine ⟨r, hr, fun δ hδ ↦ ?_⟩
  let eps : ℝ := min (δ / 2) (r / 2)
  have heps_pos : 0 < eps := lt_min (half_pos hδ) (half_pos hr)
  let x₀ : Fin 3 → ℝ := sirVec (p.θ / p.η) (eps / 2) (eps / 2)
  have hx₀_pos : x₀ ∈ posOrthant3 := by
    rw [sirVec_mem_posOrthant3_iff]
    exact ⟨div_pos hθ hη, half_pos heps_pos, half_pos heps_pos⟩
  have hx₀_nn : x₀ ∈ nonnegOrthant3 := posOrthant3_subset_nonnegOrthant3 hx₀_pos
  have hx₀_dist : ‖x₀ - p.dfe‖ < δ := by
    rw [pi_norm_lt_iff hδ]
    intro i
    fin_cases i
    · simp [x₀, p.dfe_zero, hδ]
    · simp [x₀, p.dfe_one, Real.norm_of_nonneg (half_pos heps_pos).le]
      linarith [min_le_left (δ / 2) (r / 2)]
    · simp [x₀, p.dfe_two, Real.norm_of_nonneg (half_pos heps_pos).le]
      linarith [min_le_left (δ / 2) (r / 2)]
  refine ⟨x₀, hx₀_pos, hx₀_dist, ?_⟩
  by_contra! hstay
  let x := sirFlow p x₀
  have hS_lower : ∀ t ≥ (0 : ℝ), p.θ / p.η - r < x t 0 := fun t ht ↦ by
    have hnorm : ‖x t - p.dfe‖ < r := hstay t ht
    have hcomp : |x t 0 - p.dfe 0| < r :=
      (norm_le_pi_norm (x t - p.dfe) 0).trans_lt hnorm
    rw [p.dfe_zero, abs_sub_lt_iff] at hcomp
    linarith
  have hderiv_I : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ x s 1) (p.ξ * x t 0 * x t 1 - (p.η + p.γ) * x t 1) (Ici 0) t :=
    fun t ht ↦ by
      have hd := (hasDerivAt_pi.mp
        (hasDerivAt_sirFlowWith p.ξ hθ.le hη hγ hρ hx₀_nn ht)) 1
      dsimp only [x, sirFlow_def]
      rw [sirFieldWith_one] at hd
      exact hd.hasDerivWithinAt
  have hI_lower : ∀ t ≥ (0 : ℝ), x 0 1 * Real.exp (c * t) ≤ x t 1 := fun t ht ↦ by
    have hr_le : p.ξ * r ≤ c := (mul_le_mul_of_nonneg_left (min_le_left _ _) hξ.le).trans_eq
      (mul_div_cancel₀ c hξ.ne')
    have hx_pos_t : ∀ s ∈ Ico 0 (t + 1), 0 ≤ x s 1 := fun s hs ↦
      sirFlow_mem_nonnegOrthant3 hθ.le hη hγ hρ hx₀_nn hs.1 1
    have hbound := exp_antideriv_nonneg_bound (T := t + 1)
      (y := fun s ↦ x s 1) (a := fun _ ↦ c)
      (g := fun s ↦ (p.ξ * x s 0 - (p.η + p.γ) - c) * x s 1)
      continuousOn_const
      (fun s hs ↦ (hderiv_I s hs.1).congr_deriv (by ring))
      (fun s hs ↦ mul_nonneg (by
        have hS := hS_lower s hs.1
        have h1 : p.ξ * (p.θ / p.η - r) < p.ξ * x s 0 := mul_lt_mul_of_pos_left hS hξ
        linarith [show c = p.ξ * (p.θ / p.η) - (p.η + p.γ) - c by dsimp [c]; ring])
        (hx_pos_t s hs))
      ⟨ht, lt_add_one t⟩
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hbound
  have hI_lt : ∀ t ≥ (0 : ℝ), x t 1 < r := fun t ht ↦ by
    have hcomp : |x t 1 - p.dfe 1| < r :=
      (norm_le_pi_norm (x t - p.dfe) 1).trans_lt (hstay t ht)
    rw [p.dfe_one, sub_zero,
      abs_of_nonneg (sirFlow_mem_nonnegOrthant3 hθ.le hη hγ hρ hx₀_nn ht 1)] at hcomp
    exact hcomp
  have hx01 : x 0 1 = eps / 2 := by simp [x, x₀]
  let T : ℝ := max 0 (Real.log (2 * r / eps) / c + 1)
  have hT : 0 ≤ T := le_max_left _ _
  have h1 := hI_lower T hT
  have h2 := hI_lt T hT
  rw [hx01] at h1
  have hlog : Real.log (2 * r / eps) < c * T := by
    have hcT : Real.log (2 * r / eps) / c + 1 ≤ T := le_max_right _ _
    have hc_mul := (div_lt_iff₀ hc).mp (by linarith : Real.log (2 * r / eps) / c < T)
    linarith
  have hexp : 2 * r / eps < Real.exp (c * T) := by
    rw [← Real.exp_log (div_pos (mul_pos two_pos hr) heps_pos)]
    exact Real.exp_lt_exp.mpr hlog
  have hmul : r < (eps / 2) * Real.exp (c * T) := by
    have hpos_e : 0 < eps / 2 := half_pos heps_pos
    have hlt := mul_lt_mul_of_pos_left hexp hpos_e
    have hrew : (eps / 2) * (2 * r / eps) = r := by field_simp [heps_pos.ne']
    rwa [hrew] at hlt
  linarith

end SIRParams

/-! ### 5. Repaired Theorem 4: Global Asymptotic Stability of DFE (`ψ₀ < 1`) -/

namespace SIRParams

private lemma exp_decay_integral_tail {R : ℝ → ℝ} {I : ℝ → ℝ} {r₀ γ : ℝ}
    (hr₀ : 0 < r₀) (hγ : 0 ≤ γ) (hI_nn : ∀ t ≥ 0, 0 ≤ I t) (hR_nn : ∀ t ≥ 0, 0 ≤ R t)
    (hR : ∀ t ≥ 0, HasDerivAt R (γ * I t - r₀ * R t) t)
    (hI_lim : Tendsto I atTop (𝓝 0)) :
    Tendsto R atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁_raw⟩ := Metric.tendsto_atTop.mp hI_lim (r₀ * ε / (2 * (γ + 1))) (by positivity)
  let T := max T₁ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hγI : ∀ s ≥ T, γ * I s ≤ r₀ * ε / 2 := fun s hs ↦ by
    have hs1 : |I s| < r₀ * ε / (2 * (γ + 1)) := by
      simpa [Real.dist_eq] using hT₁_raw s ((le_max_left T₁ 0).trans hs)
    rw [abs_of_nonneg (hI_nn s (hT_nn.trans hs))] at hs1
    have hmul := mul_le_mul_of_nonneg_left hs1.le hγ
    have hdiv : γ * (r₀ * ε / (2 * (γ + 1))) ≤ r₀ * ε / 2 := by
      have hre : γ * (r₀ * ε / (2 * (γ + 1))) = (γ / (γ + 1)) * (r₀ * ε / 2) := by
        field_simp [show γ + 1 ≠ 0 by linarith]
      rw [hre]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    exact hmul.trans hdiv
  let f : ℝ → ℝ := fun s ↦ Real.exp (r₀ * s) * R s - Real.exp (r₀ * s) * (ε / 2)
  have hf_deriv : ∀ s ≥ T, HasDerivAt f (Real.exp (r₀ * s) * (γ * I s - r₀ * ε / 2)) s := by
    intro s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (r₀ * u)) (Real.exp (r₀ * s) * r₀) s :=
      (((hasDerivAt_id s).const_mul r₀).congr_deriv (by ring)).exp
    have hRs := hR s (hT_nn.trans hs)
    exact ((hexp.mul hRs).sub (hexp.mul_const (ε / 2))).congr_deriv (by ring)
  have hf_anti : AntitoneOn f (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Ioi T := by rw [← interior_Ici]; exact hs
        exact (hf_deriv s hs'.le).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hf_deriv s hs.le).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hγI s hs.le))
  let C : ℝ := Real.exp (r₀ * T) * R T
  have hR_bound : ∀ t ≥ T, R t ≤ C * Real.exp (-r₀ * t) + ε / 2 := fun t ht ↦ by
    have hft := hf_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    dsimp only [f] at hft
    have hsub : Real.exp (r₀ * t) * R t ≤ C + Real.exp (r₀ * t) * (ε / 2) := by
      have h0 : 0 ≤ Real.exp (r₀ * T) * (ε / 2) := mul_nonneg (Real.exp_pos _).le (by positivity)
      linarith
    calc
      R t = Real.exp (-r₀ * t) * (Real.exp (r₀ * t) * R t) := by
        rw [← mul_assoc, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-r₀ * t) * (C + Real.exp (r₀ * t) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
      _ = C * Real.exp (-r₀ * t) + ε / 2 := by
        rw [mul_add, mul_comm (Real.exp (-r₀ * t)) C, ← mul_assoc, neg_mul, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, one_mul]
  let T₂ : ℝ := max T ((Real.log (2 * (C + 1) / ε)) / r₀ + 1)
  refine ⟨T₂, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht_nn : 0 ≤ t := hT_nn.trans htT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hR_nn t ht_nn)]
  have hC_nn : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (hR_nn T hT_nn)
  have hlog : Real.log (2 * (C + 1) / ε) < r₀ * t := by
    have ht_log : Real.log (2 * (C + 1) / ε) / r₀ + 1 ≤ t := (le_max_right _ _).trans ht
    have hdiv := (div_lt_iff₀ hr₀).mp (by linarith : Real.log (2 * (C + 1) / ε) / r₀ < t)
    linarith
  have hexp_lt : Real.exp (-r₀ * t) < ε / (2 * (C + 1)) := by
    have hexp_gt : 2 * (C + 1) / ε < Real.exp (r₀ * t) := by
      rw [← Real.exp_log (div_pos (by linarith) hε)]
      exact Real.exp_lt_exp.mpr hlog
    rw [neg_mul, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact hexp_gt
  have hC_lt : C * Real.exp (-r₀ * t) < ε / 2 := by
    calc
      C * Real.exp (-r₀ * t) ≤ (C + 1) * Real.exp (-r₀ * t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hexp_lt (by linarith)
      _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  linarith [hR_bound t htT]

/-- **Repaired Theorem 4 (Global Asymptotic Stability of DFE, `\label{maintheorem01}`)**: when
`ψ₀ < 1` (with `θ ≥ 0, ξ > 0, η > 0, γ ≥ 0, ρ ≥ 0`), every trajectory `sirFlow p x₀` starting in
`nonnegOrthant3` converges to `p.dfe = (θ / η, 0, 0)` as `t → ∞`. -/
theorem tendsto_sirFlow_dfe_of_basicRepro_lt_one {p : SIRParams}
    (hθ : 0 ≤ p.θ) (hξ : 0 < p.ξ) (hη : 0 < p.η) (hγ : 0 ≤ p.γ) (hρ : 0 ≤ p.ρ)
    (hpsi : p.basicRepro < 1) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) :
    Tendsto (fun t ↦ sirFlow p x₀ t) atTop (𝓝 p.dfe) := by
  let x := sirFlow p x₀
  have hηγ : 0 < p.η + p.γ := by linarith
  have hN_lim : Tendsto (fun t ↦ totalPop (x t)) atTop (𝓝 (p.θ / p.η)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-p.η * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
    have hlin : Tendsto (fun t : ℝ ↦ p.θ / p.η + (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * t))
        atTop (𝓝 (p.θ / p.η + (totalPop x₀ - p.θ / p.η) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
    rw [mul_zero, add_zero] at hlin
    refine hlin.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    exact (totalPop_sirFlowWith_eq p.ξ hθ hη hγ hρ hx₀ ht).symm
  have hgap : 0 < p.η + p.γ - p.ξ * (p.θ / p.η) := by
    rw [basicRepro_def, div_lt_one (mul_pos hη hηγ)] at hpsi
    have hlt : p.ξ * p.θ / p.η < p.η + p.γ := (div_lt_iff₀ hη).mpr (by linarith)
    linarith [show p.ξ * (p.θ / p.η) = p.ξ * p.θ / p.η by ring]
  let c : ℝ := (p.η + p.γ - p.ξ * (p.θ / p.η)) / 2
  have hc : 0 < c := half_pos hgap
  let δ : ℝ := c / p.ξ
  have hδ : 0 < δ := div_pos hc hξ
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hN_lim.eventually (Iic_mem_nhds (by linarith :
    p.θ / p.η < p.θ / p.η + δ)))
  let T := max T₁ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hI_exp : ∀ t ≥ T, x t 1 ≤ x T 1 * Real.exp (-c * (t - T)) := fun t ht ↦ by
    have hS_le : ∀ s ∈ Ici T, x s 0 ≤ p.θ / p.η + δ := fun s hs ↦ by
      have hs_nn : 0 ≤ s := hT_nn.trans hs
      have hs_N : totalPop (x s) ≤ p.θ / p.η + δ := hT₁ s ((le_max_left T₁ 0).trans hs)
      exact (coord_le_totalPop_of_mem_nonnegOrthant3
        (sirFlow_mem_nonnegOrthant3 hθ hη hγ hρ hx₀ hs_nn) 0).trans hs_N
    have hdI : ∀ s ∈ Ici T, HasDerivWithinAt (fun r ↦ x r 1)
        ((p.ξ * x s 0 - (p.η + p.γ)) * x s 1) (Ici s) s := fun s hs ↦ by
      have hd := (hasDerivAt_pi.mp
        (hasDerivAt_sirFlowWith p.ξ hθ hη hγ hρ hx₀ (hT_nn.trans hs))) 1
      dsimp only [x, sirFlow_def]
      rw [sirFieldWith_one] at hd
      exact (hd.congr_deriv (by ring)).hasDerivWithinAt
    have hle_I : ∀ s ∈ Ici T, (p.ξ * x s 0 - (p.η + p.γ)) * x s 1 ≤ -c * x s 1 := fun s hs ↦ by
      have hIs_nn : 0 ≤ x s 1 := sirFlow_mem_nonnegOrthant3 hθ hη hγ hρ hx₀ (hT_nn.trans hs) 1
      have hrate : p.ξ * x s 0 - (p.η + p.γ) ≤ -c := by
        have hmul := mul_le_mul_of_nonneg_left (hS_le s hs) hξ.le
        rw [mul_add, mul_div_cancel₀ c hξ.ne'] at hmul
        linarith [show c = p.η + p.γ - p.ξ * (p.θ / p.η) - c by dsimp [c]; ring]
      exact mul_le_mul_of_nonneg_right hrate hIs_nn
    exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (fun s hs ↦
        ((hasDerivAt_pi.mp (hasDerivAt_sirFlowWith p.ξ hθ hη hγ hρ hx₀
          (hT_nn.trans hs))) 1).continuousAt.continuousWithinAt)
      hdI hle_I ht
  have hI_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun t ↦ x T 1 * Real.exp (-c * (t - T))) atTop (𝓝 0) := by
      have hsub_top : Tendsto (fun t : ℝ ↦ t - T) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * (t - T))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (hsub_top.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
      simpa using tendsto_const_nhds.mul h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
    · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        sirFlow_mem_nonnegOrthant3 hθ hη hγ hρ hx₀ ht 1
    · exact (eventually_ge_atTop T).mono fun t ht ↦ hI_exp t ht
  have hR_lim : Tendsto (fun t ↦ x t 2) atTop (𝓝 0) :=
    exp_decay_integral_tail (r₀ := p.η + p.ρ) (by linarith) hγ
      (fun t ht ↦ sirFlow_mem_nonnegOrthant3 hθ hη hγ hρ hx₀ ht 1)
      (fun t ht ↦ sirFlow_mem_nonnegOrthant3 hθ hη hγ hρ hx₀ ht 2)
      (fun t ht ↦ by
        have hd := (hasDerivAt_pi.mp
          (hasDerivAt_sirFlowWith p.ξ hθ hη hγ hρ hx₀ ht)) 2
        dsimp only [x, sirFlow_def]
        rw [sirFieldWith_two] at hd
        exact hd.congr_deriv (by ring))
      hI_lim
  have hS_lim : Tendsto (fun t ↦ x t 0) atTop (𝓝 (p.θ / p.η)) := by
    have hsub := ((hN_lim.sub hI_lim).sub hR_lim)
    rw [sub_zero, sub_zero] at hsub
    exact hsub.congr fun t ↦ by simp only [totalPop_def, x, sirFlow_def]; ring
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact hS_lim
  · exact hI_lim
  · exact hR_lim

end SIRParams

end Papers.arxiv_2112_14876

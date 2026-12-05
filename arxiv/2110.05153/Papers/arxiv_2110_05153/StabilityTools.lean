module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Van Vu, Minh Hoang Trinh,
   "Decentralized sliding-mode control laws for the bearing-based formation tracking problem",
   arXiv:2110.05153 (v1), https://arxiv.org/abs/2110.05153. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2110_05153.Defs

import PaperLib.Analysis.ODE.HurwitzISS
import PaperLib.Analysis.ODE.HyperbolicLinear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Finite-Time Stability, Filippov Signum Dissipation, and Companion Tools (`arXiv:2110.05153v1`)

Formalizes the dynamical systems lemmas supporting Theorems 1 and 2 of `arXiv:2110.05153v1`:

1. **Appendix Lemma (`\label{lem:finite-time}`, Bhat & Bernstein 1998/2000)**:
   - `finiteTime_settlement_of_ae_deriv_le_rpow`: finite-time extinction at
     `T* = V(0)^(1 - α) / (κ (1 - α))` for nonnegative absolutely continuous Lyapunov functions
     obeying `V'(t) ≤ -κ V(t)^α` a.e. (`0 < κ`, `0 < α < 1`).
   - `bhatBernstein_finiteTime_stability`: trajectory/neighborhood formulation matching Appendix
     Lemma `\label{lem:finite-time}`.
2. **Lemma 2 (`\label{LemLem norm}`)**:
   - `posDef_dotProduct_mulVec_bound`: quadratic upper and lower bounds for real positive definite
     matrices.
   - `filippovSignumField` and `filippovSignumSystem_finiteTime_zero`: finite-time convergence to
     zero of `ẋ = -A (k · sign(x) + 1_f ⊗ d(t))` when `A > 0` and `sup_{t ≥ 0} ‖d(t)‖ < k`.
3. **Kronecker `PosDef`, Block Companion Hurwitz Stability, and Exponential-Input ISS**:
   - `kronecker_posDef_one`: positive definiteness of `L ⊗ I_d` when `L > 0`.
   - `blockCompanionMatrix` and `blockCompanionMatrix_isHurwitzStable`: Hurwitz stability of
     `[[0, I], [-k_a A, -k_b A]]` for `A > 0` and `k_a, k_b > 0`.
   - `hurwitz_exp_input_tendsto_zero`: asymptotic convergence to zero of solutions to
     `ζ'(t) = M ζ(t) + b(t)` when `M` is Hurwitz and `‖b(t)‖ ≤ C_b e^{-β t}` (`β > 0`).
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped Kronecker NNReal

namespace Papers.arxiv_2110_05153

/-! ### 1. Finite-Time Lyapunov Stability (Appendix Lemma `\label{lem:finite-time}`) -/

section FiniteTimeLyapunov

private lemma isAbsolutelyContinuousOn_subinterval {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ODE.IsAbsolutelyContinuousOn f a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ODE.IsAbsolutelyContinuousOn f c d := by
  obtain ⟨v, hv, hrep⟩ := hf
  have hab : a ≤ b := (hac.trans hcd).trans hdb
  have hv_cd : IntervalIntegrable v volume c d := hv.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Set.Icc_subset_Icc hac hdb)
  refine ⟨v, hv_cd, fun t ht ↦ ?_⟩
  have hv_ac : IntervalIntegrable v volume a c := hv.mono_set (by
    rw [uIcc_of_le hac, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right (hcd.trans hdb))
  have hv_ct : IntervalIntegrable v volume c t := hv_cd.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hcd]; exact Set.Icc_subset_Icc_right ht.2)
  rw [hrep t ⟨hac.trans ht.1, ht.2.trans hdb⟩, hrep c ⟨hac, hcd.trans hdb⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals hv_ac hv_ct]

private lemma antitoneOn_Ici_of_ae_deriv_rpow {V : ℝ → ℝ} {κ α : ℝ}
    (hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t)
    (hV_ac : ∀ T > (0 : ℝ), ODE.IsAbsolutelyContinuousOn V 0 T)
    (hκ : 0 < κ)
    (hV_deriv : ∀ T > (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), deriv V t ≤ -κ * V t ^ α) :
    AntitoneOn V (Set.Ici 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hb_pos : 0 < b := lt_of_le_of_lt ha hlt
    have hV_ab : ODE.IsAbsolutelyContinuousOn V a b :=
      isAbsolutelyContinuousOn_subinterval (hV_ac b hb_pos) ha hab le_rfl
    have hae_ab : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv V t ≤ 0 := by
      have hae_sub : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv V t ≤ -κ * V t ^ α :=
        ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ha) (hV_deriv b hb_pos)
      filter_upwards [hae_sub, ae_restrict_mem measurableSet_Icc] with t hle ht
      have hpow : 0 ≤ V t ^ α := Real.rpow_nonneg (hV_nonneg t (ha.trans ht.1)) α
      nlinarith
    exact ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab hV_ab hae_ab

/-- **Bhat–Bernstein finite-time settlement lemma (AC version)**: if `V : ℝ → ℝ` is nonnegative
and absolutely continuous on every `[0, T]` with `deriv V t ≤ -κ * V t ^ α` almost everywhere
(`κ > 0`, `0 < α < 1`), then `V t = 0` for all `t ≥ V 0 ^ (1 - α) / (κ * (1 - α))`. -/
theorem finiteTime_settlement_of_ae_deriv_le_rpow {V : ℝ → ℝ} {κ α : ℝ}
    (_hV_cont : ContinuousOn V (Set.Ici 0))
    (hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t)
    (hV_ac : ∀ T > (0 : ℝ), ODE.IsAbsolutelyContinuousOn V 0 T)
    (hκ : 0 < κ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hV_deriv : ∀ T > (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), deriv V t ≤ -κ * V t ^ α) :
    ∀ t ≥ V 0 ^ (1 - α) / (κ * (1 - α)), V t = 0 := by
  have _ := hα₀
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hanti : AntitoneOn V (Set.Ici 0) :=
    antitoneOn_Ici_of_ae_deriv_rpow hV_nonneg hV_ac hκ hV_deriv
  have hT_nonneg : 0 ≤ V 0 ^ (1 - α) / (κ * (1 - α)) :=
    div_nonneg (Real.rpow_nonneg (hV_nonneg 0 le_rfl) _) (mul_pos hκ h1α).le
  intro t₁ ht₁
  have ht₁_nonneg : 0 ≤ t₁ := hT_nonneg.trans ht₁
  refine le_antisymm ?_ (hV_nonneg t₁ ht₁_nonneg)
  by_contra! ht₁_pos
  have ht₁_strict : 0 < t₁ := by
    by_contra! ht₁_le0
    have ht₁0 : t₁ = 0 := le_antisymm ht₁_le0 ht₁_nonneg
    rw [ht₁0] at ht₁_pos ht₁
    have hT_pos : 0 < V 0 ^ (1 - α) / (κ * (1 - α)) :=
      div_pos (Real.rpow_pos_of_pos ht₁_pos _) (mul_pos hκ h1α)
    linarith
  have hV_lower : ∀ s ∈ Set.Icc (0 : ℝ) t₁, V t₁ ≤ V s := fun s hs ↦
    hanti hs.1 ht₁_nonneg hs.2
  have hV_pos_on : ∀ s ∈ Set.Icc (0 : ℝ) t₁, 0 < V s := fun s hs ↦
    lt_of_lt_of_le ht₁_pos (hV_lower s hs)
  let T : ℝ := t₁ + 1
  have hT : 0 < T := by linarith
  obtain ⟨v, hv, hrep⟩ := hV_ac T hT
  have hV_ac_T : AbsolutelyContinuousOnInterval V 0 T := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ V 0) 0 T :=
      (LipschitzWith.const (V 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (hconst.add (hv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
      fun t ht ↦ (hrep t (uIcc_of_le hT.le ▸ ht)).symm
  have hV_ae_d : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt V (v s) s :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep
  have hsub_uIcc : uIcc (0 : ℝ) t₁ ⊆ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le ht₁_nonneg, uIcc_of_le hT.le]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hV_ac_t₁ : AbsolutelyContinuousOnInterval V 0 t₁ := hV_ac_T.mono hsub_uIcc
  let φ : ℝ → ℝ := fun u ↦ (1 / (1 - α)) * u ^ (1 - α)
  let W : ℝ → ℝ := φ ∘ V
  have hW_ac : AbsolutelyContinuousOnInterval W 0 t₁ := by
    refine hV_ac_t₁.comp_of_contDiffAt fun u ⟨s, hs, hsu⟩ ↦ ?_
    rw [uIcc_of_le ht₁_nonneg] at hs
    have hu_ne : u ≠ 0 := by rw [← hsu]; exact (hV_pos_on s hs).ne'
    exact contDiffAt_const.mul (contDiffAt_id.rpow contDiffAt_const hu_ne)
  have hae_sub : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t₁)),
      HasDerivAt V (v s) s ∧ deriv V s ≤ -κ * V s ^ α := by
    have hsub : Set.Icc (0 : ℝ) t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right (by linarith)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hV_ae_d,
      ae_restrict_of_ae_restrict_of_subset hsub (hV_deriv T hT)] with s h1 h2
    exact ⟨h1, h2⟩
  have hW_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t₁)), deriv W s ≤ -κ := by
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Icc] with s ⟨hdV, hle⟩ hs
    have hVs_pos : 0 < V s := hV_pos_on s hs
    have hpow_d : HasDerivAt (fun r ↦ V r ^ (1 - α))
        (v s * (1 - α) * V s ^ ((1 - α) - 1)) s :=
      hdV.rpow_const (Or.inl hVs_pos.ne')
    have hWd : HasDerivAt W (V s ^ (-α) * v s) s := by
      refine (hpow_d.const_mul (1 / (1 - α))).congr_deriv ?_
      have hne : 1 - α ≠ 0 := h1α.ne'
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp]
      field_simp [hne]
    rw [hWd.deriv, ← hdV.deriv]
    have hVp_nonneg : 0 ≤ V s ^ (-α) := Real.rpow_nonneg hVs_pos.le _
    calc V s ^ (-α) * deriv V s
        ≤ V s ^ (-α) * (-κ * V s ^ α) := mul_le_mul_of_nonneg_left hle hVp_nonneg
      _ = -κ * (V s ^ (-α) * V s ^ α) := by ring
      _ = -κ * V s ^ (-α + α) := by rw [← Real.rpow_add hVs_pos]
      _ = -κ := by simp
  have hint_le : W t₁ - W 0 ≤ -κ * t₁ := by
    rw [← hW_ac.integral_deriv_eq_sub]
    have hconst : ∫ _s in (0 : ℝ)..t₁, (-κ) = -κ * t₁ := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_ae_restrict ht₁_nonneg hW_ac.intervalIntegrable_deriv
      intervalIntegrable_const hW_deriv
  have hWt₁_pos : 0 < W t₁ :=
    mul_pos (one_div_pos.mpr h1α) (Real.rpow_pos_of_pos ht₁_pos _)
  have hlt : κ * t₁ < W 0 := by dsimp only [W, φ] at hWt₁_pos hint_le ⊢; linarith
  have hdiv_lt : t₁ < V 0 ^ (1 - α) / (κ * (1 - α)) := by
    rw [lt_div_iff₀ (mul_pos hκ h1α)]
    dsimp only [W, φ] at hlt
    have hmul : (1 - α) * (κ * t₁) < (1 - α) * (1 / (1 - α) * V 0 ^ (1 - α)) :=
      mul_lt_mul_of_pos_left hlt h1α
    have hcancel : (1 - α) * (1 / (1 - α) * V 0 ^ (1 - α)) = V 0 ^ (1 - α) := by
      field_simp [h1α.ne']
    linarith
  linarith

/-- **Appendix Lemma (`\label{lem:finite-time}`, Bhat & Bernstein 1998/2000)**:
if `V` is continuous and positive definite on an open neighborhood `𝒰₀` of `0` with
`d/dt V(x(t)) + κ V(x(t))^α ≤ 0` along a trajectory `x` in `𝒰₀` (`κ > 0`, `0 < α < 1`), then
`V(x(t)) = 0` for all `t ≥ V(x(0))^(1 - α) / (κ (1 - α))`. -/
theorem bhatBernstein_finiteTime_stability {E : Type*} [NormedAddCommGroup E]
    {𝒰₀ : Set E} {V : E → ℝ} {x : ℝ → E} {κ α : ℝ}
    (hU_open : IsOpen 𝒰₀) (h0_mem : (0 : E) ∈ 𝒰₀)
    (_hV_cont : ContinuousOn V 𝒰₀) (hV_zero : V 0 = 0)
    (hV_pos : ∀ y ∈ 𝒰₀, y ≠ 0 → 0 < V y)
    (hκ : 0 < κ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ 𝒰₀)
    (hV_deriv : ∀ t ≥ (0 : ℝ),
      ∃ dV : ℝ, HasDerivAt (V ∘ x) dV t ∧ dV + κ * V (x t) ^ α ≤ 0) :
    ∀ t ≥ V (x 0) ^ (1 - α) / (κ * (1 - α)), V (x t) = 0 := by
  have _ := hα₀
  have _ : 𝒰₀ ∈ 𝓝 (0 : E) := hU_open.mem_nhds h0_mem
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  let f : ℝ → ℝ := V ∘ x
  have hf_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ f t := by
    intro t ht
    by_cases hx0 : x t = 0
    · simp [f, hx0, hV_zero]
    · exact (hV_pos (x t) (hx_mem t ht) hx0).le
  have hf_anti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hV_deriv t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) ?_
    · have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
      exact (hV_deriv t ht0).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
      obtain ⟨dV, hdV, hle⟩ := hV_deriv t ht0
      rw [hdV.deriv]
      have hpow : 0 ≤ f t ^ α := Real.rpow_nonneg (hf_nonneg t ht0) α
      simp only [f, Function.comp_apply] at hpow ⊢
      nlinarith
  have hT_nonneg : 0 ≤ f 0 ^ (1 - α) / (κ * (1 - α)) :=
    div_nonneg (Real.rpow_nonneg (hf_nonneg 0 le_rfl) _) (mul_pos hκ h1α).le
  intro t₁ ht₁
  have ht₁_nonneg : 0 ≤ t₁ := hT_nonneg.trans ht₁
  refine le_antisymm ?_ (hf_nonneg t₁ ht₁_nonneg)
  by_contra! ht₁_pos
  have ht₁_strict : 0 < t₁ := by
    by_contra! ht₁_le0
    have ht₁0 : t₁ = 0 := le_antisymm ht₁_le0 ht₁_nonneg
    rw [ht₁0] at ht₁_pos ht₁
    have hT_pos : 0 < f 0 ^ (1 - α) / (κ * (1 - α)) :=
      div_pos (Real.rpow_pos_of_pos ht₁_pos _) (mul_pos hκ h1α)
    simp only [f, Function.comp_apply] at hT_pos
    linarith
  have hf_pos_on : ∀ s ∈ Set.Icc (0 : ℝ) t₁, 0 < f s := fun s hs ↦
    lt_of_lt_of_le ht₁_pos (hf_anti hs.1 ht₁_nonneg hs.2)
  let U : ℝ → ℝ := fun s ↦ (1 / (1 - α)) * f s ^ (1 - α)
  have hU_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t₁, ∃ dU : ℝ, HasDerivAt U dU s ∧ dU ≤ -κ := by
    intro s hs
    obtain ⟨dV, hdV, hle⟩ := hV_deriv s hs.1
    have hfs_pos : 0 < f s := hf_pos_on s hs
    have hpow_d : HasDerivAt (fun r ↦ f r ^ (1 - α))
        (dV * (1 - α) * f s ^ ((1 - α) - 1)) s :=
      hdV.rpow_const (Or.inl hfs_pos.ne')
    refine ⟨f s ^ (-α) * dV, ?_, ?_⟩
    · refine (hpow_d.const_mul (1 / (1 - α))).congr_deriv ?_
      have hne : 1 - α ≠ 0 := h1α.ne'
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp]
      field_simp [hne]
    · have hfp_nonneg : 0 ≤ f s ^ (-α) := Real.rpow_nonneg hfs_pos.le _
      have hdV_le : dV ≤ -κ * f s ^ α := by
        simp only [f, Function.comp_apply]
        linarith
      calc f s ^ (-α) * dV
          ≤ f s ^ (-α) * (-κ * f s ^ α) :=
            mul_le_mul_of_nonneg_left hdV_le hfp_nonneg
        _ = -κ * (f s ^ (-α) * f s ^ α) := by ring
        _ = -κ * f s ^ (-α + α) := by rw [← Real.rpow_add hfs_pos]
        _ = -κ := by simp
  have hU_cont : ContinuousOn U (Set.Icc 0 t₁) := fun s hs ↦
    (hU_deriv s hs).choose_spec.1.continuousAt.continuousWithinAt
  have hU_hasDeriv : ∀ s ∈ Set.Ioo 0 t₁, HasDerivAt U (deriv U s) s := fun s hs ↦
    (hU_deriv s (Set.Ioo_subset_Icc_self hs)).choose_spec.1.differentiableAt.hasDerivAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope U (deriv U) ht₁_strict hU_cont hU_hasDeriv
  obtain ⟨dU, hdU, hdU_le⟩ := hU_deriv c (Set.Ioo_subset_Icc_self hc_mem)
  rw [hdU.deriv] at hc_eq
  have hsub_le : U t₁ - U 0 ≤ -κ * t₁ := by
    have hdiv : (U t₁ - U 0) / (t₁ - 0) ≤ -κ := hc_eq ▸ hdU_le
    rw [sub_zero, div_le_iff₀ ht₁_strict] at hdiv
    exact hdiv
  have hUt₁_pos : 0 < U t₁ :=
    mul_pos (one_div_pos.mpr h1α) (Real.rpow_pos_of_pos ht₁_pos _)
  have hlt : κ * t₁ < U 0 := by dsimp only [U] at hUt₁_pos hsub_le ⊢; linarith
  have hdiv_lt : t₁ < f 0 ^ (1 - α) / (κ * (1 - α)) := by
    rw [lt_div_iff₀ (mul_pos hκ h1α)]
    dsimp only [U] at hlt
    have hmul : (1 - α) * (κ * t₁) < (1 - α) * (1 / (1 - α) * f 0 ^ (1 - α)) :=
      mul_lt_mul_of_pos_left hlt h1α
    have hcancel : (1 - α) * (1 / (1 - α) * f 0 ^ (1 - α)) = f 0 ^ (1 - α) := by
      field_simp [h1α.ne']
    linarith
  simp only [f, Function.comp_apply] at hdiv_lt
  linarith

end FiniteTimeLyapunov

/-! ### 2. Lemma 2 (`\label{LemLem norm}`): Filippov Signum System -/

section FilippovLemma2

/-- Quadratic form upper and lower bounds `0 ≤ xᵀ P x ≤ C ‖x‖²` for a real symmetric positive
definite matrix `P`. -/
theorem posDef_dotProduct_mulVec_bound {m : Type*} [Fintype m] {P : Matrix m m ℝ}
    (hP : P.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : m → ℝ,
      0 ≤ x ⬝ᵥ (P *ᵥ x) ∧ x ⬝ᵥ (P *ᵥ x) ≤ C * euclidNorm x ^ 2 := by
  refine ⟨(∑ i : m, ∑ j : m, |P i j|) + 1, by positivity, fun x ↦ ?_⟩
  refine ⟨by simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg x, ?_⟩
  have hcoord : ∀ i : m, |x i| ≤ euclidNorm x := fun i ↦
    (norm_le_pi_norm x i).trans (linftyNorm_le_euclidNorm x)
  calc x ⬝ᵥ (P *ᵥ x)
      = ∑ i : m, ∑ j : m, P i j * (x i * x j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i : m, ∑ j : m, |P i j| * euclidNorm x ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        calc P i j * (x i * x j)
            ≤ |P i j * (x i * x j)| := le_abs_self _
          _ = |P i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]
          _ ≤ |P i j| * (euclidNorm x * euclidNorm x) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (euclidNorm_nonneg x))
                (abs_nonneg _)
          _ = |P i j| * euclidNorm x ^ 2 := by rw [sq]
    _ = (∑ i : m, ∑ j : m, |P i j|) * euclidNorm x ^ 2 := by
        simp_rw [← Finset.sum_mul]
    _ ≤ ((∑ i : m, ∑ j : m, |P i j|) + 1) * euclidNorm x ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Non-autonomous Filippov set-valued vector field corresponding to
`ẋ = -A (k · sign(x) + 1_f ⊗ d(t))` on `Fin f × Fin d → ℝ` (Lemma 2, Eq. (6)). -/
@[expose] def filippovSignumField {f d : ℕ}
    (A : Matrix (Fin f × Fin d) (Fin f × Fin d) ℝ) (k : ℝ)
    (disturb : ℝ → Fin d → ℝ) (t : ℝ) (z : Fin f × Fin d → ℝ) :
    Set (Fin f × Fin d → ℝ) :=
  {v : Fin f × Fin d → ℝ |
    ∃ η ∈ ODE.euclideanSetValuedSgn (WithLp.toLp 2 z),
      v = -(A *ᵥ (k • WithLp.ofLp η + kroneckerOneVec f d (disturb t)))}

theorem filippovSignumField_def {f d : ℕ}
    (A : Matrix (Fin f × Fin d) (Fin f × Fin d) ℝ) (k : ℝ)
    (disturb : ℝ → Fin d → ℝ) (t : ℝ) (z : Fin f × Fin d → ℝ) :
    filippovSignumField A k disturb t z =
      {v : Fin f × Fin d → ℝ |
        ∃ η ∈ ODE.euclideanSetValuedSgn (WithLp.toLp 2 z),
          v = -(A *ᵥ (k • WithLp.ofLp η + kroneckerOneVec f d (disturb t)))} := rfl

@[simp, grind =]
theorem mem_filippovSignumField_iff {f d : ℕ}
    {A : Matrix (Fin f × Fin d) (Fin f × Fin d) ℝ} {k : ℝ}
    {disturb : ℝ → Fin d → ℝ} {t : ℝ} {z v : Fin f × Fin d → ℝ} :
    v ∈ filippovSignumField A k disturb t z ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn (WithLp.toLp 2 z),
        v = -(A *ᵥ (k • WithLp.ofLp η + kroneckerOneVec f d (disturb t))) := Iff.rfl

private lemma dotProduct_mulVec_symm_of_posDef {m : Type*} [Fintype m]
    {P : Matrix m m ℝ} (hP : P.PosDef) (u w : m → ℝ) :
    u ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ (P *ᵥ u) := by
  have hPT : Pᵀ = P := by
    ext i j
    have hij := congrFun (congrFun hP.isHermitian i) j
    simpa [Matrix.conjTranspose_apply] using hij
  calc u ⬝ᵥ (P *ᵥ w)
      = (u ᵥ* P) ⬝ᵥ w := Matrix.dotProduct_mulVec u P w
    _ = (Pᵀ *ᵥ u) ⬝ᵥ w := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ u) ⬝ᵥ w := by rw [hPT]
    _ = w ⬝ᵥ (P *ᵥ u) := dotProduct_comm _ _

/-- **Lemma 2 (`\label{LemLem norm}`)**: Every global Filippov solution `x` of
`ẋ ∈ -A (k · sign(x) + 1_f ⊗ d(t))` with `A > 0` and `sup_{t ≥ 0} ‖d(t)‖ ≤ dBound < k`
converges to `0` in finite time (`∃ T ≥ 0, ∀ t ≥ T, x t = 0`). -/
theorem filippovSignumSystem_finiteTime_zero {f d : ℕ}
    {A : Matrix (Fin f × Fin d) (Fin f × Fin d) ℝ} {k dBound : ℝ}
    {disturb : ℝ → Fin d → ℝ} {x : ℝ → Fin f × Fin d → ℝ}
    (hA : A.PosDef) (hk : 0 < k)
    (hd_bound : ∀ t ≥ (0 : ℝ), euclidNorm (disturb t) ≤ dBound)
    (hdk : dBound < k)
    (hx : ODE.IsNonautDiffInclusionSolFrom (filippovSignumField A k disturb) 0 x) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T, x t = 0 := by
  have _ := hk
  have hAinv : A⁻¹.PosDef := hA.inv
  obtain ⟨C, hC_pos, hC_bound⟩ := posDef_dotProduct_mulVec_bound hAinv
  let ξ : ℝ := k - dBound
  have hξ : 0 < ξ := sub_pos.mpr hdk
  let κ : ℝ := ξ * Real.sqrt (2 / C)
  have hκ : 0 < κ := mul_pos hξ (Real.sqrt_pos.mpr (div_pos two_pos hC_pos))
  let B₀ : (Fin f × Fin d → ℝ) →ₗ[ℝ] (Fin f × Fin d → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u w ↦ u ⬝ᵥ (A⁻¹ *ᵥ w))
      (fun u₁ u₂ w ↦ add_dotProduct u₁ u₂ (A⁻¹ *ᵥ w))
      (fun c u w ↦ smul_dotProduct c u (A⁻¹ *ᵥ w))
      (fun u w₁ w₂ ↦ by rw [Matrix.mulVec_add, dotProduct_add])
      (fun c u w ↦ by rw [Matrix.mulVec_smul, dotProduct_smul])
  let B₁ : (Fin f × Fin d → ℝ) →ₗ[ℝ] ((Fin f × Fin d → ℝ) →L[ℝ] ℝ) :=
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap (B₀ u)
      map_add' := fun u₁ u₂ ↦ by ext w; simp [B₀]
      map_smul' := fun c u ↦ by ext w; simp [B₀] }
  let B : (Fin f × Fin d → ℝ) →L[ℝ] (Fin f × Fin d → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap B₁
  have hB_apply : ∀ u w, B u w = u ⬝ᵥ (A⁻¹ *ᵥ w) := fun _ _ ↦ rfl
  have hB_symm : ∀ u w, B u w = B w u := fun u w ↦ dotProduct_mulVec_symm_of_posDef hAinv u w
  let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * B (x t) (x t)
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    continuousOn_const.mul (B.isBoundedBilinearMap.continuous.comp_continuousOn
      (hx.1.prodMk hx.1))
  have hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦
    mul_nonneg (by norm_num) (hC_bound (x t)).1
  have hV_ac : ∀ T > (0 : ℝ), ODE.IsAbsolutelyContinuousOn V 0 T := fun T hT ↦ by
    obtain ⟨v, hv, hrep, _⟩ := hx.2 T hT
    exact (ODE.symm_bilinear_sub_eq_intervalIntegral B hB_symm hT.le hv hrep).1
  have hV_deriv : ∀ T > (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), deriv V t ≤ -κ * V t ^ (1 / 2 : ℝ) := by
    intro T hT
    obtain ⟨v, hv, hrep, hae⟩ := hx.2 T hT
    obtain ⟨⟨w, hw, hrep_V⟩, _⟩ :=
      ODE.symm_bilinear_sub_eq_intervalIntegral B hB_symm hT.le hv hrep
    have hV_ae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hw hrep_V
    have hxt_ae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep
    filter_upwards [hae, hV_ae_d, hxt_ae_d,
      ae_restrict_mem measurableSet_Icc] with t hmem hdV hxt ht
    have hBV_deriv : HasDerivAt V (B (x t) (v t)) t :=
      ((B.hasFDerivAt.comp_hasDerivAt t hxt).clm_apply hxt).const_mul (1 / 2 : ℝ) |>.congr_deriv
        (by simp only [Function.comp_apply]; rw [hB_symm (v t) (x t)]; ring)
    rw [hBV_deriv.deriv, hB_apply]
    obtain ⟨η, hη, hv_eq⟩ := hmem
    have hAinv_mul : A⁻¹ *ᵥ v t = -(k • WithLp.ofLp η + kroneckerOneVec f d (disturb t)) := by
      rw [hv_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul A (IsUnit.mk0 A.det hA.det_pos.ne'), Matrix.one_mulVec]
    rw [hAinv_mul, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hη_dot : x t ⬝ᵥ WithLp.ofLp η = l1Norm (x t) := by
      have hinner := ODE.inner_of_mem_euclideanSetValuedSgn hη
      simpa [PiLp.inner_apply, dotProduct, l1Norm_def, mul_comm] using hinner
    have hd_dot : -(x t ⬝ᵥ kroneckerOneVec f d (disturb t)) ≤ l1Norm (x t) * dBound := by
      have h1 : (-x t) ⬝ᵥ kroneckerOneVec f d (disturb t) ≤
          l1Norm (-x t) * linftyNorm (kroneckerOneVec f d (disturb t)) :=
        dotProduct_le_l1Norm_mul_linftyNorm (-x t) (kroneckerOneVec f d (disturb t))
      have hl1_neg : l1Norm (-x t) = l1Norm (x t) := by
        simp [l1Norm_def]
      rw [neg_dotProduct, hl1_neg] at h1
      have h2 : linftyNorm (kroneckerOneVec f d (disturb t)) ≤ dBound :=
        (linftyNorm_kroneckerOneVec_le f d (disturb t)).trans
          ((linftyNorm_le_euclidNorm (disturb t)).trans (hd_bound t ht.1))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (l1Norm_nonneg (x t)))
    have hV_le_l1 : κ * V t ^ (1 / 2 : ℝ) ≤ ξ * l1Norm (x t) := by
      have hV_sq : (2 / C) * V t ≤ l1Norm (x t) ^ 2 := by
        have hVb : V t ≤ (C / 2) * euclidNorm (x t) ^ 2 := by
          dsimp only [V]
          rw [hB_apply]
          linarith [(hC_bound (x t)).2]
        have heuc_l1 : euclidNorm (x t) ^ 2 ≤ l1Norm (x t) ^ 2 :=
          pow_le_pow_left₀ (euclidNorm_nonneg (x t)) (euclidNorm_le_l1Norm (x t)) 2
        have hmul : (2 / C) * V t ≤ (2 / C) * ((C / 2) * l1Norm (x t) ^ 2) :=
          mul_le_mul_of_nonneg_left (hVb.trans (by nlinarith)) (by positivity)
        have hcancel : (2 / C) * ((C / 2) * l1Norm (x t) ^ 2) = l1Norm (x t) ^ 2 := by
          field_simp [hC_pos.ne']
        linarith
      have hsqrt_le : Real.sqrt ((2 / C) * V t) ≤ l1Norm (x t) := by
        simpa [Real.sqrt_sq (l1Norm_nonneg (x t))] using Real.sqrt_le_sqrt hV_sq
      have hrew : κ * V t ^ (1 / 2 : ℝ) = ξ * Real.sqrt ((2 / C) * V t) := by
        dsimp only [κ]
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / C), mul_assoc]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hsqrt_le hξ.le
    rw [hη_dot]
    dsimp only [ξ] at hV_le_l1
    linarith
  let Tstar : ℝ := V 0 ^ (1 - (1 / 2 : ℝ)) / (κ * (1 - (1 / 2 : ℝ)))
  have hTstar_nonneg : 0 ≤ Tstar :=
    div_nonneg (Real.rpow_nonneg (hV_nonneg 0 le_rfl) _) (mul_pos hκ (by norm_num)).le
  refine ⟨Tstar, hTstar_nonneg, fun t ht ↦ ?_⟩
  have hVt0 : V t = 0 :=
    finiteTime_settlement_of_ae_deriv_le_rpow hV_cont hV_nonneg hV_ac hκ
      (by norm_num) (by norm_num) hV_deriv t ht
  have hquad0 : x t ⬝ᵥ (A⁻¹ *ᵥ x t) = 0 := by
    dsimp only [V] at hVt0
    rw [hB_apply] at hVt0
    linarith
  by_contra hxt0
  have hpos := hAinv.dotProduct_mulVec_pos hxt0
  rw [star_trivial, hquad0] at hpos
  exact lt_irrefl 0 hpos

end FilippovLemma2

/-! ### 3. Kronecker `PosDef`, Block Companion Hurwitz Stability, and Exponential-Input ISS -/

section KroneckerAndCompanion

/-- Kronecker product `L ⊗ I_d` is symmetric positive definite whenever `L` is symmetric positive
definite. -/
theorem kronecker_posDef_one {f d : ℕ} {L : Matrix (Fin f) (Fin f) ℝ} (hL : L.PosDef) :
    (L ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hsymm : (L ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hij := congrFun (congrFun hL.isHermitian i₁) j₁
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_trivial,
      Matrix.one_apply] at hij ⊢
    by_cases h2 : i₂ = j₂
    · subst h2; simp [hij]
    · have h2' : j₂ ≠ i₂ := Ne.symm h2
      simp [h2, h2']
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hslice_eq :
      star x ⬝ᵥ ((L ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) =
        ∑ a : Fin d, (fun i : Fin f ↦ x (i, a)) ⬝ᵥ (L *ᵥ fun j : Fin f ↦ x (j, a)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  rw [hslice_eq]
  have hnonneg : ∀ a : Fin d,
      0 ≤ (fun i : Fin f ↦ x (i, a)) ⬝ᵥ (L *ᵥ fun j : Fin f ↦ x (j, a)) := fun a ↦ by
    simpa [star_trivial] using hL.posSemidef.dotProduct_mulVec_nonneg (fun i : Fin f ↦ x (i, a))
  have hex : ∃ p : Fin f × Fin d, x p ≠ 0 := by
    by_contra! hall
    exact hx (funext hall)
  obtain ⟨⟨i₀, a₀⟩, hxa₀⟩ := hex
  have hslice_ne : (fun i : Fin f ↦ x (i, a₀)) ≠ 0 := fun h0 ↦
    hxa₀ (congrFun h0 i₀)
  have ha₀_pos : 0 < (fun i : Fin f ↦ x (i, a₀)) ⬝ᵥ (L *ᵥ fun j : Fin f ↦ x (j, a₀)) := by
    simpa [star_trivial] using hL.dotProduct_mulVec_pos hslice_ne
  exact lt_of_lt_of_le ha₀_pos
    (Finset.single_le_sum (fun a _ ↦ hnonneg a) (Finset.mem_univ a₀))

/-- Block companion matrix `[[0, I], [-k_a A, -k_b A]]` on `m ⊕ m` (Theorem 2, Eqs. (20)–(21)). -/
@[expose] def blockCompanionMatrix {m : Type*} [DecidableEq m]
    (A : Matrix m m ℝ) (ka kb : ℝ) : Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  Matrix.fromBlocks 0 1 (-ka • A) (-kb • A)

theorem blockCompanionMatrix_def {m : Type*} [DecidableEq m]
    (A : Matrix m m ℝ) (ka kb : ℝ) :
    blockCompanionMatrix A ka kb = Matrix.fromBlocks 0 1 (-ka • A) (-kb • A) := rfl

@[simp, grind =]
theorem blockCompanionMatrix_toBlocks₁₁ {m : Type*} [DecidableEq m]
    (A : Matrix m m ℝ) (ka kb : ℝ) :
    (blockCompanionMatrix A ka kb).toBlocks₁₁ = 0 :=
  Matrix.toBlocks_fromBlocks₁₁ 0 1 (-ka • A) (-kb • A)

@[simp, grind =]
theorem blockCompanionMatrix_toBlocks₁₂ {m : Type*} [DecidableEq m]
    (A : Matrix m m ℝ) (ka kb : ℝ) :
    (blockCompanionMatrix A ka kb).toBlocks₁₂ = 1 :=
  Matrix.toBlocks_fromBlocks₁₂ 0 1 (-ka • A) (-kb • A)

@[simp, grind =]
theorem blockCompanionMatrix_toBlocks₂₁ {m : Type*} [DecidableEq m]
    (A : Matrix m m ℝ) (ka kb : ℝ) :
    (blockCompanionMatrix A ka kb).toBlocks₂₁ = -ka • A :=
  Matrix.toBlocks_fromBlocks₂₁ 0 1 (-ka • A) (-kb • A)

@[simp, grind =]
theorem blockCompanionMatrix_toBlocks₂₂ {m : Type*} [DecidableEq m]
    (A : Matrix m m ℝ) (ka kb : ℝ) :
    (blockCompanionMatrix A ka kb).toBlocks₂₂ = -kb • A :=
  Matrix.toBlocks_fromBlocks₂₂ 0 1 (-ka • A) (-kb • A)

private lemma complex_quadratic_re_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {z : ℂ} (hz : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) :
    z.re < 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hre
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at him
  by_cases hzim : z.im = 0
  · rw [hzim] at hre
    have hsq : 0 ≤ a * (z.re * z.re) := mul_nonneg ha.le (mul_self_nonneg z.re)
    have hbz : b * z.re < 0 := by linarith
    exact ((mul_neg_iff.mp hbz).resolve_right (fun h ↦ by linarith)).2
  · have hfac : z.im * (2 * a * z.re + b) = 0 := by linarith
    have hlin : 2 * a * z.re + b = 0 := (mul_eq_zero.mp hfac).resolve_left hzim
    have ha2 : 0 < 2 * a := by linarith
    nlinarith

/-- **Hurwitz stability of the block companion matrix** `[[0, I], [-k_a A, -k_b A]]` whenever `A`
is symmetric positive definite and `k_a, k_b > 0` (Theorem 2, Eqs. (20)–(21)). -/
theorem blockCompanionMatrix_isHurwitzStable {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {ka kb : ℝ} (hA : A.PosDef) (hka : 0 < ka) (hkb : 0 < kb) :
    (blockCompanionMatrix A ka kb).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hMv
  let u : m → ℂ := fun i ↦ v (Sum.inl i)
  let w : m → ℂ := fun i ↦ v (Sum.inr i)
  let Aℂ : Matrix m m ℂ := A.map (algebraMap ℝ ℂ)
  have hw_eq : w = z • u := by
    ext i
    have hi := congrFun hMv (Sum.inl i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
      blockCompanionMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, Matrix.one_apply, map_zero, zero_mul, Finset.sum_const_zero,
      zero_add, apply_ite, map_one, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      reduceIte, Pi.smul_apply, smul_eq_mul] at hi
    exact hi
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hv
    ext x
    cases x with
    | inl i => exact congrFun hu0 i
    | inr i =>
      have hwi := congrFun hw_eq i
      simp only [hu0, smul_zero, Pi.zero_apply] at hwi
      exact hwi
  have hquad_vec : (z ^ 2) • u + ((kb : ℂ) * z + (ka : ℂ)) • (Aℂ *ᵥ u) = 0 := by
    ext i
    have hi := congrFun hMv (Sum.inr i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
      blockCompanionMatrix, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, smul_eq_mul, Complex.coe_algebraMap, Pi.smul_apply] at hi
    have hvi : v (Sum.inr i) = z * u i := congrFun hw_eq i
    have hAu : (Aℂ *ᵥ u) i = ∑ j : m, (A i j : ℂ) * u j := rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hAu, Finset.mul_sum]
    have hsum_w : ∑ j : m, ((-kb * A i j : ℝ) : ℂ) * w j =
        ∑ j : m, -((kb : ℂ) * z * ((A i j : ℂ) * u j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hwj : w j = z * u j := congrFun hw_eq j
      rw [hwj, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    have hsum_u : ∑ j : m, ((-ka * A i j : ℝ) : ℂ) * u j =
        ∑ j : m, -((ka : ℂ) * ((A i j : ℂ) * u j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    rw [hsum_u, hsum_w, hvi, ← Finset.sum_add_distrib] at hi
    have hcol : ∑ j : m, (-((ka : ℂ) * ((A i j : ℂ) * u j)) +
        -((kb : ℂ) * z * ((A i j : ℂ) * u j))) =
        -∑ j : m, ((kb : ℂ) * z + (ka : ℂ)) * ((A i j : ℂ) * u j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcol] at hi
    linear_combination -hi
  let s : ℝ := ∑ i : m, ((u i).re ^ 2 + (u i).im ^ 2)
  have hs_eq : star u ⬝ᵥ u = (s : ℂ) := by
    apply Complex.ext
    · simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, sq, s, Complex.ofReal_re]
    · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, s, Complex.ofReal_im]
      refine Finset.sum_eq_zero fun i _ ↦ by ring
  have hs_pos : 0 < s := by
    have hex : ∃ i : m, u i ≠ 0 := by
      by_contra! hall; exact hu_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hterm : 0 < (u i₀).re ^ 2 + (u i₀).im ^ 2 := by
      by_contra! hle
      have hre0 : (u i₀).re = 0 := by nlinarith [sq_nonneg (u i₀).re, sq_nonneg (u i₀).im]
      have him0 : (u i₀).im = 0 := by nlinarith [sq_nonneg (u i₀).re, sq_nonneg (u i₀).im]
      exact hi₀ (Complex.ext hre0 him0)
    have hterm_nn : ∀ i : m, (0 : ℝ) ≤ (u i).re ^ 2 + (u i).im ^ 2 := fun i ↦ by positivity
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
  let uRe : m → ℝ := fun i ↦ (u i).re
  let uIm : m → ℝ := fun i ↦ (u i).im
  let r : ℝ := uRe ⬝ᵥ (A *ᵥ uRe) + uIm ⬝ᵥ (A *ᵥ uIm)
  have hr_eq : star u ⬝ᵥ (Aℂ *ᵥ u) = (r : ℂ) := by
    apply Complex.ext
    · simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Aℂ, Matrix.map_apply,
        Complex.coe_algebraMap, Finset.mul_sum, Complex.re_sum, Complex.star_def,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, sub_zero, neg_mul, sub_neg_eq_add, r, uRe, uIm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    · have him_eq : (star u ⬝ᵥ (Aℂ *ᵥ u)).im =
          uRe ⬝ᵥ (A *ᵥ uIm) - uIm ⬝ᵥ (A *ᵥ uRe) := by
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Aℂ, Matrix.map_apply,
          Complex.coe_algebraMap, Finset.mul_sum, Complex.im_sum, Complex.star_def,
          Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, sub_eq_add_neg,
          ← Finset.sum_neg_distrib, uRe, uIm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [him_eq, dotProduct_mulVec_symm_of_posDef hA uRe uIm, sub_self, Complex.ofReal_im]
  have hr_pos : 0 < r := by
    have hnn1 : 0 ≤ uRe ⬝ᵥ (A *ᵥ uRe) := by
      simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg uRe
    have hnn2 : 0 ≤ uIm ⬝ᵥ (A *ᵥ uIm) := by
      simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg uIm
    have hor : uRe ≠ 0 ∨ uIm ≠ 0 := by
      by_contra! hall
      apply hu_ne
      ext i
      exact Complex.ext (congrFun hall.1 i) (congrFun hall.2 i)
    rcases hor with hre | him
    · exact add_pos_of_pos_of_nonneg
        (by simpa [star_trivial] using hA.dotProduct_mulVec_pos hre) hnn2
    · exact add_pos_of_nonneg_of_pos hnn1
        (by simpa [star_trivial] using hA.dotProduct_mulVec_pos him)
  have hscalar : (s : ℂ) * z ^ 2 + ((kb * r : ℝ) : ℂ) * z + ((ka * r : ℝ) : ℂ) = 0 := by
    have hdot := congrArg (fun q : m → ℂ ↦ star u ⬝ᵥ q) hquad_vec
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      hs_eq, hr_eq] at hdot
    push_cast
    linear_combination hdot
  exact complex_quadratic_re_neg hs_pos (mul_pos hkb hr_pos) (mul_pos hka hr_pos) hscalar

/-- **Exponential-input ISS convergence for Hurwitz linear systems**:
if `M` is Hurwitz stable and `ζ'(t) = M ζ(t) + b(t)` on `[T, ∞)` with `‖b(t)‖ ≤ Cb e^{-β t}`
(`β > 0`), then `ζ(t) → 0` as `t → ∞` (Theorem 2, Eqs. (22)–(23)). -/
theorem hurwitz_exp_input_tendsto_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {ζ b : ℝ → ι → ℝ} {T Cb β : ℝ}
    (hM : M.IsHurwitzStable)
    (hζ : ∀ t ≥ T, HasDerivAt ζ (M *ᵥ ζ t + b t) t)
    (hb : ∀ t ≥ T, ‖b t‖ ≤ Cb * Real.exp (-β * t))
    (hβ : 0 < β) :
    Tendsto ζ atTop (𝓝 0) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  let eCLM : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι := e.toContinuousLinearMap
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hL_hurwitz : L.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff M).mpr hM
  have he_mulVec : ∀ v : ι → ℝ, L (e v) = e (M *ᵥ v) := fun v ↦ by
    ext i
    simp [L, e, Matrix.mulVec, dotProduct]
  have hb_tendsto : Tendsto b atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ max Cb 0 * Real.exp (-β * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop T] with t ht
      exact (hb t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left Cb 0) (Real.exp_nonneg _))
    · have harg : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (max Cb 0)
  let g : ℝ → EuclideanSpace ℝ ι := fun s ↦ e (b s)
  let y : ℝ → EuclideanSpace ℝ ι := fun s ↦ e (ζ s)
  have hg_int : ∀ T' > T, IntervalIntegrable g volume T T' := by
    intro T' hT'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT'.le]
    have hζ_cont : ContinuousOn ζ (Set.Icc T T') := fun t ht ↦
      (hζ t ht.1).continuousAt.continuousWithinAt
    have hMζ_cont : ContinuousOn (fun s ↦ M *ᵥ ζ s) (Set.Icc T T') :=
      (LinearMap.toContinuousLinearMap M.mulVecLin).continuous.comp_continuousOn hζ_cont
    have hMζ_meas : AEStronglyMeasurable (fun s ↦ M *ᵥ ζ s) (volume.restrict (Set.Icc T T')) :=
      hMζ_cont.aestronglyMeasurable measurableSet_Icc
    have hderiv_meas : AEStronglyMeasurable (deriv ζ) (volume.restrict (Set.Icc T T')) :=
      aestronglyMeasurable_deriv ζ (volume.restrict (Set.Icc T T'))
    have hb_meas : AEStronglyMeasurable b (volume.restrict (Set.Icc T T')) := by
      refine (hderiv_meas.sub hMζ_meas).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [Pi.sub_apply]
      rw [(hζ s hs.1).deriv]
      abel
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc T T')) :=
      eCLM.continuous.comp_aestronglyMeasurable hb_meas
    let B : ℝ := ‖eCLM‖ * (max Cb 0 * Real.exp (β * max |T| |T'|))
    refine IntegrableOn.of_bound measure_Icc_lt_top hg_meas B ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs_abs : |s| ≤ max |T| |T'| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -max |T| |T'| ≤ -|T| := neg_le_neg (le_max_left _ _)
        have h2 : -|T| ≤ T := neg_abs_le T
        linarith [hs.1]
      · exact hs.2.trans ((le_abs_self T').trans (le_max_right _ _))
    have hexp_le : Real.exp (-β * s) ≤ Real.exp (β * max |T| |T'|) := by
      refine Real.exp_le_exp.mpr ?_
      have hneg_s : -s ≤ |s| := neg_le_abs s
      calc -β * s = β * (-s) := by ring
        _ ≤ β * |s| := mul_le_mul_of_nonneg_left hneg_s hβ.le
        _ ≤ β * max |T| |T'| := mul_le_mul_of_nonneg_left hs_abs hβ.le
    have hb_le : ‖b s‖ ≤ max Cb 0 * Real.exp (β * max |T| |T'|) :=
      calc ‖b s‖ ≤ Cb * Real.exp (-β * s) := hb s hs.1
        _ ≤ max Cb 0 * Real.exp (-β * s) :=
            mul_le_mul_of_nonneg_right (le_max_left Cb 0) (Real.exp_nonneg _)
        _ ≤ max Cb 0 * Real.exp (β * max |T| |T'|) :=
            mul_le_mul_of_nonneg_left hexp_le (le_max_right Cb 0)
    calc ‖g s‖ = ‖eCLM (b s)‖ := rfl
      _ ≤ ‖eCLM‖ * ‖b s‖ := ContinuousLinearMap.le_opNorm eCLM (b s)
      _ ≤ B := mul_le_mul_of_nonneg_left hb_le (norm_nonneg eCLM)
  have hy_deriv : ∀ t ≥ T, HasDerivAt y (L (y t) + g t) t := by
    intro t ht
    refine (eCLM.hasFDerivAt.comp_hasDerivAt t (hζ t ht)).congr_deriv ?_
    simp only [y, g, eCLM, ContinuousLinearEquiv.coe_coe, map_add, he_mulVec]
  have hy_sol : ODE.IsLinearCaratheodorySolFrom L g T y :=
    ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt hy_deriv hg_int
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have h0 : e 0 = 0 := map_zero e
    rw [← h0]
    exact e.continuous.continuousAt.tendsto.comp hb_tendsto
  have hy_tendsto : Tendsto y atTop (𝓝 0) :=
    ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero hL_hurwitz hy_sol hg_tendsto
  have h0 : e.symm 0 = 0 := map_zero e.symm
  rw [← h0]
  exact e.symm.continuous.continuousAt.tendsto.comp hy_tendsto

end KroneckerAndCompanion

end Papers.arxiv_2110_05153

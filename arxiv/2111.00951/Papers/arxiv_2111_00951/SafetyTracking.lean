module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00951.QuadcopterModel
public import Papers.arxiv_2111_00951.FlatnessConeAndReduced
public import Papers.arxiv_2111_00951.SafetyTrackingQP
public import PaperLib.Analysis.ODE.LyapunovComparison

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.FinCases

/-!
# Continuous-Time Safe Trajectory Tracking (`Theorem 2`, `Corollaries 1–2`, `Proposition 3`)

This module formalizes the continuous-time tracking guarantees in Section V
of Freire and Xu (`arXiv:2111.00951v1`):

1. **`Theorem 2` (`CBF_QP_Feasibility`) & `Corollary 1` (`bounded_vel_corollary`)**:
   state-independent feasibility of `(CBF-QP)` on `[τ_0, τ_v) × ℝ⁶`, continuous-time forward
   invariance of the tracking tube `S_h(t)`, and uniform velocity error bound `2 * δ * a₂ / a₁`,
   proved directly from `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc`.
2. **Repaired `Corollary 2` (`cbf_qp_feas_set_bound_cor`) & Repaired `Proposition 3`
   (`input_safeguard_prop`)**: explicitly including Corollary 1's initial velocity bound and the
   repaired inverse `invPsi` (with `cos θ` in the numerator of `φ`), proving
   `v_s(t) ∈ V_T ∩ V_ξ` and `Ψ(v_s(t)) = μ*(t)` for all `t ∈ [τ_0, τ_v)`.
3. **`Remark 12` (`CBF-SOCP`)**: convexity of `cbfSocpFeasibleSet` and an explicit witness showing
   that `CBF-SOCP` feasibility can fail on states where `CBF-QP` remains feasible.
-/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_00951

/-! ### 1. Theorem 2 (`CBF_QP_Feasibility`) and Corollary 1 (`bounded_vel_corollary`) -/

private lemma coord_continuousOn {f : ℝ → Vec3} {s : Set ℝ} (hf : ContinuousOn f s) (q : Fin 3) :
    ContinuousOn (fun t ↦ f t q) s :=
  continuousOn_pi.mp ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).continuous.comp_continuousOn hf) q

private lemma coord_hasDerivWithinAt {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici t) t) (q : Fin 3) :
    HasDerivWithinAt (fun u ↦ f u q) (f' q) (Set.Ici t) t :=
  (EuclideanSpace.proj q : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hf

/-- Helper showing that the paper's root relations and initial-tube bound
`|e'(τ₀) + λ₁ e(τ₀)| ≤ λ₁ δ` automatically force `0 < lam₁`, `0 < lam₂`, and `0 < a₁`. -/
theorem roots_pos_of_init_nu {a₁ a₂ δ lam₁ lam₂ : ℝ}
    (ha₂ : 0 < a₂) (hδ : 0 < δ) (hsum : lam₁ + lam₂ = a₁) (hprod : lam₁ * lam₂ = a₂)
    {r₀ r₀' rRef₀ rRef₀' : Vec3}
    (hinit_nu : ∀ q : Fin 3, |r₀' q - rRef₀' q + lam₁ * (r₀ q - rRef₀ q)| ≤ lam₁ * δ) :
    0 < lam₁ ∧ 0 < lam₂ ∧ 0 < a₁ := by
  have hnn : 0 ≤ lam₁ * δ := (abs_nonneg _).trans (hinit_nu 0)
  have h1_nn : 0 ≤ lam₁ := nonneg_of_mul_nonneg_left hnn hδ
  have h1_ne : lam₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    linarith
  have h1 : 0 < lam₁ := lt_of_le_of_ne h1_nn h1_ne.symm
  have h2 : 0 < lam₂ := pos_of_mul_pos_right (hprod.symm ▸ ha₂) h1.le
  exact ⟨h1, h2, hsum ▸ add_pos h1 h2⟩

/-- **Theorem 2**:
1. For `a₂ ≥ 0`, `δ ≥ 0`, `(CBF-QP)` is feasible at every `(t, z) ∈ [τ₀, τ_v) × ℝ⁶` and uniquely
   minimized by `cbfQpSol`.
2. If `a₂, δ > 0`, `λ^2 + a₁ λ + a₂ = (λ + λ₁)(λ + λ₂)`, and a double-integrator trajectory
   `(r, v)` driven by `μ(t) ∈ cbfFeasibleSet` satisfies the initial tube conditions
   `|r(τ₀) - r^{ref}(τ₀)| ≤ δ` and `|v(τ₀) - r'^{ref}(τ₀) + λ₁ (r(τ₀) - r^{ref}(τ₀))| ≤ λ₁ δ`
   (which automatically force `0 < λ₁`, `0 < λ₂`, and `0 < a₁` by `roots_pos_of_init_nu`), then
   `mkReducedState (r t) (v t) ∈ safeTube rRef δ t` for all `t ∈ [τ₀, τ_v)`. -/
theorem CBF_QP_Feasibility {τ₀ τv a₁ a₂ δ lam₁ lam₂ : ℝ}
    (ha₂ : 0 < a₂) (hδ : 0 < δ)
    (hsum : lam₁ + lam₂ = a₁) (hprod : lam₁ * lam₂ = a₂)
    (rRef rRef' rRef'' : ℝ → Vec3) :
    (∀ (t : ℝ) (z : Fin 6 → ℝ) (μNom : ℝ → (Fin 6 → ℝ) → Vec3),
      cbfQpSol a₁ a₂ δ ha₂.le hδ.le rRef rRef' rRef'' μNom t z ∈
        cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z ∧
      IsMinOn (cbfQpObj (μNom t z)) (cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z)
        (cbfQpSol a₁ a₂ δ ha₂.le hδ.le rRef rRef' rRef'' μNom t z)) ∧
    (∀ (r v μ : ℝ → Vec3),
      ContinuousOn r (Set.Ico τ₀ τv) →
      ContinuousOn v (Set.Ico τ₀ τv) →
      ContinuousOn rRef (Set.Ico τ₀ τv) →
      ContinuousOn rRef' (Set.Ico τ₀ τv) →
      (∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt r (v s) (Set.Ici s) s) →
      (∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt v (μ s) (Set.Ici s) s) →
      (∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt rRef (rRef' s) (Set.Ici s) s) →
      (∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt rRef' (rRef'' s) (Set.Ici s) s) →
      (∀ s ∈ Set.Ico τ₀ τv,
        μ s ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' s (mkReducedState (r s) (v s))) →
      (∀ q : Fin 3, |r τ₀ q - rRef τ₀ q| ≤ δ) →
      (∀ q : Fin 3, |v τ₀ q - rRef' τ₀ q + lam₁ * (r τ₀ q - rRef τ₀ q)| ≤ lam₁ * δ) →
      ∀ t ∈ Set.Ico τ₀ τv, mkReducedState (r t) (v t) ∈ safeTube rRef δ t) := by
  refine ⟨fun t z μNom ↦ ⟨cbfQpSol_mem ha₂.le hδ.le rRef rRef' rRef'' μNom t z,
    isMinOn_cbfQpSol ha₂.le hδ.le rRef rRef' rRef'' μNom t z⟩, ?_⟩
  intro r v μ hr_c hv_c hrR_c hrR'_c hr_d hv_d hrR_d hrR'_d hμ hinit_r hinit_nu t ht
  rw [mem_safeTube_iff_cbf_nonneg]
  intro q
  rw [hUpper_def, hLower_def, reducedPos_mkReducedState]
  have hsub : Icc τ₀ t ⊆ Ico τ₀ τv := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  -- Upper barrier `h(s) = δ + rRef s q - r s q`
  let hu : ℝ → ℝ := fun s ↦ δ + rRef s q - r s q
  let hu' : ℝ → ℝ := fun s ↦ rRef' s q - v s q
  let nu_u : ℝ → ℝ := fun s ↦ hu' s + lam₁ * hu s
  let nu_u' : ℝ → ℝ := fun s ↦ rRef'' s q - μ s q + lam₁ * hu' s
  have h_nu_u_c : ContinuousOn nu_u (Icc τ₀ t) :=
    ((coord_continuousOn hrR'_c q).sub (coord_continuousOn hv_c q)).add
      (continuousOn_const.mul ((continuousOn_const.add (coord_continuousOn hrR_c q)).sub
        (coord_continuousOn hr_c q))) |>.mono hsub
  have h_nu_u_d : ∀ s ∈ Ico τ₀ t, HasDerivWithinAt (fun x ↦ -nu_u x) (-nu_u' s) (Ici s) s := by
    intro s hs
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    have hd_hu : HasDerivWithinAt hu (hu' s) (Ici s) s :=
      ((coord_hasDerivWithinAt (hrR_d s hs_mem) q).const_add δ).sub
        (coord_hasDerivWithinAt (hr_d s hs_mem) q)
    have hd_hu' : HasDerivWithinAt hu' (rRef'' s q - μ s q) (Ici s) s :=
      (coord_hasDerivWithinAt (hrR'_d s hs_mem) q).sub (coord_hasDerivWithinAt (hv_d s hs_mem) q)
    exact (hd_hu'.add (hd_hu.const_mul lam₁)).neg
  have h_nu_u_le : ∀ s ∈ Ico τ₀ t, -nu_u' s ≤ -lam₂ * (-nu_u s) := by
    intro s hs
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    have hfeas := (mem_cbfFeasibleSet_iff a₁ a₂ δ rRef rRef' rRef'' s
      (mkReducedState (r s) (v s)) (μ s)).mp (hμ s hs_mem) q
    have hhigh : μ s q ≤ rRef'' s q + a₁ * (rRef' s q - v s q) + a₂ * (rRef s q - r s q + δ) := by
      simpa [cbfHigh_def] using hfeas.2
    dsimp only [nu_u', nu_u, hu', hu]
    rw [← hsum, ← hprod] at hhigh
    linarith
  have h_nu_u_0 : -nu_u τ₀ ≤ 0 := by
    have h1 := (abs_le.mp (hinit_nu q)).2
    dsimp only [nu_u, hu', hu]
    linarith
  have h_nu_u_nonneg : ∀ s ∈ Ico τ₀ t, 0 ≤ nu_u s := fun s hs ↦ by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc h_nu_u_c.neg h_nu_u_d h_nu_u_le
      (Ico_subset_Icc_self hs)
    dsimp only [Pi.neg_apply] at hle
    have hrhs : -nu_u τ₀ * Real.exp (-(lam₂ * (s - τ₀))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h_nu_u_0 (Real.exp_pos _).le
    linarith
  have h_hu_c : ContinuousOn (fun x ↦ -hu x) (Icc τ₀ t) :=
    ((continuousOn_const.add (coord_continuousOn hrR_c q)).sub
      (coord_continuousOn hr_c q)).mono hsub |>.neg
  have h_hu_d : ∀ s ∈ Ico τ₀ t, HasDerivWithinAt (fun x ↦ -hu x) (-hu' s) (Ici s) s := by
    intro s hs
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    exact (((coord_hasDerivWithinAt (hrR_d s hs_mem) q).const_add δ).sub
      (coord_hasDerivWithinAt (hr_d s hs_mem) q)).neg
  have h_hu_le : ∀ s ∈ Ico τ₀ t, -hu' s ≤ -lam₁ * (-hu s) := fun s hs ↦ by
    have := h_nu_u_nonneg s hs
    dsimp only [nu_u] at this
    linarith
  have h_hu_0 : -hu τ₀ ≤ 0 := by
    have := (abs_le.mp (hinit_r q)).2
    dsimp only [hu]
    linarith
  have h_hu_res := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc h_hu_c h_hu_d h_hu_le
    ⟨ht.1, le_rfl⟩
  have h_hu_nonneg : 0 ≤ hu t := by
    have hrhs : -hu τ₀ * Real.exp (-(lam₁ * (t - τ₀))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h_hu_0 (Real.exp_pos _).le
    linarith
  -- Lower barrier `hl(s) = δ + r s q - rRef s q`
  let hl : ℝ → ℝ := fun s ↦ δ + r s q - rRef s q
  let hl' : ℝ → ℝ := fun s ↦ v s q - rRef' s q
  let nu_l : ℝ → ℝ := fun s ↦ hl' s + lam₁ * hl s
  let nu_l' : ℝ → ℝ := fun s ↦ μ s q - rRef'' s q + lam₁ * hl' s
  have h_nu_l_c : ContinuousOn nu_l (Icc τ₀ t) :=
    ((coord_continuousOn hv_c q).sub (coord_continuousOn hrR'_c q)).add
      (continuousOn_const.mul ((continuousOn_const.add (coord_continuousOn hr_c q)).sub
        (coord_continuousOn hrR_c q))) |>.mono hsub
  have h_nu_l_d : ∀ s ∈ Ico τ₀ t, HasDerivWithinAt (fun x ↦ -nu_l x) (-nu_l' s) (Ici s) s := by
    intro s hs
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    have hd_hl : HasDerivWithinAt hl (hl' s) (Ici s) s :=
      ((coord_hasDerivWithinAt (hr_d s hs_mem) q).const_add δ).sub
        (coord_hasDerivWithinAt (hrR_d s hs_mem) q)
    have hd_hl' : HasDerivWithinAt hl' (μ s q - rRef'' s q) (Ici s) s :=
      (coord_hasDerivWithinAt (hv_d s hs_mem) q).sub (coord_hasDerivWithinAt (hrR'_d s hs_mem) q)
    exact (hd_hl'.add (hd_hl.const_mul lam₁)).neg
  have h_nu_l_le : ∀ s ∈ Ico τ₀ t, -nu_l' s ≤ -lam₂ * (-nu_l s) := by
    intro s hs
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    have hfeas := (mem_cbfFeasibleSet_iff a₁ a₂ δ rRef rRef' rRef'' s
      (mkReducedState (r s) (v s)) (μ s)).mp (hμ s hs_mem) q
    have hlow : rRef'' s q + a₁ * (rRef' s q - v s q) + a₂ * (rRef s q - r s q - δ) ≤ μ s q := by
      simpa [cbfLow_def] using hfeas.1
    dsimp only [nu_l', nu_l, hl', hl]
    rw [← hsum, ← hprod] at hlow
    linarith
  have h_nu_l_0 : -nu_l τ₀ ≤ 0 := by
    have h2 := (abs_le.mp (hinit_nu q)).1
    dsimp only [nu_l, hl', hl]
    linarith
  have h_nu_l_nonneg : ∀ s ∈ Ico τ₀ t, 0 ≤ nu_l s := fun s hs ↦ by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc h_nu_l_c.neg h_nu_l_d h_nu_l_le
      (Ico_subset_Icc_self hs)
    dsimp only [Pi.neg_apply] at hle
    have hrhs : -nu_l τ₀ * Real.exp (-(lam₂ * (s - τ₀))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h_nu_l_0 (Real.exp_pos _).le
    linarith
  have h_hl_c : ContinuousOn (fun x ↦ -hl x) (Icc τ₀ t) :=
    ((continuousOn_const.add (coord_continuousOn hr_c q)).sub
      (coord_continuousOn hrR_c q)).mono hsub |>.neg
  have h_hl_d : ∀ s ∈ Ico τ₀ t, HasDerivWithinAt (fun x ↦ -hl x) (-hl' s) (Ici s) s := by
    intro s hs
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    exact (((coord_hasDerivWithinAt (hr_d s hs_mem) q).const_add δ).sub
      (coord_hasDerivWithinAt (hrR_d s hs_mem) q)).neg
  have h_hl_le : ∀ s ∈ Ico τ₀ t, -hl' s ≤ -lam₁ * (-hl s) := fun s hs ↦ by
    have := h_nu_l_nonneg s hs
    dsimp only [nu_l] at this
    linarith
  have h_hl_0 : -hl τ₀ ≤ 0 := by
    have := (abs_le.mp (hinit_r q)).1
    dsimp only [hl]
    linarith
  have h_hl_res := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc h_hl_c h_hl_d h_hl_le
    ⟨ht.1, le_rfl⟩
  have h_hl_nonneg : 0 ≤ hl t := by
    have hrhs : -hl τ₀ * Real.exp (-(lam₁ * (t - τ₀))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h_hl_0 (Real.exp_pos _).le
    linarith
  exact ⟨h_hu_nonneg, h_hl_nonneg⟩

/-- **Corollary 1**: Under the conditions of Theorem 2, if
additionally `‖v(τ₀) - r'^{ref}(τ₀)‖_∞ ≤ 2 δ a₂ / a₁`, then
`‖v(t) - r'^{ref}(t)‖_∞ ≤ 2 δ a₂ / a₁` for all `t ∈ [τ₀, τ_v)`. -/
theorem bounded_vel_corollary {τ₀ τv a₁ a₂ δ lam₁ lam₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hδ : 0 < δ)
    (hsum : lam₁ + lam₂ = a₁) (hprod : lam₁ * lam₂ = a₂)
    {rRef rRef' rRef'' r v μ : ℝ → Vec3}
    (hr_c : ContinuousOn r (Set.Ico τ₀ τv)) (hv_c : ContinuousOn v (Set.Ico τ₀ τv))
    (hrR_c : ContinuousOn rRef (Set.Ico τ₀ τv)) (hrR'_c : ContinuousOn rRef' (Set.Ico τ₀ τv))
    (hr_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt r (v s) (Set.Ici s) s)
    (hv_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt v (μ s) (Set.Ici s) s)
    (hrR_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt rRef (rRef' s) (Set.Ici s) s)
    (hrR'_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt rRef' (rRef'' s) (Set.Ici s) s)
    (hμ : ∀ s ∈ Set.Ico τ₀ τv,
      μ s ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' s (mkReducedState (r s) (v s)))
    (hinit_r : ∀ q : Fin 3, |r τ₀ q - rRef τ₀ q| ≤ δ)
    (hinit_nu : ∀ q : Fin 3, |v τ₀ q - rRef' τ₀ q + lam₁ * (r τ₀ q - rRef τ₀ q)| ≤ lam₁ * δ)
    (hinit_v : ∀ q : Fin 3, |v τ₀ q - rRef' τ₀ q| ≤ 2 * δ * a₂ / a₁) :
    ∀ t ∈ Set.Ico τ₀ τv, ∀ q : Fin 3, |v t q - rRef' t q| ≤ 2 * δ * a₂ / a₁ := by
  have htube : ∀ s ∈ Set.Ico τ₀ τv, ∀ q : Fin 3, |r s q - rRef s q| ≤ δ := fun s hs q ↦ by
    have ht := (CBF_QP_Feasibility ha₂ hδ hsum hprod rRef rRef' rRef'').2
      r v μ hr_c hv_c hrR_c hrR'_c hr_d hv_d hrR_d hrR'_d hμ hinit_r hinit_nu s hs q
    simpa [reducedPos_mkReducedState] using ht
  intro t ht q
  have hsub : Icc τ₀ t ⊆ Ico τ₀ τv := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  let hu : ℝ → ℝ := fun s ↦ rRef' s q - v s q + 2 * δ * a₂ / a₁
  let hu' : ℝ → ℝ := fun s ↦ rRef'' s q - μ s q
  have h_hu_c : ContinuousOn (fun x ↦ -hu x) (Icc τ₀ t) :=
    (((coord_continuousOn hrR'_c q).sub (coord_continuousOn hv_c q)).add
      continuousOn_const).mono hsub |>.neg
  have h_hu_d : ∀ s ∈ Ico τ₀ t, HasDerivWithinAt (fun x ↦ -hu x) (-hu' s) (Ici s) s := by
    intro s hs
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    exact (((coord_hasDerivWithinAt (hrR'_d s hs_mem) q).sub
      (coord_hasDerivWithinAt (hv_d s hs_mem) q)).add_const (2 * δ * a₂ / a₁)).neg
  have h_hu_le : ∀ s ∈ Ico τ₀ t, -hu' s ≤ -a₁ * (-hu s) := fun s hs ↦ by
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    have hfeas := (mem_cbfFeasibleSet_iff a₁ a₂ δ rRef rRef' rRef'' s
      (mkReducedState (r s) (v s)) (μ s)).mp (hμ s hs_mem) q
    have hhigh : μ s q ≤ rRef'' s q + a₁ * (rRef' s q - v s q) + a₂ * (rRef s q - r s q + δ) := by
      simpa [cbfHigh_def] using hfeas.2
    have hpos_bd := (abs_le.mp (htube s hs_mem q)).1
    have ha1_div : a₁ * (2 * δ * a₂ / a₁) = 2 * δ * a₂ := by field_simp [ha₁.ne']
    dsimp only [hu', hu]
    nlinarith [ha₂]
  have h_hu_0 : -hu τ₀ ≤ 0 := by
    have := (abs_le.mp (hinit_v q)).2
    dsimp only [hu]; linarith
  have h_hu_res := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc h_hu_c h_hu_d h_hu_le
    ⟨ht.1, le_rfl⟩
  have h_hu_nonneg : 0 ≤ hu t := by
    have hrhs : -hu τ₀ * Real.exp (-(a₁ * (t - τ₀))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h_hu_0 (Real.exp_pos _).le
    linarith
  let hl : ℝ → ℝ := fun s ↦ v s q - rRef' s q + 2 * δ * a₂ / a₁
  let hl' : ℝ → ℝ := fun s ↦ μ s q - rRef'' s q
  have h_hl_c : ContinuousOn (fun x ↦ -hl x) (Icc τ₀ t) :=
    (((coord_continuousOn hv_c q).sub (coord_continuousOn hrR'_c q)).add
      continuousOn_const).mono hsub |>.neg
  have h_hl_d : ∀ s ∈ Ico τ₀ t, HasDerivWithinAt (fun x ↦ -hl x) (-hl' s) (Ici s) s := by
    intro s hs
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    exact (((coord_hasDerivWithinAt (hv_d s hs_mem) q).sub
      (coord_hasDerivWithinAt (hrR'_d s hs_mem) q)).add_const (2 * δ * a₂ / a₁)).neg
  have h_hl_le : ∀ s ∈ Ico τ₀ t, -hl' s ≤ -a₁ * (-hl s) := fun s hs ↦ by
    have hs_mem : s ∈ Ico τ₀ τv := hsub (Ico_subset_Icc_self hs)
    have hfeas := (mem_cbfFeasibleSet_iff a₁ a₂ δ rRef rRef' rRef'' s
      (mkReducedState (r s) (v s)) (μ s)).mp (hμ s hs_mem) q
    have hlow : rRef'' s q + a₁ * (rRef' s q - v s q) + a₂ * (rRef s q - r s q - δ) ≤ μ s q := by
      simpa [cbfLow_def] using hfeas.1
    have hpos_bd := (abs_le.mp (htube s hs_mem q)).2
    have ha1_div : a₁ * (2 * δ * a₂ / a₁) = 2 * δ * a₂ := by field_simp [ha₁.ne']
    dsimp only [hl', hl]
    nlinarith [ha₂]
  have h_hl_0 : -hl τ₀ ≤ 0 := by
    have := (abs_le.mp (hinit_v q)).1
    dsimp only [hl]; linarith
  have h_hl_res := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc h_hl_c h_hl_d h_hl_le
    ⟨ht.1, le_rfl⟩
  have h_hl_nonneg : 0 ≤ hl t := by
    have hrhs : -hl τ₀ * Real.exp (-(a₁ * (t - τ₀))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h_hl_0 (Real.exp_pos _).le
    linarith
  exact abs_le.mpr ⟨by dsimp only [hl] at h_hl_nonneg; linarith,
    by dsimp only [hu] at h_hu_nonneg; linarith⟩

/-! ### 2. Repaired Corollary 2 (`cbf_qp_feas_set_bound_cor`) and Repaired Proposition 3 -/

/-- Pointwise bound behind Corollary 2: whenever `‖r - r^{ref}‖_∞ ≤ δ` and
`‖v - r'^{ref}‖_∞ ≤ 2 δ a₂ / a₁` (with `0 < a₁`, `0 ≤ a₂`), every feasible `μ` of `(CBF-QP)`
satisfies `‖μ - r''^{ref}‖_∞ ≤ 4 δ a₂`. -/
theorem cbf_feasible_dist_le_of_pos_vel_bound {a₁ a₂ δ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂)
    {rRef rRef' rRef'' : ℝ → Vec3} {t : ℝ} {r v μ : Vec3}
    (hr : ∀ q : Fin 3, |r q - rRef t q| ≤ δ)
    (hv : ∀ q : Fin 3, |v q - rRef' t q| ≤ 2 * δ * a₂ / a₁)
    (hμ : μ ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t (mkReducedState r v)) :
    ∀ q : Fin 3, |μ q - rRef'' t q| ≤ 4 * δ * a₂ := by
  rw [mem_cbfFeasibleSet_iff] at hμ
  intro q
  obtain ⟨hlow, hhigh⟩ := hμ q
  simp only [cbfLow_def, cbfHigh_def, reducedPos_mkReducedState,
    reducedVel_mkReducedState] at hlow hhigh
  have hrq := abs_le.mp (hr q)
  have hvq := abs_le.mp (hv q)
  have ha1_div : a₁ * (2 * δ * a₂ / a₁) = 2 * δ * a₂ := by field_simp [ha₁.ne']
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> nlinarith [ha₁, ha₂]

/-- **Repaired Corollary 2**: adding Corollary 1's initial
velocity bound `‖v(τ₀) - r'^{ref}(τ₀)‖_∞ ≤ 2 δ a₂ / a₁` (which is required; see
`ErrataCounterexamples`) yields `‖μ'(t) - r''^{ref}(t)‖_∞ ≤ 4 δ a₂` for every `t ∈ [τ₀, τ_v)`
and every `μ'` feasible in `(CBF-QP)` along `(r, v)`. -/
theorem cbf_qp_feas_set_bound_cor {τ₀ τv a₁ a₂ δ lam₁ lam₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hδ : 0 < δ)
    (hsum : lam₁ + lam₂ = a₁) (hprod : lam₁ * lam₂ = a₂)
    {rRef rRef' rRef'' r v μ : ℝ → Vec3}
    (hr_c : ContinuousOn r (Set.Ico τ₀ τv)) (hv_c : ContinuousOn v (Set.Ico τ₀ τv))
    (hrR_c : ContinuousOn rRef (Set.Ico τ₀ τv)) (hrR'_c : ContinuousOn rRef' (Set.Ico τ₀ τv))
    (hr_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt r (v s) (Set.Ici s) s)
    (hv_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt v (μ s) (Set.Ici s) s)
    (hrR_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt rRef (rRef' s) (Set.Ici s) s)
    (hrR'_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt rRef' (rRef'' s) (Set.Ici s) s)
    (hμ : ∀ s ∈ Set.Ico τ₀ τv,
      μ s ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' s (mkReducedState (r s) (v s)))
    (hinit_r : ∀ q : Fin 3, |r τ₀ q - rRef τ₀ q| ≤ δ)
    (hinit_nu : ∀ q : Fin 3, |v τ₀ q - rRef' τ₀ q + lam₁ * (r τ₀ q - rRef τ₀ q)| ≤ lam₁ * δ)
    (hinit_v : ∀ q : Fin 3, |v τ₀ q - rRef' τ₀ q| ≤ 2 * δ * a₂ / a₁) :
    ∀ t ∈ Set.Ico τ₀ τv, ∀ μ' ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t
      (mkReducedState (r t) (v t)), ∀ q : Fin 3, |μ' q - rRef'' t q| ≤ 4 * δ * a₂ := by
  intro t ht μ' hμ'
  have hr := (CBF_QP_Feasibility ha₂ hδ hsum hprod rRef rRef' rRef'').2
    r v μ hr_c hv_c hrR_c hrR'_c hr_d hv_d hrR_d hrR'_d hμ hinit_r hinit_nu t ht
  have hv := bounded_vel_corollary ha₁ ha₂ hδ hsum hprod
    hr_c hv_c hrR_c hrR'_c hr_d hv_d hrR_d hrR'_d hμ hinit_r hinit_nu hinit_v t ht
  exact cbf_feasible_dist_le_of_pos_vel_bound ha₁ ha₂.le
    (fun q ↦ by simpa [reducedPos_mkReducedState] using hr q) hv hμ'

/-- Safe reduced input set `V = V_T ∩ V_ξ` (`\eqref{eqV}`). -/
def safeReducedInputSet (TMax ε : ℝ) : Set (Fin 4 → ℝ) :=
  {v | (0 ≤ v 0 ∧ v 0 ≤ TMax) ∧ (|v 1| ≤ ε ∧ |v 2| ≤ ε)}

/-- Repaired safe filtered input `v_s = Ψ⁻¹(μ*, ψ)` (`\eqref{safe_input}` via repaired
`invPsi`). -/
noncomputable def safeFilteredInput (g : ℝ) (μStar : Vec3) (ψ : ℝ) : Fin 4 → ℝ :=
  invPsi g μStar ψ

private theorem safeFilteredInput_of_mem_cone {g ε TMax : ℝ} (hε0 : 0 < ε) (hεpi : ε < π / 2)
    {μ : Vec3} (hcone : μ ∈ epsilonCone g ε) (hT : flatThrust g μ ≤ TMax) (ψ : ℝ) :
    safeFilteredInput g μ ψ ∈ safeReducedInputSet TMax ε ∧
      psiMap g (safeFilteredInput g μ ψ) = μ := by
  have hz_nonneg : 0 ≤ μ 2 + g := (norm_nonneg _).trans ((mem_epsilonCone_iff g ε μ).mp hcone)
  have hT_eq : (safeFilteredInput g μ ψ) 0 = flatThrust g μ := by
    rw [safeFilteredInput, invPsi_def, mkQuadInput_zero, flatThrust_def]
  refine ⟨⟨⟨hT_eq ▸ norm_nonneg _, hT_eq ▸ hT⟩, ?_⟩, ?_⟩
  · rcases hz_nonneg.eq_or_lt with hz0 | hzpos
    · have hnorm0 : ‖coneMatrixAMul ε μ‖ = 0 :=
        le_antisymm (((mem_epsilonCone_iff g ε μ).mp hcone).trans_eq hz0.symm) (norm_nonneg _)
      have hsq0 : (cos ε / sin ε) ^ 2 * (μ 0 ^ 2 + μ 1 ^ 2) = 0 := by
        rw [← norm_sq_coneMatrixAMul, hnorm0, zero_pow two_ne_zero]
      have hsin : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (hεpi.trans (by linarith [pi_pos]))
      have hcos : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hεpi⟩
      have hcot_ne : (cos ε / sin ε) ^ 2 ≠ 0 := pow_ne_zero 2 (div_pos hcos hsin).ne'
      have h01 : μ 0 ^ 2 + μ 1 ^ 2 = 0 := (mul_eq_zero.mp hsq0).resolve_left hcot_ne
      have hμ0 : μ 0 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (μ 1)]) (sq_nonneg _))
      have hμ1 : μ 1 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (μ 0)]) (sq_nonneg _))
      simp [safeFilteredInput, invPsi_def, hμ0, hμ1, ← hz0, hε0.le]
    · exact abs_invPsi_phi_theta_le_of_mem_epsilonCone hε0 hεpi hcone hzpos ψ
  · rcases hz_nonneg.eq_or_lt with hz0 | hzpos
    · have hnorm0 : ‖coneMatrixAMul ε μ‖ = 0 :=
        le_antisymm (((mem_epsilonCone_iff g ε μ).mp hcone).trans_eq hz0.symm) (norm_nonneg _)
      have hsq0 : (cos ε / sin ε) ^ 2 * (μ 0 ^ 2 + μ 1 ^ 2) = 0 := by
        rw [← norm_sq_coneMatrixAMul, hnorm0, zero_pow two_ne_zero]
      have hsin : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (hεpi.trans (by linarith [pi_pos]))
      have hcos : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hεpi⟩
      have hcot_ne : (cos ε / sin ε) ^ 2 ≠ 0 := pow_ne_zero 2 (div_pos hcos hsin).ne'
      have h01 : μ 0 ^ 2 + μ 1 ^ 2 = 0 := (mul_eq_zero.mp hsq0).resolve_left hcot_ne
      have hμ0 : μ 0 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (μ 1)]) (sq_nonneg _))
      have hμ1 : μ 1 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (μ 0)]) (sq_nonneg _))
      have hT0 : (safeFilteredInput g μ ψ) 0 = 0 := by
        simp [safeFilteredInput, invPsi_def, hμ0, hμ1, ← hz0]
      simp only [psiMap_def, hT0, zero_smul, zero_sub]
      ext i
      fin_cases i <;> simp [zW_def, hμ0, hμ1]; linarith
    · exact psiMap_invPsi g hzpos ψ

/-- **Repaired Proposition 3**: under Theorem 2 together with
Corollary 1's initial velocity bound `‖v(τ₀) - r'^{ref}(τ₀)‖_∞ ≤ 2 δ a₂ / a₁`, `0 < ε < π / 2`,
and reference margin conditions `\eqref{satprop_T}` and `\eqref{satprop_eul}` on `[τ₀, τ_v)`, every
feasible virtual input `μ*` of `(CBF-QP)` mapped through the repaired `invPsi` yields
`safeFilteredInput g μ* ψ ∈ V_T ∩ V_ξ` and `Ψ(safeFilteredInput g μ* ψ) = μ*` for any yaw `ψ`.
Works even on the cone apex `μ* = -g z_W` when `0 ≤ flatThrust g (r''^{ref})`. -/
theorem input_safeguard_prop {τ₀ τv g a₁ a₂ δ lam₁ lam₂ TMax ε : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hδ : 0 < δ)
    (hsum : lam₁ + lam₂ = a₁) (hprod : lam₁ * lam₂ = a₂)
    (hε0 : 0 < ε) (hεpi : ε < π / 2)
    {rRef rRef' rRef'' r v μ : ℝ → Vec3}
    (hr_c : ContinuousOn r (Set.Ico τ₀ τv)) (hv_c : ContinuousOn v (Set.Ico τ₀ τv))
    (hrR_c : ContinuousOn rRef (Set.Ico τ₀ τv)) (hrR'_c : ContinuousOn rRef' (Set.Ico τ₀ τv))
    (hr_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt r (v s) (Set.Ici s) s)
    (hv_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt v (μ s) (Set.Ici s) s)
    (hrR_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt rRef (rRef' s) (Set.Ici s) s)
    (hrR'_d : ∀ s ∈ Set.Ico τ₀ τv, HasDerivWithinAt rRef' (rRef'' s) (Set.Ici s) s)
    (hμ : ∀ s ∈ Set.Ico τ₀ τv,
      μ s ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' s (mkReducedState (r s) (v s)))
    (hinit_r : ∀ q : Fin 3, |r τ₀ q - rRef τ₀ q| ≤ δ)
    (hinit_nu : ∀ q : Fin 3, |v τ₀ q - rRef' τ₀ q + lam₁ * (r τ₀ q - rRef τ₀ q)| ≤ lam₁ * δ)
    (hinit_v : ∀ q : Fin 3, |v τ₀ q - rRef' τ₀ q| ≤ 2 * δ * a₂ / a₁)
    (hT_ref : ∀ t ∈ Set.Ico τ₀ τv,
      flatThrust g (rRef'' t) ≤ TMax - 4 * Real.sqrt 3 * δ * a₂)
    (heul_ref : ∀ t ∈ Set.Ico τ₀ τv,
      ‖coneMatrixAMul ε (rRef'' t)‖ ≤
        rRef'' t 2 + g - 4 * δ * a₂ * (1 + |cos ε / sin ε| * Real.sqrt 2)) :
    ∀ t ∈ Set.Ico τ₀ τv, ∀ μStar ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t
      (mkReducedState (r t) (v t)), ∀ ψ : ℝ,
      safeFilteredInput g μStar ψ ∈ safeReducedInputSet TMax ε ∧
        psiMap g (safeFilteredInput g μStar ψ) = μStar := by
  intro t ht μStar hμStar ψ
  have hinf := cbf_qp_feas_set_bound_cor ha₁ ha₂ hδ hsum hprod
    hr_c hv_c hrR_c hrR'_c hr_d hv_d hrR_d hrR'_d hμ hinit_r hinit_nu hinit_v t ht μStar hμStar
  have hnorm3 : ‖μStar - rRef'' t‖ ≤ 4 * Real.sqrt 3 * δ * a₂ := by
    rw [PiLp.norm_eq_of_L2]
    have hsum_sq : ∑ q : Fin 3, ‖(μStar - rRef'' t) q‖ ^ 2 ≤ 3 * (4 * δ * a₂) ^ 2 := by
      have hterm : ∀ q : Fin 3, ‖(μStar - rRef'' t) q‖ ^ 2 ≤ (4 * δ * a₂) ^ 2 := fun q ↦ by
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hinf q) 2
      calc
        ∑ q : Fin 3, ‖(μStar - rRef'' t) q‖ ^ 2 ≤ ∑ _ : Fin 3, (4 * δ * a₂) ^ 2 :=
            Finset.sum_le_sum fun q _ ↦ hterm q
        _ = 3 * (4 * δ * a₂) ^ 2 := by simp
    calc
      Real.sqrt (∑ q : Fin 3, ‖(μStar - rRef'' t) q‖ ^ 2)
          ≤ Real.sqrt (3 * (4 * δ * a₂) ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt 3 * (4 * δ * a₂) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      _ = 4 * Real.sqrt 3 * δ * a₂ := by ring
  have hT_star : flatThrust g μStar ≤ TMax := by
    have htri : flatThrust g μStar - flatThrust g (rRef'' t) ≤ ‖μStar - rRef'' t‖ := by
      rw [flatThrust_apply, flatThrust_apply, flatThrustVec_def, flatThrustVec_def]
      simpa only [add_sub_add_right_eq_sub] using norm_sub_norm_le (μStar + g • zW)
        (rRef'' t + g • zW)
    linarith [hT_ref t ht]
  have hcone_star : μStar ∈ epsilonCone g ε := by
    rw [mem_epsilonCone_iff]
    have hdiff2 : ‖coneMatrixAMul ε μStar - coneMatrixAMul ε (rRef'' t)‖ ≤
        |cos ε / sin ε| * 4 * Real.sqrt 2 * δ * a₂ := by
      have hsq2 : ‖coneMatrixAMul ε μStar - coneMatrixAMul ε (rRef'' t)‖ ^ 2 ≤
          (|cos ε / sin ε| * 4 * Real.sqrt 2 * δ * a₂) ^ 2 := by
        have hlin : coneMatrixAMul ε μStar - coneMatrixAMul ε (rRef'' t) =
            coneMatrixAMul ε (μStar - rRef'' t) := by
          ext i
          fin_cases i <;>
            simp [coneMatrixAMul_apply, PiLp.sub_apply, vec3_def] <;> ring
        rw [hlin, norm_sq_coneMatrixAMul, PiLp.sub_apply, PiLp.sub_apply]
        have h0 : (μStar 0 - rRef'' t 0) ^ 2 ≤ (4 * δ * a₂) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hinf 0) 2
        have h1 : (μStar 1 - rRef'' t 1) ^ 2 ≤ (4 * δ * a₂) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hinf 1) 2
        have hcot_sq : (cos ε / sin ε) ^ 2 = |cos ε / sin ε| ^ 2 := (sq_abs _).symm
        calc
          (cos ε / sin ε) ^ 2 * ((μStar 0 - rRef'' t 0) ^ 2 + (μStar 1 - rRef'' t 1) ^ 2)
              ≤ (cos ε / sin ε) ^ 2 * ((4 * δ * a₂) ^ 2 + (4 * δ * a₂) ^ 2) := by
                gcongr
          _ = |cos ε / sin ε| ^ 2 * (16 * 2 * (δ * a₂) ^ 2) := by rw [hcot_sq]; ring
          _ = (|cos ε / sin ε| * 4 * Real.sqrt 2 * δ * a₂) ^ 2 := by
                have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
                calc
                  |cos ε / sin ε| ^ 2 * (16 * 2 * (δ * a₂) ^ 2)
                      = |cos ε / sin ε| ^ 2 * (16 * Real.sqrt 2 ^ 2 * (δ * a₂) ^ 2) := by rw [h2]
                  _ = (|cos ε / sin ε| * 4 * Real.sqrt 2 * δ * a₂) ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq2
    have htri : ‖coneMatrixAMul ε μStar‖ - ‖coneMatrixAMul ε (rRef'' t)‖ ≤
        ‖coneMatrixAMul ε μStar - coneMatrixAMul ε (rRef'' t)‖ := norm_sub_norm_le _ _
    have hz3 : rRef'' t 2 ≤ μStar 2 + 4 * δ * a₂ := by
      linarith [(abs_le.mp (hinf 2)).1]
    linarith [heul_ref t ht]
  exact safeFilteredInput_of_mem_cone hε0 hεpi hcone_star hT_star ψ

/-! ### 3. Remark 12 (`CBF-SOCP`): Convexity and Possible Infeasibility -/

/-- Feasible virtual input set of the `CBF-SOCP` variant in Remark 12,
intersecting the 6 linear CBF constraints with the thrust ball and attitude cone. -/
def cbfSocpFeasibleSet (g a₁ a₂ δ TMax ε : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) : Set Vec3 :=
  cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z ∩
    {μ | ‖μ + g • zW‖ ≤ TMax} ∩ epsilonCone g ε

theorem convex_cbfSocpFeasibleSet (g a₁ a₂ δ TMax ε : ℝ) (rRef rRef' rRef'' : ℝ → Vec3)
    (t : ℝ) (z : Fin 6 → ℝ) :
    Convex ℝ (cbfSocpFeasibleSet g a₁ a₂ δ TMax ε rRef rRef' rRef'' t z) := by
  have h1 : Convex ℝ (cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z) := by
    intro x hx y hy u v hu hv huv
    rw [mem_cbfFeasibleSet_iff] at hx hy ⊢
    intro q
    obtain ⟨hx1, hx2⟩ := hx q
    obtain ⟨hy1, hy2⟩ := hy q
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlo_eq : u * cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q +
        v * cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q = cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q := by
      linear_combination cbfLow a₁ a₂ δ rRef rRef' rRef'' t z q * huv
    have hhi_eq : u * cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z q +
        v * cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z q =
        cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z q := by
      linear_combination cbfHigh a₁ a₂ δ rRef rRef' rRef'' t z q * huv
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hx1 hu, mul_le_mul_of_nonneg_left hy1 hv],
      by linarith [mul_le_mul_of_nonneg_left hx2 hu, mul_le_mul_of_nonneg_left hy2 hv]⟩
  have h2 : Convex ℝ {μ : Vec3 | ‖μ + g • zW‖ ≤ TMax} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hcomb : u • x + v • y + g • zW = u • (x + g • zW) + v • (y + g • zW) := by
      have hg : u • (g • zW) + v • (g • zW) = g • zW := by rw [← add_smul, huv, one_smul]
      calc
        u • x + v • y + g • zW = u • x + v • y + (u • (g • zW) + v • (g • zW)) := by rw [hg]
        _ = u • (x + g • zW) + v • (y + g • zW) := by rw [smul_add, smul_add]; abel
    rw [hcomb]
    calc
      ‖u • (x + g • zW) + v • (y + g • zW)‖
          ≤ ‖u • (x + g • zW)‖ + ‖v • (y + g • zW)‖ := norm_add_le _ _
      _ = u * ‖x + g • zW‖ + v * ‖y + g • zW‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      _ ≤ u * TMax + v * TMax := by gcongr
      _ = TMax := by linear_combination TMax * huv
  exact (h1.inter h2).inter (convex_epsilonCone g ε)

/-- **Remark 12 witness**: unlike `(CBF-QP)` (which is always feasible by
Theorem 2), adding the SOC thrust/attitude constraints can render `CBF-SOCP` infeasible on states
`z` where `(CBF-QP)` itself remains feasible. -/
theorem cbfSocpFeasibleSet_empty_witness :
    let g : ℝ := 9.81
    let a₁ : ℝ := 6
    let a₂ : ℝ := 8
    let δ : ℝ := 0.1
    let TMax : ℝ := 20
    let ε : ℝ := π / 3
    let rRef : ℝ → Vec3 := fun _ ↦ 0
    let z : Fin 6 → ℝ := mkReducedState 0 (vec3 0 0 (-5))
    (cbfFeasibleSet a₁ a₂ δ rRef rRef rRef 0 z).Nonempty ∧
      cbfSocpFeasibleSet g a₁ a₂ δ TMax ε rRef rRef rRef 0 z = ∅ := by
  intro g a₁ a₂ δ TMax ε rRef z
  refine ⟨⟨cbfQpSol a₁ a₂ δ (by norm_num) (by norm_num) rRef rRef rRef (fun _ _ ↦ 0) 0 z,
    cbfQpSol_mem (by norm_num) (by norm_num) rRef rRef rRef (fun _ _ ↦ 0) 0 z⟩, ?_⟩
  ext μ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ⟨⟨hqp, hT⟩, _⟩
  rw [mem_cbfFeasibleSet_iff] at hqp
  have h2 := (hqp 2).1
  simp only [cbfLow_def, rRef, z, reducedPos_mkReducedState, reducedVel_mkReducedState,
    vec3_apply_two, PiLp.zero_apply] at h2
  have hnorm_ge : ‖μ + g • zW‖ ≥ μ 2 + g := by
    have hcomp : |μ 2 + g| ≤ ‖μ + g • zW‖ := by
      simpa [Real.norm_eq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zW_two] using
        PiLp.norm_apply_le (p := 2) (μ + g • zW) 2
    exact (le_abs_self _).trans hcomp
  dsimp [a₁, a₂, δ, g, TMax] at h2 hT hnorm_ge
  linarith

end Papers.arxiv_2111_00951

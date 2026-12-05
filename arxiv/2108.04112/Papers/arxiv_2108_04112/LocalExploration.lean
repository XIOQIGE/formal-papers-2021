module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.AttemptClosure

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Component Hitting-Time Dichotomy (Proposition 4.3)

This module formalizes the Phase 1 / Phase 2 local exploration hitting-time dichotomy
(repaired Proposition 4.3, ``) of Section 4.1
(``, L869–946) of Ivan Kryven and Rik Versendaal, *Giant component
in the configuration model under geometric constraints* (`arXiv:2108.04112`), under standard Lean
axioms:

1. `exists_phase1_phase2_dichotomy`: arbitrary-initial-state Phase 1 queue-growth and Phase 2
   component-size (`M_target = max 1 ⌈m^{2/3}⌉`) fiber dichotomy with polynomial `m^{-K}` tail.
2. `exists_component_bound_hitting_time`: repaired Proposition 4.3 component-size gap dichotomy
   showing `P(β log m(n) < |C_{v₀}| < m(n)^{2/3}) ≤ 2 * m(n)^{-K_exp}`.

## Main declarations

- `Papers.arxiv_2108_04112.exists_phase1_phase2_dichotomy`
- `Papers.arxiv_2108_04112.exists_component_bound_hitting_time`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4.1 ``, L869–946):
- Repaired Proposition 4.3 (``, L871–946):
  `exists_phase1_phase2_dichotomy`, `exists_component_bound_hitting_time`.

## Formalization Notes

- Proposition 4.3 (``) is false as literally stated for the
  unbounded hitting time `T = inf {n | ‖A_n‖ = 0}` on finite graphs (see
  `exists_prop_component_bound_hitting_time_counterexample` in `Exploration.lean`); repaired by
  replacing `T < ∞` with termination before reaching size `m(n)^{2/3}`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### Phase 1 / Phase 2 Exploration Dichotomy and Repaired Proposition 4.3 -/

section Phase12Dichotomy
/-- Phase-1 & Phase-2 fiber dichotomy starting from an arbitrary `StubState st₀` with enough
per-compartment `V_seen` headroom `T₁ + N₂`. -/
theorem exists_phase1_phase2_dichotomy {d : ℕ} {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ}
    {θ δ_exp ε_A ε_coll q_root s_step ρ_step : ℝ} {B_max : ℕ}
    (hεc : ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hq : q_root ∈ Set.Ioo (0 : ℝ) 1) (hs : s_step ∈ Set.Ioo q_root 1)
    (hρ : ρ_step ∈ Set.Ioo (0 : ℝ) 1)
    (hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    (hprop41 : ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 ≤ k n ∧ 1 ≤ m n ∧
      (∀ c S, S ⊆ compartmentFinset d (k n) (m n) c → (#S : ℝ) ≤ δ_exp * (m n : ℝ) →
        ∑ x ∈ S, (deg n x : ℝ) ≤ ε_A * (m n : ℝ)) ∧
      ∀ (i : CompartmentIdx d (k n)) (A : Finset (SimpleGraph.HalfEdge (deg n)))
        (f : SimpleGraph.HalfEdge (deg n) → SimpleGraph.HalfEdge (deg n))
        (V_seen : Finset (CompartmentVertex d (k n) (m n))) (h' : SimpleGraph.HalfEdge (deg n)),
        (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m n : ℝ)) →
        (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ)) →
        h' ∈ unexposedComp A i →
        (compartmentModelMeasure (deg n)).real
            ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∩
              {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
          ε_coll * (compartmentModelMeasure (deg n)).real
            {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∧
        ∀ t_base ∈ ({q_root, s_step} : Set ℝ),
          ∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ},
            t_base ^ stepDelta (deg n) σ A V_seen B_max h' ∂(compartmentModelMeasure (deg n)) ≤
            (if t_base = q_root then 1 else ρ_step) * (compartmentModelMeasure (deg n)).real
              {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ})
    (K_exp : ℝ) (hK : 0 < K_exp) :
    ∃ c_q > 0, ∃ β_step > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      let q_thresh := max 1 (Nat.ceil (c_q * Real.log (m n : ℝ)))
      let T₁ := max 1 (Nat.ceil (β_step * Real.log (m n : ℝ)))
      let M_target := max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3)))
      let N₂ := 3 * M_target
      let stop0 := fun s : StubState (deg n) ↦ decide (s.totalQueue = 0)
      ∀ (st₀ : StubState (deg n)), StubInv st₀ →
        (∀ c, (#(st₀.V_seen.filter (·.1 = c)) : ℝ) + (T₁ + N₂ : ℝ) ≤ δ_exp * (m n : ℝ)) →
        let μ := compartmentModelMeasure (deg n)
        let E₀ := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ}
        let st₁ := fun σ ↦ runSteps T₁ stop0 σ st₀
        let st₂ := fun σ ↦ runSteps N₂ stop0 σ (st₁ σ)
        μ.real (E₀ ∩ {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) ≤
          (m n : ℝ) ^ (-K_exp) * μ.real E₀ ∧
        μ.real (E₀ ∩ {σ | q_thresh ≤ (st₁ σ).totalQueue ∧
            ((st₂ σ).totalQueue = 0 ∨ #(st₂ σ).V_cur < M_target)}) ≤
          2 * (m n : ℝ) ^ (-K_exp) * μ.real E₀ := by
  have hlogq_neg : Real.log q_root < 0 := Real.log_neg hq.1 hq.2
  have hs0 : 0 < s_step := hq.1.trans hs.1
  have hs1 : s_step ≤ 1 := hs.2.le
  have hlogs_neg : Real.log s_step < 0 := Real.log_neg hs0 hs.2
  have hlogρ_neg : Real.log ρ_step < 0 := Real.log_neg hρ.1 hρ.2
  let c_q : ℝ := (K_exp + 1) / (-Real.log q_root)
  let β_step : ℝ := (K_exp + 2 + c_q * (-Real.log s_step)) / (-Real.log ρ_step)
  have hc_q : 0 < c_q := div_pos (by linarith) (neg_pos.mpr hlogq_neg)
  have hβ : 0 < β_step := div_pos (by linarith [mul_pos hc_q (neg_pos.mpr hlogs_neg)])
    (neg_pos.mpr hlogρ_neg)
  obtain ⟨N₀, hprop⟩ := hprop41
  have hm_thr : ∀ᶠ n : ℕ in atTop, max 2 (1 / s_step) ≤ (m n : ℝ) :=
    hm_top.eventually_ge_atTop (max 2 (1 / s_step))
  have hm_pow_2 : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ^ (max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3)))) ≤ (m n : ℝ) ^ (-K_exp) := by
    have h0 : Tendsto (fun x : ℝ ↦ (x ^ (2 / 3 : ℝ) * Real.log (1 / 2) + K_exp * Real.log x))
        atTop atBot := by
      have hr : Tendsto (fun x : ℝ ↦ x ^ (2 / 3 : ℝ) * (Real.log (1 / 2) +
          K_exp * (Real.log x / x ^ (2 / 3 : ℝ)))) atTop atBot := by
        have hlogp : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
          have hb := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
            (tendsto_rpow_atTop (by positivity : 0 < (2 / 3 : ℝ)))
          simp only [pow_one, one_mul, add_zero] at hb
          have hlin : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (2 / 3 : ℝ)) atTop (𝓝 (3 / 2 * 0)) :=
            (hb.const_mul (3 / 2 : ℝ)).congr' (by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
              dsimp only [Function.comp_apply]
              rw [Real.log_rpow hx (2 / 3)]
              ring)
          simpa using hlin
        refine Tendsto.atTop_mul_neg
          (show Real.log (1 / 2) < 0 from Real.log_neg (by norm_num) (by norm_num))
          (tendsto_rpow_atTop (by positivity)) ?_
        simpa using (tendsto_const_nhds (x := Real.log (1 / 2))).add (hlogp.const_mul K_exp)
      refine hr.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hxp : 0 < x ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
      field_simp [hxp.ne']
    filter_upwards [hm_top.eventually_ge_atTop 2, (h0.comp hm_top).eventually_le_atBot 0]
      with n hm2 hneg
    have hm_pos : 0 < (m n : ℝ) := by linarith
    have hceil : (m n : ℝ) ^ ((2 : ℝ) / 3) ≤
        ((max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3))) : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Real.rpow_def_of_pos hm_pos (-K_exp)]
    refine Real.exp_le_exp.mpr ?_
    have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hm1 := mul_le_mul_of_nonpos_left hceil hlog_neg.le
    dsimp only [Function.comp_apply] at hneg
    linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hm_thr.and (hm_pow_2.and
    (hm_top.eventually_ge_atTop 2)))
  refine ⟨c_q, hc_q, β_step, hβ, max N₀ N₁, fun n hn ↦ ?_⟩
  obtain ⟨hm_thr_n, hm_p2_n, hm2⟩ := hN₁ n (le_trans (le_max_right _ _) hn)
  obtain ⟨_, _, hdeg_sub, hloc⟩ := hprop n (le_trans (le_max_left _ _) hn)
  have hm_pos : 0 < (m n : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by linarith)
  have hs_inv_le_m : s_step⁻¹ ≤ (m n : ℝ) :=
    ((le_max_right 2 (1 / s_step)).trans hm_thr_n).trans' (by simp [one_div])
  intro q_thresh T₁ M_target N₂ stop0 st₀ hinv₀ hV_cap μ E₀ st₁ st₂
  have hstep_run (R : ℕ) (st_init : StubState (deg n))
      (hinv_i : StubInv st_init) (hV_i : ∀ c, (#(st_init.V_seen.filter (·.1 = c)) : ℝ) + (R : ℝ) ≤
        δ_exp * (m n : ℝ)) :
      let step := fun σ s ↦ if stop0 s then s else stubStep σ s
      let W_s := fun s : StubState (deg n) ↦
        if s.totalQueue = 0 then (0 : ℝ) else s_step ^ (s.totalQueue : ℤ)
      let W_q := fun s : StubState (deg n) ↦ q_root ^ (s.totalQueue : ℤ)
      let W_v := fun s : StubState (deg n) ↦
        if s.totalQueue = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (#s.V_cur)
      let E_i := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_init.A st_init.f σ}
      (∫ σ in E_i, W_s (runSteps R stop0 σ st_init) ∂μ ≤ ρ_step ^ R * W_s st_init * μ.real E_i) ∧
      (∫ σ in E_i, W_q (runSteps R stop0 σ st_init) ∂μ ≤ W_q st_init * μ.real E_i) ∧
      (∫ σ in E_i, W_v (runSteps R stop0 σ st_init) ∂μ ≤
        (9 / 16 : ℝ) ^ R * W_v st_init * μ.real E_i) := by
    intro step W_s W_q W_v E_i
    let P_inv (j : ℕ) (st : StubState (deg n)) : Prop :=
      StubInv st ∧ st_init.V_seen ⊆ st.V_seen ∧ #(st.V_seen \ st_init.V_seen) ≤ j
    have hP0 : P_inv 0 st_init := ⟨hinv_i, Finset.Subset.rfl, by simp⟩
    have hP_step : ∀ j < R, ∀ σ st, P_inv j st → IsMacroBalancedMatching (deg n) θ σ →
        AgreesOn st.A st.f σ → P_inv (j + 1) (step σ st) := fun j _ σ st ⟨hi, hs, hc⟩ hb ha ↦ by
      have hσ_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hb).1).1).1
      dsimp only [step]; split_ifs
      · exact ⟨hi, hs, hc.trans (Nat.le_succ _)⟩
      · have hsr : st.V_seen ⊆ (stubStep σ st).V_seen := by
          rw [stubStep_def]
          simpa [show st.rolloverGen.V_seen = st.V_seen by
            rw [StubState.rolloverGen_def]; split_ifs <;> rfl] using
            V_seen_subset_popQCurStep σ st.rolloverGen
        have hcr : #((stubStep σ st).V_seen \ st.V_seen) ≤ 1 := by
          rw [stubStep_def]
          simpa [show st.rolloverGen.V_seen = st.V_seen by
            rw [StubState.rolloverGen_def]; split_ifs <;> rfl] using
            card_V_seen_sdiff_popQCurStep_le σ st.rolloverGen
        have htri : #((stubStep σ st).V_seen \ st_init.V_seen) ≤
            #((stubStep σ st).V_seen \ st.V_seen) + #(st.V_seen \ st_init.V_seen) :=
          (Finset.card_le_card fun x hx ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
            by_cases hxm : x ∈ st.V_seen
            · exact .inr ⟨hxm, hx.2⟩
            · exact .inl ⟨hx.1, hxm⟩).trans (Finset.card_union_le _ _)
        exact ⟨hi.stubStep hσ_inv ha, hs.trans hsr, by omega⟩
    have hA_step : ∀ j < R, ∀ σ st, P_inv j st → IsMacroBalancedMatching (deg n) θ σ →
        AgreesOn st.A st.f σ → st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
        AgreesOn (step σ st).A (step σ st).f σ ∧
        (∀ σ', IsMacroBalancedMatching (deg n) θ σ' →
          AgreesOn (step σ st).A (step σ st).f σ' → step σ' st = step σ st) :=
      fun _ _ σ st ⟨hi, _, _⟩ hb ha ↦ stubStep_agrees_bundle stop0
        ((isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
          (isMacroBalancedMatching_iff.mp hb).1).1).1) hi ha
    have hV_cap_j : ∀ j < R, ∀ st, P_inv j st →
        ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ) :=
      fun j hj st ⟨_, hs, hc⟩ c ↦ by
      have hsub : st.V_seen.filter (·.1 = c) ⊆
          st_init.V_seen.filter (·.1 = c) ∪ (st.V_seen \ st_init.V_seen) := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
      have hle_nat : #(st.V_seen.filter (·.1 = c)) ≤ #(st_init.V_seen.filter (·.1 = c)) + R :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      exact ((Nat.cast_le (α := ℝ)).mpr hle_nat).trans (by push_cast; exact hV_i c)
    have hint3 : ∀ j < R, ∀ st, P_inv j st →
        (∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st.A st.f σ},
          W_s (step σ st) ∂μ ≤ ρ_step * W_s st * μ.real
            {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st.A st.f σ}) ∧
        (∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st.A st.f σ},
          W_q (step σ st) ∂μ ≤ 1 * W_q st * μ.real
            {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st.A st.f σ}) ∧
        (∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st.A st.f σ},
          W_v (step σ st) ∂μ ≤ (9 / 16 : ℝ) * W_v st * μ.real
            {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st.A st.f σ}) :=
      fun j hj st hP ↦ phase_step_integrals hq hs hεc hdeg_sub hloc hP.1 (hV_cap_j j hj st hP)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [E_i, step]
      simpa [runSteps_def] using balSet_supermartingale_steps hρ.1.le R step
        (fun _ s ↦ W_s s) P_inv hP_step hA_step (fun j hj st hP _ ↦ (hint3 j hj st hP).1)
        R 0 (zero_add R).le st_init hP0
    · dsimp only [E_i, step]
      simpa [runSteps_def, one_pow, one_mul] using balSet_supermartingale_steps zero_le_one R step
        (fun _ s ↦ W_q s) P_inv hP_step hA_step (fun j hj st hP _ ↦ (hint3 j hj st hP).2.1)
        R 0 (zero_add R).le st_init hP0
    · dsimp only [E_i, step]
      simpa [runSteps_def] using balSet_supermartingale_steps (by norm_num) R step
        (fun _ s ↦ W_v s) P_inv hP_step hA_step (fun j hj st hP _ ↦ (hint3 j hj st hP).2.2)
        R 0 (zero_add R).le st_init hP0
  have h1 := hstep_run T₁ st₀ hinv₀ (fun c ↦ by have := hV_cap c; linarith)
  have hbound1 : μ.real (E₀ ∩ {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) ≤
      (m n : ℝ) ^ (-K_exp) * μ.real E₀ := by
    let th := s_step ^ (q_thresh : ℤ)
    have hth : 0 < th := zpow_pos hs0 _
    have hmark := integral_balSet_le_of_nonneg_weight (deg := deg n) (E := E₀)
      {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh} hth
      (W := fun σ ↦ if (st₁ σ).totalQueue = 0 then (0 : ℝ) else s_step ^ ((st₁ σ).totalQueue : ℤ))
      (fun σ _ ↦ by split_ifs <;> [norm_num; exact zpow_nonneg hs0.le _])
      fun σ hσ ↦ by
        obtain ⟨hpos, hlt⟩ := hσ.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
        dsimp only [th]
        rw [← Real.rpow_intCast, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (Int.cast_le.mpr (Int.ofNat_le.mpr hlt.le))
    refine hmark.trans ((div_le_div_of_nonneg_right h1.1 hth.le).trans ?_)
    have hWs0_le : (if st₀.totalQueue = 0 then (0 : ℝ) else s_step ^ (st₀.totalQueue : ℤ)) ≤ 1 := by
      split_ifs
      · norm_num
      · rw [zpow_natCast]; exact pow_le_one₀ hs0.le hs1
    have hq_upper : (q_thresh : ℝ) ≤ c_q * Real.log (m n : ℝ) + 1 := by
      dsimp [q_thresh]; push_cast
      exact max_le (by linarith [mul_pos hc_q hlogm_pos]) (Nat.ceil_lt_add_one (by positivity)).le
    have hT₁_lower : β_step * Real.log (m n : ℝ) ≤ (T₁ : ℝ) := by
      dsimp [T₁]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hpow_le : ρ_step ^ T₁ / th ≤ (m n : ℝ) ^ (-K_exp) := by
      rw [div_eq_mul_inv]
      have hth_eq : th⁻¹ = Real.exp ((q_thresh : ℝ) * (-Real.log s_step)) := by
        dsimp [th]; rw [zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hs0, ← Real.exp_neg]
        congr 1; ring
      rw [hth_eq, ← Real.rpow_natCast ρ_step T₁, Real.rpow_def_of_pos hρ.1, ← Real.exp_add,
        Real.rpow_def_of_pos hm_pos (-K_exp)]
      refine Real.exp_le_exp.mpr ?_
      have hs_inv_log : -Real.log s_step ≤ Real.log (m n : ℝ) := by
        rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hs0) hs_inv_le_m
      have h1' : (T₁ : ℝ) * Real.log ρ_step ≤ -(K_exp + 2 + c_q * (-Real.log s_step)) *
          Real.log (m n : ℝ) := by
        calc (T₁ : ℝ) * Real.log ρ_step
            ≤ (β_step * Real.log (m n : ℝ)) * Real.log ρ_step :=
              mul_le_mul_of_nonpos_right hT₁_lower hlogρ_neg.le
          _ = -(K_exp + 2 + c_q * (-Real.log s_step)) * Real.log (m n : ℝ) := by
              dsimp [β_step]; field_simp [hlogρ_neg.ne]
      have h2' : (q_thresh : ℝ) * (-Real.log s_step) ≤
          (c_q * (-Real.log s_step) + 1) * Real.log (m n : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hq_upper (neg_pos.mpr hlogs_neg).le
        linarith [hs_inv_log]
      nlinarith only [h1', h2', hlogm_pos]
    calc (ρ_step ^ T₁ * (if st₀.totalQueue = 0 then (0 : ℝ) else s_step ^ (st₀.totalQueue : ℤ)) *
            μ.real E₀) / th
        ≤ (ρ_step ^ T₁ * 1 * μ.real E₀) / th :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hWs0_le (pow_nonneg hρ.1.le _)) measureReal_nonneg) hth.le
      _ = (ρ_step ^ T₁ / th) * μ.real E₀ := by ring
      _ ≤ (m n : ℝ) ^ (-K_exp) * μ.real E₀ := mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg
  have hbound2 : μ.real (E₀ ∩ {σ | q_thresh ≤ (st₁ σ).totalQueue ∧
      ((st₂ σ).totalQueue = 0 ∨ #(st₂ σ).V_cur < M_target)}) ≤
      2 * (m n : ℝ) ^ (-K_exp) * μ.real E₀ := by
    let S₂ : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
      {σ | q_thresh ≤ (st₁ σ).totalQueue ∧ ((st₂ σ).totalQueue = 0 ∨ #(st₂ σ).V_cur < M_target)}
    obtain ⟨I, hI, hsum_all, hsum_S⟩ := balSet_fiber_measureReal_eq_sum (deg := deg n) (θ := θ)
      st₁
      (fun σ _ ha ↦ (runSteps_bounds T₁ stop0 σ st₀).1)
      (fun σ hb ha ↦ agreesOn_runSteps_of_agreesOn ((isAllowedPartialMatching_iff.mp
        (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
        T₁ stop0 hinv₀ ha)
      (fun σ hb ha ↦ (StubInv.runSteps ((isAllowedPartialMatching_iff.mp
        (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
        T₁ stop0 hinv₀ ha).2)
      (fun σ hb ha σ' hb' ha' ↦ runSteps_congr_of_agreesOn T₁ stop0
        ((StubInv.runSteps ((isAllowedPartialMatching_iff.mp
          (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
          T₁ stop0 hinv₀ ha).2) ha')
      S₂
    have hq_pow : q_root ^ (q_thresh : ℤ) ≤ (m n : ℝ) ^ (-K_exp) := by
      have hq_lower : c_q * Real.log (m n : ℝ) ≤ (q_thresh : ℝ) := by
        dsimp [q_thresh]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      rw [zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hq.1,
        Real.rpow_def_of_pos hm_pos (-K_exp)]
      refine Real.exp_le_exp.mpr ?_
      have hqt : (q_thresh : ℝ) * Real.log q_root ≤ -(K_exp + 1) * Real.log (m n : ℝ) :=
        (mul_le_mul_of_nonpos_right hq_lower hlogq_neg.le).trans_eq (by
          dsimp [c_q]; field_simp [hlogq_neg.ne])
      linarith only [hqt, hlogm_pos]
    have h916_pow : (9 / 16 : ℝ) ^ N₂ / ((1 / 2 : ℝ) ^ M_target) ≤ (m n : ℝ) ^ (-K_exp) := by
      have hratio : (9 / 16 : ℝ) ^ N₂ / ((1 / 2 : ℝ) ^ M_target) ≤ (1 / 2 : ℝ) ^ M_target := by
        dsimp [N₂]
        rw [pow_mul, div_eq_mul_inv, show ((1 / 2 : ℝ) ^ M_target)⁻¹ = (2 : ℝ) ^ M_target by
          rw [← inv_pow]; norm_num, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) M_target
      exact hratio.trans hm_p2_n
    have hfiber : ∀ st' ∈ I,
        μ.real ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st'.A st'.f σ} ∩ S₂) ≤
          2 * (m n : ℝ) ^ (-K_exp) *
            μ.real {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st'.A st'.f σ} := by
      intro st' hst'
      obtain ⟨⟨σ₀, hσ₀_bal, hσ₀_agr, rfl⟩, -, -, -, hdet'⟩ := hI st' hst'
      let st' := st₁ σ₀
      let E' := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st'.A st'.f σ}
      have hσ₀_inv : Function.Involutive σ₀ := (isAllowedPartialMatching_iff.mp
        (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hσ₀_bal).1).1).1
      have hinv' : StubInv st' := (StubInv.runSteps hσ₀_inv T₁ stop0 hinv₀ hσ₀_agr).1
      by_cases hq_ge : q_thresh ≤ st'.totalQueue
      · have hV' : ∀ c, (#(st'.V_seen.filter (·.1 = c)) : ℝ) + (N₂ : ℝ) ≤ δ_exp * (m n : ℝ) := by
          intro c
          have hsub : st'.V_seen.filter (·.1 = c) ⊆
              st₀.V_seen.filter (·.1 = c) ∪ (st'.V_seen \ st₀.V_seen) := fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
          have hcard : #(st'.V_seen.filter (·.1 = c)) ≤ #(st₀.V_seen.filter (·.1 = c)) + T₁ :=
            (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left (runSteps_bounds T₁ stop0 σ₀ st₀).2.2.2.2.1 _))
          have hcast : (#(st'.V_seen.filter (·.1 = c)) : ℝ) ≤
              #(st₀.V_seen.filter (·.1 = c)) + (T₁ : ℝ) := by exact_mod_cast hcard
          linarith [hV_cap c]
        have h2 := hstep_run N₂ st' hinv' hV'
        have hst2_eq : ∀ σ ∈ E', st₂ σ = runSteps N₂ stop0 σ st' := fun σ hσ ↦ by
          dsimp [st₂]; rw [hdet' σ hσ.1 hσ.2]
        have hsub_union : E' ∩ S₂ ⊆
            (E' ∩ {σ | (runSteps N₂ stop0 σ st').totalQueue = 0}) ∪
              (E' ∩ {σ | 0 < (runSteps N₂ stop0 σ st').totalQueue ∧
                #(runSteps N₂ stop0 σ st').V_cur < M_target}) := fun σ ⟨hσE, hσS⟩ ↦ by
          have heq := hst2_eq σ hσE
          rcases hσS.2 with h0 | hlt
          · exact .inl ⟨hσE, Set.mem_ofPred_eq.mpr (by rw [← heq]; exact h0)⟩
          · by_cases h0 : (runSteps N₂ stop0 σ st').totalQueue = 0
            · exact .inl ⟨hσE, Set.mem_ofPred_eq.mpr h0⟩
            · exact .inr ⟨hσE, Set.mem_ofPred_eq.mpr ⟨Nat.pos_of_ne_zero h0, by
                rw [← heq]; exact hlt⟩⟩
        have hpart_q : μ.real (E' ∩ {σ | (runSteps N₂ stop0 σ st').totalQueue = 0}) ≤
            (m n : ℝ) ^ (-K_exp) * μ.real E' := by
          have hmark := integral_balSet_le_of_nonneg_weight (deg := deg n) (E := E')
            {σ | (runSteps N₂ stop0 σ st').totalQueue = 0} (by norm_num : (0 : ℝ) < 1)
            (W := fun σ ↦ q_root ^ ((runSteps N₂ stop0 σ st').totalQueue : ℤ))
            (fun σ _ ↦ zpow_nonneg hq.1.le _)
            (fun σ hσ ↦ by rw [Set.mem_ofPred_eq.mp hσ.2]; norm_num)
          rw [div_one] at hmark
          refine hmark.trans (h2.2.1.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg))
          have hle_q : q_root ^ (st'.totalQueue : ℤ) ≤ q_root ^ (q_thresh : ℤ) :=
            Real.rpow_intCast q_root _ ▸ Real.rpow_intCast q_root _ ▸
              Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2.le
                (Int.cast_le.mpr (Int.ofNat_le.mpr hq_ge))
          exact hle_q.trans hq_pow
        have hpart_v : μ.real (E' ∩ {σ | 0 < (runSteps N₂ stop0 σ st').totalQueue ∧
              #(runSteps N₂ stop0 σ st').V_cur < M_target}) ≤
            (m n : ℝ) ^ (-K_exp) * μ.real E' := by
          let thv := (1 / 2 : ℝ) ^ M_target
          have hthv : 0 < thv := by positivity
          have hmark := integral_balSet_le_of_nonneg_weight (deg := deg n) (E := E')
            {σ | 0 < (runSteps N₂ stop0 σ st').totalQueue ∧
              #(runSteps N₂ stop0 σ st').V_cur < M_target} hthv
            (W := fun σ ↦ if (runSteps N₂ stop0 σ st').totalQueue = 0 then (0 : ℝ) else
              (1 / 2 : ℝ) ^ #(runSteps N₂ stop0 σ st').V_cur)
            (fun σ _ ↦ by split_ifs <;> positivity)
            (fun σ hσ ↦ by
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ.2.1.ne']
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hσ.2.2.le)
          refine hmark.trans ((div_le_div_of_nonneg_right h2.2.2 hthv.le).trans ?_)
          have hWv_le1 :
              (if st'.totalQueue = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ #st'.V_cur) ≤ 1 := by
            split_ifs <;> [norm_num; exact pow_le_one₀ (by norm_num) (by norm_num)]
          calc ((9 / 16 : ℝ) ^ N₂ *
                  (if st'.totalQueue = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ #st'.V_cur) *
                  μ.real E') / thv
              ≤ ((9 / 16 : ℝ) ^ N₂ * 1 * μ.real E') / thv :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hWv_le1 (by positivity)) measureReal_nonneg) hthv.le
            _ = ((9 / 16 : ℝ) ^ N₂ / thv) * μ.real E' := by ring
            _ ≤ (m n : ℝ) ^ (-K_exp) * μ.real E' :=
                mul_le_mul_of_nonneg_right h916_pow measureReal_nonneg
        exact (measureReal_mono hsub_union (measure_ne_top _ _)).trans
          ((measureReal_union_le _ _).trans (by linarith only [hpart_q, hpart_v]))
      · have hemp :
            {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st'.A st'.f σ} ∩ S₂ = ∅ := by
          ext σ
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ⟨hσE, hσS⟩
          have h1 : st₁ σ = st' := hdet' σ hσE.1 hσE.2
          exact hq_ge (h1 ▸ hσS.1)
        rw [hemp, measureReal_empty]
        exact mul_nonneg (by positivity) measureReal_nonneg
    rw [hsum_S, hsum_all, Finset.mul_sum]
    exact Finset.sum_le_sum hfiber
  exact ⟨hbound1, hbound2⟩

/-- **Repaired Proposition 4.3 (``, component-size
gap dichotomy)**: under the assumptions of Theorem 2.2 / Proposition 4.1, for every exponent
`K_exp > 0`, there exists `β > 0` such that eventually the probability that the component of a
vertex `v₀` has size in `(β log m(n), m(n)^{2/3})` is at most `2 * m(n)^{-K_exp}`. -/
theorem exists_component_bound_hitting_time {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0))
    (K_exp : ℝ) (hK : 0 < K_exp) :
    ∃ β > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ v₀ : CompartmentVertex d (k n) (m n),
      (compartmentModelMeasure (deg n)).real
          {σ | β * Real.log (m n : ℝ) < (#(componentFinset σ v₀) : ℝ) ∧
            (#(componentFinset σ v₀) : ℝ) < (m n : ℝ) ^ ((2 : ℝ) / 3)} ≤
        2 * (m n : ℝ) ^ (-K_exp) := by
  obtain ⟨hInt1, -, -⟩ := integrable_moments_of_exp hmgf
  have hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := by
    obtain ⟨κ, hκ⟩ := hm_poly
    have hrat : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) ∧
        ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) < 2 := by
      filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hn; rw [Real.dist_eq, abs_lt] at hn; exact ⟨by linarith, by linarith⟩
    have hpol := hκ.eventually (gt_mem_nhds one_pos)
    rw [tendsto_atTop_atTop]; intro M
    obtain ⟨N, hN⟩ := (hrat.and (hpol.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop
      ((max M 1) ^ κ)))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨⟨hgt, _⟩, hdiv1, hbig⟩
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by
      by_contra hle; have h0 : (m n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
      simp [h0] at hgt; linarith
    have hlt_pow : (max M 1) ^ κ < (m n : ℝ) ^ κ :=
      hbig.trans ((div_lt_one (pow_pos hm_pos κ)).mp hdiv1)
    by_contra hltM
    exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((not_le.mp hltM).le.trans (le_max_left M 1)) κ) hlt_pow
  obtain ⟨B_max, ν_sub, _, _, _, _, _, θ, δ_exp, ε_A, ε_coll, q_root, s_step, ρ_step,
    hθ, hδ_pos, _, _, hεc, hq, hs, hρ, _, hμD_pos, N₀, hprop41⟩ :=
    exists_truncated_sizeBiased_offspring hd hconv hmgf hsuper hk_top hm_top
  obtain ⟨c_q, _, β_step, hβ, N_d, hdich⟩ := exists_phase1_phase2_dichotomy hεc hq hs hρ hm_top
    ⟨N₀, fun n hn ↦ let h := hprop41 n hn; ⟨h.1, h.2.1, h.2.2.1, fun i A f V h' hf hA hV hh' ↦
      ⟨(h.2.2.2 i A f V h' hf hA hV hh').2.2.2.1,
       (h.2.2.2 i A f V h' hf hA hV hh').2.2.2.2.1⟩⟩⟩ (K_exp + 1) (by linarith)
  obtain ⟨C_b, hCb_pos, c_b, hcb_pos, hbal_ev⟩ :=
    exists_macroBalancedMatching_prob hd hconv hInt1 hμD_pos hk_top hθ
  have hbal_small : ∀ᶠ n in atTop,
      (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ≤
        (m n : ℝ) ^ (-K_exp) := by
    obtain ⟨κ, hκ⟩ := hm_poly
    have hrat : ∀ᶠ n in atTop, ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) < 2 := by
      filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hn; rw [Real.dist_eq, abs_lt] at hn; linarith
    have hpol := hκ.eventually (gt_mem_nhds one_pos)
    let K_nat := Nat.ceil K_exp
    have hpow_exp : Tendsto (fun x : ℝ ↦ (2 * C_b) * (x ^ (κ + K_nat) * Real.exp (-c_b * x)))
        atTop (𝓝 0) := by
      have hb := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (κ + K_nat)).comp
        (Tendsto.const_mul_atTop hcb_pos tendsto_id)
      refine ((hb.const_mul ((2 * C_b) * c_b⁻¹ ^ (κ + K_nat))).congr fun x ↦ ?_).trans (by simp)
      dsimp only [Function.comp_apply, id_eq]
      calc ((2 * C_b) * c_b⁻¹ ^ (κ + K_nat)) *
          ((c_b * x) ^ (κ + K_nat) * Real.exp (-(c_b * x)))
          = (2 * C_b) * ((c_b⁻¹ * c_b) ^ (κ + K_nat) *
              (x ^ (κ + K_nat) * Real.exp (-c_b * x))) := by
            rw [mul_pow, neg_mul]; ring
        _ = _ := by rw [inv_mul_cancel₀ hcb_pos.ne', one_pow, one_mul]
    filter_upwards [hbal_ev, hrat, hpol, hm_top.eventually_ge_atTop 2, eventually_ge_atTop 1,
      (hpow_exp.comp hm_top).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hbal hrat2 hdiv1 hm2 hn1 hsmall
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := by linarith
    have hk_le : (k n : ℝ) ^ d ≤ 2 * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have h1 : (k n : ℝ) ^ d * (m n : ℝ) ≤ 2 * (n : ℝ) := ((div_lt_iff₀ hn_pos).mp hrat2).le
      nlinarith [show (0 : ℝ) ≤ (k n : ℝ) ^ d by positivity]
    have hn_le : (n : ℝ) ≤ (m n : ℝ) ^ κ := ((div_lt_one (by positivity)).mp hdiv1).le
    have hmk : (m n : ℝ) ^ K_exp ≤ (m n : ℝ) ^ (K_nat : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hm1 (Nat.le_ceil K_exp)
    have hprod_le : (m n : ℝ) ^ K_exp *
        (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ≤ 1 := by
      calc (m n : ℝ) ^ K_exp *
              (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ}
          ≤ (m n : ℝ) ^ K_nat * (C_b * (2 * (m n : ℝ) ^ κ) * Real.exp (-c_b * (m n : ℝ))) :=
            mul_le_mul hmk (hbal.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hk_le.trans (by linarith)) hCb_pos.le)
              (Real.exp_pos _).le)) measureReal_nonneg (by positivity)
        _ = (2 * C_b) * ((m n : ℝ) ^ (κ + K_nat) * Real.exp (-c_b * (m n : ℝ))) := by
            rw [pow_add]; ring
        _ ≤ 1 := hsmall.le
    rw [Real.rpow_neg (by positivity), ← one_div,
      le_div_iff₀' (Real.rpow_pos_of_pos (by positivity) _)]
    exact hprod_le
  have hlog_ge : ∀ᶠ n in atTop, max 2 (1 / β_step) ≤ Real.log (m n : ℝ) :=
    (Real.tendsto_log_atTop.comp hm_top).eventually_ge_atTop (max 2 (1 / β_step))
  have hcap_ev : ∀ᶠ n in atTop,
      (1 : ℝ) + (max 1 (Nat.ceil (β_step * Real.log (m n : ℝ))) : ℝ) +
        3 * (max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3))) : ℝ) ≤ δ_exp * (m n : ℝ) := by
    have ht_log : Tendsto (fun x : ℝ ↦ (2 + β_step * Real.log x) / x) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul β_step
      have h2 := tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id
      rw [mul_zero] at h1
      simpa [add_div] using (h2.add h1).congr' (Eventually.of_forall fun x ↦ by
        simp [pow_one]; ring)
    have ht_23 : Tendsto (fun x : ℝ ↦ (6 + 3 * x ^ ((2 : ℝ) / 3)) / x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3) |>.congr fun x ↦ by congr 1; ring
      have h2 := (tendsto_const_nhds (x := (6 : ℝ)).div_atTop tendsto_id).add (h1.const_mul 3)
      rw [zero_add, mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [id_eq]
      rw [add_div, mul_div_assoc, show x ^ ((2 : ℝ) / 3) / x = x ^ (-(1 : ℝ) / 3) by
        nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_sub hx]; congr 1; norm_num]
    filter_upwards [hm_top.eventually_ge_atTop 2, hlog_ge,
      (ht_log.comp hm_top).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ_exp / 2)),
      (ht_23.comp hm_top).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ_exp / 2))]
      with n hm2 hl2 hl_bd h23_bd
    have hm_pos : 0 < (m n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (m n : ℝ) := by linarith [le_max_left 2 (1 / β_step) |>.trans hl2]
    have hT₁_le : (max 1 (Nat.ceil (β_step * Real.log (m n : ℝ))) : ℝ) ≤
        1 + β_step * Real.log (m n : ℝ) := by
      exact max_le (by linarith [mul_pos hβ hlog_pos])
        (by linarith [Nat.ceil_lt_add_one (mul_pos hβ hlog_pos).le])
    have hM_le : 3 * (max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3))) : ℝ) ≤
        6 + 3 * (m n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : (max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3))) : ℝ) ≤
          2 + (m n : ℝ) ^ ((2 : ℝ) / 3) := by
        exact max_le (by linarith [Real.rpow_nonneg hm_pos.le ((2 : ℝ) / 3)])
          (by linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le ((2 : ℝ) / 3))])
      linarith
    have hb1 : 2 + β_step * Real.log (m n : ℝ) ≤ (δ_exp / 2) * (m n : ℝ) :=
      ((div_lt_iff₀ hm_pos).mp hl_bd).le
    have hb2 : 6 + 3 * (m n : ℝ) ^ ((2 : ℝ) / 3) ≤ (δ_exp / 2) * (m n : ℝ) :=
      ((div_lt_iff₀ hm_pos).mp h23_bd).le
    linarith
  obtain ⟨N₂_ev, hN₂_ev⟩ := Filter.eventually_atTop.mp (hm_top.eventually_ge_atTop 3 |>.and
    (hbal_small.and (hlog_ge.and hcap_ev)))
  refine ⟨β_step + 1, by linarith, max N_d N₂_ev, fun n hn v₀ ↦ ?_⟩
  obtain ⟨hm3, hbal_n, hlog_n, hcap_n⟩ := hN₂_ev n (le_trans (le_max_right _ _) hn)
  have hm_pos : 0 < (m n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (m n : ℝ) := by linarith [le_max_left 2 (1 / β_step) |>.trans hlog_n]
  have hd_n := hdich n (le_trans (le_max_left _ _) hn)
  dsimp only at hd_n
  let q_thresh := max 1 (Nat.ceil (c_q * Real.log (m n : ℝ)))
  let T₁ := max 1 (Nat.ceil (β_step * Real.log (m n : ℝ)))
  let M_target := max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3)))
  let N₂ := 3 * M_target
  let stop0 := fun s : StubState (deg n) ↦ decide (s.totalQueue = 0)
  let st₀ := StubState.init (deg n) v₀
  have hV₀_cap : ∀ c, (#(st₀.V_seen.filter (·.1 = c)) : ℝ) + (T₁ + N₂ : ℝ) ≤ δ_exp * (m n : ℝ) := by
    intro c
    have hV1 : (#(st₀.V_seen.filter (·.1 = c)) : ℝ) ≤ 1 := by
      have : st₀.V_seen.filter (·.1 = c) ⊆ {v₀} :=
        (Finset.filter_subset _ _).trans (by simp [st₀, StubState.init_def])
      exact_mod_cast (Finset.card_le_card this).trans_eq (Finset.card_singleton v₀)
    dsimp [T₁, N₂, M_target] at hcap_n ⊢
    push_cast at hcap_n ⊢; linarith
  obtain ⟨hP1, hP2⟩ := hd_n st₀ (StubInv.init (deg n) v₀) hV₀_cap
  let μ := compartmentModelMeasure (deg n)
  let st₁ := fun σ ↦ runSteps T₁ stop0 σ st₀
  let st₂ := fun σ ↦ runSteps N₂ stop0 σ (st₁ σ)
  let G : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | (β_step + 1) * Real.log (m n : ℝ) < (#(componentFinset σ v₀) : ℝ) ∧
      (#(componentFinset σ v₀) : ℝ) < (m n : ℝ) ^ ((2 : ℝ) / 3)}
  have h1T₁_le : ((1 + T₁ : ℕ) : ℝ) ≤ (β_step + 1) * Real.log (m n : ℝ) := by
    have hT₁_le : (T₁ : ℝ) ≤ 1 + β_step * Real.log (m n : ℝ) := by
      dsimp [T₁]; push_cast; exact max_le (by linarith [mul_pos hβ hlog_pos])
        (by linarith [Nat.ceil_lt_add_one (mul_pos hβ hlog_pos).le])
    have hl2 : 2 ≤ Real.log (m n : ℝ) := (le_max_left 2 _).trans hlog_n
    push_cast; linarith
  have hG_sub : G ⊆ {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ∪
      ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ} ∩
        {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) ∪
      ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ} ∩
        {σ | q_thresh ≤ (st₁ σ).totalQueue ∧
          ((st₂ σ).totalQueue = 0 ∨ #(st₂ σ).V_cur < M_target)}) := by
    intro σ hσG
    by_cases hbal : IsMacroBalancedMatching (deg n) θ σ
    · have hallow := (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hbal).1).1
      have hσ_inv := (isAllowedPartialMatching_iff.mp hallow).1
      have hagr₀ : AgreesOn st₀.A st₀.f σ := agreesOn_iff.mpr fun _ hx ↦ by
        simp [st₀, StubState.init_def] at hx
      by_cases hq1 : (st₁ σ).totalQueue = 0
      · exfalso
        have hinv1 := (StubInv.runSteps hσ_inv T₁ stop0 (StubInv.init (deg n) v₀) hagr₀).1
        have hcinv1 := (StubCompInv.init σ v₀).runSteps hallow T₁ stop0 (StubInv.init (deg n) v₀)
        have hcl1 := (AttemptClosureInv.init σ v₀).runSteps hσ_inv T₁ stop0
          (StubInv.init (deg n) v₀) hagr₀
        rcases componentFinset_eq_or_hit_of_empty hσ_inv hcinv1 hcl1 hq1 with hcomp | ⟨_, hy, _⟩
        · have hle : #(componentFinset σ v₀) ≤ 1 + T₁ := by
            change (st₁ σ).V_cur = componentFinset σ v₀ at hcomp
            rw [← hcomp]
            have hb : #((st₁ σ).V_cur \ st₀.V_cur) ≤ T₁ :=
              (runSteps_bounds T₁ stop0 σ st₀).2.2.2.2.2.1
            have hc0 : #st₀.V_cur = 1 := by simp [st₀, StubState.init_def]
            have hin : #(st₁ σ).V_cur ≤ #st₀.V_cur + #((st₁ σ).V_cur \ st₀.V_cur) :=
              (Finset.card_le_card fun x hx ↦ by
                by_cases h : x ∈ st₀.V_cur <;> simp [h, hx]).trans (Finset.card_union_le _ _)
            rw [hc0] at hin
            exact hin.trans (Nat.add_le_add_left hb 1)
          have hle_r : (#(componentFinset σ v₀) : ℝ) ≤ (β_step + 1) * Real.log (m n : ℝ) :=
            (Nat.cast_le.mpr hle).trans h1T₁_le
          exact not_le_of_gt hσG.1 hle_r
        · simp at hy
      · have hq1_pos : 0 < (st₁ σ).totalQueue := Nat.pos_of_ne_zero hq1
        by_cases hq_lt : (st₁ σ).totalQueue < q_thresh
        · exact .inl (.inr ⟨⟨hbal, hagr₀⟩, hq1_pos, hq_lt⟩)
        · refine .inr ⟨⟨hbal, hagr₀⟩, not_lt.mp hq_lt, ?_⟩
          by_cases hq2 : (st₂ σ).totalQueue = 0
          · exact .inl hq2
          · right; by_contra! hM
            have hcinv1 := (StubCompInv.init σ v₀).runSteps hallow T₁ stop0
              (StubInv.init (deg n) v₀)
            have hinv1 := (StubInv.runSteps hσ_inv T₁ stop0 (StubInv.init (deg n) v₀) hagr₀).1
            have hcinv2 := hcinv1.runSteps hallow N₂ stop0 hinv1
            have hle_comp : M_target ≤ #(componentFinset σ v₀) :=
              hM.trans (Finset.card_le_card hcinv2.V_cur_sub_comp)
            have hlt_M : (#(componentFinset σ v₀) : ℝ) < (M_target : ℝ) :=
              hσG.2.trans_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
            exact not_le_of_gt hlt_M (Nat.cast_le.mpr hle_comp)
    · exact .inl (.inl hbal)
  have hE₀_le : μ.real {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ} ≤ 1 :=
    measureReal_le_one
  have hm_neg_eq : (m n : ℝ) ^ (-(K_exp + 1)) ≤ (1 / 3 : ℝ) * (m n : ℝ) ^ (-K_exp) := by
    rw [show -(K_exp + 1) = -K_exp + (-1 : ℝ) by ring, Real.rpow_add hm_pos, Real.rpow_neg_one,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm_pos.le _)
    rw [inv_eq_one_div, div_le_div_iff_of_pos_left (by norm_num) hm_pos (by norm_num)]
    exact hm3
  calc μ.real G
      ≤ μ.real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} +
          μ.real ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ} ∩
            {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) +
          μ.real ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ} ∩
            {σ | q_thresh ≤ (st₁ σ).totalQueue ∧
              ((st₂ σ).totalQueue = 0 ∨ #(st₂ σ).V_cur < M_target)}) :=
        (measureReal_mono hG_sub (measure_ne_top _ _)).trans
          ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    _ ≤ (m n : ℝ) ^ (-K_exp) +
          (m n : ℝ) ^ (-(K_exp + 1)) * 1 + 2 * (m n : ℝ) ^ (-(K_exp + 1)) * 1 :=
        add_le_add (add_le_add hbal_n (hP1.trans (mul_le_mul_of_nonneg_left hE₀_le
          (Real.rpow_nonneg hm_pos.le _))))
          (hP2.trans (mul_le_mul_of_nonneg_left hE₀_le (by positivity)))
    _ ≤ 2 * (m n : ℝ) ^ (-K_exp) := by linarith

end Phase12Dichotomy

end Papers.arxiv_2108_04112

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

public import Papers.arxiv_2108_04112.GenerationGrowth

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Repaired Proposition 4.5 (Stage 2): Local Seed Frontier Fiber Bound

This module establishes the balanced-fiber seed frontier theorem `exists_local_seed_fiber`
(repaired Proposition 4.5, ``, Stage 2) supporting Section 4.2 of
Ivan Kryven and Rik Versendaal, *Giant component in the configuration model under geometric
constraints* (`arXiv:2108.04112`), under standard Lean axioms:

1. `repeatExplore_large_queue_fiber`: arbitrary-`c_q`, arbitrary-`K_exp` Phase-1 repeated
   exploration queue bound requiring only `r * (T₁ + 1)` compartment headroom.
2. `exists_local_seed_fiber`: balanced-fiber theorem starting from an arbitrary `st₀` with
   `StubInv st₀`, showing `localSeedExplore T₁ R_att K_seed G_grow i σ st₀` succeeds with a
   frontier queue `Q_cur` of length `≥ K_seed = 2 * ⌈m^{2/3 - τ/2}⌉` outside conditional failure
   probability `m(n)^{-K_exp} * μ.real E₀`.

## Main declarations

- `Papers.arxiv_2108_04112.exists_local_seed_fiber`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4.2 ``, L1126–1205):
- Repaired Proposition 4.5 (``): `exists_local_seed_fiber`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

private lemma finset_card_sdiff_le_lsf {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    #(Z \ X) ≤ #(Z \ Y) + #(Y \ X) :=
  (Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at ha ⊢
    by_cases haY : a ∈ Y
    · exact .inr ⟨haY, ha.2⟩
    · exact .inl ⟨ha.1, haY⟩).trans (Finset.card_union_le _ _)

private lemma repeatExplore_large_queue_fiber {d : ℕ} {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D) (hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D)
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
    (c_q : ℝ) (hc_q : 0 < c_q) (K_exp : ℝ) (hK : 0 < K_exp) :
    ∃ β_step > 0, ∃ c_pos > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      let q_thresh := max 1 (Nat.ceil (c_q * Real.log (m n : ℝ)))
      let T₁ := max 1 (Nat.ceil (β_step * Real.log (m n : ℝ)))
      ∀ (i : CompartmentIdx d (k n)) (r : ℕ) (st₀ : StubState (deg n)), StubInv st₀ →
        (#(st₀.V_seen.filter (·.1 = i)) : ℝ) + (r * (T₁ + 1) : ℝ) ≤ c_pos * (m n : ℝ) →
        (∀ c, (#(st₀.V_seen.filter (·.1 = c)) : ℝ) + (r * (T₁ + 1) : ℝ) ≤
          δ_exp * (m n : ℝ)) →
        let μ := compartmentModelMeasure (deg n)
        let E₀ := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ}
        let res := fun σ ↦ repeatExplore T₁ i r σ st₀
        μ.real (E₀ ∩ {σ | (res σ).2 = none}) ≤ q_root ^ r * μ.real E₀ ∧
        μ.real (E₀ ∩ {σ | ∃ v, (res σ).2 = some v ∧ (res σ).1.totalQueue < q_thresh}) ≤
          (1 / (1 - q_root)) * (m n : ℝ) ^ (-K_exp) * μ.real E₀ := by
  have hs0 : 0 < s_step := hq.1.trans hs.1
  have hlogs_neg : Real.log s_step < 0 := Real.log_neg hs0 hs.2
  have hlogρ_neg : Real.log ρ_step < 0 := Real.log_neg hρ.1 hρ.2
  let β_step : ℝ := (K_exp + 1 + c_q * (-Real.log s_step)) / (-Real.log ρ_step)
  have hβ : 0 < β_step := div_pos (by linarith [mul_pos hc_q (neg_pos.mpr hlogs_neg)])
    (neg_pos.mpr hlogρ_neg)
  have hD0_compl_pos : 0 < D.real ({0}ᶜ) := by
    refine measureReal_nonneg.lt_of_ne' fun hz ↦ ?_
    have hae0 : ∀ᵐ r : ℕ ∂D, r = 0 := by
      rw [ae_iff]; exact (measureReal_eq_zero_iff (measure_ne_top D _)).mp hz
    exact hμD_pos.ne' (integral_eq_zero_of_ae (hae0.mono fun r hr ↦ by simp [hr]))
  let c_pos : ℝ := D.real ({0}ᶜ) / 2
  have hc_pos : 0 < c_pos := half_pos hD0_compl_pos
  have hD0_sum : D.real {0} + D.real ({0}ᶜ) = 1 := by
    rw [← measureReal_union (Set.disjoint_singleton_left.mpr (by simp))
      MeasurableSet.of_discrete (measure_ne_top _ _) (measure_ne_top _ _),
      Set.union_compl_self, probReal_univ]
  obtain ⟨N₀, hprop⟩ := hprop41
  obtain ⟨N_deg0, hN_deg0⟩ := (convergentDegreeSeq_iff.mp hconv).1 (D.real ({0}ᶜ) / 2) hc_pos
  obtain ⟨N_m, hN_m⟩ := Filter.eventually_atTop.mp (hm_top.eventually_ge_atTop (max 2 (1 / s_step)))
  refine ⟨β_step, hβ, c_pos, hc_pos, max N₀ (max N_deg0 N_m), fun n hn ↦ ?_⟩
  obtain ⟨_, _, hdeg_sub, hloc⟩ := hprop n (le_trans (le_max_left _ _) hn)
  have hm_ge := hN_m n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith [le_max_left (2 : ℝ) (1 / s_step)]
  have hs_inv_le : s_step⁻¹ ≤ (m n : ℝ) :=
    ((le_max_right (2 : ℝ) (1 / s_step)).trans hm_ge).trans' (by simp [one_div])
  intro q_thresh T₁ i r st₀ hinv₀ hV_deg hV_cap μ E₀ res
  let stop0 := fun s : StubState (deg n) ↦ decide (s.totalQueue = 0)
  have hpos_deg_card : c_pos * (m n : ℝ) <
      (#((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x)) : ℝ) := by
    have hsplit : (compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x) ∪
        (compartmentFinset d (k n) (m n) i).filter (fun x ↦ deg n x = 0) =
        compartmentFinset d (k n) (m n) i := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (h | h) <;> exact h.1
      · intro h; by_cases h0 : deg n x = 0 <;>
          [exact .inr ⟨h, h0⟩; exact .inl ⟨h, Nat.pos_of_ne_zero h0⟩]
    have hdisj : Disjoint ((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x))
        ((compartmentFinset d (k n) (m n) i).filter (fun x ↦ deg n x = 0)) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hcard_sum : #((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x)) +
        degCount (deg n) i 0 = m n := by
      rw [degCount_def, ← Finset.card_union_of_disjoint hdisj, hsplit, card_compartmentFinset]
    have herr := (abs_lt.mp (hN_deg0 n (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) hn)) i 0)).2
    have hdeg0_lt : (degCount (deg n) i 0 : ℝ) <
        (D.real {0} + D.real ({0}ᶜ) / 2) * (m n : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right (by linarith : (degCount (deg n) i 0 : ℝ) / (m n : ℝ) <
        D.real {0} + D.real ({0}ᶜ) / 2) hm_pos
      rwa [div_mul_cancel₀ _ hm_pos.ne'] at h1
    have hcast : (#((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x)) : ℝ) +
        (degCount (deg n) i 0 : ℝ) = (m n : ℝ) := by exact_mod_cast hcard_sum
    have hsum_m : (D.real {0} + D.real ({0}ᶜ)) * (m n : ℝ) = (m n : ℝ) := by
      rw [hD0_sum, one_mul]
    dsimp [c_pos]; nlinarith
  have hd_q : ∀ (st_a : StubState (deg n)), StubInv st_a → 1 ≤ st_a.totalQueue →
      (∀ c, (#(st_a.V_seen.filter (·.1 = c)) : ℝ) + (T₁ : ℝ) ≤ δ_exp * (m n : ℝ)) →
      let E_a := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_a.A st_a.f σ}
      let st₁ := fun σ ↦ runSteps T₁ stop0 σ st_a
      μ.real (E_a ∩ {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) ≤
        (m n : ℝ) ^ (-K_exp) * μ.real E_a := by
    intro st_a hinv_a hq_pos hV_a E_a st₁
    let step := fun σ s ↦ if stop0 s then s else stubStep σ s
    let W_s := fun s : StubState (deg n) ↦
      if s.totalQueue = 0 then (0 : ℝ) else s_step ^ (s.totalQueue : ℤ)
    let P_inv (j : ℕ) (st : StubState (deg n)) : Prop :=
      StubInv st ∧ st_a.V_seen ⊆ st.V_seen ∧ #(st.V_seen \ st_a.V_seen) ≤ j
    have hP_step : ∀ j < T₁, ∀ σ st, P_inv j st → IsMacroBalancedMatching (deg n) θ σ →
        AgreesOn st.A st.f σ → P_inv (j + 1) (step σ st) := fun j _ σ st ⟨hi, hsub, hc⟩ hb ha ↦ by
      have hσ_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hb).1).1).1
      dsimp only [step]; split_ifs
      · exact ⟨hi, hsub, hc.trans (Nat.le_succ _)⟩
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
        have htri := finset_card_sdiff_le_lsf st_a.V_seen st.V_seen (stubStep σ st).V_seen
        exact ⟨hi.stubStep hσ_inv ha, hsub.trans hsr, by omega⟩
    have hA_step : ∀ j < T₁, ∀ σ st, P_inv j st → IsMacroBalancedMatching (deg n) θ σ →
        AgreesOn st.A st.f σ → st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
        AgreesOn (step σ st).A (step σ st).f σ ∧
        (∀ σ', IsMacroBalancedMatching (deg n) θ σ' →
          AgreesOn (step σ st).A (step σ st).f σ' → step σ' st = step σ st) :=
      fun _ _ σ st ⟨hi, _, _⟩ hb ha ↦ stubStep_agrees_bundle stop0
        ((isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
          (isMacroBalancedMatching_iff.mp hb).1).1).1) hi ha
    have hV_j : ∀ j < T₁, ∀ st, P_inv j st →
        ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ) := fun _ _ st ⟨_, _, hc⟩ c ↦ by
      have hsub : st.V_seen.filter (·.1 = c) ⊆
          st_a.V_seen.filter (·.1 = c) ∪ (st.V_seen \ st_a.V_seen) := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
      have hle_nat : #(st.V_seen.filter (·.1 = c)) ≤ #(st_a.V_seen.filter (·.1 = c)) + T₁ :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      exact ((Nat.cast_le (α := ℝ)).mpr hle_nat).trans (by push_cast; exact hV_a c)
    have hint : ∫ σ in E_a, W_s (st₁ σ) ∂μ ≤ ρ_step ^ T₁ * W_s st_a * μ.real E_a := by
      simpa [E_a, μ, step, st₁, runSteps_def] using balSet_supermartingale_steps hρ.1.le T₁ step
        (fun _ s ↦ W_s s) P_inv hP_step hA_step (fun j hj st hP _ ↦
          (phase_step_integrals hq hs hεc hdeg_sub hloc hP.1 (hV_j j hj st hP)).1)
        T₁ 0 (zero_add T₁).le st_a ⟨hinv_a, Finset.Subset.rfl, by simp⟩
    have hWs_le1 : W_s st_a ≤ 1 := by
      dsimp only [W_s]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zpow_natCast]
      exact pow_le_one₀ hs0.le hs.2.le
    have hmark := integral_balSet_le_of_nonneg_weight (deg := deg n) (E := E_a)
      {σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)) |
        0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}
      (pow_pos hs0 q_thresh) (W := fun σ ↦ W_s (st₁ σ))
      (fun σ _ ↦ by dsimp only [W_s]; split_ifs <;> [exact le_rfl; exact zpow_nonneg hs0.le _])
      fun σ hσ ↦ by
        dsimp only [W_s]
        have hne : (st₁ σ).totalQueue ≠ 0 := hσ.2.1.ne'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zpow_natCast]
        exact pow_le_pow_of_le_one hs0.le hs.2.le hσ.2.2.le
    refine hmark.trans ((div_le_div_of_nonneg_right
      (hint.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWs_le1
        (pow_nonneg hρ.1.le _)) measureReal_nonneg)) (pow_pos hs0 q_thresh).le).trans ?_)
    have hlogm_nn : 0 ≤ Real.log (m n : ℝ) :=
      Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (1 / s_step)])
    have hq_le : (q_thresh : ℝ) ≤ 1 + c_q * Real.log (m n : ℝ) := by
      dsimp [q_thresh]; push_cast
      have hceil := Nat.ceil_lt_add_one (mul_nonneg hc_q.le hlogm_nn)
      exact max_le (by linarith [mul_nonneg hc_q.le hlogm_nn]) (by linarith)
    have hT1_ge : β_step * Real.log (m n : ℝ) ≤ (T₁ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hpow_le : ρ_step ^ T₁ / s_step ^ q_thresh ≤ (m n : ℝ) ^ (-K_exp) := by
      have hs_den : s_step ^ (1 + c_q * Real.log (m n : ℝ)) ≤ s_step ^ (q_thresh : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hs0 hs.2.le hq_le
      rw [← Real.rpow_natCast s_step, ← Real.rpow_natCast ρ_step]
      have hnum : ρ_step ^ (T₁ : ℝ) ≤ ρ_step ^ (β_step * Real.log (m n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le hT1_ge
      calc ρ_step ^ (T₁ : ℝ) / s_step ^ (q_thresh : ℝ)
          ≤ ρ_step ^ (β_step * Real.log (m n : ℝ)) / s_step ^ (1 + c_q * Real.log (m n : ℝ)) :=
            div_le_div₀ (Real.rpow_nonneg hρ.1.le _) hnum (Real.rpow_pos_of_pos hs0 _) hs_den
        _ = s_step⁻¹ * ((m n : ℝ) ^ (-(K_exp + 1))) := by
            rw [Real.rpow_add hs0, Real.rpow_one, mul_comm s_step, ← div_div,
              div_eq_mul_inv _ s_step, mul_comm _ (s_step⁻¹),
              Real.rpow_def_of_pos hρ.1, Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hm_pos,
              ← Real.exp_sub]
            congr 2
            have hlogρ_ne : Real.log ρ_step ≠ 0 := hlogρ_neg.ne
            have hneg_logρ_ne : -Real.log ρ_step ≠ 0 := neg_ne_zero.mpr hlogρ_ne
            dsimp [β_step]; field_simp [hlogρ_ne, hneg_logρ_ne]; ring
        _ ≤ (m n : ℝ) * (m n : ℝ) ^ (-(K_exp + 1)) :=
            mul_le_mul_of_nonneg_right hs_inv_le (Real.rpow_nonneg hm_pos.le _)
        _ = (m n : ℝ) ^ (-K_exp) := by
            nth_rw 1 [← Real.rpow_one (m n : ℝ)]
            rw [← Real.rpow_add hm_pos]; congr 1; ring
    rw [mul_one, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg
  have hind : ∀ (t : ℕ) (st : StubState (deg n)), StubInv st →
      (#(st.V_seen.filter (·.1 = i)) : ℝ) + (t * (T₁ + 1) : ℝ) ≤ c_pos * (m n : ℝ) →
      (∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) + (t * (T₁ + 1) : ℝ) ≤ δ_exp * (m n : ℝ)) →
      let E := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st.A st.f σ}
      let res_t := fun σ ↦ repeatExplore T₁ i t σ st
      μ.real (E ∩ {σ | (res_t σ).2 = none}) ≤ q_root ^ t * μ.real E ∧
      μ.real (E ∩ {σ | ∃ v, (res_t σ).2 = some v ∧ (res_t σ).1.totalQueue < q_thresh}) ≤
        (∑ j ∈ Finset.range t, q_root ^ j) * (m n : ℝ) ^ (-K_exp) * μ.real E := by
    intro t; induction t with
    | zero =>
      intro st _ _ _ E res_t
      have he1 : E ∩ {σ | (res_t σ).2 = none} = E := by
        ext σ; simp [res_t, repeatExplore_zero]
      have he2 : E ∩ {σ | ∃ v, (res_t σ).2 = some v ∧ (res_t σ).1.totalQueue < q_thresh} = ∅ := by
        ext σ; simp [res_t, repeatExplore_zero]
      rw [he1, he2, measureReal_empty]; simp
    | succ t ih =>
      intro st hinv_s hVd hVc E res_t
      have hlt_deg : #(st.V_seen.filter (·.1 = i)) <
          #((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x)) := by
        rw [← Nat.cast_lt (α := ℝ)]
        have hnn : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * ((T₁ : ℝ) + 1) := by positivity
        exact (le_add_of_nonneg_right hnn).trans_lt (hVd.trans_lt hpos_deg_card)
      obtain ⟨v, hsel⟩ := nextUnseenPosDeg_isSome_of_lt i st.V_seen hlt_deg
      obtain ⟨_, hv_not_seen, hdeg_v⟩ := nextUnseenPosDeg_spec hsel
      let st_a := st.nextAttempt v
      have hinv_a : StubInv st_a := hinv_s.nextAttempt hv_not_seen
      have hst_a_q : 1 ≤ st_a.totalQueue := by simp [st_a, StubState.nextAttempt_totalQueue, hdeg_v]
      have hV_a_cap : ∀ c, (#(st_a.V_seen.filter (·.1 = c)) : ℝ) + (T₁ : ℝ) ≤
          δ_exp * (m n : ℝ) := fun c ↦ by
        have hsub : st_a.V_seen.filter (·.1 = c) ⊆ insert v (st.V_seen.filter (·.1 = c)) := by
          intro x hx
          simp only [st_a, StubState.nextAttempt_def, Finset.mem_filter, Finset.mem_insert] at hx ⊢
          tauto
        have hc1 : (#(st_a.V_seen.filter (·.1 = c)) : ℝ) ≤ #(st.V_seen.filter (·.1 = c)) + 1 := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hc := hVc c; push_cast at hc; nlinarith
      let st₁ := fun σ ↦ runSteps T₁ stop0 σ st_a
      have hE_eq : {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_a.A st_a.f σ} = E := by
        simp [E, st_a, StubState.nextAttempt_def]
      have hzero_le : μ.real (E ∩ {σ | (st₁ σ).totalQueue = 0}) ≤ q_root * μ.real E := by
        have hz0 := balSet_runSteps_totalQueue_zero_le hq hs hεc hdeg_sub hloc T₁
          hinv_a hst_a_q hV_a_cap
        dsimp only at hz0; rwa [hE_eq] at hz0
      have hd1 := hd_q st_a hinv_a hst_a_q hV_a_cap
      dsimp only at hd1; rw [hE_eq] at hd1
      have hres_unfold (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :
          res_t σ = if (st₁ σ).totalQueue = 0 then repeatExplore T₁ i t σ (st₁ σ)
            else (st₁ σ, some v) := by
        change repeatExplore T₁ i (t + 1) σ st = _
        rw [repeatExplore_succ, hsel]
      obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (deg := deg n) (θ := θ)
        (A₀ := st_a.A) (f₀ := st_a.f) st₁
        (fun σ _ _ ↦ (runSteps_bounds T₁ stop0 σ st_a).1)
        (fun σ hb ha ↦ agreesOn_runSteps_of_agreesOn ((isAllowedPartialMatching_iff.mp
          (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
          T₁ stop0 hinv_a ha)
        (fun σ hb ha ↦ (StubInv.runSteps ((isAllowedPartialMatching_iff.mp
          (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
          T₁ stop0 hinv_a ha).2)
        (fun σ hb ha σ' _ ha' ↦ runSteps_congr_of_agreesOn T₁ stop0
          ((StubInv.runSteps ((isAllowedPartialMatching_iff.mp
            (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
            T₁ stop0 hinv_a ha).2) ha')
      let E' (st' : StubState (deg n)) :=
        {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st'.A st'.f σ}
      have hdecomp (S : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n)))) :
          μ.real (E ∩ S) = ∑ st' ∈ I, μ.real (E' st' ∩ S) := by
        rw [← hE_eq, hunion, Set.iUnion₂_inter]
        exact measureReal_biUnion_finset
          (fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj hs₁ hs₂ hne).mono Set.inter_subset_left
            Set.inter_subset_left)
          (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
      have hsum_zero : μ.real (E ∩ {σ | (st₁ σ).totalQueue = 0}) =
          ∑ st' ∈ I.filter (fun s ↦ s.totalQueue = 0), μ.real (E' st') := by
        rw [hdecomp {σ | (st₁ σ).totalQueue = 0},
          ← Finset.sum_filter_add_sum_filter_not I (fun s ↦ s.totalQueue = 0)]
        have hzero_rest : ∑ st' ∈ I.filter (fun s ↦ ¬ s.totalQueue = 0),
            μ.real (E' st' ∩ {σ | (st₁ σ).totalQueue = 0}) = 0 :=
          Finset.sum_eq_zero fun st' hst' ↦ by
            obtain ⟨hst'I, hne⟩ := Finset.mem_filter.mp hst'
            have hemp : E' st' ∩ {σ | (st₁ σ).totalQueue = 0} = ∅ := by
              ext σ; simp only [E', Set.mem_inter_iff, Set.mem_ofPred_eq,
                Set.mem_empty_iff_false, iff_false]
              intro ⟨hσ, hz⟩; exact hne ((hI st' hst'I).2.2.2.2 σ hσ.1 hσ.2 ▸ hz)
            rw [hemp, measureReal_empty]
        rw [hzero_rest, add_zero]
        exact Finset.sum_congr rfl fun st' hst' ↦ by
          obtain ⟨hst'I, hz⟩ := Finset.mem_filter.mp hst'
          rw [show E' st' ∩ {σ | (st₁ σ).totalQueue = 0} = E' st' by
            ext σ; simp only [E', Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
            intro hσ; rw [(hI st' hst'I).2.2.2.2 σ hσ.1 hσ.2]; exact hz]
      have hst'_props : ∀ st' ∈ I, StubInv st' ∧
          (#(st'.V_seen.filter (·.1 = i)) : ℝ) + (t * (T₁ + 1) : ℝ) ≤ c_pos * (m n : ℝ) ∧
          (∀ c, (#(st'.V_seen.filter (·.1 = c)) : ℝ) + (t * (T₁ + 1) : ℝ) ≤
            δ_exp * (m n : ℝ)) := fun st' hst' ↦ by
        obtain ⟨⟨σ₀, hσ₀_bal, hσ₀_agr, rfl⟩, -, -, -, -⟩ := hI st' hst'
        have hσ₀_inv := (isAllowedPartialMatching_iff.mp
          (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hσ₀_bal).1).1).1
        have hinv' := (StubInv.runSteps hσ₀_inv T₁ stop0 hinv_a hσ₀_agr).1
        have hV_r (c : CompartmentIdx d (k n)) :
            (#((st₁ σ₀).V_seen.filter (·.1 = c)) : ℝ) ≤
              #(st.V_seen.filter (·.1 = c)) + ((T₁ + 1 : ℕ) : ℝ) := by
          have hb := (runSteps_bounds T₁ stop0 σ₀ st_a).2.2.2.2.1
          change #((st₁ σ₀).V_seen \ st_a.V_seen) ≤ T₁ at hb
          have hsub : (st₁ σ₀).V_seen.filter (·.1 = c) ⊆
              (st.V_seen.filter (·.1 = c)) ∪ insert v ((st₁ σ₀).V_seen \ st_a.V_seen) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
              Finset.mem_sdiff] at hx ⊢
            by_cases hxV : x ∈ st.V_seen <;> [exact .inl ⟨hxV, hx.2⟩; by_cases hxv : x = v <;>
              [exact .inr (.inl hxv); exact .inr (.inr ⟨hx.1, fun hxa ↦ hxV (by
                simpa [st_a, StubState.nextAttempt_def, hxv] using hxa)⟩)]]
          exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right hb 1)) _))
        refine ⟨hinv', ?_, fun c ↦ ?_⟩
        · have h1 := hV_r i; have hVd' := hVd; push_cast at h1 hVd' ⊢; linarith
        · have h1 := hV_r c; have hVc' := hVc c; push_cast at h1 hVc' ⊢; linarith
      let S₁ : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) := {σ | (res_t σ).2 = none}
      let S₂ : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
        {σ | ∃ w, (res_t σ).2 = some w ∧ (res_t σ).1.totalQueue < q_thresh}
      refine ⟨?_, ?_⟩
      · rw [hdecomp S₁]
        have hterm1 : ∀ st' ∈ I, μ.real (E' st' ∩ S₁) ≤
            if st'.totalQueue = 0 then q_root ^ t * μ.real (E' st') else 0 := fun st' hst' ↦ by
          obtain ⟨hinv', hVd', hVc'⟩ := hst'_props st' hst'
          split_ifs with hz
          · rw [show E' st' ∩ S₁ = E' st' ∩ {σ | (repeatExplore T₁ i t σ st').2 = none} by
              ext σ; simp only [S₁, Set.mem_inter_iff, Set.mem_ofPred_eq]
              refine and_congr_right fun hσ ↦ ?_
              rw [hres_unfold σ, (hI st' hst').2.2.2.2 σ hσ.1 hσ.2]; simp only [hz, ↓reduceIte]]
            exact (ih st' hinv' hVd' hVc').1
          · rw [show E' st' ∩ S₁ = ∅ by
              ext σ; simp only [S₁, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false]
              intro ⟨hσ, hnone⟩
              rw [hres_unfold σ, (hI st' hst').2.2.2.2 σ hσ.1 hσ.2] at hnone; simp [hz] at hnone,
              measureReal_empty]
        calc ∑ st' ∈ I, μ.real (E' st' ∩ S₁)
            ≤ ∑ st' ∈ I, (if st'.totalQueue = 0 then q_root ^ t * μ.real (E' st') else 0) :=
              Finset.sum_le_sum hterm1
          _ = q_root ^ t * μ.real (E ∩ {σ | (st₁ σ).totalQueue = 0}) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum, ← hsum_zero]
          _ ≤ q_root ^ t * (q_root * μ.real E) :=
              mul_le_mul_of_nonneg_left hzero_le (pow_nonneg hq.1.le _)
          _ = q_root ^ (t + 1) * μ.real E := by rw [pow_succ]; ring
      · rw [hdecomp S₂]
        have hterm2 : ∀ st' ∈ I, μ.real (E' st' ∩ S₂) ≤
            if st'.totalQueue = 0 then
              (∑ j ∈ Finset.range t, q_root ^ j) * (m n : ℝ) ^ (-K_exp) * μ.real (E' st')
            else μ.real (E' st' ∩ {σ | 0 < (st₁ σ).totalQueue ∧
              (st₁ σ).totalQueue < q_thresh}) := fun st' hst' ↦ by
          obtain ⟨hinv', hVd', hVc'⟩ := hst'_props st' hst'
          split_ifs with hz
          · rw [show E' st' ∩ S₂ = E' st' ∩ {σ | ∃ w, (repeatExplore T₁ i t σ st').2 = some w ∧
                (repeatExplore T₁ i t σ st').1.totalQueue < q_thresh} by
              ext σ; simp only [S₂, Set.mem_inter_iff, Set.mem_ofPred_eq]
              refine and_congr_right fun hσ ↦ ?_
              rw [hres_unfold σ, (hI st' hst').2.2.2.2 σ hσ.1 hσ.2]; simp only [hz, ↓reduceIte]]
            exact (ih st' hinv' hVd' hVc').2
          · refine le_of_eq (congrArg μ.real ?_)
            ext σ; simp only [S₂, Set.mem_inter_iff, Set.mem_ofPred_eq]
            refine and_congr_right fun hσ ↦ ?_
            rw [hres_unfold σ, (hI st' hst').2.2.2.2 σ hσ.1 hσ.2]; simp [hz, Nat.pos_of_ne_zero hz]
        have hsplit := Finset.sum_le_sum hterm2
        rw [Finset.sum_ite, ← Finset.mul_sum, ← hsum_zero] at hsplit
        have hrem : ∑ st' ∈ I.filter (fun s ↦ ¬ s.totalQueue = 0),
            μ.real (E' st' ∩ {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) ≤
            μ.real (E ∩ {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) := by
          rw [hdecomp {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ measureReal_nonneg
        have hcomb := hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hzero_le
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq.1.le _) (by positivity)))
          (hrem.trans hd1))
        refine hcomb.trans_eq ?_
        dsimp only [μ]
        simp only [Finset.sum_range_succ', pow_succ, ← Finset.sum_mul, pow_zero]
        ring
  have hgeom : ∑ j ∈ Finset.range r, q_root ^ j ≤ 1 / (1 - q_root) := by
    rw [geom_sum_eq hq.2.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq.1.le r]) (sub_pos.mpr hq.2).le
  obtain ⟨hR1, hR2⟩ := hind r st₀ hinv₀ hV_deg hV_cap
  exact ⟨hR1, hR2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hgeom (Real.rpow_nonneg hm_pos.le _)) measureReal_nonneg)⟩

/-- **Repaired Proposition 4.5 (Stage 2 balanced-fiber seed frontier)**: starting from any
`st₀` satisfying `StubInv st₀` with sufficient compartment degree-`≥ 1` and `V_seen` headroom,
`localSeedExplore T₁ R_att K_seed G_grow i σ st₀` succeeds in producing `some v₀` and a frontier
queue of length `≥ K_seed = 2 * ⌈m^{2/3 - τ/2}⌉` outside conditional failure probability
`m(n)^{-K_exp} * μ.real E₀`. -/
theorem exists_local_seed_fiber {d : ℕ} {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D) (hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D)
    (ν_sub : Measure ℕ) [IsProbabilityMeasure ν_sub] {B_max : ℕ}
    (hB_sub : ν_sub (Set.Ioi B_max) = 0)
    {θ δ_exp ε_A ε_coll q_root s_step ρ_step : ℝ}
    (hεc : ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hq : q_root ∈ Set.Ioo (0 : ℝ) 1) (hs : s_step ∈ Set.Ioo q_root 1)
    (hρ : ρ_step ∈ Set.Ioo (0 : ℝ) 1)
    (hdrift : 0 < (1 - ε_coll) * (offspringMean ν_sub - 1) - 3 * ε_coll)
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
        (∀ {g : ℕ → ℝ}, Antitone g →
          ∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ},
            g (stepOffspring (deg n) σ A V_seen B_max h') ∂(compartmentModelMeasure (deg n)) ≤
            (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure (deg n)).real
              {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ}) ∧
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
    (τ : ℝ) (hτ0 : 0 < τ) (_hτ1 : τ < 2 / 3) (K_exp : ℝ) (hK : 0 < K_exp) :
    ∃ c_att > 0, ∃ β_step > 0, ∃ c_grow > 0, ∃ c_pos > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      let R_att := max 1 (Nat.ceil (c_att * Real.log (m n : ℝ)))
      let T₁ := max 1 (Nat.ceil (β_step * Real.log (m n : ℝ)))
      let G_grow := max 1 (Nat.ceil (c_grow * Real.log (m n : ℝ)))
      let K_sub := max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)))
      let K_seed := 2 * K_sub
      ∀ (i : CompartmentIdx d (k n)) (st₀ : StubState (deg n)), StubInv st₀ →
        (#(st₀.V_seen.filter (·.1 = i)) : ℝ) + (R_att * (T₁ + 1) : ℝ) ≤ c_pos * (m n : ℝ) →
        (∀ c, (#(st₀.V_seen.filter (·.1 = c)) : ℝ) +
            (R_att * (T₁ + 1) + G_grow * K_seed : ℝ) ≤ δ_exp * (m n : ℝ)) →
        let μ := compartmentModelMeasure (deg n)
        let E₀ := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ}
        let res := fun σ ↦ localSeedExplore T₁ R_att K_seed G_grow i σ st₀
        μ.real (E₀ ∩ {σ | (res σ).2 = none ∨ (res σ).1.Q_cur.length < K_seed}) ≤
          (m n : ℝ) ^ (-K_exp) * μ.real E₀ := by
  obtain ⟨η', hη1, hη32, θ_g, hθg, hmgf_le⟩ :=
    exist_growth_rate_params_three ν_sub hB_sub hεc.1.le (hεc.2.trans (by norm_num)) hdrift
  let η'' : ℝ := (1 + η') / 2
  have hη''1 : 1 < η'' := by dsimp [η'']; linarith
  have hη''_lt : η'' < η' := by dsimp [η'']; linarith
  let c_q : ℝ := 2 * (K_exp + 2) / (θ_g * (η' - η''))
  have hc_q : 0 < c_q := div_pos (by linarith) (mul_pos hθg (sub_pos.mpr hη''_lt))
  obtain ⟨N₀, hprop⟩ := hprop41
  obtain ⟨β_step, hβ, c_pos, hc_pos, N_r, hrep⟩ :=
    repeatExplore_large_queue_fiber hconv hμD_pos hεc hq hs hρ hm_top
      ⟨N₀, fun n hn ↦ let h := hprop n hn; ⟨h.1, h.2.1, h.2.2.1, fun i A f V h' hf hA hV hh' ↦
        ⟨(h.2.2.2 i A f V h' hf hA hV hh').2.1, (h.2.2.2 i A f V h' hf hA hV hh').2.2⟩⟩⟩
      c_q hc_q (K_exp + 1) (by linarith)
  have hlogq_neg : Real.log q_root < 0 := Real.log_neg hq.1 hq.2
  let c_att : ℝ := (K_exp + 2) / (-Real.log q_root)
  let c_grow : ℝ := 2 / Real.log η''
  have hc_att : 0 < c_att := div_pos (by linarith) (neg_pos.mpr hlogq_neg)
  have hc_grow : 0 < c_grow := div_pos zero_lt_two (Real.log_pos hη''1)
  let C_err : ℝ := 2 + 1 / (1 - q_root)
  have hCerr_pos : 0 < C_err := by have := hq.2; positivity
  have hquad_ev : ∀ᶠ n : ℕ in atTop,
      4 + 2 * (m n : ℝ) ≤ (1 / (2 * η'')) * (m n : ℝ) ^ 2 ∧
      1 + c_grow * Real.log (m n : ℝ) ≤ (m n : ℝ) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [pow_one, Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    filter_upwards [hm_top.eventually_ge_atTop (max (16 * η'') 2),
      (hlog_div.comp hm_top).eventually (gt_mem_nhds (inv_pos.mpr (by linarith : 0 < 2 * c_grow)))]
      with n hm_big hlog_small
    have hm2 : (2 : ℝ) ≤ (m n : ℝ) := (le_max_right _ _).trans hm_big
    have hm16 : 16 * η'' ≤ (m n : ℝ) := (le_max_left _ _).trans hm_big
    have hlog_le : c_grow * Real.log (m n : ℝ) ≤ (m n : ℝ) / 2 := by
      have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < (m n : ℝ))).mp hlog_small
      have h2 := mul_le_mul_of_nonneg_left h1.le hc_grow.le
      calc c_grow * Real.log (m n : ℝ) ≤ c_grow * ((2 * c_grow)⁻¹ * (m n : ℝ)) := h2
        _ = (m n : ℝ) / 2 := by field_simp [hc_grow.ne']
    refine ⟨?_, by linarith⟩
    have h1 : 4 * (2 * η'') + 2 * (2 * η'') * (m n : ℝ) ≤ (m n : ℝ) * (m n : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m n : ℝ) := by linarith
      nlinarith [show (4 : ℝ) ≤ 2 * (m n : ℝ) by linarith, show (1 : ℝ) < η'' by linarith]
    have hden : 0 < 2 * η'' := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith [show 2 * (m n : ℝ) ^ 2 / 2 =
      (m n : ℝ) * (m n : ℝ) by ring]
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    ((hm_top.eventually_ge_atTop (max 2 C_err)).and
      ((Real.tendsto_log_atTop.comp hm_top).eventually_ge_atTop 1 |>.and hquad_ev))
  refine ⟨c_att, hc_att, β_step, hβ, c_grow, hc_grow, c_pos, hc_pos, max N₀ (max N_r N_ev),
    fun n hn ↦ ?_⟩
  obtain ⟨_, _, hdeg_sub, hloc⟩ := hprop n (le_trans (le_max_left _ _) hn)
  obtain ⟨hm_ge, hlog_ge1, hquad_n, hcg_le⟩ := hN_ev n (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) hn))
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith [le_max_left (2 : ℝ) C_err]
  have hm_ge1 : (1 : ℝ) ≤ (m n : ℝ) := by linarith [le_max_left (2 : ℝ) C_err]
  intro R_att T₁ G_grow K_sub K_seed i st₀ hinv₀ hVd hVc μ E₀ res
  let rep := fun σ ↦ repeatExplore T₁ i R_att σ st₀
  have hsub_ev : E₀ ∩ {σ | (res σ).2 = none ∨ (res σ).1.Q_cur.length < K_seed} ⊆
      (E₀ ∩ {σ | (rep σ).2 = none}) ∪
        (E₀ ∩ {σ | ∃ v, (rep σ).2 = some v ∧ (rep σ).1.totalQueue <
          max 1 (Nat.ceil (c_q * Real.log (m n : ℝ)))}) ∪
        (E₀ ∩ {σ | ∃ v, (rep σ).2 = some v ∧
          max 1 (Nat.ceil (c_q * Real.log (m n : ℝ))) ≤ (rep σ).1.totalQueue ∧
          (growRounds K_seed G_grow σ (rep σ).1).Q_cur.length < K_seed}) := by
    intro σ ⟨hσE, hbad⟩
    dsimp only [res] at hbad; simp only [localSeedExplore_def] at hbad
    cases hrep2 : (rep σ).2 with
    | none => exact .inl (.inl ⟨hσE, hrep2⟩)
    | some v₀ =>
      dsimp only [rep] at hrep2
      rw [Set.mem_ofPred_eq, hrep2] at hbad
      dsimp only at hbad
      simp only [reduceCtorEq, false_or] at hbad
      by_cases hql : (rep σ).1.totalQueue < max 1 (Nat.ceil (c_q * Real.log (m n : ℝ)))
      · exact .inl (.inr ⟨hσE, v₀, hrep2, hql⟩)
      · exact .inr ⟨hσE, v₀, hrep2, not_lt.mp hql, hbad⟩
  have hVc_rep : ∀ c, (#(st₀.V_seen.filter (·.1 = c)) : ℝ) + (R_att * (T₁ + 1) : ℝ) ≤
      δ_exp * (m n : ℝ) := fun c ↦ by
    have hnn : (0 : ℝ) ≤ (G_grow * K_seed : ℝ) := by positivity
    linarith [hVc c]
  obtain ⟨hr1, hr2⟩ := hrep n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    i R_att st₀ hinv₀ hVd hVc_rep
  dsimp only at hr1 hr2
  have hq_pow : q_root ^ R_att ≤ (m n : ℝ) ^ (-(K_exp + 2)) := by
    have hR_lb : c_att * Real.log (m n : ℝ) ≤ (R_att : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq.1, Real.rpow_def_of_pos hm_pos]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log q_root * (R_att : ℝ) ≤ Real.log q_root * (c_att * Real.log (m n : ℝ)) :=
          mul_le_mul_of_nonpos_left hR_lb hlogq_neg.le
      _ = Real.log (m n : ℝ) * -(K_exp + 2) := by dsimp [c_att]; field_simp [hlogq_neg.ne]
  have hm21 : (m n : ℝ) ^ (-(K_exp + 2)) ≤ (m n : ℝ) ^ (-(K_exp + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  have hb3 : μ.real (E₀ ∩ {σ | ∃ v, (rep σ).2 = some v ∧
        max 1 (Nat.ceil (c_q * Real.log (m n : ℝ))) ≤ (rep σ).1.totalQueue ∧
        (growRounds K_seed G_grow σ (rep σ).1).Q_cur.length < K_seed}) ≤
      (m n : ℝ) ^ (-(K_exp + 1)) * μ.real E₀ := by
    let q_thresh := max 1 (Nat.ceil (c_q * Real.log (m n : ℝ)))
    let S₃ := {σ | ∃ v, (rep σ).2 = some v ∧ q_thresh ≤ (rep σ).1.totalQueue ∧
      (growRounds K_seed G_grow σ (rep σ).1).Q_cur.length < K_seed}
    have hallow_of_bal : ∀ σ, IsMacroBalancedMatching (deg n) θ σ →
        IsAllowedPartialMatching σ := fun σ hb ↦
      (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1
    obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (deg := deg n) (θ := θ)
      (A₀ := st₀.A) (f₀ := st₀.f) (fun σ ↦ (rep σ).1)
      (fun σ hb ha ↦ (repeatExplore_spec T₁ i R_att (hallow_of_bal σ hb) hinv₀ ha).1)
      (fun σ hb ha ↦ (repeatExplore_spec T₁ i R_att (hallow_of_bal σ hb) hinv₀ ha).2.2.2.2.2.1)
      (fun σ hb ha ↦ (repeatExplore_spec T₁ i R_att (hallow_of_bal σ hb) hinv₀ ha).2.2.2.2.2.2.1)
      (fun σ hb ha σ' _ ha' ↦ congrArg Prod.fst
        (repeatExplore_congr_of_agreesOn T₁ i R_att (hallow_of_bal σ hb) hinv₀ ha ha'))
    let E' (st' : StubState (deg n)) :=
      {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st'.A st'.f σ}
    have hdecomp : μ.real (E₀ ∩ S₃) = ∑ st' ∈ I, μ.real (E' st' ∩ S₃) := by
      rw [show E₀ ∩ S₃ = (⋃ st' ∈ I, E' st') ∩ S₃ from congrArg (· ∩ S₃) hunion, Set.iUnion₂_inter]
      exact measureReal_biUnion_finset
        (fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj hs₁ hs₂ hne).mono Set.inter_subset_left
          Set.inter_subset_left)
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
    have hG_pos : 1 ≤ G_grow := le_max_left _ _
    let g := G_grow - 1
    have hG_eq : g + 1 = G_grow := Nat.sub_add_cancel hG_pos
    have hK_bound : (K_seed : ℝ) ≤ η'' ^ g * ((q_thresh : ℝ) / 2) := by
      have hK_le : (K_seed : ℝ) ≤ 4 + 2 * (m n : ℝ) := by
        have hpow_le : (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2) ≤ (m n : ℝ) := by
          nth_rw 2 [← Real.rpow_one (m n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
        have hsub_le : (K_sub : ℝ) ≤ 2 + (m n : ℝ) := by
          dsimp [K_sub]; push_cast
          have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le ((2 : ℝ) / 3 - τ / 2))
          exact max_le (by linarith) (by linarith)
        dsimp [K_seed]; push_cast; linarith
      have hg_ge : c_grow * Real.log (m n : ℝ) - 1 ≤ (g : ℝ) := by
        have h1 : c_grow * Real.log (m n : ℝ) ≤ (G_grow : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
        rw [← hG_eq] at h1; push_cast at h1; linarith
      have hη_pow : (1 / η'') * (m n : ℝ) ^ 2 ≤ η'' ^ g := by
        have hlogη : 0 < Real.log η'' := Real.log_pos hη''1
        rw [← Real.rpow_natCast η'' g, Real.rpow_def_of_pos (by linarith : 0 < η'')]
        have hexp_ge : Real.log η'' * (c_grow * Real.log (m n : ℝ) - 1) ≤ Real.log η'' * (g : ℝ) :=
          mul_le_mul_of_nonneg_left hg_ge hlogη.le
        have h_eq : Real.exp (Real.log η'' * (c_grow * Real.log (m n : ℝ) - 1)) =
            (1 / η'') * (m n : ℝ) ^ 2 := by
          rw [mul_sub, mul_one, Real.exp_sub, Real.exp_log (by linarith : 0 < η'')]
          rw [show Real.log η'' * (c_grow * Real.log (m n : ℝ)) = Real.log (m n : ℝ) * 2 by
            dsimp [c_grow]; field_simp [hlogη.ne], ← Real.rpow_def_of_pos hm_pos,
            Real.rpow_two, div_eq_mul_inv, one_div, mul_comm]
        exact h_eq.symm.trans_le (Real.exp_le_exp.mpr hexp_ge)
      have hqt1 : (1 / 2 : ℝ) ≤ (q_thresh : ℝ) / 2 := by
        have : (1 : ℝ) ≤ (q_thresh : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ q_thresh)
        linarith
      calc (K_seed : ℝ) ≤ 4 + 2 * (m n : ℝ) := hK_le
        _ ≤ (1 / (2 * η'')) * (m n : ℝ) ^ 2 := hquad_n
        _ = ((1 / η'') * (m n : ℝ) ^ 2) * (1 / 2) := by field_simp
        _ ≤ η'' ^ g * ((q_thresh : ℝ) / 2) := mul_le_mul hη_pow hqt1 (by norm_num) (by positivity)
    have hterm3 : ∀ st' ∈ I, μ.real (E' st' ∩ S₃) ≤
        (m n : ℝ) ^ (-(K_exp + 1)) * μ.real (E' st') := fun st' hst' ↦ by
      obtain ⟨⟨σ₀, hσ₀_bal, hσ₀_agr, rfl⟩, -, -, -, -⟩ := hI st' hst'
      have hallow₀ := hallow_of_bal σ₀ hσ₀_bal
      have hσ₀_inv := (isAllowedPartialMatching_iff.mp hallow₀).1
      have hspec₀ := repeatExplore_spec T₁ i R_att hallow₀ hinv₀ hσ₀_agr
      have hcon_all : ∀ σ ∈ E' (rep σ₀).1, rep σ = rep σ₀ := fun σ hσ ↦ by
        have h1 : (rep σ).1 = (rep σ₀).1 := (hI (rep σ₀).1 hst').2.2.2.2 σ hσ.1 hσ.2
        exact repeatExplore_congr_of_agreesOn T₁ i R_att hallow₀ hinv₀ hσ₀_agr
          (by simpa [h1] using hσ.2)
      by_cases hgood_st : (∃ v, (rep σ₀).2 = some v) ∧ q_thresh ≤ (rep σ₀).1.totalQueue
      · obtain ⟨⟨v₀, _⟩, hqt_le⟩ := hgood_st
        have hV' : ∀ c, (#((rep σ₀).1.V_seen.filter (·.1 = c)) : ℝ) +
            (((g + 1) * K_seed : ℕ) : ℝ) ≤ δ_exp * (m n : ℝ) := fun c ↦ by
          have hsub : (rep σ₀).1.V_seen.filter (·.1 = c) ⊆
              st₀.V_seen.filter (·.1 = c) ∪ ((rep σ₀).1.V_seen \ st₀.V_seen) := fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
          have hc1 : (#((rep σ₀).1.V_seen.filter (·.1 = c)) : ℝ) ≤
              #(st₀.V_seen.filter (·.1 = c)) + (R_att * (T₁ + 1) : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left hspec₀.2.2.2.1 _))
          rw [hG_eq]
          have hV_c := hVc c; push_cast at hV_c ⊢; linarith
        have hsub_S3 : E' (rep σ₀).1 ∩ S₃ ⊆ E' (rep σ₀).1 ∩
            {σ | ¬ K_seed ≤ (growRounds K_seed (g + 1) σ (rep σ₀).1).Q_cur.length ∧
              ((growRounds K_seed (g + 1) σ (rep σ₀).1).Q_cur.length : ℝ) <
                η'' ^ g * ((q_thresh : ℝ) / 2)} := fun σ ⟨hσ, _, _, _, hlt⟩ ↦ by
          refine ⟨hσ, ?_, ?_⟩
          · rw [hG_eq, ← hcon_all σ hσ]; exact not_le.mpr hlt
          · exact ((Nat.cast_lt (α := ℝ)).mpr (by rwa [hG_eq, ← hcon_all σ hσ])).trans_le hK_bound
        have hgr := growRounds_succ_from_queue_tail_bound hB_sub hη1 hη32 hθg hεc.1.le hmgf_le
          hdeg_sub (fun A f V h' hf hA hV hh' g₀ hg₀ ↦ (hloc h'.1.1 A f V h' hf hA hV
            (by simpa using hh')).1 hg₀)
          (fun A f V h' hf hA hV hh' ↦ (hloc h'.1.1 A f V h' hf hA hV (by simpa using hh')).2.1)
          K_seed g q_thresh (rep σ₀).1 hspec₀.2.2.2.2.1 hqt_le hV'
        dsimp only at hgr
        have hexp_m : ((g + 1 : ℕ) : ℝ) *
            Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2)) ≤ (m n : ℝ) ^ (-(K_exp + 1)) := by
          have hqt_lb : c_q * Real.log (m n : ℝ) ≤ (q_thresh : ℝ) :=
            (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
          have hG_lb : ((g + 1 : ℕ) : ℝ) ≤ (m n : ℝ) := by
            rw [hG_eq]; refine le_trans ?_ hcg_le
            dsimp [G_grow]; push_cast
            dsimp only [Function.comp_apply] at hlog_ge1
            have hlog_nn : 0 ≤ Real.log (m n : ℝ) := by linarith
            have hceil := Nat.ceil_lt_add_one (mul_nonneg hc_grow.le hlog_nn)
            exact max_le (by linarith [mul_nonneg hc_grow.le hlog_nn]) (by linarith)
          have hexp_p : Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2)) ≤
              (m n : ℝ) ^ (-(K_exp + 2)) := by
            rw [Real.rpow_def_of_pos hm_pos]; refine Real.exp_le_exp.mpr ?_
            have hcoef : 0 ≤ θ_g * (η' - η'') / 2 := by
              have := sub_pos.mpr hη''_lt; positivity
            calc -θ_g * (η' - η'') * ((q_thresh : ℝ) / 2)
                = -(θ_g * (η' - η'') / 2) * (q_thresh : ℝ) := by ring
              _ ≤ -(θ_g * (η' - η'') / 2) * (c_q * Real.log (m n : ℝ)) := by nlinarith [hqt_lb]
              _ = Real.log (m n : ℝ) * -(K_exp + 2) := by
                  have hgne : θ_g * (η' - η'') ≠ 0 := (mul_pos hθg (sub_pos.mpr hη''_lt)).ne'
                  dsimp [c_q]; field_simp [hgne]
          calc ((g + 1 : ℕ) : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2))
              ≤ (m n : ℝ) * (m n : ℝ) ^ (-(K_exp + 2)) :=
                mul_le_mul hG_lb hexp_p (Real.exp_pos _).le hm_pos.le
            _ = (m n : ℝ) ^ (-(K_exp + 1)) := by
                nth_rw 1 [← Real.rpow_one (m n : ℝ)]
                rw [← Real.rpow_add hm_pos]; congr 1; ring
        exact (measureReal_mono hsub_S3 (measure_ne_top _ _)).trans (hgr.trans
          (mul_le_mul_of_nonneg_right hexp_m measureReal_nonneg))
      · have hemp : E' (rep σ₀).1 ∩ S₃ = ∅ := by
          ext σ; simp only [S₃, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨hσ, v, hv, hqt, _⟩
          have hcon := hcon_all σ hσ
          exact hgood_st ⟨⟨v, hcon ▸ hv⟩, hqt.trans_eq (congrArg (fun p ↦ p.1.totalQueue) hcon)⟩
        rw [hemp, measureReal_empty]; positivity
    rw [hdecomp]
    calc ∑ st' ∈ I, μ.real (E' st' ∩ S₃)
        ≤ ∑ st' ∈ I, (m n : ℝ) ^ (-(K_exp + 1)) * μ.real (E' st') := Finset.sum_le_sum hterm3
      _ = (m n : ℝ) ^ (-(K_exp + 1)) * ∑ st' ∈ I, μ.real (E' st') := by rw [← Finset.mul_sum]
      _ = (m n : ℝ) ^ (-(K_exp + 1)) * μ.real E₀ := by
          have htot : μ.real (E₀ ∩ Set.univ) = ∑ st' ∈ I, μ.real (E' st' ∩ Set.univ) := by
            rw [show E₀ ∩ Set.univ = (⋃ st' ∈ I, E' st') ∩ Set.univ from
                congrArg (· ∩ Set.univ) hunion, Set.iUnion₂_inter]
            exact measureReal_biUnion_finset
              (fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj hs₁ hs₂ hne).mono Set.inter_subset_left
                Set.inter_subset_left)
              (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
          simp only [Set.inter_univ] at htot; rw [htot]
  have hu := (measureReal_mono hsub_ev (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have hr1' := hr1.trans (mul_le_mul_of_nonneg_right (hq_pow.trans hm21) measureReal_nonneg)
  have hCerr_m : C_err * (m n : ℝ) ^ (-(K_exp + 1)) ≤ (m n : ℝ) ^ (-K_exp) := by
    have hCm : C_err ≤ (m n : ℝ) := (le_max_right (2 : ℝ) C_err).trans hm_ge
    rw [show -(K_exp + 1) = (-1 : ℝ) + -K_exp by ring, Real.rpow_add hm_pos, Real.rpow_neg_one,
      ← mul_assoc]
    refine mul_le_of_le_one_left (Real.rpow_nonneg hm_pos.le _) ?_
    rw [← div_eq_mul_inv, div_le_one hm_pos]; exact hCm
  calc μ.real (E₀ ∩ {σ | (res σ).2 = none ∨ (res σ).1.Q_cur.length < K_seed})
      ≤ (m n : ℝ) ^ (-(K_exp + 1)) * μ.real E₀ +
          (1 / (1 - q_root)) * (m n : ℝ) ^ (-(K_exp + 1)) * μ.real E₀ +
          (m n : ℝ) ^ (-(K_exp + 1)) * μ.real E₀ := by linarith [hu, hr1', hr2, hb3]
    _ = (C_err * (m n : ℝ) ^ (-(K_exp + 1))) * μ.real E₀ := by dsimp [C_err]; ring
    _ ≤ (m n : ℝ) ^ (-K_exp) * μ.real E₀ := mul_le_mul_of_nonneg_right hCerr_m measureReal_nonneg

end Papers.arxiv_2108_04112

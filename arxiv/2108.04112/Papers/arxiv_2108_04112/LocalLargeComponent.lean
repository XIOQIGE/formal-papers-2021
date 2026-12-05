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

public import Papers.arxiv_2108_04112.RepeatedExploration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Repaired Proposition 4.4: Local Large Component via Repeated Exploration

This module formalizes repaired Proposition 4.4 (``,
L948–981) of Section 4.1 of Ivan Kryven and Rik Versendaal, *Giant component in the configuration
model under geometric constraints* (`arXiv:2108.04112`), under standard Lean axioms:

1. `exists_repeated_exploration_fiber`: arbitrary-initial-state balanced-fiber inductive bound
   for `r` repeated Phase-1/Phase-2 attempts in compartment `i`.
2. `exists_local_large_component_before_budget`: after `R_att = O(log m)` attempts exposing at
   most `δ_exp * m(n)` vertices per compartment, exploration finds a component in `C_i^n` of size
   `≥ m(n)^{2/3}` outside probability `m(n)^{-K_exp}`.

## Main declarations

- `Papers.arxiv_2108_04112.exists_repeated_exploration_fiber`
- `Papers.arxiv_2108_04112.exists_local_large_component_before_budget`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4.1 ``, L948–981):
- Repaired Proposition 4.4 (``, L950–981):
  `exists_repeated_exploration_fiber`, `exists_local_large_component_before_budget`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### Repaired Proposition 4.4: Balanced-Fiber and Unconditional Local Large Component -/

section RepeatExploreProb

/-- Balanced-fiber repeated exploration theorem parameterized by Proposition 4.1 local bounds:
from any `st₀` satisfying `StubInv st₀` with sufficient compartment degree-`≥ 1` and `V_seen`
headroom, `r` repeated attempts fail to find a `≥ M_target` local component with probability at
most `(q_root^r + (3 / (1 - q_root)) * m^{-K'}) * μ.real E₀`. -/
theorem exists_repeated_exploration_fiber {d : ℕ} {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ} [IsProbabilityMeasure D]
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
    (K_exp : ℝ) (hK : 0 < K_exp) :
    ∃ c_q > 0, ∃ β_step > 0, ∃ c_pos > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      let q_thresh := max 1 (Nat.ceil (c_q * Real.log (m n : ℝ)))
      let T₁ := max 1 (Nat.ceil (β_step * Real.log (m n : ℝ)))
      let M_target := max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3)))
      let N₂ := 3 * M_target
      let stop0 := fun s : StubState (deg n) ↦ decide (s.totalQueue = 0)
      ∀ (i : CompartmentIdx d (k n)) (r : ℕ) (st₀ : StubState (deg n)), StubInv st₀ →
        (#(st₀.V_seen.filter (·.1 = i)) : ℝ) + (r * (T₁ + 1) : ℝ) ≤ c_pos * (m n : ℝ) →
        (∀ c, (#(st₀.V_seen.filter (·.1 = c)) : ℝ) + (r * (T₁ + 1) + N₂ : ℝ) ≤
          δ_exp * (m n : ℝ)) →
        let μ := compartmentModelMeasure (deg n)
        let E₀ := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ}
        let res := fun σ ↦ repeatExplore T₁ i r σ st₀
        let st₂ := fun σ ↦ runSteps N₂ stop0 σ (res σ).1
        μ.real (E₀ ∩ {σ | (res σ).2 = none}) ≤ q_root ^ r * μ.real E₀ ∧
        μ.real (E₀ ∩ {σ | ∃ v, (res σ).2 = some v ∧ (res σ).1.totalQueue < q_thresh}) ≤
          (1 / (1 - q_root)) * (m n : ℝ) ^ (-K_exp) * μ.real E₀ ∧
        μ.real (E₀ ∩ {σ | ∃ v, (res σ).2 = some v ∧ q_thresh ≤ (res σ).1.totalQueue ∧
            ((st₂ σ).totalQueue = 0 ∨ #(st₂ σ).V_cur < M_target)}) ≤
          (2 / (1 - q_root)) * (m n : ℝ) ^ (-K_exp) * μ.real E₀ := by
  have hD0_compl_pos : 0 < D.real ({0}ᶜ) := by
    refine measureReal_nonneg.lt_of_ne' fun hz ↦ ?_
    have hD_compl : D ({0}ᶜ) = 0 := (measureReal_eq_zero_iff (measure_ne_top D _)).mp hz
    have hae0 : ∀ᵐ r : ℕ ∂D, r = 0 := by rw [ae_iff]; exact hD_compl
    have hae_r : (fun r : ℕ ↦ (r : ℝ)) =ᵐ[D] 0 := by
      filter_upwards [hae0] with r hr; simp [hr]
    exact hμD_pos.ne' (integral_eq_zero_of_ae hae_r)
  let c_pos : ℝ := D.real ({0}ᶜ) / 2
  have hc_pos : 0 < c_pos := half_pos hD0_compl_pos
  obtain ⟨c_q, hc_q, β_step, hβ, N_d, hdich⟩ :=
    exists_phase1_phase2_dichotomy hεc hq hs hρ hm_top hprop41 K_exp hK
  obtain ⟨N₀, hprop⟩ := hprop41
  obtain ⟨N_deg0, hN_deg0⟩ := (convergentDegreeSeq_iff.mp hconv).1 (D.real ({0}ᶜ) / 2) hc_pos
  have hD0_sum : D.real {0} + D.real ({0}ᶜ) = 1 := by
    rw [← measureReal_union (Set.disjoint_singleton_left.mpr (by simp))
      MeasurableSet.of_discrete (measure_ne_top _ _) (measure_ne_top _ _),
      Set.union_compl_self, probReal_univ]
  obtain ⟨N_m, hN_m⟩ := Filter.eventually_atTop.mp (hm_top.eventually_ge_atTop 1)
  refine ⟨c_q, hc_q, β_step, hβ, c_pos, hc_pos, max N_d (max N₀ (max N_deg0 N_m)), fun n hn ↦ ?_⟩
  obtain ⟨_, hm1_nat, hdeg_sub, hloc⟩ := hprop n (by omega)
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith [hN_m n (by omega)]
  have hd_n := hdich n (by omega)
  dsimp only at hd_n
  intro q_thresh T₁ M_target N₂ stop0 i r st₀ hinv₀ hV_deg hV_cap μ E₀ res st₂
  have hpos_deg_card : c_pos * (m n : ℝ) <
      (#((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x)) : ℝ) := by
    have hsplit : (compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x) ∪
        (compartmentFinset d (k n) (m n) i).filter (fun x ↦ deg n x = 0) =
        compartmentFinset d (k n) (m n) i := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (h | h) <;> exact h.1
      · intro h; by_cases h0 : deg n x = 0
        · exact .inr ⟨h, h0⟩
        · exact .inl ⟨h, Nat.pos_of_ne_zero h0⟩
    have hdisj : Disjoint ((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x))
        ((compartmentFinset d (k n) (m n) i).filter (fun x ↦ deg n x = 0)) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hcard_sum : #((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x)) +
        degCount (deg n) i 0 = m n := by
      rw [degCount_def, ← Finset.card_union_of_disjoint hdisj, hsplit, card_compartmentFinset]
    have herr := (abs_lt.mp (hN_deg0 n (by omega) i 0)).2
    have hdeg0_lt : (degCount (deg n) i 0 : ℝ) < (D.real {0} + D.real ({0}ᶜ) / 2) * (m n : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right (by linarith : (degCount (deg n) i 0 : ℝ) / (m n : ℝ) <
        D.real {0} + D.real ({0}ᶜ) / 2) hm_pos
      rwa [div_mul_cancel₀ _ hm_pos.ne'] at h1
    have hcast : (#((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x)) : ℝ) +
        (degCount (deg n) i 0 : ℝ) = (m n : ℝ) := by exact_mod_cast hcard_sum
    have hsum_m : (D.real {0} + D.real ({0}ᶜ)) * (m n : ℝ) = (m n : ℝ) := by
      rw [hD0_sum, one_mul]
    dsimp [c_pos]; nlinarith
  have hind : ∀ (t : ℕ) (st : StubState (deg n)), StubInv st →
      (#(st.V_seen.filter (·.1 = i)) : ℝ) + (t * (T₁ + 1) : ℝ) ≤ c_pos * (m n : ℝ) →
      (∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) + (t * (T₁ + 1) + N₂ : ℝ) ≤
        δ_exp * (m n : ℝ)) →
      let E := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st.A st.f σ}
      let res_t := fun σ ↦ repeatExplore T₁ i t σ st
      let st2_t := fun σ ↦ runSteps N₂ stop0 σ (res_t σ).1
      μ.real (E ∩ {σ | (res_t σ).2 = none}) ≤ q_root ^ t * μ.real E ∧
      μ.real (E ∩ {σ | ∃ v, (res_t σ).2 = some v ∧ (res_t σ).1.totalQueue < q_thresh}) ≤
        (∑ j ∈ Finset.range t, q_root ^ j) * (m n : ℝ) ^ (-K_exp) * μ.real E ∧
      μ.real (E ∩ {σ | ∃ v, (res_t σ).2 = some v ∧ q_thresh ≤ (res_t σ).1.totalQueue ∧
          ((st2_t σ).totalQueue = 0 ∨ #(st2_t σ).V_cur < M_target)}) ≤
        (∑ j ∈ Finset.range t, q_root ^ j) * (2 * (m n : ℝ) ^ (-K_exp)) * μ.real E := by
    intro t; induction t with
    | zero =>
      intro st _ _ _ E res_t st2_t
      have he1 : E ∩ {σ | (res_t σ).2 = none} = E := by
        ext σ; simp [res_t, repeatExplore_zero]
      have he2 : E ∩ {σ | ∃ v, (res_t σ).2 = some v ∧ (res_t σ).1.totalQueue < q_thresh} = ∅ := by
        ext σ; simp [res_t, repeatExplore_zero]
      have he3 : E ∩ {σ | ∃ v, (res_t σ).2 = some v ∧ q_thresh ≤ (res_t σ).1.totalQueue ∧
          ((st2_t σ).totalQueue = 0 ∨ #(st2_t σ).V_cur < M_target)} = ∅ := by
        ext σ; simp [res_t, repeatExplore_zero]
      rw [he1, he2, he3, measureReal_empty]
      simp [pow_zero]
    | succ t ih =>
      intro st hinv_s hVd hVc E res_t st2_t
      have hlt_deg : #(st.V_seen.filter (·.1 = i)) <
          #((compartmentFinset d (k n) (m n) i).filter (fun x ↦ 1 ≤ deg n x)) := by
        rw [← Nat.cast_lt (α := ℝ)]
        have hnn : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * ((T₁ : ℝ) + 1) := by positivity
        exact (le_add_of_nonneg_right hnn).trans_lt (hVd.trans_lt hpos_deg_card)
      obtain ⟨v, hsel⟩ := nextUnseenPosDeg_isSome_of_lt i st.V_seen hlt_deg
      obtain ⟨_, hv_not_seen, hdeg_v⟩ := nextUnseenPosDeg_spec hsel
      let st_a := st.nextAttempt v
      have hst_a_A : st_a.A = st.A := by simp [st_a, StubState.nextAttempt_def]
      have hst_a_f : st_a.f = st.f := by simp [st_a, StubState.nextAttempt_def]
      have hst_a_V : st_a.V_seen = insert v st.V_seen := by simp [st_a, StubState.nextAttempt_def]
      have hst_a_q : 1 ≤ st_a.totalQueue := by
        simp [st_a, StubState.nextAttempt_totalQueue, hdeg_v]
      have hinv_a : StubInv st_a := hinv_s.nextAttempt hv_not_seen
      have hV_a_cap : ∀ c, (#(st_a.V_seen.filter (·.1 = c)) : ℝ) + (T₁ + N₂ : ℝ) ≤
          δ_exp * (m n : ℝ) := fun c ↦ by
        have hle1 : #(st_a.V_seen.filter (·.1 = c)) ≤ #(st.V_seen.filter (·.1 = c)) + 1 := by
          have hsub : st_a.V_seen.filter (·.1 = c) ⊆
              insert v (st.V_seen.filter (·.1 = c)) := fun x hx ↦ by
            simp only [hst_a_V, Finset.mem_filter, Finset.mem_insert] at hx ⊢
            tauto
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hle1_r : (#(st_a.V_seen.filter (·.1 = c)) : ℝ) ≤
            #(st.V_seen.filter (·.1 = c)) + 1 := by exact_mod_cast hle1
        have hT1_r : (1 : ℝ) + (T₁ : ℝ) + (N₂ : ℝ) ≤ ((t + 1) * (T₁ + 1) + N₂ : ℝ) := by
          nlinarith
        have hVc_c := hVc c; push_cast at hVc_c; linarith
      let st₁ := fun σ ↦ runSteps T₁ stop0 σ st_a
      let st2_a := fun σ ↦ runSteps N₂ stop0 σ (st₁ σ)
      have hE_eq : {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_a.A st_a.f σ} = E := by
        simp [E, hst_a_A, hst_a_f]
      have hzero_le : μ.real (E ∩ {σ | (st₁ σ).totalQueue = 0}) ≤ q_root * μ.real E := by
        have hV_a_T1 : ∀ c, (#(st_a.V_seen.filter (·.1 = c)) : ℝ) + (T₁ : ℝ) ≤
            δ_exp * (m n : ℝ) := fun c ↦ by
          have h1 := hV_a_cap c
          have hN2_nn : (0 : ℝ) ≤ (N₂ : ℝ) := by positivity
          linarith
        have hz0 := balSet_runSteps_totalQueue_zero_le hq hs hεc hdeg_sub hloc T₁
          hinv_a hst_a_q hV_a_T1
        dsimp only at hz0; rwa [hE_eq] at hz0
      obtain ⟨hd1, hd2⟩ := hd_n st_a hinv_a hV_a_cap
      rw [hE_eq] at hd1 hd2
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
        rw [← hE_eq]
        rw [hunion, Set.iUnion₂_inter]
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
        refine Finset.sum_congr rfl fun st' hst' ↦ ?_
        obtain ⟨hst'I, hz⟩ := Finset.mem_filter.mp hst'
        rw [show E' st' ∩ {σ | (st₁ σ).totalQueue = 0} = E' st' by
          ext σ; simp only [E', Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro hσ; rw [(hI st' hst'I).2.2.2.2 σ hσ.1 hσ.2]; exact hz]
      have hst'_props : ∀ st' ∈ I, StubInv st' ∧
          (#(st'.V_seen.filter (·.1 = i)) : ℝ) + (t * (T₁ + 1) : ℝ) ≤ c_pos * (m n : ℝ) ∧
          (∀ c, (#(st'.V_seen.filter (·.1 = c)) : ℝ) + (t * (T₁ + 1) + N₂ : ℝ) ≤
            δ_exp * (m n : ℝ)) := fun st' hst' ↦ by
        obtain ⟨⟨σ₀, hσ₀_bal, hσ₀_agr, rfl⟩, -, -, -, -⟩ := hI st' hst'
        have hσ₀_inv : Function.Involutive σ₀ := (isAllowedPartialMatching_iff.mp
          (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hσ₀_bal).1).1).1
        have hinv' := (StubInv.runSteps hσ₀_inv T₁ stop0 hinv_a hσ₀_agr).1
        have hV_card_c (c : CompartmentIdx d (k n)) :
            #((st₁ σ₀).V_seen.filter (·.1 = c)) ≤ #(st.V_seen.filter (·.1 = c)) + (T₁ + 1) := by
          have hb := (runSteps_bounds T₁ stop0 σ₀ st_a).2.2.2.2.1
          have hsub : (st₁ σ₀).V_seen.filter (·.1 = c) ⊆
              (st.V_seen.filter (·.1 = c)) ∪ insert v ((st₁ σ₀).V_seen \ st_a.V_seen) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
              Finset.mem_sdiff] at hx ⊢
            by_cases hxV : x ∈ st.V_seen
            · exact .inl ⟨hxV, hx.2⟩
            · by_cases hxv : x = v
              · exact .inr (.inl hxv)
              · exact .inr (.inr ⟨hx.1, fun hxa ↦ hxV (by simpa [hst_a_V, hxv] using hxa)⟩)
          dsimp only [st₁] at hsub ⊢
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left ((Finset.card_insert_le _ _).trans (by omega)) _))
        have hV_r (c : CompartmentIdx d (k n)) :
            (#((st₁ σ₀).V_seen.filter (·.1 = c)) : ℝ) ≤
              #(st.V_seen.filter (·.1 = c)) + ((T₁ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hV_card_c c
        refine ⟨hinv', ?_, fun c ↦ ?_⟩
        · have h1 := hV_r i; have hVd' := hVd; push_cast at h1 hVd' ⊢; linarith
        · have h1 := hV_r c; have hVc' := hVc c; push_cast at h1 hVc' ⊢; linarith
      let S₁ : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) := {σ | (res_t σ).2 = none}
      let S₂ : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
        {σ | ∃ w, (res_t σ).2 = some w ∧ (res_t σ).1.totalQueue < q_thresh}
      let S₃ : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
        {σ | ∃ w, (res_t σ).2 = some w ∧ q_thresh ≤ (res_t σ).1.totalQueue ∧
          ((st2_t σ).totalQueue = 0 ∨ #(st2_t σ).V_cur < M_target)}
      have hterm1 : ∀ st' ∈ I, μ.real (E' st' ∩ S₁) ≤
          if st'.totalQueue = 0 then q_root ^ t * μ.real (E' st') else 0 := fun st' hst' ↦ by
        obtain ⟨hinv', hVd', hVc'⟩ := hst'_props st' hst'
        split_ifs with hz
        · have heq : E' st' ∩ S₁ = E' st' ∩ {σ | (repeatExplore T₁ i t σ st').2 = none} := by
            ext σ; simp only [S₁, Set.mem_inter_iff, Set.mem_ofPred_eq]
            refine and_congr_right fun hσ ↦ ?_
            have h1 : st₁ σ = st' := (hI st' hst').2.2.2.2 σ hσ.1 hσ.2
            rw [hres_unfold σ, h1]; simp only [hz, ↓reduceIte]
          rw [heq]; exact (ih st' hinv' hVd' hVc').1
        · have hemp : E' st' ∩ S₁ = ∅ := by
            ext σ; simp only [S₁, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]
            intro ⟨hσ, hnone⟩
            have h1 : st₁ σ = st' := (hI st' hst').2.2.2.2 σ hσ.1 hσ.2
            rw [hres_unfold σ, h1] at hnone; simp [hz] at hnone
          rw [hemp, measureReal_empty]
      have hterm2 : ∀ st' ∈ I, μ.real (E' st' ∩ S₂) ≤
          if st'.totalQueue = 0 then
            (∑ j ∈ Finset.range t, q_root ^ j) * (m n : ℝ) ^ (-K_exp) * μ.real (E' st')
          else μ.real (E' st' ∩ {σ | 0 < (st₁ σ).totalQueue ∧
            (st₁ σ).totalQueue < q_thresh}) := fun st' hst' ↦ by
        obtain ⟨hinv', hVd', hVc'⟩ := hst'_props st' hst'
        split_ifs with hz
        · have heq : E' st' ∩ S₂ = E' st' ∩ {σ | ∃ w, (repeatExplore T₁ i t σ st').2 = some w ∧
              (repeatExplore T₁ i t σ st').1.totalQueue < q_thresh} := by
            ext σ; simp only [S₂, Set.mem_inter_iff, Set.mem_ofPred_eq]
            refine and_congr_right fun hσ ↦ ?_
            have h1 : st₁ σ = st' := (hI st' hst').2.2.2.2 σ hσ.1 hσ.2
            rw [hres_unfold σ, h1]; simp only [hz, ↓reduceIte]
          rw [heq]; exact (ih st' hinv' hVd' hVc').2.1
        · refine le_of_eq (congrArg μ.real ?_)
          ext σ; simp only [S₂, Set.mem_inter_iff, Set.mem_ofPred_eq]
          refine and_congr_right fun hσ ↦ ?_
          have h1 : st₁ σ = st' := (hI st' hst').2.2.2.2 σ hσ.1 hσ.2
          rw [hres_unfold σ, h1]; simp [hz, Nat.pos_of_ne_zero hz]
      have hterm3 : ∀ st' ∈ I, μ.real (E' st' ∩ S₃) ≤
          if st'.totalQueue = 0 then
            (∑ j ∈ Finset.range t, q_root ^ j) * (2 * (m n : ℝ) ^ (-K_exp)) * μ.real (E' st')
          else μ.real (E' st' ∩ {σ | q_thresh ≤ (st₁ σ).totalQueue ∧
            ((st2_a σ).totalQueue = 0 ∨ #(st2_a σ).V_cur < M_target)}) := fun st' hst' ↦ by
        obtain ⟨hinv', hVd', hVc'⟩ := hst'_props st' hst'
        split_ifs with hz
        · have heq : E' st' ∩ S₃ = E' st' ∩ {σ | ∃ w, (repeatExplore T₁ i t σ st').2 = some w ∧
              q_thresh ≤ (repeatExplore T₁ i t σ st').1.totalQueue ∧
              ((runSteps N₂ stop0 σ (repeatExplore T₁ i t σ st').1).totalQueue = 0 ∨
                #(runSteps N₂ stop0 σ (repeatExplore T₁ i t σ st').1).V_cur < M_target)} := by
            ext σ; simp only [S₃, st2_t, Set.mem_inter_iff, Set.mem_ofPred_eq]
            refine and_congr_right fun hσ ↦ ?_
            have h1 : st₁ σ = st' := (hI st' hst').2.2.2.2 σ hσ.1 hσ.2
            rw [hres_unfold σ, h1]; simp only [hz, ↓reduceIte]
          rw [heq]; exact (ih st' hinv' hVd' hVc').2.2
        · refine le_of_eq (congrArg μ.real ?_)
          ext σ; simp only [S₃, st2_t, st2_a, Set.mem_inter_iff, Set.mem_ofPred_eq]
          refine and_congr_right fun hσ ↦ ?_
          have h1 : st₁ σ = st' := (hI st' hst').2.2.2.2 σ hσ.1 hσ.2
          rw [hres_unfold σ, h1]; simp [hz]
      have hb1 : μ.real (E ∩ S₁) ≤ q_root ^ (t + 1) * μ.real E := by
        rw [hdecomp S₁]
        calc ∑ st' ∈ I, μ.real (E' st' ∩ S₁)
            ≤ ∑ st' ∈ I, (if st'.totalQueue = 0 then q_root ^ t * μ.real (E' st') else 0) :=
              Finset.sum_le_sum hterm1
          _ = q_root ^ t * ∑ st' ∈ I.filter (fun s ↦ s.totalQueue = 0), μ.real (E' st') := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
          _ = q_root ^ t * μ.real (E ∩ {σ | (st₁ σ).totalQueue = 0}) := by rw [hsum_zero]
          _ ≤ q_root ^ t * (q_root * μ.real E) :=
              mul_le_mul_of_nonneg_left hzero_le (pow_nonneg hq.1.le t)
          _ = q_root ^ (t + 1) * μ.real E := by rw [pow_succ]; ring
      have hb2 : μ.real (E ∩ S₂) ≤
          (∑ j ∈ Finset.range (t + 1), q_root ^ j) * (m n : ℝ) ^ (-K_exp) * μ.real E := by
        rw [hdecomp S₂]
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
      have hb3 : μ.real (E ∩ S₃) ≤
          (∑ j ∈ Finset.range (t + 1), q_root ^ j) * (2 * (m n : ℝ) ^ (-K_exp)) * μ.real E := by
        rw [hdecomp S₃]
        have hsplit := Finset.sum_le_sum hterm3
        rw [Finset.sum_ite, ← Finset.mul_sum, ← hsum_zero] at hsplit
        have hrem : ∑ st' ∈ I.filter (fun s ↦ ¬ s.totalQueue = 0),
            μ.real (E' st' ∩ {σ | q_thresh ≤ (st₁ σ).totalQueue ∧
              ((st2_a σ).totalQueue = 0 ∨ #(st2_a σ).V_cur < M_target)}) ≤
            μ.real (E ∩ {σ | q_thresh ≤ (st₁ σ).totalQueue ∧
              ((st2_a σ).totalQueue = 0 ∨ #(st2_a σ).V_cur < M_target)}) := by
          rw [hdecomp {σ | q_thresh ≤ (st₁ σ).totalQueue ∧
            ((st2_a σ).totalQueue = 0 ∨ #(st2_a σ).V_cur < M_target)}]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ measureReal_nonneg
        have hcomb := hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hzero_le
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq.1.le _) (by positivity)))
          (hrem.trans hd2))
        refine hcomb.trans_eq ?_
        dsimp only [μ]
        simp only [Finset.sum_range_succ', pow_succ, ← Finset.sum_mul, pow_zero]
        ring
      exact ⟨hb1, hb2, hb3⟩
  have hgeom : ∑ j ∈ Finset.range r, q_root ^ j ≤ 1 / (1 - q_root) := by
    rw [geom_sum_eq hq.2.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq.1.le r]) (sub_pos.mpr hq.2).le
  obtain ⟨hR1, hR2, hR3⟩ := hind r st₀ hinv₀ hV_deg hV_cap
  refine ⟨hR1, hR2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hgeom (by positivity : (0 : ℝ) ≤ (m n : ℝ) ^ (-K_exp)))
    measureReal_nonneg),
    (hR3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hgeom (by positivity : (0 : ℝ) ≤ 2 * (m n : ℝ) ^ (-K_exp)))
      measureReal_nonneg)).trans_eq (by ring)⟩

/-- **Repaired Proposition 4.4 (``)**:
for every exponent `K_exp > 0`, there exist `c_att > 0`, `β_step > 0`, `δ_exp > 0`, such that
eventually for every compartment `i`, running `R_att = max 1 ⌈c_att * log m(n)⌉` repeated
Phase-1 attempts of `T₁ = max 1 ⌈β_step * log m(n)⌉` steps (followed by `N₂ = 3 * ⌈m^{2/3}⌉`
Phase-2 steps) finds a vertex `v₀ ∈ C_i^n` with `#(componentFinset σ v₀) ≥ m(n)^{2/3}` while
exposing at most `δ_exp * m(n)` vertices in every compartment, outside probability
`m(n)^{-K_exp}`. -/
theorem exists_local_large_component_before_budget {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0))
    (K_exp : ℝ) (hK : 0 < K_exp) :
    ∃ c_att > 0, ∃ β_step > 0, ∃ δ_exp > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      let R_att := max 1 (Nat.ceil (c_att * Real.log (m n : ℝ)))
      let T₁ := max 1 (Nat.ceil (β_step * Real.log (m n : ℝ)))
      let M_target := max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3)))
      let N₂ := 3 * M_target
      let stop0 := fun s : StubState (deg n) ↦ decide (s.totalQueue = 0)
      ∀ i : CompartmentIdx d (k n),
        1 - (m n : ℝ) ^ (-K_exp) ≤ (compartmentModelMeasure (deg n)).real
          {σ | ∃ v₀, (repeatExplore T₁ i R_att σ (emptyStubState (deg n))).2 = some v₀ ∧
            v₀ ∈ compartmentFinset d (k n) (m n) i ∧
            (m n : ℝ) ^ ((2 : ℝ) / 3) ≤ (#(componentFinset σ v₀) : ℝ) ∧
            let st₂ := runSteps N₂ stop0 σ
              (repeatExplore T₁ i R_att σ (emptyStubState (deg n))).1
            ∀ c, (#(st₂.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ)} := by
  obtain ⟨hInt1, -, -⟩ := integrable_moments_of_exp hmgf
  have hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := by
    obtain ⟨κ, hκ⟩ := hm_poly
    have hrat : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) := by
      filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hn; rw [Real.dist_eq, abs_lt] at hn; linarith
    have hpol := hκ.eventually (gt_mem_nhds one_pos)
    rw [tendsto_atTop_atTop]; intro M
    obtain ⟨N, hN⟩ := (hrat.and (hpol.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop
      ((max M 1) ^ κ)))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hgt, hdiv1, hbig⟩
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
  obtain ⟨c_q, hc_q, β_step, hβ, c_pos, hc_pos, N_r, hrep⟩ :=
    exists_repeated_exploration_fiber hconv hμD_pos hεc hq hs hρ hm_top
      ⟨N₀, fun n hn ↦ let h := hprop41 n hn; ⟨h.1, h.2.1, h.2.2.1, fun i A f V h' hf hA hV hh' ↦
        ⟨(h.2.2.2 i A f V h' hf hA hV hh').2.2.2.1,
         (h.2.2.2 i A f V h' hf hA hV hh').2.2.2.2.1⟩⟩⟩
      (K_exp + 1) (by linarith)
  obtain ⟨C_b, hCb_pos, c_b, hcb_pos, hbal_ev⟩ :=
    exists_macroBalancedMatching_prob hd hconv hInt1 hμD_pos hk_top hθ
  have hbal_small : ∀ᶠ n in atTop,
      (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ≤
        (m n : ℝ) ^ (-(K_exp + 1)) := by
    obtain ⟨κ, hκ⟩ := hm_poly
    have hrat : ∀ᶠ n in atTop, ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) < 2 := by
      filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hn; rw [Real.dist_eq, abs_lt] at hn; linarith
    have hpol := hκ.eventually (gt_mem_nhds one_pos)
    let K_nat := Nat.ceil (K_exp + 1)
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
      with n hbal hrat2 hdiv1 _ hn1 hsmall
    have hk_le : (k n : ℝ) ^ d ≤ 2 * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have h1 : (k n : ℝ) ^ d * (m n : ℝ) ≤ 2 * (n : ℝ) := ((div_lt_iff₀ hn_pos).mp hrat2).le
      nlinarith [show (0 : ℝ) ≤ (k n : ℝ) ^ d by positivity]
    have hn_le : (n : ℝ) ≤ (m n : ℝ) ^ κ := ((div_lt_one (by positivity)).mp hdiv1).le
    have hmk : (m n : ℝ) ^ (K_exp + 1) ≤ (m n : ℝ) ^ (K_nat : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
    have hprod_le : (m n : ℝ) ^ (K_exp + 1) *
        (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ≤ 1 := by
      calc (m n : ℝ) ^ (K_exp + 1) *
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
  have hlogq_neg : Real.log q_root < 0 := Real.log_neg hq.1 hq.2
  let c_att : ℝ := (K_exp + 1) / (-Real.log q_root)
  have hc_att : 0 < c_att := div_pos (by linarith) (neg_pos.mpr hlogq_neg)
  have ht_log2 : Tendsto (fun x : ℝ ↦ (2 + c_att * Real.log x) * (2 + β_step * Real.log x) / x)
      atTop (𝓝 0) := by
    have hl2 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hl1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [pow_one, Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h0 : Tendsto (fun x : ℝ ↦ 4 / x + (2 * β_step + 2 * c_att) * (Real.log x / x) +
        (c_att * β_step) * ((Real.log x) ^ 2 / x)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (4 : ℝ)).div_atTop tendsto_id).add
        (hl1.const_mul (2 * β_step + 2 * c_att))).add (hl2.const_mul (c_att * β_step))
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    ring
  have ht_23 : Tendsto (fun x : ℝ ↦ (6 + 3 * x ^ ((2 : ℝ) / 3)) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).congr fun x ↦ by congr 1; ring
    have h2 := (tendsto_const_nhds (x := (6 : ℝ)).div_atTop tendsto_id).add (h1.const_mul 3)
    rw [zero_add, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [id_eq]
    rw [add_div, mul_div_assoc, show x ^ ((2 : ℝ) / 3) / x = x ^ (-(1 : ℝ) / 3) by
      nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_sub hx]; congr 1; norm_num]
  let ε_m : ℝ := min c_pos (δ_exp / 2)
  have hεm : 0 < ε_m := lt_min hc_pos (half_pos hδ_pos)
  let C_err : ℝ := 2 + 3 / (1 - q_root)
  have hCerr_pos : 0 < C_err := by have := hq.2; positivity
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    ((hm_top.eventually_ge_atTop (max 2 C_err)).and
      ((Real.tendsto_log_atTop.comp hm_top).eventually_ge_atTop 1 |>.and
      (hbal_small.and
      ((ht_log2.comp hm_top).eventually (gt_mem_nhds hεm) |>.and
      ((ht_23.comp hm_top).eventually (gt_mem_nhds (half_pos hδ_pos)))))))
  refine ⟨c_att, hc_att, β_step, hβ, δ_exp, hδ_pos, max N_r N_ev, fun n hn ↦ ?_⟩
  obtain ⟨hm_ge, hlog_ge1, hbal_n, hlog2_n, h23_n⟩ := hN_ev n (le_trans (le_max_right _ _) hn)
  dsimp only [Function.comp_apply] at hlog_ge1 hlog2_n h23_n
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith [le_max_left (2 : ℝ) C_err]
  have hlog_pos : 0 < Real.log (m n : ℝ) := by linarith
  intro R_att T₁ M_target N₂ stop0 i
  have hR_le : (R_att : ℝ) ≤ 1 + c_att * Real.log (m n : ℝ) := by
    dsimp [R_att]; push_cast
    exact max_le (by linarith [mul_pos hc_att hlog_pos])
      (by linarith [Nat.ceil_lt_add_one (mul_pos hc_att hlog_pos).le])
  have hT_le : (T₁ : ℝ) + 1 ≤ 2 + β_step * Real.log (m n : ℝ) := by
    dsimp [T₁]; push_cast
    have h1 : (max 1 (Nat.ceil (β_step * Real.log (m n : ℝ))) : ℝ) ≤
        1 + β_step * Real.log (m n : ℝ) :=
      max_le (by linarith [mul_pos hβ hlog_pos])
        (by linarith [Nat.ceil_lt_add_one (mul_pos hβ hlog_pos).le])
    linarith
  have hRT_le : (R_att * (T₁ + 1) : ℝ) ≤ ε_m * (m n : ℝ) := by
    have h1 : (R_att : ℝ) ≤ 2 + c_att * Real.log (m n : ℝ) := by linarith
    have hmul := mul_le_mul h1 hT_le (by positivity) (by positivity)
    exact hmul.trans (((div_lt_iff₀ hm_pos).mp hlog2_n).le)
  have hN2_le : (N₂ : ℝ) ≤ (δ_exp / 2) * (m n : ℝ) := by
    have hM_le : (M_target : ℝ) ≤ 2 + (m n : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [M_target]; push_cast
      exact max_le (by linarith [Real.rpow_nonneg hm_pos.le ((2 : ℝ) / 3)])
        (by linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le ((2 : ℝ) / 3))])
    have h1 : (N₂ : ℝ) ≤ 6 + 3 * (m n : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [N₂]; push_cast; linarith
    exact h1.trans (((div_lt_iff₀ hm_pos).mp h23_n).le)
  have hst0_V : (emptyStubState (deg n)).V_seen = ∅ := emptyStubState_V_seen (deg n)
  have hVd0 : (#((emptyStubState (deg n)).V_seen.filter (·.1 = i)) : ℝ) +
      (R_att * (T₁ + 1) : ℝ) ≤ c_pos * (m n : ℝ) := by
    rw [hst0_V]; simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_add]
    exact hRT_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos.le)
  have hVc0 : ∀ c, (#((emptyStubState (deg n)).V_seen.filter (·.1 = c)) : ℝ) +
      (R_att * (T₁ + 1) + N₂ : ℝ) ≤ δ_exp * (m n : ℝ) := fun c ↦ by
    rw [hst0_V]; simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_add]
    have h1 := hRT_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm_pos.le)
    linarith
  obtain ⟨hr1, hr2, hr3⟩ := hrep n (le_trans (le_max_left _ _) hn) i R_att (emptyStubState (deg n))
    (stubInv_emptyStubState (deg n)) hVd0 hVc0
  dsimp only at hr1 hr2 hr3
  let q_thresh := max 1 (Nat.ceil (c_q * Real.log (m n : ℝ)))
  let μ := compartmentModelMeasure (deg n)
  let E₀ := {σ | IsMacroBalancedMatching (deg n) θ σ ∧
    AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ}
  let res := fun σ ↦ repeatExplore T₁ i R_att σ (emptyStubState (deg n))
  let st₂ := fun σ ↦ runSteps N₂ stop0 σ (res σ).1
  let G : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | ∃ v₀, (res σ).2 = some v₀ ∧ v₀ ∈ compartmentFinset d (k n) (m n) i ∧
      (m n : ℝ) ^ ((2 : ℝ) / 3) ≤ (#(componentFinset σ v₀) : ℝ) ∧
      ∀ c, (#((st₂ σ).V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ)}
  have hq_pow : q_root ^ R_att ≤ (m n : ℝ) ^ (-(K_exp + 1)) := by
    have hR_lower : c_att * Real.log (m n : ℝ) ≤ (R_att : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq.1, Real.rpow_def_of_pos hm_pos (-(K_exp + 1))]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log q_root * (R_att : ℝ)
        ≤ Real.log q_root * (c_att * Real.log (m n : ℝ)) :=
          mul_le_mul_of_nonpos_left hR_lower hlogq_neg.le
      _ = Real.log (m n : ℝ) * -(K_exp + 1) := by dsimp [c_att]; field_simp [hlogq_neg.ne]
  have hGc_sub : Gᶜ ⊆ {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ∪
      (E₀ ∩ {σ | (res σ).2 = none}) ∪
      (E₀ ∩ {σ | ∃ v, (res σ).2 = some v ∧ (res σ).1.totalQueue < q_thresh}) ∪
      (E₀ ∩ {σ | ∃ v, (res σ).2 = some v ∧ q_thresh ≤ (res σ).1.totalQueue ∧
        ((st₂ σ).totalQueue = 0 ∨ #(st₂ σ).V_cur < M_target)}) := by
    intro σ hσGc
    by_cases hbal : IsMacroBalancedMatching (deg n) θ σ
    · have hagr₀ : AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ :=
        agreesOn_emptyStubState _ σ
      have hallow := (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hbal).1).1
      have hspec := repeatExplore_spec T₁ i R_att hallow (stubInv_emptyStubState (deg n)) hagr₀
      cases hres : (res σ).2 with
      | none => exact .inl (.inl (.inr ⟨⟨hbal, hagr₀⟩, hres⟩))
      | some v₀ =>
        by_cases hq_lt : (res σ).1.totalQueue < q_thresh
        · exact .inl (.inr ⟨⟨hbal, hagr₀⟩, v₀, hres, hq_lt⟩)
        · have hq_ge : q_thresh ≤ (res σ).1.totalQueue := not_lt.mp hq_lt
          by_cases hbad : (st₂ σ).totalQueue = 0 ∨ #(st₂ σ).V_cur < M_target
          · exact .inr ⟨⟨hbal, hagr₀⟩, v₀, hres, hq_ge, hbad⟩
          · exfalso; apply hσGc
            obtain ⟨hv₀_i, _, _, hcinv1⟩ := hspec.2.2.2.2.2.2.2 v₀ hres
            have hinv1 := hspec.2.2.2.2.1
            have hcinv2 := hcinv1.runSteps hallow N₂ stop0 hinv1
            have hM_le : M_target ≤ #(st₂ σ).V_cur := not_lt.mp (not_or.mp hbad).2
            have hm23_le : (m n : ℝ) ^ ((2 : ℝ) / 3) ≤ (#(componentFinset σ v₀) : ℝ) := by
              have h1 : (m n : ℝ) ^ ((2 : ℝ) / 3) ≤ (M_target : ℝ) :=
                (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
              exact h1.trans (Nat.cast_le.mpr (hM_le.trans (Finset.card_le_card
                hcinv2.V_cur_sub_comp)))
            have hV_c : ∀ c, (#((st₂ σ).V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ) := by
              intro c
              have hsubV : (st₂ σ).V_seen ⊆
                  ((res σ).1.V_seen \ (emptyStubState (deg n)).V_seen) ∪
                    ((st₂ σ).V_seen \ (res σ).1.V_seen) := by
                intro x hx
                by_cases hxr : x ∈ (res σ).1.V_seen
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxr, by simp⟩)
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxr⟩)
              have hcard_tot : #((st₂ σ).V_seen.filter (·.1 = c)) ≤ R_att * (T₁ + 1) + N₂ :=
                (Finset.card_filter_le _ _).trans ((Finset.card_le_card hsubV).trans
                  ((Finset.card_union_le _ _).trans (Nat.add_le_add hspec.2.2.2.1
                    (runSteps_bounds N₂ stop0 σ (res σ).1).2.2.2.2.1)))
              exact ((Nat.cast_le (α := ℝ)).mpr hcard_tot).trans (by
                push_cast; linarith [hVc0 c, show (#((emptyStubState (deg n)).V_seen.filter
                  (·.1 = c)) : ℝ) = 0 by simp])
            exact ⟨v₀, hres, hv₀_i, hm23_le, hV_c⟩
    · exact .inl (.inl (.inl hbal))
  have hE0_le : μ.real E₀ ≤ 1 := measureReal_le_one
  have hCerr_m : C_err * (m n : ℝ) ^ (-(K_exp + 1)) ≤ (m n : ℝ) ^ (-K_exp) := by
    have hCm : C_err ≤ (m n : ℝ) := (le_max_right (2 : ℝ) C_err).trans hm_ge
    rw [show -(K_exp + 1) = (-1 : ℝ) + -K_exp by ring, Real.rpow_add hm_pos, Real.rpow_neg_one,
      ← mul_assoc]
    refine mul_le_of_le_one_left (Real.rpow_nonneg hm_pos.le _) ?_
    rw [← div_eq_mul_inv, div_le_one hm_pos]; exact hCm
  have hGc_le : μ.real Gᶜ ≤ (m n : ℝ) ^ (-K_exp) := by
    have hu := (measureReal_mono hGc_sub (measure_ne_top μ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
    have hq_nn : (0 : ℝ) ≤ (1 - q_root)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hq.2).le
    have hb_sum : μ.real Gᶜ ≤ C_err * (m n : ℝ) ^ (-(K_exp + 1)) := by
      have hr1' : μ.real (E₀ ∩ {σ | (res σ).2 = none}) ≤ (m n : ℝ) ^ (-(K_exp + 1)) :=
        hr1.trans ((mul_le_mul_of_nonneg_right hq_pow measureReal_nonneg).trans
          (mul_le_of_le_one_right (Real.rpow_nonneg hm_pos.le _) hE0_le))
      have hr2' : μ.real (E₀ ∩ {σ | ∃ v, (res σ).2 = some v ∧ (res σ).1.totalQueue < q_thresh}) ≤
          (1 / (1 - q_root)) * (m n : ℝ) ^ (-(K_exp + 1)) :=
        hr2.trans (mul_le_of_le_one_right (by
          have : 0 ≤ 1 / (1 - q_root) := by simpa [one_div] using hq_nn
          positivity) hE0_le)
      have hr3' : μ.real (E₀ ∩ {σ | ∃ v, (res σ).2 = some v ∧ q_thresh ≤ (res σ).1.totalQueue ∧
          ((st₂ σ).totalQueue = 0 ∨ #(st₂ σ).V_cur < M_target)}) ≤
          (2 / (1 - q_root)) * (m n : ℝ) ^ (-(K_exp + 1)) :=
        hr3.trans (mul_le_of_le_one_right (by
          have : 0 ≤ 2 / (1 - q_root) := mul_nonneg (by norm_num) hq_nn
          positivity) hE0_le)
      calc μ.real Gᶜ
          ≤ (m n : ℝ) ^ (-(K_exp + 1)) + (m n : ℝ) ^ (-(K_exp + 1)) +
              (1 / (1 - q_root)) * (m n : ℝ) ^ (-(K_exp + 1)) +
              (2 / (1 - q_root)) * (m n : ℝ) ^ (-(K_exp + 1)) := by
            linarith [hu, hr1', hr2', hr3', hbal_n]
        _ = C_err * (m n : ℝ) ^ (-(K_exp + 1)) := by dsimp [C_err]; ring
    exact hb_sum.trans hCerr_m
  have hcompl : μ.real G + μ.real Gᶜ = 1 := probReal_add_probReal_compl .of_discrete
  linarith

end RepeatExploreProb

end Papers.arxiv_2108_04112

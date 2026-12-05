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

public import Papers.arxiv_2108_04112.SubtreeSeedSpread

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Repaired Proposition 4.6: Multi-Probe Subtree Coupling and Witness Frontier (`SubtreeCoupling`)

This module builds on `SubtreeSeedSpread` (`exists_seed_to_spread_fiber`) to establish repaired
Proposition 4.6 (``) and the compartment-level
unexposed witness stub frontier supporting Section 4.2 of Ivan Kryven and Rik Versendaal, *Giant
component in the configuration model under geometric constraints* (`arXiv:2108.04112v2`), under
standard Lean axioms:

1. `exists_vertex_spreading_through_compartments` (repaired Proposition 4.6, per-vertex active-set
   form): for all sufficiently large step scales `β_step ≥ β₀`, `c_grow ≥ c₀`, the unconditioned
   active-frontier event `Active := {σ | K_seed ≤ (st_seed σ).Q_cur.length}` from any `v ∈ C_i^n`
   with `1 ≤ deg n v` has uniform non-vanishing probability `p_act ≤ μ.real Active`, and on
   `Active` the component satisfies `#(C_v ∩ C_{c_target}^n) ≥ ε m(n)^{2/3 - τ}` outside
   stretched-exponential probability `3 exp(-(log 2 / 8) m(n)^{2/3 - τ/2}) * μ.real Active`
   across the full range `0 < τ < 2/3`.
2. `localSpreadExplore_spec`: deterministic structural, agreement, determinism, and witness
   specification for `localSpreadExplore` on macroscopically balanced matchings.
3. `exists_local_spread_fiber`: compartment-level `localSpreadExplore` bound combining repaired
   Proposition 4.5 (`exists_local_seed_fiber`) with `exists_seed_to_spread_fiber`.

## Main declarations

- `Papers.arxiv_2108_04112.exists_vertex_spreading_through_compartments`
- `Papers.arxiv_2108_04112.localSpreadExplore_spec`
- `Papers.arxiv_2108_04112.exists_local_spread_fiber`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112v2`, Section 4.2 ``, L1332–1415):
- Repaired Proposition 4.6 (``):
  `exists_vertex_spreading_through_compartments`, `exists_local_spread_fiber`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 1. Repaired Proposition 4.6 (`exists_vertex_spreading_through_compartments` and
`exists_local_spread_fiber`) -/

section RepairedProp46

private lemma log_pow_div_rpow_tendsto_zero (p : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ p / x ^ α) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 p one_ne_zero).comp
    (tendsto_rpow_atTop hα)
  simp only [one_mul, add_zero] at h1
  refine Tendsto.congr' ?_ ((h1.const_mul (α ^ p)⁻¹).trans (by simp))
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  rw [Real.log_rpow (zero_lt_one.trans hx), mul_pow]
  have hne : α ^ p ≠ 0 := pow_ne_zero p hα.ne'
  field_simp [hne]

private lemma max_one_ceil_rpow_le {x α : ℝ} (hx : 1 ≤ x) (hα : 0 ≤ α) :
    ((max 1 (Nat.ceil (x ^ α)) : ℕ) : ℝ) ≤ 2 * x ^ α := by
  have h1 : (1 : ℝ) ≤ x ^ α := Real.one_le_rpow hx hα
  have hc : 1 ≤ Nat.ceil (x ^ α) := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one h1)).ne'
  rw [max_eq_right hc]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le.trans (by linarith only [h1])

private lemma max_one_ceil_mul_log_le {x c : ℝ} (hx : 3 ≤ Real.log x) (hc : 0 < c) :
    ((max 1 (Nat.ceil (c * Real.log x)) : ℕ) : ℝ) ≤ 2 * (c + 1) * Real.log x := by
  push_cast
  refine max_le (by nlinarith only [hc, hx]) ?_
  have h1 := (Nat.ceil_lt_add_one (mul_nonneg hc.le (by linarith only [hx]))).le
  nlinarith only [h1, hc, hx]

private lemma card_sdiff_le_add_sdiff {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    #(Z \ X) ≤ #(Z \ Y) + #(Y \ X) :=
  (Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    by_cases hxy : x ∈ Y <;> [exact .inr ⟨hxy, hx.2⟩; exact .inl ⟨hx.1, hxy⟩]).trans
    (Finset.card_union_le _ _)

private lemma card_filter_le_add_sdiff {α : Type*} [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (X Y : Finset α) :
    #(Y.filter P) ≤ #(X.filter P) + #(Y \ X) :=
  (Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    by_cases hxX : x ∈ X <;> [exact .inl ⟨hxX, hx.2⟩; exact .inr ⟨hx.1, hxX⟩]).trans
    (Finset.card_union_le _ _)

private lemma measureReal_biUnion_inter_sum {α ι : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {I : Finset ι} {E : ι → Set α} (hdisj : (I : Set ι).PairwiseDisjoint E) (S : Set α) :
    μ.real ((⋃ s ∈ I, E s) ∩ S) = ∑ s ∈ I, μ.real (E s ∩ S) := by
  rw [Set.iUnion₂_inter]
  exact measureReal_biUnion_finset (fun s₁ hs₁ s₂ hs₂ hne ↦
    (hdisj hs₁ hs₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)

private lemma torusLeeDist_add_one_le_sqrt {d k : ℕ} [NeZero k]
    {i c_root c_target : CompartmentIdx d k} {B T_2 : ℕ} {c_dist x : ℝ}
    (hd1 : ProbabilityTheory.torusLeeDist i c_root ≤ B)
    (hd_ic : (ProbabilityTheory.torusLeeDist i c_target : ℝ) ≤ c_dist * Real.log x)
    (hroom : ((B + 1 : ℕ) : ℝ) + c_dist * Real.log x ≤ Real.sqrt (T_2 : ℝ)) :
    ((ProbabilityTheory.torusLeeDist c_root c_target + 1 : ℕ) : ℝ) ≤ Real.sqrt (T_2 : ℝ) := by
  have ht := ProbabilityTheory.torusDist_triangle c_root i c_target
  rw [ProbabilityTheory.torusDist_comm c_root i] at ht
  have hle : ((ProbabilityTheory.torusLeeDist c_root c_target + 1 : ℕ) : ℝ) ≤
      ((B + 1 : ℕ) : ℝ) + (ProbabilityTheory.torusLeeDist i c_target : ℝ) := by
    exact_mod_cast (show ProbabilityTheory.torusLeeDist c_root c_target + 1 ≤
      (B + 1) + ProbabilityTheory.torusLeeDist i c_target by omega)
  linarith only [hle, hd_ic, hroom]

private lemma seed_probe_headroom_le {x τ c_grow : ℝ} (hx1 : 1 ≤ x) (hlog3 : 3 ≤ Real.log x)
    (hlog_rp : Real.log x ≤ x ^ (τ / 16)) (hτ0 : 0 < τ) (hτ1 : τ < 2 / 3) (hc : 0 < c_grow) :
    let G_grow := max 1 (Nat.ceil (c_grow * Real.log x))
    let K_seed := 2 * max 1 (Nat.ceil (x ^ ((2 : ℝ) / 3 - τ / 8)))
    let K_probe := max 1 (Nat.ceil (x ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
    let L_cap := max 1 (Nat.ceil (x ^ (τ / 8)))
    (G_grow : ℝ) * (K_seed : ℝ) + ((K_probe * L_cap : ℕ) : ℝ) ≤
      (8 * (c_grow + 1) + 4) * x ^ ((2 : ℝ) / 3 - τ / 16) := by
  intro G_grow K_seed K_probe L_cap
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hG_ub := (max_one_ceil_mul_log_le hlog3 hc).trans
    (mul_le_mul_of_nonneg_left hlog_rp (by positivity))
  have hKs_ub : (K_seed : ℝ) ≤ 4 * x ^ ((2 : ℝ) / 3 - τ / 8) := by
    dsimp only [K_seed]; rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (max_one_ceil_rpow_le hx1 (by linarith)) zero_le_two).trans_eq
      (by ring)
  have hGK : (G_grow : ℝ) * (K_seed : ℝ) ≤ 8 * (c_grow + 1) * x ^ ((2 : ℝ) / 3 - τ / 16) := by
    calc (G_grow : ℝ) * (K_seed : ℝ)
        ≤ (2 * (c_grow + 1) * x ^ (τ / 16)) * (4 * x ^ ((2 : ℝ) / 3 - τ / 8)) :=
          mul_le_mul hG_ub hKs_ub (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (c_grow + 1) * (x ^ (τ / 16) * x ^ ((2 : ℝ) / 3 - τ / 8)) := by ring
      _ = 8 * (c_grow + 1) * x ^ ((2 : ℝ) / 3 - τ / 16) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hKL : ((K_probe * L_cap : ℕ) : ℝ) ≤ 4 * x ^ ((2 : ℝ) / 3 - τ / 16) := by
    rw [Nat.cast_mul]
    calc (K_probe : ℝ) * (L_cap : ℝ)
        ≤ (2 * x ^ ((2 : ℝ) / 3 - 3 * τ / 8)) * (2 * x ^ (τ / 8)) :=
          mul_le_mul (max_one_ceil_rpow_le hx1 (by linarith))
            (max_one_ceil_rpow_le hx1 (by positivity)) (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (x ^ ((2 : ℝ) / 3 - 3 * τ / 8) * x ^ (τ / 8)) := by ring
      _ = 4 * x ^ ((2 : ℝ) / 3 - τ / 4) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
      _ ≤ 4 * x ^ ((2 : ℝ) / 3 - τ / 16) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
            (by norm_num)
  linarith only [hGK, hKL]

private lemma card_comp_inter_ge_of_multiProbeInv {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {v₀ : CompartmentVertex d k m} {T_2 L_cap : ℕ} {c_target : CompartmentIdx d k}
    {st_seed : StubState deg} {r : ℕ} {ms : StubState deg × Finset (SimpleGraph.HalfEdge deg)}
    (hmp : MultiProbeInv σ v₀ T_2 L_cap c_target st_seed r ms) :
    #(ms.2 \ ms.1.A) ≤ #(componentFinset σ v₀ ∩ compartmentFinset d k m c_target) := by
  rw [← Finset.card_image_of_injOn (hmp.W_inj.mono (Finset.coe_subset.mpr Finset.sdiff_subset))]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
  obtain ⟨hct, _, hcomp, _⟩ := hmp.W_spec w (Finset.sdiff_subset hw)
  exact Finset.mem_inter.mpr ⟨hcomp, mem_compartmentFinset.mpr hct⟩

private lemma hm_top_of_hkmn_poly_sc {d : ℕ} {k m : ℕ → ℕ}
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := by
  obtain ⟨κ, hκ⟩ := hm_poly; rw [tendsto_atTop_atTop]; intro M
  obtain ⟨N, hN⟩ := ((hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))).and
    ((hκ.eventually (gt_mem_nhds one_pos)).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop ((max M 1) ^ κ)))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hball, hdiv1, hbig⟩
  rw [Real.dist_eq, abs_lt] at hball
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by
    by_contra hle; have h0 : (m n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    simp [h0] at hball; linarith
  by_contra hltM
  exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((not_le.mp hltM).le.trans (le_max_left M 1)) κ)
    (hbig.trans ((div_lt_one (pow_pos hm_pos κ)).mp hdiv1))

private lemma balSet_runSteps_pos_lt_queue_le {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {θ δ_exp s_step ρ_step : ℝ}
    (hs0 : 0 < s_step) (hs1 : s_step ≤ 1) (hρ0 : 0 ≤ ρ_step)
    (hstep_W : ∀ st : StubState deg, StubInv st →
      (∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ},
        (fun s : StubState deg ↦ if s.totalQueue = 0 then (0 : ℝ) else s_step ^ (s.totalQueue : ℤ))
          (if decide (st.totalQueue =
            0) then st else stubStep σ st) ∂(compartmentModelMeasure deg) ≤
        ρ_step * (if st.totalQueue = 0 then (0 : ℝ) else s_step ^ (st.totalQueue : ℤ)) *
          (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ})
    (T₁ q_thresh : ℕ) {st_a : StubState deg} (hinv_a : StubInv st_a) (hq_pos : 1 ≤ st_a.totalQueue)
    (hV_a : ∀ c, (#(st_a.V_seen.filter (·.1 = c)) : ℝ) + (T₁ : ℝ) ≤ δ_exp * (m : ℝ)) :
    let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
    let μ := compartmentModelMeasure deg
    let E_a := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st_a.A st_a.f σ}
    let st₁ := fun σ ↦ runSteps T₁ stop0 σ st_a
    μ.real (E_a ∩ {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) ≤
      (ρ_step ^ T₁ / s_step ^ q_thresh) * μ.real E_a := by
  intro stop0 μ E_a st₁
  let step := fun σ s ↦ if stop0 s then s else stubStep σ s
  let W_s := fun s : StubState deg ↦
    if s.totalQueue = 0 then (0 : ℝ) else s_step ^ (s.totalQueue : ℤ)
  let P_inv (j : ℕ) (st : StubState deg) : Prop :=
    StubInv st ∧ st_a.V_seen ⊆ st.V_seen ∧ #(st.V_seen \ st_a.V_seen) ≤ j
  have hP_step : ∀ j < T₁, ∀ σ st, P_inv j st → IsMacroBalancedMatching deg θ σ →
      AgreesOn st.A st.f σ → P_inv (j + 1) (step σ st) := fun _ _ σ st ⟨hi, hsub, hc⟩ hb ha ↦ by
    have hσ_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
      (isMacroBalancedMatching_iff.mp hb).1).1).1
    dsimp only [step]; split_ifs
    · exact ⟨hi, hsub, hc.trans (Nat.le_succ _)⟩
    · have hrv : st.rolloverGen.V_seen = st.V_seen := by
        rw [StubState.rolloverGen_def]; split_ifs <;> rfl
      have hsr : st.V_seen ⊆ (stubStep σ st).V_seen := by
        rw [stubStep_def]; simpa [hrv] using V_seen_subset_popQCurStep σ st.rolloverGen
      have hcr : #((stubStep σ st).V_seen \ st.V_seen) ≤ 1 := by
        rw [stubStep_def]; simpa [hrv] using card_V_seen_sdiff_popQCurStep_le σ st.rolloverGen
      have htri := card_sdiff_le_add_sdiff st_a.V_seen st.V_seen (stubStep σ st).V_seen
      exact ⟨hi.stubStep hσ_inv ha, hsub.trans hsr, by omega⟩
  have hA_step : ∀ j < T₁, ∀ σ st, P_inv j st → IsMacroBalancedMatching deg θ σ →
      AgreesOn st.A st.f σ → st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
      AgreesOn (step σ st).A (step σ st).f σ ∧ (∀ σ', IsMacroBalancedMatching deg θ σ' →
        AgreesOn (step σ st).A (step σ st).f σ' → step σ' st = step σ st) :=
    fun _ _ _ _ ⟨hi, _, _⟩ hb ha ↦ stubStep_agrees_bundle stop0 ((isAllowedPartialMatching_iff.mp
      (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1) hi ha
  have hV_j : ∀ j < T₁, ∀ st, P_inv j st →
      ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ) := fun _ _ st ⟨_, _, hc⟩ c ↦ by
    have hc1 := card_filter_le_add_sdiff (·.1 = c) st_a.V_seen st.V_seen
    exact ((Nat.cast_le (α := ℝ)).mpr (by omega : #(st.V_seen.filter (·.1 = c)) ≤
      #(st_a.V_seen.filter (·.1 = c)) + T₁)).trans (by push_cast; exact hV_a c)
  have hint : ∫ σ in E_a, W_s (st₁ σ) ∂μ ≤ ρ_step ^ T₁ * W_s st_a * μ.real E_a := by
    simpa [E_a, μ, step, st₁, runSteps_def] using balSet_supermartingale_steps hρ0 T₁ step
      (fun _ s ↦ W_s s) P_inv hP_step hA_step (fun j hj st hP _ ↦ hstep_W st hP.1 (hV_j j hj st hP))
      T₁ 0 (zero_add T₁).le st_a ⟨hinv_a, Finset.Subset.rfl, by simp⟩
  have hWs_le1 : W_s st_a ≤ 1 := by
    dsimp only [W_s]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zpow_natCast]
    exact pow_le_one₀ hs0.le hs1
  have hmark := integral_balSet_le_of_nonneg_weight (deg := deg) (E := E_a)
    {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh} (pow_pos hs0 q_thresh)
    (W := fun σ ↦ W_s (st₁ σ))
    (fun _ _ ↦ by dsimp only [W_s]; split_ifs <;> [exact le_rfl; exact zpow_nonneg hs0.le _])
    fun _ hσ ↦ by
      dsimp only [W_s]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ.2.1.ne', zpow_natCast]
      exact pow_le_pow_of_le_one hs0.le hs1 hσ.2.2.le
  refine hmark.trans ((div_le_div_of_nonneg_right (hint.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hWs_le1 (pow_nonneg hρ0 _)) measureReal_nonneg))
    (pow_pos hs0 q_thresh).le).trans ?_)
  rw [mul_one, mul_div_right_comm]

/-- **Repaired Proposition 4.6 (per-vertex active-frontier spreading)**: under the degree-sequence
and polynomial-compartment-size assumptions, for every `τ ∈ (0, 2/3)`, `ε > 0`, and `c_dist > 0`,
there exist universal step-scale thresholds `β₀, c₀ > 0` and a uniform positive probability
`p_act > 0` such that for all `β_step ≥ β₀` and `c_grow ≥ c₀`, eventually in `n`, for every
starting vertex `v ∈ C_i^n` with `1 ≤ deg n v` and every target compartment `c_target` within
torus distance `c_dist * log m(n)` of `i`, the unconditioned active-frontier event
`Active := {σ | K_seed ≤ (st_seed σ).Q_cur.length}` has non-vanishing probability
`p_act ≤ μ.real Active`, and on `Active` the component `C_v` contains at least
`ε * m(n)^{2/3 - τ}` vertices in `C_{c_target}^n` outside stretched-exponential probability
`3 * exp(-(log 2 / 8) * m(n)^{2/3 - τ/2}) * μ.real Active`. -/
theorem exists_vertex_spreading_through_compartments {d : ℕ} (hd : 1 ≤ d)
    {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0))
    {τ ε c_dist : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 2 / 3) (hε : 0 < ε) (hc_dist : 0 < c_dist) :
    ∃ β₀ > 0, ∃ c₀ > 0, ∃ p_act > 0, ∀ β_step ≥ β₀, ∀ c_grow ≥ c₀, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      let T₁ := max 1 (Nat.ceil (β_step * Real.log (m n : ℝ)))
      let G_grow := max 1 (Nat.ceil (c_grow * Real.log (m n : ℝ)))
      let K_seed := 2 * max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 8)))
      let stop0 := fun s : StubState (deg n) ↦ decide (s.totalQueue = 0)
      let μ := compartmentModelMeasure (deg n)
      ∀ (i c_target : CompartmentIdx d (k n)),
        (ProbabilityTheory.torusLeeDist i c_target : ℝ) ≤ c_dist * Real.log (m n : ℝ) →
        ∀ v ∈ compartmentFinset d (k n) (m n) i, 1 ≤ deg n v →
          let st_seed := fun σ ↦ growRounds K_seed G_grow σ
            (runSteps T₁ stop0 σ (StubState.init (deg n) v))
          let Active := {σ | K_seed ≤ (st_seed σ).Q_cur.length}
          p_act ≤ μ.real Active ∧
          μ.real (Active ∩ {σ |
            (#(componentFinset σ v ∩ compartmentFinset d (k n) (m n) c_target) : ℝ) <
              ε * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ)}) ≤
            3 * Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) *
              μ.real Active := by
  have hm_top := hm_top_of_hkmn_poly_sc hkmn hm_poly
  obtain ⟨κ, hκ⟩ := hm_poly
  obtain ⟨B_max, ν_sub, hB2, _, hνB, _, hsup, θ, δ_exp, ε_A, ε_coll, q_root, s_step, ρ_step,
    hθ, hδ_pos, _, _, hεc, hq, hs, hρ, hdrift4, hμD_pos, N₀, hprop⟩ :=
    exists_truncated_sizeBiased_offspring hd hconv hmgf hsuper hk_top hm_top
  obtain ⟨η', hη1, hη32, θ_g, hθg, hmgf_le⟩ :=
    exist_growth_rate_params_three ν_sub hνB hεc.1.le (by linarith [hεc.2])
      (by linarith [hεc.1, hdrift4])
  let η'' : ℝ := (1 + η') / 2
  have hη''1 : 1 < η'' := by dsimp [η'']; linarith
  have hη''_lt : η'' < η' := by dsimp [η'']; linarith
  have hs0 : 0 < s_step := hq.1.trans hs.1
  have hlogρ_neg : Real.log ρ_step < 0 := Real.log_neg hρ.1 hρ.2
  have hlogη_pos : 0 < Real.log η'' := Real.log_pos hη''1
  let c_q : ℝ := 4 / (θ_g * (η' - η''))
  have hc_q : 0 < c_q := div_pos (by norm_num) (mul_pos hθg (sub_pos.mpr hη''_lt))
  let β₀ : ℝ := (2 + c_q * (-Real.log s_step)) / (-Real.log ρ_step)
  have hβ₀ : 0 < β₀ := div_pos (by linarith [mul_pos hc_q (neg_pos.mpr (Real.log_neg hs0 hs.2))])
    (neg_pos.mpr hlogρ_neg)
  let c₀ : ℝ := 2 / Real.log η''; let p_act : ℝ := (1 - q_root) / 2
  have hc₀ : 0 < c₀ := div_pos zero_lt_two hlogη_pos
  have hp_act : 0 < p_act := half_pos (sub_pos.mpr hq.2)
  obtain ⟨C_bal, hCbal_pos, c_bal, hcbal_pos, hbal_ev⟩ :=
    exists_macroBalancedMatching_prob hd hconv (integrable_moments_of_exp hmgf).1 hμD_pos hk_top hθ
  have hbal_ev2 : ∀ᶠ n in atTop,
      (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ≤
        ((1 - q_root) / 8) * Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) := by
    have hpow_exp : Tendsto (fun x : ℝ ↦ (2 * C_bal) * (x ^ κ * Real.exp (-(c_bal / 2) * x)))
        atTop (𝓝 0) := by
      have hc2 : 0 < c_bal / 2 := half_pos hcbal_pos
      have hb := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero κ).comp
        (Tendsto.const_mul_atTop hc2 tendsto_id)
      have h0 : Tendsto (fun x : ℝ ↦ (2 * C_bal * (c_bal / 2)⁻¹ ^ κ) *
          ((c_bal / 2 * x) ^ κ * Real.exp (-(c_bal / 2 * x)))) atTop (𝓝 0) := by
        simpa using hb.const_mul (2 * C_bal * (c_bal / 2)⁻¹ ^ κ)
      refine h0.congr fun x ↦ ?_
      rw [mul_pow, ← neg_mul]
      calc (2 * C_bal * (c_bal / 2)⁻¹ ^ κ) *
            ((c_bal / 2) ^ κ * x ^ κ * Real.exp (-(c_bal / 2) * x))
          = 2 * C_bal * (((c_bal / 2)⁻¹ * (c_bal / 2)) ^ κ *
              (x ^ κ * Real.exp (-(c_bal / 2) * x))) := by rw [mul_pow]; ring
        _ = 2 * C_bal * (x ^ κ * Real.exp (-(c_bal / 2) * x)) := by
            rw [inv_mul_cancel₀ hc2.ne', one_pow, one_mul]
    filter_upwards [hbal_ev,
      hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)),
      hκ.eventually (gt_mem_nhds one_pos), hm_top.eventually_ge_atTop 1, eventually_ge_atTop 1,
      (hpow_exp.comp hm_top).eventually
        (gt_mem_nhds (div_pos (sub_pos.mpr hq.2) (by norm_num : (0 : ℝ) < 8))),
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 : ℝ) / 3 + τ / 2)).comp hm_top).eventually
        (gt_mem_nhds (div_pos (half_pos hcbal_pos) (by positivity : 0 < Real.log 2 / 8)))]
      with n hbal hball hdiv1 hm1 hn1 hsmall hstr_n
    dsimp only [Function.comp_apply] at hsmall hstr_n
    rw [Real.dist_eq, abs_lt] at hball
    have hx_pos : (0 : ℝ) < (m n : ℝ) := by linarith only [hm1]
    have hk_le : (k n : ℝ) ^ d ≤ 2 * (m n : ℝ) ^ κ := by
      have h1 : (k n : ℝ) ^ d * (m n : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) :=
        ((div_lt_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ))).mp
          (by linarith only [hball.2])).le
      have h2 : (k n : ℝ) ^ d ≤ 2 * (n : ℝ) := by
        nlinarith only [h1, hm1, show (0 : ℝ) ≤ (k n : ℝ) ^ d by positivity]
      exact h2.trans (mul_le_mul_of_nonneg_left
        (((div_lt_one (pow_pos hx_pos κ)).mp hdiv1).le) zero_le_two)
    have hstr_le : (Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2) ≤
        (c_bal / 2) * (m n : ℝ) := by
      have h1 : (m n : ℝ) ^ (-((1 : ℝ) / 3 + τ / 2)) * (Real.log 2 / 8) ≤ c_bal / 2 :=
        ((lt_div_iff₀ (by positivity : 0 < Real.log 2 / 8)).mp hstr_n).le
      have hpow_eq : (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2) =
          (m n : ℝ) * (m n : ℝ) ^ (-((1 : ℝ) / 3 + τ / 2)) := by
        rw [show (2 : ℝ) / 3 - τ / 2 = 1 + (-((1 : ℝ) / 3 + τ / 2)) by ring,
          Real.rpow_add hx_pos, Real.rpow_one]
      rw [hpow_eq]
      nlinarith only [h1, hx_pos]
    calc (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ}
        ≤ C_bal * (2 * (m n : ℝ) ^ κ) * Real.exp (-c_bal * (m n : ℝ)) :=
          hbal.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk_le hCbal_pos.le) (Real.exp_pos _).le)
      _ = ((2 * C_bal) * ((m n : ℝ) ^ κ * Real.exp (-(c_bal / 2) * (m n : ℝ)))) *
            Real.exp (-(c_bal / 2) * (m n : ℝ)) := by
          rw [show Real.exp (-c_bal * (m n : ℝ)) = Real.exp (-(c_bal / 2) * (m n : ℝ)) *
            Real.exp (-(c_bal / 2) * (m n : ℝ)) by rw [← Real.exp_add]; congr 1; ring]; ring
      _ ≤ ((1 - q_root) / 8) *
            Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) :=
          mul_le_mul hsmall.le (Real.exp_le_exp.mpr (by linarith only [hstr_le]))
            (Real.exp_pos _).le (by linarith [hq.2])
  refine ⟨β₀, hβ₀, c₀, hc₀, p_act, hp_act, fun β_step hβ_ge c_grow hc_ge ↦ ?_⟩
  have hβ_pos : 0 < β_step := hβ₀.trans_le hβ_ge; have hc_pos : 0 < c_grow := hc₀.trans_le hc_ge
  let C_dist : ℝ := 2 * (β_step + 1) + 2 * (c_grow + 1) + c_dist + 4
  have hC_dist_pos : 0 < C_dist := by dsimp only [C_dist]; positivity
  obtain ⟨N_sp, hsp⟩ := exists_seed_to_spread_fiber hd hconv hμD_pos ν_sub hB2 hνB hsup hm_top
    ⟨N₀, fun n hn ↦ let h := hprop n hn; ⟨h.1, h.2.1, h.2.2.1, fun i A f V h' hf hA hV hh' ↦
      ⟨(h.2.2.2 i A f V h' hf hA hV hh').1, (h.2.2.2 i A f V h' hf hA hV hh').2.2.2.2.2⟩⟩⟩
    τ C_dist hτ0 hτ1 hC_dist_pos
  have hev_room : ∀ᶠ n : ℕ in atTop,
      let x := (m n : ℝ)
      let T₁ := max 1 (Nat.ceil (β_step * Real.log x))
      let G_grow := max 1 (Nat.ceil (c_grow * Real.log x))
      let K_seed := 2 * max 1 (Nat.ceil (x ^ ((2 : ℝ) / 3 - τ / 8)))
      let L_cap := max 1 (Nat.ceil (x ^ (τ / 8)))
      let K_probe := max 1 (Nat.ceil (x ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
      let T_2 := max 1 (Nat.ceil ((C_dist * Real.log x) ^ 2))
      let q_thresh := max 1 (Nat.ceil (c_q * Real.log x))
      (1 + (T₁ : ℝ) + (G_grow : ℝ) * (K_seed : ℝ) + ((K_probe * L_cap : ℕ) : ℝ) ≤ δ_exp * x) ∧
      ((T₁ + G_grow + 1 : ℕ) : ℝ) + c_dist * Real.log x ≤ Real.sqrt (T_2 : ℝ) ∧
      ε * x ^ ((2 : ℝ) / 3 - τ) ≤ (1 / 2 : ℝ) * x ^ ((2 : ℝ) / 3 - τ / 2) ∧
      ρ_step ^ T₁ / s_step ^ q_thresh ≤ x⁻¹ ∧
      (K_seed : ℝ) ≤ η'' ^ (G_grow - 1) * ((q_thresh : ℝ) / 2) ∧
      (G_grow : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2)) ≤ x⁻¹ ∧
      2 * x⁻¹ ≤ (1 - q_root) / 8 := by
    let C_bud : ℝ := 2 * (β_step + 1) + 8 * (c_grow + 1) + 6
    have hC_bud_pos : 0 < C_bud := by dsimp only [C_bud]; positivity
    let M_lo : ℝ := max (Real.exp 3) (max (1 / s_step) (max (8 * η'') (16 / (1 - q_root))))
    filter_upwards [hm_top.eventually_ge_atTop M_lo,
      ((log_pow_div_rpow_tendsto_zero 1 (by positivity : 0 < τ / 16)).comp hm_top).eventually
        (gt_mem_nhds one_pos),
      ((log_pow_div_rpow_tendsto_zero 1 one_pos).comp hm_top).eventually
        (gt_mem_nhds (inv_pos.mpr (by positivity : 0 < 2 * (c_grow + 1)))),
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 : ℝ) / 3 + τ / 16)).comp hm_top).eventually
        (gt_mem_nhds (div_pos hδ_pos hC_bud_pos)),
      ((tendsto_rpow_neg_atTop (by positivity : 0 < τ / 2)).comp hm_top).eventually
        (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hε))]
      with n hm_big hlog_sm hlog_g hr_bud hr_eps
    intro x T₁ G_grow K_seed L_cap K_probe T_2 q_thresh
    have hm_e3 : Real.exp 3 ≤ x := (le_max_left _ _).trans hm_big
    have hs_inv_le : s_step⁻¹ ≤ x := by
      simpa [one_div] using (le_max_left _ _).trans ((le_max_right _ _).trans hm_big)
    have h8η_le : 8 * η'' ≤ x :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm_big))
    have h16q_le : 16 / (1 - q_root) ≤ x :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm_big))
    have hx_ge4 : (4 : ℝ) ≤ x := by linarith only [hm_e3, Real.add_one_le_exp (3 : ℝ)]
    have hx_pos : 0 < x := by linarith only [hx_ge4]
    have hx1 : (1 : ℝ) ≤ x := by linarith only [hx_ge4]
    have hlog_ge3 : (3 : ℝ) ≤ Real.log x := by
      rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hm_e3
    have hT1_ub := max_one_ceil_mul_log_le hlog_ge3 hβ_pos
    have hG_ub := max_one_ceil_mul_log_le hlog_ge3 hc_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Function.comp_def] at hlog_sm hr_bud; rw [pow_one] at hlog_sm
      have hlog_rp : Real.log x ≤ x ^ (τ / 16) := by
        linarith only [(div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos _)).mp hlog_sm]
      have hmid := seed_probe_headroom_le hx1 hlog_ge3 hlog_rp hτ0 hτ1 hc_pos
      have h1_le := Real.one_le_rpow hx1 (by linarith : (0 : ℝ) ≤ (2 : ℝ) / 3 - τ / 16)
      have hT1_rp := hT1_ub.trans (mul_le_mul_of_nonneg_left (hlog_rp.trans
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : τ / 16 ≤ (2 : ℝ) / 3 - τ / 16)))
        (by positivity))
      have htot : 1 + (T₁ : ℝ) + (G_grow : ℝ) * (K_seed : ℝ) + ((K_probe * L_cap : ℕ) : ℝ) ≤
          C_bud * x ^ ((2 : ℝ) / 3 - τ / 16) := by
            dsimp only [C_bud]; nlinarith only [h1_le, hT1_rp, hmid]
      refine htot.trans ?_
      rw [show x ^ ((2 : ℝ) / 3 - τ / 16) = x * x ^ (-((1 : ℝ) / 3 + τ / 16)) by
        rw [show (2 : ℝ) / 3 - τ / 16 = 1 + (-((1 : ℝ) / 3 + τ / 16)) by ring,
          Real.rpow_add hx_pos, Real.rpow_one]]
      have hr_bud' := (lt_div_iff₀ hC_bud_pos).mp hr_bud
      dsimp only [x] at hx_pos ⊢; nlinarith only [hr_bud', hx_pos]
    · push_cast
      refine le_trans ?_
        ((Real.sqrt_sq (mul_nonneg hC_dist_pos.le (by linarith only [hlog_ge3]))).symm.trans_le
          (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))))
      dsimp only [C_dist]
      have hT1_ub' : (T₁ : ℝ) ≤ 2 * (β_step + 1) * Real.log x := hT1_ub
      have hG_ub' : (G_grow : ℝ) ≤ 2 * (c_grow + 1) * Real.log x := hG_ub
      linarith only [hT1_ub', hG_ub', hlog_ge3]
    · dsimp only [Function.comp_def] at hr_eps
      rw [show x ^ ((2 : ℝ) / 3 - τ) = x ^ ((2 : ℝ) / 3 - τ / 2) * x ^ (-(τ / 2)) by
        rw [← Real.rpow_add hx_pos]; congr 1; ring]
      nlinarith only [mul_le_mul_of_nonneg_right ((lt_div_iff₀ hε).mp hr_eps).le
        (Real.rpow_nonneg hx_pos.le ((2 : ℝ) / 3 - τ / 2))]
    · have hq_le : (q_thresh : ℝ) ≤ 1 + c_q * Real.log x := by
        dsimp [q_thresh]; push_cast
        have hnn := mul_nonneg hc_q.le (by linarith only [hlog_ge3] : 0 ≤ Real.log x)
        exact max_le (by linarith only [hnn]) ((Nat.ceil_lt_add_one hnn).le.trans (by linarith))
      have hT1_ge := (mul_le_mul_of_nonneg_right hβ_ge (by linarith only [hlog_ge3])).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
      rw [← Real.rpow_natCast s_step, ← Real.rpow_natCast ρ_step]
      calc ρ_step ^ (T₁ : ℝ) / s_step ^ (q_thresh : ℝ)
          ≤ ρ_step ^ (β₀ * Real.log x) / s_step ^ (1 + c_q * Real.log x) :=
            div_le_div₀ (Real.rpow_nonneg hρ.1.le _)
              (Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le hT1_ge)
              (Real.rpow_pos_of_pos hs0 _) (Real.rpow_le_rpow_of_exponent_ge hs0 hs.2.le hq_le)
        _ = s_step⁻¹ * (x ^ (-(2 : ℝ))) := by
            rw [Real.rpow_add hs0, Real.rpow_one, mul_comm s_step, ← div_div,
              div_eq_mul_inv _ s_step, mul_comm _ (s_step⁻¹), Real.rpow_def_of_pos hρ.1,
              Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hx_pos, ← Real.exp_sub]
            congr 2; dsimp [β₀]; field_simp [hlogρ_neg.ne, neg_ne_zero.mpr hlogρ_neg.ne]; ring
        _ ≤ x⁻¹ := by
            rw [show -(2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hx_pos,
              Real.rpow_neg_one, ← mul_assoc]
            exact mul_le_of_le_one_left (inv_nonneg.mpr hx_pos.le)
              (by rw [← div_eq_mul_inv, div_le_one hx_pos]; exact hs_inv_le)
    · have hK_4x : (K_seed : ℝ) ≤ 4 * x := by
        dsimp only [K_seed]; rw [Nat.cast_mul, Nat.cast_ofNat]
        have h1 := max_one_ceil_rpow_le hx1 (by linarith : (0 : ℝ) ≤ (2 : ℝ) / 3 - τ / 8)
        have h2 := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (2 : ℝ) / 3 - τ / 8 ≤ 1)
        rw [Real.rpow_one] at h2; linarith only [h1, h2]
      have hg_ge : c₀ * Real.log x - 1 ≤ ((G_grow - 1 : ℕ) : ℝ) := by
        have h1 := (mul_le_mul_of_nonneg_right hc_ge (by linarith only [hlog_ge3])).trans
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
        rw [Nat.cast_sub (le_max_left 1 _), Nat.cast_one]; linarith only [h1]
      have hη_pow : (1 / η'') * x ^ 2 ≤ η'' ^ (G_grow - 1) := by
        rw [← Real.rpow_natCast η'', Real.rpow_def_of_pos (by linarith : 0 < η'')]
        refine (show Real.exp (Real.log η'' * (c₀ * Real.log x - 1)) = (1 / η'') * x ^ 2 by
          rw [mul_sub, mul_one, Real.exp_sub, Real.exp_log (by linarith : 0 < η''),
            show Real.log η'' * (c₀ * Real.log x) = Real.log x * 2 by
              dsimp [c₀]; field_simp [hlogη_pos.ne'],
            ← Real.rpow_def_of_pos hx_pos, Real.rpow_two, div_eq_mul_inv, one_div,
              mul_comm]).symm.trans_le
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg_ge hlogη_pos.le))
      have hqt1 : (1 / 2 : ℝ) ≤ (q_thresh : ℝ) / 2 := by
        have : (1 : ℝ) ≤ (q_thresh : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ q_thresh)
        linarith only [this]
      calc (K_seed : ℝ) ≤ 4 * x := hK_4x
        _ ≤ ((1 / η'') * x ^ 2) * (1 / 2) := by
            rw [one_div]; field_simp [show η'' ≠ 0 by linarith]; nlinarith only [h8η_le, hx_pos]
        _ ≤ η'' ^ (G_grow - 1) * ((q_thresh : ℝ) / 2) :=
            mul_le_mul hη_pow hqt1 (by norm_num) (by positivity)
    · dsimp only [Function.comp_def] at hlog_g; rw [pow_one, Real.rpow_one] at hlog_g
      have hG_le_x : (G_grow : ℝ) ≤ x := hG_ub.trans (by
        have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hx_pos).mp hlog_g)
          (by positivity : 0 < 2 * (c_grow + 1))
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * (c_grow + 1) : ℝ) ≠ 0),
          one_mul] at h2; linarith only [h2])
      have hexp_p : Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2)) ≤ x⁻¹ * x⁻¹ := by
        rw [show x⁻¹ * x⁻¹ = Real.exp (Real.log x * (-2)) by
          rw [← Real.rpow_def_of_pos hx_pos, show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by ring,
            Real.rpow_add hx_pos, Real.rpow_neg_one]]
        refine Real.exp_le_exp.mpr ?_
        have hcoef : 0 ≤ θ_g * (η' - η'') / 2 := by have := sub_pos.mpr hη''_lt; positivity
        have hqt_lb : c_q * Real.log x ≤ (q_thresh : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
        calc -θ_g * (η' - η'') * ((q_thresh : ℝ) / 2)
            = -(θ_g * (η' - η'') / 2) * (q_thresh : ℝ) := by ring
          _ ≤ -(θ_g * (η' - η'') / 2) * (c_q * Real.log x) := by nlinarith only [hcoef, hqt_lb]
          _ = Real.log x * (-2) := by
              dsimp [c_q]; field_simp [(mul_pos hθg (sub_pos.mpr hη''_lt)).ne']; ring
      calc (G_grow : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_thresh : ℝ) / 2))
          ≤ x * (x⁻¹ * x⁻¹) := mul_le_mul hG_le_x hexp_p (Real.exp_pos _).le hx_pos.le
        _ = x⁻¹ := by field_simp [hx_pos.ne']
    · have h1 := (div_le_iff₀ (sub_pos.mpr hq.2)).mp h16q_le
      rw [← div_eq_mul_inv, div_le_div_iff₀ hx_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [h1]
  obtain ⟨N_rm, hN_rm⟩ := Filter.eventually_atTop.mp hev_room
  obtain ⟨N_bl, hN_bl⟩ := Filter.eventually_atTop.mp hbal_ev2
  refine ⟨max N₀ (max N_sp (max N_rm N_bl)), fun n hn ↦ ?_⟩
  obtain ⟨hk3, _, hdeg_sub, hloc⟩ := hprop n ((le_max_left _ _).trans hn)
  obtain ⟨hroom_V, hroom_dist, hroom_eps, hpow_inv, hK_eta, hG_exp, h2m_le⟩ :=
    hN_rm n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hbal_c_both :=
    hN_bl n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  obtain ⟨h2KL_le, hsp_n⟩ := hsp n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) hk3
  intro T₁ G_grow K_seed stop0 μ i c_target hdist_ic v hv hv_deg st_seed Active; classical
  let T_2 := max 1 (Nat.ceil ((C_dist * Real.log (m n : ℝ)) ^ 2))
  let L_cap := max 1 (Nat.ceil ((m n : ℝ) ^ (τ / 8)))
  let K_probe := max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
  let M_unexp := max 1 (Nat.ceil ((1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)))
  let q_thresh := max 1 (Nat.ceil (c_q * Real.log (m n : ℝ)))
  let ν_crit := criticalThinnedLaw ν_sub
  let E_bal := {σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)) | IsMacroBalancedMatching (deg n) θ σ}
  let ActBal := E_bal ∩ Active; let st₀ := StubState.init (deg n) v
  let st₁ := fun σ ↦ runSteps T₁ stop0 σ st₀
  have hv_eq : v.1 = i := mem_compartmentFinset.mp hv
  have hinv0 : StubInv st₀ := StubInv.init (deg n) v
  have hq0_pos : 1 ≤ st₀.totalQueue := by dsimp [st₀]; rwa [StubState.init_totalQueue]
  have hV0_card : #st₀.V_seen = 1 := by simp [st₀, StubState.init_def]
  have hE_emp : E_bal = {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn ∅ id σ} := by
    ext σ; simp only [E_bal, Set.mem_ofPred_eq, iff_self_and]
    exact fun _ ↦ agreesOn_iff.mpr fun _ h ↦ absurd h (Finset.notMem_empty _)
  have hE0_eq : {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st₀.A st₀.f σ} = E_bal := by
    simpa [st₀, StubState.init_def] using hE_emp.symm
  have hloc_att : ∀ (i' : CompartmentIdx d (k n)) (A : Finset (SimpleGraph.HalfEdge (deg n)))
      (f : SimpleGraph.HalfEdge (deg n) → SimpleGraph.HalfEdge (deg n))
      (V_seen : Finset (CompartmentVertex d (k n) (m n))) (h' : SimpleGraph.HalfEdge (deg n)),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m n : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ)) →
      h' ∈ unexposedComp A i' →
      (compartmentModelMeasure (deg n)).real
          ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∩
            {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
        ε_coll * (compartmentModelMeasure (deg n)).real
          {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∧
      ∀ t_base ∈ ({q_root, s_step} : Set ℝ),
        ∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ},
          t_base ^ stepDelta (deg n) σ A V_seen B_max h' ∂(compartmentModelMeasure (deg n)) ≤
          (if t_base = q_root then 1 else ρ_step) * (compartmentModelMeasure (deg n)).real
            {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} :=
    fun i' A f V h' hf hA hV hh' ↦
      ⟨(hloc i' A f V h' hf hA hV hh').2.2.2.1, (hloc i' A f V h' hf hA hV hh').2.2.2.2.1⟩
  have hV_T1 : ∀ c, (#(st₀.V_seen.filter (·.1 = c)) : ℝ) + (T₁ : ℝ) ≤ δ_exp * (m n : ℝ) :=
    fun c ↦ by
      have h1 : (#(st₀.V_seen.filter (·.1 = c)) : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq hV0_card
      linarith only [h1, show (0 : ℝ) ≤ (G_grow : ℝ) * (K_seed : ℝ) + ((K_probe * L_cap : ℕ) : ℝ)
        by positivity, hroom_V]
  have hst1_step : ∀ σ, IsMacroBalancedMatching (deg n) θ σ →
      StubInv (st₁ σ) ∧ StubCompInv σ v (st₁ σ) ∧ AgreesOn (st₁ σ).A (st₁ σ).f σ ∧
      (st₁ σ).gen ≤ T₁ ∧ #((st₁ σ).V_seen) ≤ 1 + T₁ ∧
      (∀ σ', IsMacroBalancedMatching (deg n) θ σ' →
        AgreesOn (st₁ σ).A (st₁ σ).f σ' → st₁ σ' = st₁ σ) := fun σ hbal ↦ by
    have hallow := (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
    have hcinv0 := StubCompInv.init (deg := deg n) σ v
    obtain ⟨hinv1, hagr1⟩ := StubInv.runSteps (isAllowedPartialMatching_iff.mp hallow).1 T₁ stop0
      hinv0 hcinv0.agrees
    obtain ⟨_, _, _, _, hcVs1, _, hgen1_raw⟩ := runSteps_bounds T₁ stop0 σ st₀
    have hinit_gen : st₀.gen = 0 := by dsimp only [st₀]; rw [StubState.init_def]
    have h2 := card_filter_le_add_sdiff (fun _ ↦ True) st₀.V_seen (st₁ σ).V_seen
    simp only [Finset.filter_true] at h2
    exact ⟨hinv1, hcinv0.runSteps hallow T₁ stop0 hinv0, hagr1,
      by change (st₁ σ).gen ≤ st₀.gen + T₁ at hgen1_raw; omega,
      by change #((st₁ σ).V_seen \ st₀.V_seen) ≤ T₁ at hcVs1; omega,
      fun _ _ ha' ↦ runSteps_congr_of_agreesOn T₁ stop0 hagr1 ha'⟩
  have hF1 : μ.real (E_bal ∩ {σ | (st₁ σ).totalQueue = 0}) ≤ q_root * μ.real E_bal := by
    have h := balSet_runSteps_totalQueue_zero_le hq hs hεc hdeg_sub hloc_att T₁ hinv0 hq0_pos hV_T1
    dsimp only at h; rwa [hE0_eq] at h
  have hF2 : μ.real (E_bal ∩ {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) ≤
      (m n : ℝ)⁻¹ * μ.real E_bal := by
    have h := balSet_runSteps_pos_lt_queue_le hs0 hs.2.le hρ.1.le
      (fun st hi hV ↦ (phase_step_integrals hq hs hεc hdeg_sub hloc_att hi hV).1)
      T₁ q_thresh hinv0 hq0_pos hV_T1
    dsimp only at h; rw [hE0_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right hpow_inv measureReal_nonneg)
  let S₃ := {σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)) |
    q_thresh ≤ (st₁ σ).totalQueue ∧ (st_seed σ).Q_cur.length < K_seed}
  have hF3 : μ.real (E_bal ∩ S₃) ≤ (m n : ℝ)⁻¹ * μ.real E_bal := by
    obtain ⟨I₁, hI₁, hdisj₁, hunion₁⟩ := balSet_fiber_partition (θ := θ)
      (A₀ := (∅ : Finset (SimpleGraph.HalfEdge (deg n)))) (f₀ := id) st₁
      (fun _ _ _ ↦ Finset.empty_subset _)
      (fun _ _ _ ↦ agreesOn_iff.mpr fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun σ hb _ ↦ (hst1_step σ hb).2.2.1)
      (fun σ hb _ σ' hb' ha' ↦ (hst1_step σ hb).2.2.2.2.2 σ' hb' ha')
    let E' (s : StubState (deg n)) :=
      {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn s.A s.f σ}
    have hE_u : E_bal = ⋃ s ∈ I₁, E' s := hE_emp.trans hunion₁
    have hE_sum : μ.real E_bal = ∑ s ∈ I₁, μ.real (E' s) := by
      simpa [hE_u] using measureReal_biUnion_inter_sum μ (E := E') hdisj₁ Set.univ
    rw [hE_u, measureReal_biUnion_inter_sum μ (E := E') hdisj₁ S₃, ← hE_u, hE_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    obtain ⟨⟨σ₀, hb₀, _, hs0⟩, -, -, -, hdet_s⟩ := hI₁ s hs
    by_cases hqt_s : q_thresh ≤ s.totalQueue
    · obtain ⟨hinv_s, -, -, -, hVs, -⟩ := hs0 ▸ hst1_step σ₀ hb₀
      have hG_eq : (G_grow - 1) + 1 = G_grow := Nat.sub_add_cancel (le_max_left 1 _)
      have hV_s1 : ∀ c, (#(s.V_seen.filter (·.1 = c)) : ℝ) +
          ((((G_grow - 1) + 1) * K_seed : ℕ) : ℝ) ≤ δ_exp * (m n : ℝ) := fun c ↦ by
        rw [hG_eq, Nat.cast_mul]
        have h1 : (#(s.V_seen.filter (·.1 = c)) : ℝ) ≤ 1 + (T₁ : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans hVs
        linarith only [h1, Nat.cast_nonneg (α := ℝ) (K_probe * L_cap), hroom_V]
      have hgr := growRounds_succ_from_queue_tail_bound hνB hη1 hη32 hθg hεc.1.le hmgf_le
        hdeg_sub (fun A f V h' hf hA hV hh' g₀ hg₀ ↦
          (hloc h'.1.1 A f V h' hf hA hV (by simpa using hh')).2.2.1 hg₀)
        (fun A f V h' hf hA hV hh' ↦
          (hloc h'.1.1 A f V h' hf hA hV (by simpa using hh')).2.2.2.1)
        K_seed (G_grow - 1) q_thresh s hinv_s hqt_s hV_s1
      dsimp only at hgr; rw [hG_eq] at hgr
      have hsub : E' s ∩ S₃ ⊆ E' s ∩ {σ | ¬ K_seed ≤ (growRounds K_seed G_grow σ s).Q_cur.length ∧
          ((growRounds K_seed G_grow σ s).Q_cur.length : ℝ) <
            η'' ^ (G_grow - 1) * ((q_thresh : ℝ) / 2)} := fun σ ⟨hσ, _, hlt⟩ ↦ by
        have hlt' : (growRounds K_seed G_grow σ s).Q_cur.length < K_seed := by
          change (growRounds K_seed G_grow σ (st₁ σ)).Q_cur.length < K_seed at hlt
          rwa [hdet_s σ hσ.1 hσ.2] at hlt
        exact ⟨hσ, not_le.mpr hlt', (Nat.cast_lt.mpr hlt').trans_le hK_eta⟩
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (hgr.trans (mul_le_mul_of_nonneg_right hG_exp measureReal_nonneg))
    · have hemp : E' s ∩ S₃ = ∅ := Set.eq_empty_of_forall_notMem fun σ ⟨hσ, hqt, _⟩ ↦
        hqt_s (hdet_s σ hσ.1 hσ.2 ▸ hqt)
      rw [hemp, measureReal_empty]; positivity
  have hp_act_bal : p_act ≤ μ.real ActBal := by
    have hbal_c_le1 : μ.real E_balᶜ ≤ (1 - q_root) / 8 :=
      hbal_c_both.trans (mul_le_of_le_one_right (by linarith only [hq.2])
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg (Real.log_pos one_lt_two).le (by norm_num)))
          (Real.rpow_nonneg (Nat.cast_nonneg (m n)) _))))
    have hEbal_78 : (7 / 8 : ℝ) ≤ μ.real E_bal := by
      linarith only [probReal_compl_eq_one_sub (μ := μ) (s := E_bal) MeasurableSet.of_discrete,
        hbal_c_le1, hq.1]
    have hcov_E : E_bal ⊆ ActBal ∪ (E_bal ∩ {σ | (st₁ σ).totalQueue = 0}) ∪
        (E_bal ∩ {σ | 0 < (st₁ σ).totalQueue ∧ (st₁ σ).totalQueue < q_thresh}) ∪ (E_bal ∩ S₃) := by
      intro σ hb
      by_cases hA : K_seed ≤ (st_seed σ).Q_cur.length
      · exact .inl (.inl (.inl ⟨hb, hA⟩))
      · push Not at hA; by_cases hq0 : (st₁ σ).totalQueue = 0
        · exact .inl (.inl (.inr ⟨hb, hq0⟩))
        · by_cases hql : (st₁ σ).totalQueue < q_thresh
          · exact .inl (.inr ⟨hb, Nat.pos_of_ne_zero hq0, hql⟩)
          · exact .inr ⟨hb, not_lt.mp hql, hA⟩
    have hu := (measureReal_mono hcov_E (measure_ne_top μ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
    have hdiff : (1 - q_root - 2 * (m n : ℝ)⁻¹) * μ.real E_bal ≤ μ.real ActBal := by
      linarith only [hu, hF1, hF2, hF3]
    have hgap_ge : (7 / 8 : ℝ) * (1 - q_root) ≤ 1 - q_root - 2 * (m n : ℝ)⁻¹ := by
      linarith only [h2m_le]
    dsimp only [p_act]
    nlinarith only [hdiff, hgap_ge, hEbal_78, measureReal_nonneg (μ := μ) (s := E_bal), hq.2]
  have hp_act_le : p_act ≤ μ.real Active :=
    hp_act_bal.trans (measureReal_mono Set.inter_subset_right (measure_ne_top _ _))
  refine ⟨hp_act_le, ?_⟩
  have hseed_step : ∀ σ, IsMacroBalancedMatching (deg n) θ σ →
      StubInv (st_seed σ) ∧ StubCompInv σ v (st_seed σ) ∧ AgreesOn (st_seed σ).A (st_seed σ).f σ ∧
      (st_seed σ).gen ≤ T₁ + G_grow ∧ #((st_seed σ).V_seen) ≤ 1 + T₁ + G_grow * K_seed ∧
      (∀ σ', IsMacroBalancedMatching (deg n) θ σ' →
        AgreesOn (st_seed σ).A (st_seed σ).f σ' → st_seed σ' = st_seed σ) := by
    intro σ hbal
    have hallow := (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
    have hσ := (isAllowedPartialMatching_iff.mp hallow).1
    obtain ⟨hinv1, hcinv1, hagr1, hgen1, hV1, hdet1⟩ := hst1_step σ hbal
    obtain ⟨hAg, _, _, _, hcVg, hgeng, hinvg, haoldg, hagrg, -⟩ :=
      growRounds_spec K_seed G_grow hσ hinv1 hagr1
    have hVg : #((st_seed σ).V_seen) ≤ 1 + T₁ + G_grow * K_seed := by
      have h2 := card_filter_le_add_sdiff (fun _ ↦ True) (st₁ σ).V_seen (st_seed σ).V_seen
      simp only [Finset.filter_true] at h2
      change #((st_seed σ).V_seen \ (st₁ σ).V_seen) ≤ G_grow * K_seed at hcVg; omega
    refine ⟨hinvg, hcinv1.growRounds K_seed G_grow hallow hinv1, hagrg,
      hgeng.trans (Nat.add_le_add_right hgen1 G_grow), hVg, fun σ' hbal' ha' ↦ ?_⟩
    have ha1' : AgreesOn (st₁ σ).A (st₁ σ).f σ' := agreesOn_iff.mpr fun x hx ↦
      (agreesOn_iff.mp ha' x (hAg hx)).trans (agreesOn_iff.mp haoldg x hx)
    change growRounds K_seed G_grow σ' (st₁ σ') = growRounds K_seed G_grow σ (st₁ σ)
    rw [hdet1 σ' hbal' ha1']
    exact growRounds_congr_of_agreesOn K_seed G_grow hσ hinv1 hagr1 ha'
  let BadComp := {σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)) |
    (#(componentFinset σ v ∩ compartmentFinset d (k n) (m n) c_target) : ℝ) <
      ε * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ)}
  have hsp_bal : μ.real (ActBal ∩ BadComp) ≤
      2 * Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) * μ.real ActBal := by
    obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (θ := θ)
      (A₀ := (∅ : Finset (SimpleGraph.HalfEdge (deg n)))) (f₀ := id) st_seed
      (fun _ _ _ ↦ Finset.empty_subset _)
      (fun _ _ _ ↦ agreesOn_iff.mpr fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun σ hb _ ↦ (hseed_step σ hb).2.2.1)
      (fun σ hb _ σ' hb' ha' ↦ (hseed_step σ hb).2.2.2.2.2 σ' hb' ha')
    let E' (s : StubState (deg n)) :=
      {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn s.A s.f σ}
    let I_act := I.filter fun s ↦ K_seed ≤ s.Q_cur.length
    have hAct_eq : ActBal = ⋃ s ∈ I_act, E' s := by
      ext σ; simp only [ActBal, E_bal, Active, I_act, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨hb, hQ⟩
        have hb' : σ ∈ ⋃ s ∈ I, {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn s.A s.f σ} :=
          (hE_emp.trans hunion) ▸ (show σ ∈ E_bal from hb)
        rcases Set.mem_iUnion₂.mp hb' with ⟨s, hs, hσE⟩
        exact ⟨s, ⟨hs, (hI s hs).2.2.2.2 σ hσE.1 hσE.2 ▸ hQ⟩, hσE⟩
      · rintro ⟨s, ⟨hs, hQ⟩, hσE⟩
        exact ⟨hσE.1, ((hI s hs).2.2.2.2 σ hσE.1 hσE.2).symm ▸ hQ⟩
    have hdisj_a : (I_act : Set (StubState (deg n))).PairwiseDisjoint E' :=
      hdisj.subset (Finset.coe_subset.mpr
        (Finset.filter_subset (fun s : StubState (deg n) ↦ K_seed ≤ s.Q_cur.length) I))
    have hAct_meas : μ.real ActBal = ∑ s ∈ I_act, μ.real (E' s) := by
      simpa [hAct_eq] using measureReal_biUnion_inter_sum μ (E := E') hdisj_a Set.univ
    rw [hAct_eq, measureReal_biUnion_inter_sum μ (E := E') hdisj_a BadComp, ← hAct_eq, hAct_meas,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    obtain ⟨hs_I, hQ_s⟩ := Finset.mem_filter.mp hs
    obtain ⟨⟨σ₀, hb₀, _, hs0⟩, -, -, -, -⟩ := hI s hs_I
    obtain ⟨hinv_s, hcinv_s0, -, hgen_s, hV_s, -⟩ := hs0 ▸ hseed_step σ₀ hb₀
    have hsp_s := hsp_n c_target s hinv_s hQ_s
      (fun h_root hmem ↦ torusLeeDist_add_one_le_sqrt
        (by rw [← hv_eq]; exact (hcinv_s0.torusDist_cur h_root hmem).trans hgen_s)
        hdist_ic hroom_dist)
      (fun c ↦ by
        have h2 : (#(s.V_seen.filter (·.1 = c)) : ℝ) ≤
            1 + (T₁ : ℝ) + (G_grow : ℝ) * (K_seed : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans hV_s
        linarith only [h2, hroom_V])
    dsimp only at hsp_s; refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hsp_s
    intro σ ⟨hσE, hbad⟩; refine ⟨hσE, ?_⟩
    rw [Set.mem_ofPred_eq]; by_contra! hge_unexp
    have hmp_σ := runMultiProbes_spec hk3 θ B_max ν_crit T_2 L_cap (le_max_left 1 _) c_target
      hσE.1 hinv_s ((hI s hs_I).2.2.2.2 σ hσE.1 hσE.2 ▸ (hseed_step σ hσE.1).2.1)
      K_probe (h2KL_le.trans hQ_s)
    have hMu_ge : (1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2) ≤ (M_unexp : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hcomp_ge : (M_unexp : ℝ) ≤
        (#(componentFinset σ v ∩ compartmentFinset d (k n) (m n) c_target) : ℝ) := by
      exact_mod_cast hge_unexp.trans (card_comp_inter_ge_of_multiProbeInv hmp_σ)
    dsimp only [BadComp, Set.mem_ofPred_eq] at hbad; linarith only [hroom_eps, hMu_ge, hcomp_ge,
      hbad]
  have hbal_c_act : μ.real E_balᶜ ≤
      Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) * μ.real Active := by
    have h1 : (1 - q_root) / 8 ≤ p_act := by dsimp [p_act]; linarith [hq.2]
    exact hbal_c_both.trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h1.trans hp_act_le) (Real.exp_pos _).le)
  calc μ.real (Active ∩ BadComp)
      ≤ μ.real ((ActBal ∩ BadComp) ∪ E_balᶜ) := measureReal_mono (fun σ ⟨hA, hB⟩ ↦ by
        by_cases hb : σ ∈ E_bal <;> [exact .inl ⟨⟨hb, hA⟩, hB⟩; exact .inr hb]) (measure_ne_top _ _)
    _ ≤ μ.real (ActBal ∩ BadComp) + μ.real E_balᶜ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) * μ.real Active +
          Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) * μ.real Active :=
        add_le_add (hsp_bal.trans (mul_le_mul_of_nonneg_left
          (measureReal_mono Set.inter_subset_right (measure_ne_top _ _))
            (by positivity))) hbal_c_act
    _ = 3 * Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) * μ.real Active := by
        ring

/-- Deterministic structural, agreement, determinism, and witness specification for
`localSpreadExplore` on macroscopically balanced matchings. -/
theorem localSpreadExplore_spec {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T₁ R_att K_seed G_grow T_2 L_cap K_probe : ℕ) (hL : 1 ≤ L_cap)
    (i c_target : CompartmentIdx d k)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    {st₀ : StubState deg} (hinv₀ : StubInv st₀) (hagr₀ : AgreesOn st₀.A st₀.f σ) :
    let seed := localSeedExplore T₁ R_att K_seed G_grow i σ st₀
    let res := localSpreadExplore hk3 θ B_max ν_crit T₁ R_att K_seed G_grow T_2 L_cap K_probe
      i c_target σ st₀
    StubInv res.1 ∧ st₀.A ⊆ res.1.A ∧
      AgreesOn st₀.A st₀.f res.1.f ∧ AgreesOn res.1.A res.1.f σ ∧
      res.2.1 = seed.2 ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' → AgreesOn res.1.A res.1.f σ' →
        localSpreadExplore hk3 θ B_max ν_crit T₁ R_att K_seed G_grow T_2 L_cap K_probe
          i c_target σ' st₀ = res) ∧
      (∀ v₀, seed.2 = some v₀ → 2 * K_probe * L_cap ≤ seed.1.Q_cur.length →
        v₀ ∈ compartmentFinset d k m i ∧
        #(res.1.V_seen \ st₀.V_seen) ≤ R_att * (T₁ + 1) + G_grow * K_seed + K_probe * L_cap ∧
        st₀.V_seen ⊆ res.1.V_seen ∧
        seed.1.V_seen ⊆ res.1.V_seen ∧
        (∀ x ∈ res.1.V_seen \ seed.1.V_seen, x ∈ componentFinset σ v₀) ∧
        res.2.2 ⊆ unexposedComp res.1.A c_target ∧
        (∀ w ∈ res.2.2, w.1 ∈ componentFinset σ v₀ ∧ 1 ≤ deg w.1) ∧
        Set.InjOn Sigma.fst (res.2.2 : Set (SimpleGraph.HalfEdge deg)) ∧
        #res.2.2 ≤ #(componentFinset σ v₀ ∩ compartmentFinset d k m c_target)) := by
  intro seed res
  have hallow := (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
  obtain ⟨hAs0, hVs0, _, hcVs0, _, hinv_s, haold0, hagr_s, hsome_s⟩ :=
    localSeedExplore_spec T₁ R_att K_seed G_grow i hallow hinv₀ hagr₀
  cases hseed2 : seed.2 with
  | none =>
    have hres_eq : res = (seed.1, none, ∅) := by
      dsimp only [res]; rw [localSpreadExplore_def]
      change (match seed.2 with | none => _ | some v₀ => _) = _; rw [hseed2]
    rw [hres_eq]; dsimp only
    refine ⟨hinv_s, hAs0, haold0, hagr_s, rfl, fun σ' _ ha' ↦ ?_, fun _ hv ↦ by cases hv⟩
    rw [localSpreadExplore_def]; dsimp only
    rw [localSeedExplore_congr_of_agreesOn T₁ R_att K_seed G_grow i hallow hinv₀ hagr₀ ha', hseed2]
  | some v₀ =>
    let mp := runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target seed.1.Q_cur σ
      (pauseStubState seed.1, ∅) K_probe
    have hres_eq : res = (mp.1, some v₀, mp.2 \ mp.1.A) := by
      dsimp only [res]; rw [localSpreadExplore_def]
      change (match seed.2 with | none => _ | some v₀ => _) = _; rw [hseed2]
    have hinv_p0 := stubInv_pauseStubState hinv_s
    have hagr_p0 : AgreesOn (pauseStubState seed.1).A (pauseStubState seed.1).f σ := by
      simpa using hagr_s
    obtain ⟨hinv_mp, hAs_mp, haold_mp, hagr_mp⟩ := runMultiProbes_inv_agrees hk3 θ B_max ν_crit T_2
      L_cap c_target seed.1.Q_cur hbal (ms₀ := (pauseStubState seed.1, ∅)) hinv_p0 hagr_p0 K_probe
    rw [pauseStubState_A] at hAs_mp; rw [pauseStubState_A, pauseStubState_f] at haold_mp
    rw [hres_eq]; dsimp only
    refine ⟨hinv_mp, hAs0.trans hAs_mp, agreesOn_iff.mpr fun x hx ↦
      (agreesOn_iff.mp haold_mp x (hAs0 hx)).trans (agreesOn_iff.mp haold0 x hx),
      hagr_mp, rfl, fun σ' _ ha' ↦ ?_, fun v₁ hv₁ hlen ↦ ?_⟩
    · have ha_s' : AgreesOn seed.1.A seed.1.f σ' := agreesOn_iff.mpr fun x hx ↦
        (agreesOn_iff.mp ha' x (hAs_mp hx)).trans (agreesOn_iff.mp haold_mp x hx)
      rw [localSpreadExplore_def]; dsimp only
      rw [localSeedExplore_congr_of_agreesOn T₁ R_att K_seed G_grow i hallow hinv₀ hagr₀ ha_s',
        hseed2]
      dsimp only
      rw [runMultiProbes_congr_of_agreesOn hk3 θ B_max ν_crit T_2 L_cap c_target seed.1.Q_cur hbal
        (ms₀ := (pauseStubState seed.1, ∅)) hinv_p0 hagr_p0 K_probe ha']
    · cases hv₁; obtain ⟨hv₀_i, _, hcinv_s⟩ := hsome_s v₀ hseed2
      have hmp_spec := runMultiProbes_spec hk3 θ B_max ν_crit T_2 L_cap hL c_target hbal
        hinv_s hcinv_s K_probe hlen
      have htri := card_sdiff_le_add_sdiff st₀.V_seen seed.1.V_seen mp.1.V_seen
      have hc2 : #(mp.1.V_seen \ seed.1.V_seen) ≤ K_probe * L_cap := hmp_spec.card_V_le
      refine ⟨hv₀_i, by change #(seed.1.V_seen \ st₀.V_seen) ≤ _ at hcVs0; omega,
        hVs0.trans hmp_spec.V_sub, hmp_spec.V_sub, fun x hx ↦ (hmp_spec.V_new_spec x hx).1,
        fun w hw ↦ mem_unexposedComp.mpr
          ⟨(hmp_spec.W_spec w (Finset.sdiff_subset hw)).1, (Finset.mem_sdiff.mp hw).2⟩,
        fun w hw ↦ ⟨(hmp_spec.W_spec w (Finset.sdiff_subset hw)).2.2.1,
          (hmp_spec.W_spec w (Finset.sdiff_subset hw)).2.2.2⟩,
        hmp_spec.W_inj.mono (Finset.coe_subset.mpr Finset.sdiff_subset),
        card_comp_inter_ge_of_multiProbeInv hmp_spec⟩

/-- **Compartment-level `localSpreadExplore` fiber bound**: combining repaired Proposition 4.5
(`exists_local_seed_fiber`) with `exists_seed_to_spread_fiber`, starting from `emptyStubState`,
`localSpreadExplore` produces `(st_f, some v₀, W_unexp)` with `K_seed ≤ seed.1.Q_cur.length` and
`#W_unexp ≥ M_unexp` outside conditional failure probability `m(n)^{-K_exp} * μ.real E₀`. -/
theorem exists_local_spread_fiber {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D) (hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D)
    (ν_sub : Measure ℕ) [IsProbabilityMeasure ν_sub] {B_max : ℕ} (hB2 : 2 ≤ B_max)
    (hνB : ν_sub (Set.Ioi B_max) = 0) (hsup : 1 < offspringMean ν_sub)
    {θ δ_exp ε_A ε_coll q_root s_step ρ_step : ℝ}
    (hδ_pos : 0 < δ_exp)
    (hεc : ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hq : q_root ∈ Set.Ioo (0 : ℝ) 1) (hs : s_step ∈ Set.Ioo q_root 1)
    (hρ : ρ_step ∈ Set.Ioo (0 : ℝ) 1)
    (hdrift : 0 < (1 - ε_coll) * (offspringMean ν_sub - 1) - 3 * ε_coll)
    (hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    (hprop_full : ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 ≤ k n ∧ 1 ≤ m n ∧
      (∀ c S, S ⊆ compartmentFinset d (k n) (m n) c → (#S : ℝ) ≤ δ_exp * (m n : ℝ) →
        ∑ x ∈ S, (deg n x : ℝ) ≤ ε_A * (m n : ℝ)) ∧
      ∀ (i : CompartmentIdx d (k n)) (A : Finset (SimpleGraph.HalfEdge (deg n)))
        (f : SimpleGraph.HalfEdge (deg n) → SimpleGraph.HalfEdge (deg n))
        (V_seen : Finset (CompartmentVertex d (k n) (m n))) (h' : SimpleGraph.HalfEdge (deg n)),
        (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m n : ℝ)) →
        (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ)) →
        h' ∈ unexposedComp A i →
        (∀ r : ℕ, ∀ j ∈ ProbabilityTheory.torusBall i 1,
          (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * (compartmentModelMeasure (deg n)).real
              {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ≤
            (compartmentModelMeasure (deg n)).real
              ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∩
                {σ | σ h' ≠ h' ∧ (σ h').1 ∉ V_seen ∧ (σ h').1.1 = j ∧
                  r < stepOffspring (deg n) σ A V_seen B_max h'})) ∧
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
        (∀ t_base ∈ ({q_root, s_step} : Set ℝ),
          ∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ},
            t_base ^ stepDelta (deg n) σ A V_seen B_max h' ∂(compartmentModelMeasure (deg n)) ≤
            (if t_base = q_root then 1 else ρ_step) * (compartmentModelMeasure (deg n)).real
              {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ}) ∧
        (∀ S : Finset (SimpleGraph.HalfEdge (deg n)),
          (compartmentModelMeasure (deg n)).real
              ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∩ {σ | σ h' ∈ S}) ≤
            (8 * ((#S : ℝ) + 1) / ((∫ r : ℕ, (r : ℝ) ∂D) * (m n : ℝ))) *
              (compartmentModelMeasure (deg n)).real
                {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ}))
    (τ c_dist K_exp : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 2 / 3) (hc_dist : 0 < c_dist)
    (hK : 0 < K_exp) :
    ∃ c_att > 0, ∃ β_step > 0, ∃ c_grow > 0, ∃ C_dist > 0, ∃ N₁ : ℕ,
      ∀ (n : ℕ) (_hn : N₁ ≤ n) (hk3 : 3 ≤ k n),
        let R_att := max 1 (Nat.ceil (c_att * Real.log (m n : ℝ)))
        let T₁ := max 1 (Nat.ceil (β_step * Real.log (m n : ℝ)))
        let G_grow := max 1 (Nat.ceil (c_grow * Real.log (m n : ℝ)))
        let K_seed := 2 * max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 8)))
        let T_2 := max 1 (Nat.ceil ((C_dist * Real.log (m n : ℝ)) ^ 2))
        let L_cap := max 1 (Nat.ceil ((m n : ℝ) ^ (τ / 8)))
        let K_probe := max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
        let M_unexp := max 1 (Nat.ceil ((1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)))
        let ν_crit := criticalThinnedLaw ν_sub
        2 * K_probe * L_cap ≤ K_seed ∧
        ∀ (i c_target : CompartmentIdx d (k n)),
          (ProbabilityTheory.torusLeeDist i c_target : ℝ) ≤ c_dist * Real.log (m n : ℝ) →
          let μ := compartmentModelMeasure (deg n)
          let E₀ := {σ | IsMacroBalancedMatching (deg n) θ σ}
          let seed := fun σ ↦ localSeedExplore T₁ R_att K_seed G_grow i σ (emptyStubState (deg n))
          let spread := fun σ ↦ localSpreadExplore hk3 θ B_max ν_crit T₁ R_att K_seed G_grow
            T_2 L_cap K_probe i c_target σ (emptyStubState (deg n))
          μ.real (E₀ ∩ {σ | (seed σ).2 = none ∨ (seed σ).1.Q_cur.length < K_seed ∨
              #(spread σ).2.2 < M_unexp}) ≤
            (m n : ℝ) ^ (-K_exp) * μ.real E₀ := by
  obtain ⟨N₀, hprop⟩ := hprop_full
  obtain ⟨c_att, hc_att, β_step, hβ, c_grow, hc_grow, c_pos, hc_pos, N_seed, hseed⟩ :=
    exists_local_seed_fiber hconv hμD_pos ν_sub hνB hεc hq hs hρ hdrift hm_top
      ⟨N₀, fun n hn ↦ let h := hprop n hn; ⟨h.1, h.2.1, h.2.2.1, fun i A f V h' hf hA hV hh' ↦
        ⟨(h.2.2.2 i A f V h' hf hA hV hh').2.1,
          (h.2.2.2 i A f V h' hf hA hV hh').2.2.1,
          (h.2.2.2 i A f V h' hf hA hV hh').2.2.2.1⟩⟩⟩
      (τ / 4) (by positivity) (by linarith) (K_exp + 1) (by linarith)
  let C_dist : ℝ := 2 * (β_step + 1) + 2 * (c_grow + 1) + c_dist + 4
  have hC_dist : 0 < C_dist := by dsimp [C_dist]; positivity
  obtain ⟨N_sp, hsp⟩ := exists_seed_to_spread_fiber hd hconv hμD_pos ν_sub hB2 hνB hsup hm_top
    ⟨N₀, fun n hn ↦ let h := hprop n hn; ⟨h.1, h.2.1, h.2.2.1, fun i A f V h' hf hA hV hh' ↦
      ⟨(h.2.2.2 i A f V h' hf hA hV hh').1, (h.2.2.2 i A f V h' hf hA hV hh').2.2.2.2⟩⟩⟩
    τ C_dist hτ0 hτ1 hC_dist
  have hev_asymp : ∀ᶠ n : ℕ in atTop,
      let x := (m n : ℝ)
      let R_att := max 1 (Nat.ceil (c_att * Real.log x))
      let T₁ := max 1 (Nat.ceil (β_step * Real.log x))
      let G_grow := max 1 (Nat.ceil (c_grow * Real.log x))
      let K_seed := 2 * max 1 (Nat.ceil (x ^ ((2 : ℝ) / 3 - τ / 8)))
      let T_2 := max 1 (Nat.ceil ((C_dist * Real.log x) ^ 2))
      let L_cap := max 1 (Nat.ceil (x ^ (τ / 8)))
      let K_probe := max 1 (Nat.ceil (x ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
      (2 : ℝ) ≤ x ∧
      ((R_att * (T₁ + 1) : ℕ) : ℝ) ≤ c_pos * x ∧
      ((R_att * (T₁ + 1) + G_grow * K_seed + K_probe * L_cap : ℕ) : ℝ) ≤ δ_exp * x ∧
      ((T₁ + G_grow + 1 : ℕ) : ℝ) + c_dist * Real.log x ≤ Real.sqrt (T_2 : ℝ) ∧
      2 * Real.exp (-(Real.log 2 / 8) * x ^ ((2 : ℝ) / 3 - τ / 2)) ≤
        (1 / 2 : ℝ) * x ^ (-K_exp) := by
    let γ : ℝ := (2 : ℝ) / 3 - τ / 2
    have hγ : 0 < γ := by dsimp [γ]; linarith
    let C_att : ℝ := 2 * (c_att + 1) * (2 * (β_step + 1) + 1)
    have hC_att : 0 < C_att := by dsimp [C_att]; positivity
    filter_upwards [hm_top.eventually_ge_atTop (Real.exp 3),
      ((log_pow_div_rpow_tendsto_zero 2 one_pos).comp hm_top).eventually
        (gt_mem_nhds (div_pos (lt_min hc_pos (half_pos hδ_pos)) hC_att)),
      ((log_pow_div_rpow_tendsto_zero 1 (by positivity : 0 < τ / 16)).comp hm_top).eventually
        (gt_mem_nhds one_pos),
      ((log_pow_div_rpow_tendsto_zero 1 hγ).comp hm_top).eventually
        (gt_mem_nhds (div_pos (by positivity : 0 < Real.log 2 / 8)
          (by positivity : 0 < K_exp + 2))),
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 : ℝ) / 3 + τ / 16)).comp hm_top).eventually
        (gt_mem_nhds (div_pos (half_pos hδ_pos) (by positivity : 0 < 8 * (c_grow + 1) + 4)))]
      with n hm_e3 hl2 hl1 hle hr_b
    intro x R_att T₁ G_grow K_seed T_2 L_cap K_probe
    have hx_ge4 : (4 : ℝ) ≤ x := by linarith only [hm_e3, Real.add_one_le_exp (3 : ℝ)]
    have hx_pos : 0 < x := by linarith only [hx_ge4]
    have hx1 : (1 : ℝ) ≤ x := by linarith only [hx_ge4]
    have hlog_ge3 : (3 : ℝ) ≤ Real.log x := by
      rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hm_e3
    have hR_ub := max_one_ceil_mul_log_le hlog_ge3 hc_att
    have hT1_ub := max_one_ceil_mul_log_le hlog_ge3 hβ
    have hG_ub := max_one_ceil_mul_log_le hlog_ge3 hc_grow
    have hRT_ub : ((R_att * (T₁ + 1) : ℕ) : ℝ) ≤ C_att * (Real.log x) ^ 2 := by
      have hT1_p1 : (T₁ : ℝ) + 1 ≤ (2 * (β_step + 1) + 1) * Real.log x := by
        linarith only [hT1_ub, hlog_ge3]
      push_cast
      exact (mul_le_mul hR_ub hT1_p1 (by positivity) (by positivity)).trans_eq
        (by dsimp only [C_att]; ring)
    have hl2_x : C_att * (Real.log x) ^ 2 ≤ min c_pos (δ_exp / 2) * x := by
      dsimp only [Function.comp_def] at hl2; rw [Real.rpow_one] at hl2
      have h1 := (div_lt_iff₀ hx_pos).mp hl2; rw [div_mul_eq_mul_div] at h1
      linarith only [(lt_div_iff₀ hC_att).mp h1]
    refine ⟨by linarith only [hx_ge4], hRT_ub.trans (hl2_x.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hx_pos.le)), ?_, ?_, ?_⟩
    · dsimp only [Function.comp_def] at hl1 hr_b; rw [pow_one] at hl1
      have hlog_rp : Real.log x ≤ x ^ (τ / 16) := by
        linarith only [(div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos _)).mp hl1]
      have hmid_le : ((G_grow * K_seed : ℕ) : ℝ) + ((K_probe * L_cap : ℕ) : ℝ) ≤
          (δ_exp / 2) * x := by
        rw [Nat.cast_mul]
        refine (seed_probe_headroom_le hx1 hlog_ge3 hlog_rp hτ0 hτ1 hc_grow).trans ?_
        rw [show x ^ ((2 : ℝ) / 3 - τ / 16) = x * x ^ (-((1 : ℝ) / 3 + τ / 16)) by
          rw [show (2 : ℝ) / 3 - τ / 16 = 1 + (-((1 : ℝ) / 3 + τ / 16)) by ring,
            Real.rpow_add hx_pos, Real.rpow_one]]
        have hr_b' := (lt_div_iff₀ (by positivity : 0 < 8 * (c_grow + 1) + 4)).mp hr_b
        dsimp only [x] at hx_pos ⊢; nlinarith only [hr_b', hx_pos]
      have hRT_d :=
        hRT_ub.trans (hl2_x.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx_pos.le))
      have hadd_nat : ((R_att * (T₁ + 1) + G_grow * K_seed + K_probe * L_cap : ℕ) : ℝ) =
          ((R_att * (T₁ + 1) : ℕ) : ℝ) + ((G_grow * K_seed : ℕ) : ℝ) +
            ((K_probe * L_cap : ℕ) : ℝ) := by push_cast; ring
      linarith only [hadd_nat, hRT_d, hmid_le]
    · push_cast
      refine le_trans ?_ ((Real.sqrt_sq (by positivity : 0 ≤ C_dist * Real.log x)).symm.trans_le
        (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))))
      have hT1_ub' : (T₁ : ℝ) ≤ 2 * (β_step + 1) * Real.log x := hT1_ub
      have hG_ub' : (G_grow : ℝ) ≤ 2 * (c_grow + 1) * Real.log x := hG_ub
      dsimp only [C_dist]; linarith only [hT1_ub', hG_ub', hlog_ge3]
    · dsimp only [Function.comp_def] at hle; rw [pow_one] at hle
      have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos γ)).mp hle
      have h2 : Real.log x * (K_exp + 2) < (Real.log 2 / 8) * x ^ γ := by
        have hlt := (lt_div_iff₀ (by positivity : 0 < K_exp + 2)).mp (by
          rw [← div_mul_eq_mul_div]; exact h1)
        exact hlt.trans_eq (by ring)
      have hlog4 : Real.log 4 < 2 * Real.log x := by
        have hl4 : Real.log 4 ≤ 3 := by
          rw [← Real.log_exp 3]
          exact Real.log_le_log (by norm_num) (by linarith only [Real.add_one_le_exp (3 : ℝ)])
        linarith only [hl4, hlog_ge3]
      have h3 := Real.exp_le_exp.mpr (show -(Real.log 2 / 8) * x ^ γ ≤
        -Real.log 4 + Real.log x * (-K_exp) by dsimp only [γ] at h2 ⊢; nlinarith only [h2, hlog4])
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4),
        ← Real.rpow_def_of_pos hx_pos] at h3
      linarith only [h3]
  obtain ⟨N_as, hN_as⟩ := Filter.eventually_atTop.mp hev_asymp
  refine ⟨c_att, hc_att, β_step, hβ, c_grow, hc_grow, C_dist, hC_dist,
    max N₀ (max N_seed (max N_sp N_as)), fun n hn hk3 ↦ ?_⟩
  obtain ⟨hm_ge2, hRT_cpos, hV_tot_bd, hdist_bd, hexp_bd⟩ :=
    hN_as n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  obtain ⟨h2KL_le, hsp_n⟩ :=
    hsp n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))) hk3
  intro R_att T₁ G_grow K_seed T_2 L_cap K_probe M_unexp ν_crit
  refine ⟨h2KL_le, fun i c_target hdist_ic ↦ ?_⟩
  intro μ E₀ seed spread; classical
  have hallow_b : ∀ σ, IsMacroBalancedMatching (deg n) θ σ → IsAllowedPartialMatching σ :=
    fun σ hb ↦ (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1
  have hinv_emp := stubInv_emptyStubState (deg n)
  have hagr_emp : ∀ σ, AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ :=
    fun _ ↦ agreesOn_iff.mpr fun _ h ↦ absurd h (by simp)
  have hE0_eq : {σ | IsMacroBalancedMatching (deg n) θ σ ∧
      AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ} = E₀ := by ext σ; simp [E₀]
  have hseed_bd : μ.real (E₀ ∩ {σ | (seed σ).2 = none ∨ (seed σ).1.Q_cur.length < K_seed}) ≤
      (m n : ℝ) ^ (-(K_exp + 1)) * μ.real E₀ := by
    have hK_eq : 2 * max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - (τ / 4) / 2))) = K_seed := by
      dsimp only [K_seed]; rw [show (τ / 4) / 2 = τ / 8 by ring]
    have hs := hseed n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) i
      (emptyStubState (deg n)) hinv_emp
      (by simp only [emptyStubState_V_seen, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
            zero_add]; exact_mod_cast hRT_cpos)
      (fun _ ↦ by
        simp only [emptyStubState_V_seen, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
          zero_add, hK_eq]
        have h1 : ((R_att * (T₁ + 1) + G_grow * K_seed + K_probe * L_cap : ℕ) : ℝ) ≤
            δ_exp * (m n : ℝ) := hV_tot_bd
        push_cast at h1; linarith only [h1, show (0 : ℝ) ≤
          (K_probe : ℝ) * (L_cap : ℝ) by positivity])
    dsimp only at hs; rwa [hK_eq, hE0_eq] at hs
  let GoodSeed := {σ | (seed σ).2 ≠ none ∧ K_seed ≤ (seed σ).1.Q_cur.length}
  have hprobe_bd : μ.real (E₀ ∩ GoodSeed ∩ {σ | #(spread σ).2.2 < M_unexp}) ≤
      2 * Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) * μ.real E₀ := by
    obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (deg := deg n) (θ := θ)
      (A₀ := (emptyStubState (deg n)).A) (f₀ := (emptyStubState (deg n)).f) (fun σ ↦ (seed σ).1)
      (fun σ hb ha ↦ (localSeedExplore_spec T₁ R_att K_seed G_grow i (hallow_b σ hb) hinv_emp ha).1)
      (fun σ hb ha ↦
        (localSeedExplore_spec T₁ R_att K_seed G_grow i (hallow_b σ hb) hinv_emp ha).2.2.2.2.2.2.1)
      (fun σ hb ha ↦
        (localSeedExplore_spec T₁ R_att K_seed G_grow i
          (hallow_b σ hb) hinv_emp ha).2.2.2.2.2.2.2.1)
      (fun σ hb ha σ' _ ha' ↦ congrArg Prod.fst
        (localSeedExplore_congr_of_agreesOn T₁ R_att K_seed G_grow i
          (hallow_b σ hb) hinv_emp ha ha'))
    let E' (s : StubState (deg n)) :=
      {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn s.A s.f σ}
    have hE0_union : E₀ = ⋃ s ∈ I, E' s := hE0_eq.symm.trans hunion
    let BadSpread := GoodSeed ∩ {σ | #(spread σ).2.2 < M_unexp}
    have hE0_sum : μ.real E₀ = ∑ s ∈ I, μ.real (E' s) := by
      simpa [hE0_union] using measureReal_biUnion_inter_sum μ (E := E') hdisj Set.univ
    rw [Set.inter_assoc, hE0_union, measureReal_biUnion_inter_sum μ (E := E') hdisj BadSpread,
      ← hE0_union, hE0_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    by_cases hne_gs : (E' s ∩ GoodSeed).Nonempty
    · obtain ⟨σ₀, ⟨hb₀, ha₀⟩, hgs₀⟩ := hne_gs
      have hs0_eq : (seed σ₀).1 = s := (hI s hs).2.2.2.2 σ₀ hb₀ ha₀
      obtain ⟨v₀, hv₀⟩ := Option.ne_none_iff_exists'.mp hgs₀.1
      have hspec0 := localSeedExplore_spec T₁ R_att K_seed G_grow i (hallow_b σ₀ hb₀)
        hinv_emp (hagr_emp σ₀)
      have hcV_s : #s.V_seen ≤ R_att * (T₁ + 1) + G_grow * K_seed := by
        have h1 := hspec0.2.2.2.1
        change #((seed σ₀).1.V_seen \ (emptyStubState (deg n)).V_seen) ≤ _ at h1
        rwa [hs0_eq, emptyStubState_V_seen, Finset.sdiff_empty] at h1
      have hsp_s := hsp_n c_target s (hs0_eq ▸ hspec0.2.2.2.2.2.1) (hs0_eq ▸ hgs₀.2)
        (fun h_root hmem ↦ by
          obtain ⟨hv₀_i, hgen0, hcinv0⟩ := hspec0.2.2.2.2.2.2.2.2 v₀ hv₀
          exact torusLeeDist_add_one_le_sqrt (by
            rw [← mem_compartmentFinset.mp hv₀_i]
            exact (hcinv0.torusDist_cur h_root (hs0_eq.symm ▸ hmem)).trans hgen0)
            hdist_ic hdist_bd)
        (fun c ↦ (show _ ≤ ((R_att * (T₁ + 1) + G_grow * K_seed + K_probe * L_cap : ℕ) : ℝ) by
          exact_mod_cast Nat.add_le_add_right ((Finset.card_filter_le _ _).trans hcV_s) _).trans
          hV_tot_bd)
      dsimp only at hsp_s; refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hsp_s
      intro σ ⟨hσE, _, hlt_u⟩; refine ⟨hσE, ?_⟩
      have hseed_eq := localSeedExplore_congr_of_agreesOn T₁ R_att K_seed G_grow i (hallow_b σ₀ hb₀)
        hinv_emp (hagr_emp σ₀) (hs0_eq.symm ▸ hσE.2)
      have hsp_eq : (spread σ).2.2 = (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target s.Q_cur σ
          (pauseStubState s, ∅) K_probe).2 \ (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target
          s.Q_cur σ (pauseStubState s, ∅) K_probe).1.A := by
        dsimp only [spread]; rw [localSpreadExplore_def]
        simp only [show localSeedExplore T₁ R_att K_seed G_grow i σ (emptyStubState (deg n)) =
          seed σ₀ from hseed_eq, hv₀, hs0_eq]
      rwa [Set.mem_ofPred_eq, hsp_eq] at hlt_u
    · have hemp : E' s ∩ BadSpread = ∅ := Set.eq_empty_of_forall_notMem fun σ ⟨h1, h2, _⟩ ↦
        hne_gs ⟨σ, h1, h2⟩
      dsimp only [E'] at hemp ⊢
      rw [hemp, measureReal_empty]; positivity
  have hm_pow_half : (m n : ℝ) ^ (-(K_exp + 1)) ≤ (1 / 2 : ℝ) * (m n : ℝ) ^ (-K_exp) := by
    have hx_pos : (0 : ℝ) < (m n : ℝ) := by linarith only [hm_ge2]
    rw [show -(K_exp + 1) = (-1 : ℝ) + (-K_exp) by ring, Real.rpow_add hx_pos, Real.rpow_neg_one]
    have hinv_le : ((m n : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hm_ge2
    nlinarith only [hinv_le, Real.rpow_nonneg hx_pos.le (-K_exp)]
  calc μ.real (E₀ ∩ {σ | (seed σ).2 = none ∨ (seed σ).1.Q_cur.length < K_seed ∨
          #(spread σ).2.2 < M_unexp})
      ≤ μ.real ((E₀ ∩ {σ | (seed σ).2 = none ∨ (seed σ).1.Q_cur.length < K_seed}) ∪
          (E₀ ∩ GoodSeed ∩ {σ | #(spread σ).2.2 < M_unexp})) :=
        measureReal_mono (fun σ ⟨hE, hbad⟩ ↦ by
          by_cases hs_bad : (seed σ).2 = none ∨ (seed σ).1.Q_cur.length < K_seed
          · exact .inl ⟨hE, hs_bad⟩
          · push Not at hs_bad; rcases hbad with h1 | h2 | h3
            · exact absurd h1 hs_bad.1
            · exact absurd h2 (not_lt.mpr hs_bad.2)
            · exact .inr ⟨⟨hE, hs_bad⟩, h3⟩) (measure_ne_top _ _)
    _ ≤ μ.real (E₀ ∩ {σ | (seed σ).2 = none ∨ (seed σ).1.Q_cur.length < K_seed}) +
          μ.real (E₀ ∩ GoodSeed ∩ {σ | #(spread σ).2.2 < M_unexp}) := measureReal_union_le _ _
    _ ≤ (m n : ℝ) ^ (-(K_exp + 1)) * μ.real E₀ +
          2 * Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) * μ.real E₀ :=
        add_le_add hseed_bd hprobe_bd
    _ ≤ (1 / 2 : ℝ) * (m n : ℝ) ^ (-K_exp) * μ.real E₀ +
          (1 / 2 : ℝ) * (m n : ℝ) ^ (-K_exp) * μ.real E₀ :=
        add_le_add (mul_le_mul_of_nonneg_right hm_pow_half measureReal_nonneg)
          (mul_le_mul_of_nonneg_right hexp_bd measureReal_nonneg)
    _ = (m n : ℝ) ^ (-K_exp) * μ.real E₀ := by ring

end RepairedProp46

end Papers.arxiv_2108_04112

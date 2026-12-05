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

public import Papers.arxiv_2108_04112.MultiProbeMachine

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multi-Probe Seed-Frontier to Witness-Frontier Bound (`SubtreeSeedSpread`)

This module chains sequential `L_cap`-step critical-thinned subtree probes from any seed frontier
`st_seed.Q_cur` to establish the stretched-exponential balanced-fiber witness bound supporting
repaired Proposition 4.6 (``) in Section 4.2 of Ivan
Kryven and Rik Versendaal, *Giant component in the configuration model under geometric constraints*
(`arXiv:2108.04112v2`), under standard Lean axioms:

- `exists_seed_to_spread_fiber`: stretched-exponential balanced-fiber bound proving that running
  `K_probe` probes from any seed frontier `st_seed` yields `≥ ⌈(1/2) m^{2/3 - τ/2}⌉` unexposed
  witness half-edges in `c_target` on `componentFinset σ v₀`.

## Main declarations

- `Papers.arxiv_2108_04112.exists_seed_to_spread_fiber`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112v2`, Section 4.2 ``, L1332–1415):
- Witness-frontier step for repaired Proposition 4.6 (``):
  `exists_seed_to_spread_fiber`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 1. Seed-Frontier to Unexposed Witness Frontier (`exists_seed_to_spread_fiber`) -/

section SeedToSpread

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

private lemma card_filter_le_add_sdiff {α : Type*} [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (X Y : Finset α) :
    #(Y.filter P) ≤ #(X.filter P) + #(Y \ X) :=
  (Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    by_cases hxX : x ∈ X <;> [exact .inl ⟨hxX, hx.2⟩; exact .inr ⟨hx.1, hxX⟩]).trans
    (Finset.card_union_le _ _)

/-- Combined multi-probe stretched-exponential bound from any seed frontier `st_seed`:
if `st_seed` has `K_seed ≤ st_seed.Q_cur.length` and `V_seen` headroom, running `K_probe` probes
leaves at least `⌈(1/2) m^{2/3 - τ/2}⌉` unexposed witness half-edges in `c_target` outside
exponentially small conditional probability. -/
theorem exists_seed_to_spread_fiber {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    (_hconv : ConvergentDegreeSeq k m deg D) (hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D)
    (ν_sub : Measure ℕ) [IsProbabilityMeasure ν_sub] {B_max : ℕ} (hB2 : 2 ≤ B_max)
    (hνB : ν_sub (Set.Ioi B_max) = 0) (hsup : 1 < offspringMean ν_sub)
    {θ δ_exp ε_A : ℝ}
    (hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    (hprop_probe : ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 ≤ k n ∧ 1 ≤ m n ∧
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
        (∀ S : Finset (SimpleGraph.HalfEdge (deg n)),
          (compartmentModelMeasure (deg n)).real
              ({σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} ∩ {σ | σ h' ∈ S}) ≤
            (8 * ((#S : ℝ) + 1) / ((∫ r : ℕ, (r : ℝ) ∂D) * (m n : ℝ))) *
              (compartmentModelMeasure (deg n)).real
                {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ}))
    (τ C_dist : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 2 / 3) (hC_dist : 0 < C_dist) :
    ∃ N₁ : ℕ, ∀ (n : ℕ) (_hn : N₁ ≤ n) (hk3 : 3 ≤ k n),
      let T_2 := max 1 (Nat.ceil ((C_dist * Real.log (m n : ℝ)) ^ 2))
      let L_cap := max 1 (Nat.ceil ((m n : ℝ) ^ (τ / 8)))
      let K_probe := max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
      let K_seed := 2 * max 1 (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 8)))
      let M_unexp := max 1 (Nat.ceil ((1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)))
      let ν_crit := criticalThinnedLaw ν_sub
      2 * K_probe * L_cap ≤ K_seed ∧
      ∀ (c_target : CompartmentIdx d (k n)) (st_seed : StubState (deg n)),
        StubInv st_seed → K_seed ≤ st_seed.Q_cur.length →
        (∀ h_root ∈ st_seed.Q_cur,
          ((ProbabilityTheory.torusLeeDist h_root.1.1 c_target + 1 : ℕ) : ℝ) ≤
            Real.sqrt (T_2 : ℝ)) →
        (∀ c, (#(st_seed.V_seen.filter (·.1 = c)) : ℝ) + ((K_probe * L_cap : ℕ) : ℝ) ≤
          δ_exp * (m n : ℝ)) →
        let μ := compartmentModelMeasure (deg n)
        let E_seed := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_seed.A st_seed.f σ}
        let mp := fun σ ↦ runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur σ
          (pauseStubState st_seed, ∅) K_probe
        μ.real (E_seed ∩ {σ | #((mp σ).2 \ (mp σ).1.A) < M_unexp}) ≤
          2 * Real.exp (-(Real.log 2 / 8) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 2)) *
            μ.real E_seed := by
  let μ_D := ∫ r : ℕ, (r : ℝ) ∂D
  obtain ⟨N₀, hprop⟩ := hprop_probe
  obtain ⟨c_hit, hchit_pos, hev_bfs⟩ :=
    sum_bfsHistWeight_reached_ge hd ν_sub hνB hsup (by positivity : 0 < τ / 2) hC_dist
  obtain ⟨M_peel, _, hM_peel⟩ : ∃ M_peel : ℝ, 0 < M_peel ∧ ∀ (x : ℝ), M_peel ≤ x →
      ∀ r < B_max, 0 < ν_sub.real (Set.Ioi r) →
        16 * (B_max : ℝ) / (μ_D * x) ≤
          (1 - 1 / offspringMean ν_sub) * (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) := by
    let S_pos := (Finset.range B_max).filter fun r ↦ 0 < ν_sub.real (Set.Ioi r)
    by_cases hne : S_pos.Nonempty
    · obtain ⟨r_min, hr_mem, hr_min⟩ :=
        S_pos.exists_min_image (fun r ↦ ν_sub.real (Set.Ioi r)) hne
      have hpos_min : 0 < ν_sub.real (Set.Ioi r_min) := (Finset.mem_filter.mp hr_mem).2
      have hone_div : 1 / offspringMean ν_sub < 1 := (div_lt_one (by linarith)).mpr hsup
      have hgap : 0 < (1 - 1 / offspringMean ν_sub) *
          (ν_sub.real (Set.Ioi r_min) / (2 * (d : ℝ) + 1)) :=
        mul_pos (sub_pos.mpr hone_div) (by positivity)
      let M_p := max 1 (16 * (B_max : ℝ) / (μ_D * ((1 - 1 / offspringMean ν_sub) *
        (ν_sub.real (Set.Ioi r_min) / (2 * (d : ℝ) + 1)))))
      have hMp1 : 1 ≤ M_p := le_max_left _ _
      have hMp2 : 16 * (B_max : ℝ) / (μ_D * ((1 - 1 / offspringMean ν_sub) *
          (ν_sub.real (Set.Ioi r_min) / (2 * (d : ℝ) + 1)))) ≤ M_p := le_max_right _ _
      refine ⟨M_p, lt_of_lt_of_le one_pos hMp1, fun x hx r hr hpos ↦ ?_⟩
      have h1 : 16 * (B_max : ℝ) / (μ_D * x) ≤ 16 * (B_max : ℝ) / (μ_D * M_p) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos hμD_pos (lt_of_lt_of_le one_pos hMp1))
          (mul_le_mul_of_nonneg_left hx hμD_pos.le)
      have h2 : 16 * (B_max : ℝ) / (μ_D * M_p) ≤
          (1 - 1 / offspringMean ν_sub) * (ν_sub.real (Set.Ioi r_min) / (2 * (d : ℝ) + 1)) := by
        rw [div_le_iff₀ (mul_pos hμD_pos (lt_of_lt_of_le one_pos hMp1))]
        nlinarith only [(div_le_iff₀ (mul_pos hμD_pos hgap)).mp hMp2]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (hr_min r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hpos⟩)) (by positivity))
        (sub_pos.mpr hone_div).le))
    · exact ⟨1, one_pos, fun _ _ r hr hpos ↦
        absurd ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hpos⟩⟩ hne⟩
  have h_asymp : ∀ᶠ n : ℕ in atTop,
      let x := (m n : ℝ)
      let L_cap := max 1 (Nat.ceil (x ^ (τ / 8)))
      let K_probe := max 1 (Nat.ceil (x ^ ((2 : ℝ) / 3 - 3 * τ / 8)))
      let K_seed := 2 * max 1 (Nat.ceil (x ^ ((2 : ℝ) / 3 - τ / 8)))
      let c_reach := c_hit / (Real.log x) ^ (d + 2)
      let p_coll := 8 * ((K_probe : ℝ) + 1) / (μ_D * x)
      M_peel ≤ x ∧ (4 : ℝ) ≤ x ∧ c_reach ≤ 2 ∧
      2 * K_probe * L_cap ≤ K_seed ∧
      (L_cap : ℝ) * ((16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) +
        8 * ((L_cap * B_max + 2 : ℕ) : ℝ)) / (μ_D * x)) ≤ c_reach / 2 ∧
      (2 * (1 + x ^ ((2 : ℝ) / 3 - τ / 2)) * Real.log 2 +
        (Real.log 2 / 8) * x ^ ((2 : ℝ) / 3 - τ / 2)) ≤ (K_probe : ℝ) * (c_reach / 4) ∧
      ((K_probe * L_cap : ℕ) : ℝ) * p_coll ≤
        (Real.log 2 / 8) * x ^ ((2 : ℝ) / 3 - τ / 2) := by
    let C_err1 : ℝ := (16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) + 32 * (B_max : ℝ) + 16) / μ_D
    have hC_err1_pos : 0 < C_err1 := by dsimp only [C_err1]; positivity
    filter_upwards [hm_top.eventually_ge_atTop (max M_peel 4),
      ((tendsto_rpow_neg_atTop (by positivity : 0 < τ / 8)).comp hm_top).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
      ((tendsto_rpow_neg_atTop (by positivity : 0 < (1 : ℝ) / 3 + τ / 8)).comp hm_top).eventually
        (gt_mem_nhds (div_pos (by positivity : 0 < Real.log 2 / 8)
          (div_pos (by norm_num : (0 : ℝ) < 128) hμD_pos))),
      (((tendsto_pow_atTop (by omega : d + 2 ≠ 0)).comp
        (Real.tendsto_log_atTop.comp hm_top)).eventually_ge_atTop (c_hit / 2)),
      ((log_pow_div_rpow_tendsto_zero (d + 2) (by positivity : 0 < τ / 8)).comp hm_top).eventually
        (gt_mem_nhds (div_pos (div_pos hchit_pos (by norm_num : (0 : ℝ) < 4))
          (by positivity : 0 < 5 * Real.log 2))),
      ((log_pow_div_rpow_tendsto_zero (d + 2) (by linarith : 0 < 1 - τ / 4)).comp hm_top).eventually
        (gt_mem_nhds (div_pos (div_pos hchit_pos (by norm_num : (0 : ℝ) < 2))
          (mul_pos (by norm_num : (0 : ℝ) < 4) hC_err1_pos)))]
      with n hm_big hr1 hr2 hc_sm hl1 hl2
    intro x L_cap K_probe K_seed c_reach p_coll
    have hx4 : (4 : ℝ) ≤ x := (le_max_right _ _).trans hm_big
    have hx1 : (1 : ℝ) ≤ x := by linarith only [hx4]
    have hx_pos : (0 : ℝ) < x := by linarith only [hx4]
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx4])
    have hL_ge1 : (1 : ℝ) ≤ x ^ (τ / 8) := Real.one_le_rpow hx1 (by positivity)
    have hKp_ge1 : (1 : ℝ) ≤ x ^ ((2 : ℝ) / 3 - 3 * τ / 8) := Real.one_le_rpow hx1 (by linarith)
    have hKs_ge1 : (1 : ℝ) ≤ x ^ ((2 : ℝ) / 3 - τ / 8) := Real.one_le_rpow hx1 (by linarith)
    have hM_ge1 : (1 : ℝ) ≤ x ^ ((2 : ℝ) / 3 - τ / 2) := Real.one_le_rpow hx1 (by linarith)
    have hL_ub : (L_cap : ℝ) ≤ 2 * x ^ (τ / 8) := max_one_ceil_rpow_le hx1 (by positivity)
    have hKp_ub : (K_probe : ℝ) ≤ 2 * x ^ ((2 : ℝ) / 3 - 3 * τ / 8) :=
      max_one_ceil_rpow_le hx1 (by linarith)
    have hKp_lb : x ^ ((2 : ℝ) / 3 - 3 * τ / 8) ≤ (K_probe : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hKs_lb : 2 * x ^ ((2 : ℝ) / 3 - τ / 8) ≤ (K_seed : ℝ) := by
      dsimp only [K_seed]; push_cast
      exact mul_le_mul_of_nonneg_left
        ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)) zero_le_two
    refine ⟨(le_max_left _ _).trans hm_big, hx4, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [c_reach, Function.comp_def] at hc_sm ⊢
      rw [div_le_iff₀ (pow_pos hlog_pos _)]; linarith only [hc_sm]
    · have hprod_real : (2 * K_probe * L_cap : ℝ) ≤ (K_seed : ℝ) := by
        have hstep1 : 2 * (K_probe : ℝ) * (L_cap : ℝ) ≤ 8 * x ^ ((2 : ℝ) / 3 - τ / 4) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hKp_ub zero_le_two) hL_ub (Nat.cast_nonneg _)
            (by positivity)).trans_eq (by
              rw [show 2 * (2 * x ^ ((2 : ℝ) / 3 - 3 * τ / 8)) * (2 * x ^ (τ / 8)) =
                8 * (x ^ ((2 : ℝ) / 3 - 3 * τ / 8) * x ^ (τ / 8)) by ring,
                ← Real.rpow_add hx_pos]; congr 2; ring)
        have hstep2 : 8 * x ^ ((2 : ℝ) / 3 - τ / 4) ≤ 2 * x ^ ((2 : ℝ) / 3 - τ / 8) := by
          rw [show x ^ ((2 : ℝ) / 3 - τ / 4) = x ^ ((2 : ℝ) / 3 - τ / 8) * x ^ (-(τ / 8)) by
            rw [← Real.rpow_add hx_pos]; congr 1; ring]
          have hr1' : x ^ (-(τ / 8)) < 1 / 16 := hr1
          nlinarith only [hr1', hKs_ge1]
        exact hstep1.trans (hstep2.trans hKs_lb)
      exact_mod_cast hprod_real
    · dsimp only [Function.comp_def] at hl2
      have hnum_le : 16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) +
          8 * ((L_cap * B_max + 2 : ℕ) : ℝ) ≤
          (16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) + 16 * (B_max : ℝ) + 16) * x ^ (τ / 8) := by
        push_cast
        let A_const : ℝ := 16 * (2 * (d : ℝ) + 1) * (B_max : ℝ)
        have hA_nn : 0 ≤ A_const := by dsimp [A_const]; positivity
        have hLB : (L_cap : ℝ) * (B_max : ℝ) ≤ 2 * (B_max : ℝ) * x ^ (τ / 8) := by
          nlinarith only [hL_ub, show (0 : ℝ) ≤ (B_max : ℝ) from Nat.cast_nonneg _]
        change A_const + 8 * ((L_cap : ℝ) * (B_max : ℝ) + 2) ≤
          (A_const + 16 * (B_max : ℝ) + 16) * x ^ (τ / 8)
        nlinarith only [hL_ge1, hLB, hA_nn]
      have hlhs_le : (L_cap : ℝ) * ((16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) +
          8 * ((L_cap * B_max + 2 : ℕ) : ℝ)) / (μ_D * x)) ≤ 4 * C_err1 / x ^ (1 - τ / 4) := by
        calc (L_cap : ℝ) * ((16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) +
              8 * ((L_cap * B_max + 2 : ℕ) : ℝ)) / (μ_D * x))
            ≤ (2 * x ^ (τ / 8)) * (((16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) +
                16 * (B_max : ℝ) + 16) * x ^ (τ / 8)) / (μ_D * x)) :=
              mul_le_mul hL_ub (div_le_div_of_nonneg_right hnum_le (by positivity))
                (by positivity) (by positivity)
          _ ≤ 4 * C_err1 * (x ^ (τ / 4) / x) := by
              rw [show (2 * x ^ (τ / 8)) * (((16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) +
                  16 * (B_max : ℝ) + 16) * x ^ (τ / 8)) / (μ_D * x)) =
                  (2 * (16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) + 16 * (B_max : ℝ) + 16) / μ_D) *
                  (x ^ (τ / 8) * x ^ (τ / 8) / x) by ring,
                show x ^ (τ / 8) * x ^ (τ / 8) = x ^ (τ / 4) by
                  rw [← Real.rpow_add hx_pos]; congr 1; ring]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp only [C_err1, μ_D]; rw [← mul_div_assoc]
              refine div_le_div_of_nonneg_right ?_ hμD_pos.le
              nlinarith only [Nat.cast_nonneg (α := ℝ) B_max, Nat.cast_nonneg (α := ℝ) d]
          _ = 4 * C_err1 / x ^ (1 - τ / 4) := by
              rw [div_eq_mul_inv]; congr 1
              rw [Real.rpow_sub hx_pos 1 (τ / 4), Real.rpow_one, inv_div]; ring
      refine hlhs_le.trans ?_; dsimp only [c_reach]
      have hx_pow_pos : 0 < x ^ (1 - τ / 4) := Real.rpow_pos_of_pos hx_pos _
      rw [div_div, div_le_div_iff₀ hx_pow_pos (mul_pos (pow_pos hlog_pos _) zero_lt_two)]
      have hl2' := (div_lt_iff₀ hx_pow_pos).mp hl2; rw [div_mul_eq_mul_div] at hl2'
      linarith only [(lt_div_iff₀ (mul_pos (by norm_num) hC_err1_pos)).mp hl2']
    · dsimp only [Function.comp_def] at hl1
      have hlhs_ub : 2 * (1 + x ^ ((2 : ℝ) / 3 - τ / 2)) * Real.log 2 +
          (Real.log 2 / 8) * x ^ ((2 : ℝ) / 3 - τ / 2) ≤
          5 * Real.log 2 * x ^ ((2 : ℝ) / 3 - τ / 2) := by
        nlinarith only [hM_ge1, Real.log_pos one_lt_two]
      have hdiv_le : 5 * Real.log 2 ≤ (c_hit / 4 / (Real.log x) ^ (d + 2)) * x ^ (τ / 8) := by
        have hl1' := (div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos (τ / 8))).mp hl1
        rw [div_mul_eq_mul_div] at hl1'
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog_pos _)]
        linarith only [(lt_div_iff₀ (by positivity : 0 < 5 * Real.log 2)).mp hl1']
      have hmid : 5 * Real.log 2 * x ^ ((2 : ℝ) / 3 - τ / 2) ≤
          (c_hit / 4 / (Real.log x) ^ (d + 2)) * x ^ ((2 : ℝ) / 3 - 3 * τ / 8) := by
        rw [show x ^ ((2 : ℝ) / 3 - 3 * τ / 8) = x ^ ((2 : ℝ) / 3 - τ / 2) * x ^ (τ / 8) by
          rw [← Real.rpow_add hx_pos]; congr 1; ring]
        exact (mul_le_mul_of_nonneg_right hdiv_le
          (Real.rpow_nonneg hx_pos.le ((2 : ℝ) / 3 - τ / 2))).trans_eq (by ring)
      have htop : (c_hit / 4 / (Real.log x) ^ (d + 2)) * x ^ ((2 : ℝ) / 3 - 3 * τ / 8) ≤
          (K_probe : ℝ) * (c_reach / 4) := by
        dsimp only [c_reach]; rw [div_right_comm _ _ 4, mul_comm (K_probe : ℝ)]
        exact mul_le_mul_of_nonneg_left hKp_lb (by positivity)
      exact hlhs_ub.trans (hmid.trans htop)
    · dsimp only [Function.comp_def] at hr2; push_cast
      have hprod1 : (K_probe : ℝ) * (L_cap : ℝ) * p_coll ≤
          (128 / μ_D) * x ^ ((1 : ℝ) / 3 - 5 * τ / 8) := by
        dsimp only [p_coll]
        calc (K_probe : ℝ) * (L_cap : ℝ) * (8 * ((K_probe : ℝ) + 1) / (μ_D * x))
            ≤ (2 * x ^ ((2 : ℝ) / 3 - 3 * τ / 8)) * (2 * x ^ (τ / 8)) *
                (8 * (4 * x ^ ((2 : ℝ) / 3 - 3 * τ / 8)) / (μ_D * x)) :=
              mul_le_mul (mul_le_mul hKp_ub hL_ub (Nat.cast_nonneg _) (by positivity))
                (div_le_div_of_nonneg_right (by linarith only [hKp_ub, hKp_ge1]) (by positivity))
                (by positivity) (by positivity)
          _ = (128 / μ_D) * (x ^ ((2 : ℝ) / 3 - 3 * τ / 8) * x ^ (τ / 8) *
                x ^ ((2 : ℝ) / 3 - 3 * τ / 8) / x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = (128 / μ_D) * x ^ ((1 : ℝ) / 3 - 5 * τ / 8) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_sub hx_pos]
              congr 2; ring
      refine hprod1.trans ?_
      rw [show x ^ ((1 : ℝ) / 3 - 5 * τ / 8) =
        x ^ ((2 : ℝ) / 3 - τ / 2) * x ^ (-((1 : ℝ) / 3 + τ / 8)) by
        rw [← Real.rpow_add hx_pos]; congr 1; ring]
      have hr2' := (lt_div_iff₀ (div_pos (by norm_num : (0 : ℝ) < 128) hμD_pos)).mp hr2
      linarith only [mul_le_mul_of_nonneg_right hr2'.le
        (Real.rpow_nonneg hx_pos.le ((2 : ℝ) / 3 - τ / 2))]
  obtain ⟨M_bfs, hM_bfs⟩ := Filter.eventually_atTop.mp hev_bfs
  obtain ⟨N_bfs, hN_bfs⟩ := Filter.eventually_atTop.mp (hm_top.eventually_ge_atTop (M_bfs : ℝ))
  obtain ⟨N_as, hN_as⟩ := Filter.eventually_atTop.mp h_asymp
  refine ⟨max N₀ (max N_bfs N_as), fun n hn hk3 ↦ ?_⟩
  obtain ⟨_, _, hdeg_sub, hloc⟩ := hprop n ((le_max_left _ _).trans hn)
  have hm_bfs : M_bfs ≤ m n := by
    exact_mod_cast hN_bfs n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨hM_peel_le, hx4, hc_le2, h2KL_le, herr_le, hhit_exp, hcoll_exp⟩ :=
    hN_as n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  intro T_2 L_cap K_probe K_seed M_unexp ν_crit
  refine ⟨h2KL_le, fun c_target st_seed hinv_seed hQ_ge hdist_seed hV_seed ↦ ?_⟩
  intro μ E_seed mp; classical
  let x := (m n : ℝ); let y := x ^ ((2 : ℝ) / 3 - τ / 2)
  have hx_pos : 0 < x := by dsimp only [x]; linarith only [hx4]
  have hy_ge1 : (1 : ℝ) ≤ y :=
    Real.one_le_rpow (by dsimp only [x]; linarith only [hx4]) (by linarith)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by dsimp only [x]; linarith only [hx4])
  let c_reach := c_hit / (Real.log x) ^ (d + 2)
  have hc_pos : 0 < c_reach := div_pos hchit_pos (pow_pos hlog_pos _)
  let p_coll := 8 * ((K_probe : ℝ) + 1) / (μ_D * x)
  have htail_all := fun A f V_seen h' hf hA hV hh' ↦
    (hloc h'.1.1 A f V_seen h' hf hA hV (mem_unexposedComp.mpr ⟨rfl, hh'⟩)).1
  have hsub_all := fun A f V_seen h' hf hA hV hh' ↦
    (hloc h'.1.1 A f V_seen h' hf hA hV (mem_unexposedComp.mpr ⟨rfl, hh'⟩)).2
  have hreach_lb : ∀ h_root ∈ st_seed.Q_cur, ∀ c₀ ∈ ProbabilityTheory.torusBall h_root.1.1 1,
      c_reach ≤ bfsReachProb d B_max ν_crit T_2
        (targetVecTo c_target c₀) L_cap (BFSSeqState.init d) := fun h_root hmem c₀ hc₀ ↦ by
    have h1 := ProbabilityTheory.mem_torusBall.mp hc₀
    rw [ProbabilityTheory.torusDist_comm] at h1
    have h2 := ProbabilityTheory.torusDist_triangle c₀ h_root.1.1 c_target
    have hnorm_le : ((∑ j : Fin d, (targetVecTo c_target c₀ j).natAbs : ℕ) : ℝ) ≤
        Real.sqrt (T_2 : ℝ) := by
      rw [targetVecTo_def, sum_natAbs_torusDiffToLattice]
      exact (Nat.cast_le.mpr (by omega)).trans (hdist_seed h_root hmem)
    have hbfs := hM_bfs (m n) hm_bfs (targetVecTo c_target c₀) hnorm_le
    rw [show (τ / 2) / 4 = τ / 8 by ring] at hbfs
    rwa [bfsReachProb_init_eq_sum_bfsHistWeight]
  let step_mp := multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur
  have hlen_K : 2 * K_probe * L_cap ≤ st_seed.Q_cur.length := h2KL_le.trans hQ_ge
  have hlt_of_j : ∀ j < K_probe, 2 * j * L_cap < st_seed.Q_cur.length := fun j hj ↦ by
    have hL1 : 1 ≤ L_cap := le_max_left 1 _
    have : 2 * j * L_cap + 2 * L_cap ≤ 2 * K_probe * L_cap :=
      (by ring : 2 * j * L_cap + 2 * L_cap = 2 * (j + 1) * L_cap).trans_le
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    omega
  have hP_mp : ∀ j < K_probe, ∀ σ ms, ProbeStepInv L_cap st_seed j ms →
      IsMacroBalancedMatching (deg n) θ σ → AgreesOn ms.1.A ms.1.f σ →
      ProbeStepInv L_cap st_seed (j + 1) (step_mp σ ms) := fun j hj _ ms hp hbal hagr ↦
    (probeStepInv_step hk3 θ B_max ν_crit T_2 L_cap c_target hbal hinv_seed hp hagr
      (hlt_of_j j hj)).1
  have hA_mp : ∀ j < K_probe, ∀ σ ms, ProbeStepInv L_cap st_seed j ms →
      IsMacroBalancedMatching (deg n) θ σ → AgreesOn ms.1.A ms.1.f σ →
      ms.1.A ⊆ (step_mp σ ms).1.A ∧ AgreesOn ms.1.A ms.1.f (step_mp σ ms).1.f ∧
      AgreesOn (step_mp σ ms).1.A (step_mp σ ms).1.f σ ∧
      (∀ σ', IsMacroBalancedMatching (deg n) θ σ' →
        AgreesOn (step_mp σ ms).1.A (step_mp σ ms).1.f σ' →
        step_mp σ' ms = step_mp σ ms) := fun j hj _ ms hp hbal hagr ↦ by
    obtain ⟨_, hAs, hAo, hAg, _⟩ :=
      probeStepInv_step hk3 θ B_max ν_crit T_2 L_cap c_target hbal hinv_seed hp hagr
        (hlt_of_j j hj)
    exact ⟨hAs, hAo, hAg, fun _ _ ha' ↦
      multiProbeStep_congr_of_agreesOn hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur ms
        hAg ha'⟩
  have hV_ms_of_inv : ∀ j < K_probe, ∀ ms, ProbeStepInv L_cap st_seed j ms →
      ∀ c, (#(ms.1.V_seen.filter (·.1 = c)) : ℝ) + (L_cap : ℝ) ≤ δ_exp * x := fun j hj ms hp c ↦ by
    have hc1 := card_filter_le_add_sdiff (·.1 = c) st_seed.V_seen ms.1.V_seen
    have hc2 := hp.card_V_le
    have : j * L_cap + L_cap ≤ K_probe * L_cap :=
      (by ring : j * L_cap + L_cap = (j + 1) * L_cap).trans_le (Nat.mul_le_mul_right _ (by omega))
    exact (show (#(ms.1.V_seen.filter (·.1 = c)) : ℝ) + (L_cap : ℝ) ≤
      (#(st_seed.V_seen.filter (·.1 = c)) : ℝ) + ((K_probe * L_cap : ℕ) : ℝ) by
      exact_mod_cast (by omega : #(ms.1.V_seen.filter (·.1 = c)) + L_cap ≤
        #(st_seed.V_seen.filter (·.1 = c)) + K_probe * L_cap)).trans (hV_seed c)
  have hsm_half := balSet_supermartingale_proj Prod.fst (by linarith only [hc_le2]) K_probe step_mp
    (fun _ ms ↦ (1 / 2 : ℝ) ^ #ms.2) (ProbeStepInv L_cap st_seed) hP_mp hA_mp
    (fun j hj ms hp _ ↦ multiProbeStep_half_pow_integral_le hk3 hμD_pos hB2 hνB hsup hx_pos
      (hM_peel x hM_peel_le) hdeg_sub htail_all hsub_all T_2 L_cap (le_max_left 1 _)
      (le_max_left 1 _) c_target hinv_seed hp (hlt_of_j j hj) (hV_ms_of_inv j hj ms hp) hc_pos.le
      hreach_lb herr_le)
    K_probe 0 (by omega) (pauseStubState st_seed, ∅) (probeStepInv_zero L_cap hinv_seed)
  have hpcoll_nn : 0 ≤ p_coll := by dsimp only [p_coll]; positivity
  have hsm_two := balSet_supermartingale_proj Prod.fst (pow_nonneg (by linarith) L_cap) K_probe
    step_mp (fun _ ms ↦ (2 : ℝ) ^ #(ms.2 ∩ ms.1.A)) (ProbeStepInv L_cap st_seed) hP_mp hA_mp
    (fun j hj ms hp _ ↦ multiProbeStep_two_pow_exposed_integral_le hk3 hμD_pos B_max ν_crit hx_pos
      hdeg_sub hsub_all T_2 L_cap K_probe c_target hinv_seed hp hj.le (hlt_of_j j hj)
      (hV_ms_of_inv j hj ms hp))
    K_probe 0 (by omega) (pauseStubState st_seed, ∅) (probeStepInv_zero L_cap hinv_seed)
  simp only [pauseStubState_A, pauseStubState_f, Finset.card_empty, pow_zero,
    mul_one, Finset.empty_inter] at hsm_half hsm_two
  have hmp_iter : ∀ σ, (fun ms ↦ step_mp σ ms)^[K_probe] (pauseStubState st_seed, ∅) = mp σ :=
    fun σ ↦ (runMultiProbes_eq_iterate hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur σ
      (pauseStubState st_seed, ∅) K_probe).symm
  simp_rw [hmp_iter] at hsm_half hsm_two
  let M_hit := max 1 (Nat.ceil y); let H_bad := max 1 (Nat.ceil (y / 4))
  let Bad1 := {σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)) | #(mp σ).2 < M_hit}
  let Bad2 := {σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)) | H_bad ≤ #((mp σ).2 ∩ (mp σ).1.A)}
  have hsub_bad : E_seed ∩ {σ | #((mp σ).2 \ (mp σ).1.A) < M_unexp} ⊆
      (E_seed ∩ Bad1) ∪ (E_seed ∩ Bad2) := fun σ ⟨hE, hlt_u⟩ ↦ by
    rw [Set.mem_ofPred_eq] at hlt_u
    by_cases hb1 : #(mp σ).2 < M_hit
    · exact .inl ⟨hE, hb1⟩
    by_cases hb2 : H_bad ≤ #((mp σ).2 ∩ (mp σ).1.A)
    · exact .inr ⟨hE, hb2⟩
    exfalso; push Not at hb1 hb2
    have hcard_add := Finset.card_sdiff_add_card_inter (mp σ).2 (mp σ).1.A
    by_cases hy4 : y ≤ 4
    · have hH1 : H_bad = 1 := max_eq_left (Nat.ceil_le.mpr (by push_cast; linarith only [hy4]))
      have hMu_le : M_unexp ≤ M_hit := max_le_max le_rfl (Nat.ceil_mono (by linarith only [hy_ge1]))
      omega
    · push Not at hy4
      have hH_lt : (H_bad : ℝ) < y / 4 + 1 := by
        rw [show H_bad = Nat.ceil (y / 4) from
          max_eq_right (Nat.lt_ceil.mpr (by push_cast; linarith only [hy4])).le]
        exact Nat.ceil_lt_add_one (by positivity)
      have h1 : (#((mp σ).2 ∩ (mp σ).1.A) : ℝ) + 1 ≤ (H_bad : ℝ) := by exact_mod_cast hb2
      have hM_ge_y : y ≤ (#(mp σ).2 : ℝ) :=
        (Nat.le_ceil y).trans ((Nat.cast_le.mpr (le_max_right 1 _)).trans (Nat.cast_le.mpr hb1))
      have hsdiff_real : (#((mp σ).2 \ (mp σ).1.A) : ℝ) + (#((mp σ).2 ∩ (mp σ).1.A) : ℝ) =
          (#(mp σ).2 : ℝ) := by exact_mod_cast hcard_add
      have hge_half : (1 / 2 : ℝ) * y ≤ (#((mp σ).2 \ (mp σ).1.A) : ℝ) := by
        linarith only [h1, hH_lt, hM_ge_y, hsdiff_real, hy4]
      have h1_le : 1 ≤ #((mp σ).2 \ (mp σ).1.A) := by
        exact_mod_cast (by linarith only [hge_half, hy4] : (0 : ℝ) < (#((mp σ).2 \ (mp σ).1.A) : ℝ))
      have hMu_le : M_unexp ≤ #((mp σ).2 \ (mp σ).1.A) := max_le h1_le (Nat.ceil_le.mpr hge_half)
      omega
  have hbad1_le : μ.real (E_seed ∩ Bad1) ≤ Real.exp (-(Real.log 2 / 8) * y) * μ.real E_seed := by
    have hmarkov := integral_balSet_le_of_nonneg_weight (deg := deg n) (E := E_seed) Bad1
      (pow_pos (by positivity : (0 : ℝ) < 1 / 2) M_hit) (W := fun σ ↦ (1 / 2 : ℝ) ^ #(mp σ).2)
      (fun _ _ ↦ pow_nonneg (by positivity) _)
      (fun _ hσ ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) hσ.2.le)
    refine hmarkov.trans ((div_le_div_of_nonneg_right hsm_half (by positivity)).trans ?_)
    rw [mul_div_right_comm]; refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have h0mc : 0 ≤ 1 - c_reach / 4 :=
      sub_nonneg.mpr (div_le_one_of_le₀ (hc_le2.trans (by norm_num)) (by norm_num))
    have h1mc : 1 - c_reach / 4 ≤ Real.exp (-(c_reach / 4)) := by
      rw [sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp _
    have hpow_le : (1 - c_reach / 4) ^ K_probe ≤ Real.exp (-(K_probe : ℝ) * (c_reach / 4)) :=
      (pow_le_pow_left₀ h0mc h1mc K_probe).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    refine (div_le_div_of_nonneg_right hpow_le (by positivity)).trans ((show
      Real.exp (-(K_probe : ℝ) * (c_reach / 4)) / ((1 / 2 : ℝ) ^ M_hit) =
        Real.exp ((M_hit : ℝ) * Real.log 2 - (K_probe : ℝ) * (c_reach / 4)) by
      rw [div_eq_mul_inv, show ((1 / 2 : ℝ) ^ M_hit)⁻¹ = Real.exp ((M_hit : ℝ) * Real.log 2) by
        rw [show ((1 / 2 : ℝ) ^ M_hit)⁻¹ = (2 : ℝ) ^ M_hit by rw [← inv_pow]; norm_num,
          ← Real.rpow_natCast 2 M_hit, Real.rpow_def_of_pos zero_lt_two, mul_comm],
        ← Real.exp_add]; congr 1; ring).le.trans (Real.exp_le_exp.mpr ?_))
    have hM_ub : (M_hit : ℝ) ≤ 1 + y := by
      rw [show M_hit = Nat.ceil y from max_eq_right (Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hy_ge1)).ne')]
      exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
    nlinarith only [hM_ub, Real.log_pos one_lt_two, hhit_exp]
  have hbad2_le : μ.real (E_seed ∩ Bad2) ≤ Real.exp (-(Real.log 2 / 8) * y) * μ.real E_seed := by
    have hmarkov := integral_balSet_le_of_nonneg_weight (deg := deg n) (E := E_seed) Bad2
      (pow_pos zero_lt_two H_bad) (W := fun σ ↦ (2 : ℝ) ^ #((mp σ).2 ∩ (mp σ).1.A))
      (fun _ _ ↦ pow_nonneg zero_le_two _) (fun _ hσ ↦ pow_le_pow_right₀ (by norm_num) hσ.2)
    refine hmarkov.trans ((div_le_div_of_nonneg_right hsm_two (by positivity)).trans ?_)
    rw [mul_div_right_comm]; refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hpow_le : ((1 + p_coll) ^ L_cap) ^ K_probe ≤
        Real.exp (((K_probe * L_cap : ℕ) : ℝ) * p_coll) := by
      rw [← pow_mul, mul_comm L_cap K_probe]
      have h1pe : 1 + p_coll ≤ Real.exp p_coll := by rw [add_comm]; exact Real.add_one_le_exp p_coll
      exact (pow_le_pow_left₀ (add_nonneg zero_le_one hpcoll_nn) h1pe _).trans_eq
        (by rw [← Real.exp_nat_mul])
    refine (div_le_div_of_nonneg_right hpow_le (by positivity)).trans ((show
      Real.exp (((K_probe * L_cap : ℕ) : ℝ) * p_coll) / ((2 : ℝ) ^ H_bad) =
        Real.exp (((K_probe * L_cap : ℕ) : ℝ) * p_coll - (H_bad : ℝ) * Real.log 2) by
      rw [show (2 : ℝ) ^ H_bad = Real.exp ((H_bad : ℝ) * Real.log 2) by
        rw [← Real.rpow_natCast 2 H_bad, Real.rpow_def_of_pos zero_lt_two, mul_comm],
          ← Real.exp_sub]).le.trans (Real.exp_le_exp.mpr ?_))
    have hH_lb : y / 4 ≤ (H_bad : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    nlinarith only [hH_lb, Real.log_pos one_lt_two, hcoll_exp]
  have hu := (measureReal_mono (μ := μ) hsub_bad (measure_ne_top _ _)).trans
    (measureReal_union_le (μ := μ) _ _)
  exact hu.trans ((add_le_add hbad1_le hbad2_le).trans_eq (by dsimp only [y, x]; ring))

end SeedToSpread

end Papers.arxiv_2108_04112

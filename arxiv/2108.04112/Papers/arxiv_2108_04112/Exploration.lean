module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112v2,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.BranchingStopping
public import Papers.arxiv_2108_04112.ExplorationSymmetry

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Independence.InfinitePi

/-!
# Exploration Process Domination, Stub-Queue Explorer, and Local Large Components

Formalizes Section 4.1 (``, L768–981) of Ivan Kryven and Rik
Versendaal, *Giant component in the configuration model under geometric constraints*
(`arXiv:2108.04112v2`), under standard Lean axioms: Errata #3 & #4 (`Prop 4.1`, `Prop 4.3`),
one-step truncated size-biased domination, stub-queue explorer, multi-step coupling, repaired
`Prop 4.3`, and `Prop 4.4`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Source Discrepancies #3 & #4 Counterexamples -/

section ErrataProp41Prop43

private lemma totalActiveNorm_one_eq_zero_of_deg_zero {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {v : CompartmentVertex d k m} (hv : deg v = 0)
    (initR : CompartmentIdx d k → Finset (CompartmentVertex d k m))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    totalActiveNorm σ initR (initAOfVertex v) 1 = 0 := by
  rw [totalActiveNorm_def, Finset.sum_eq_zero_iff]; intro i _
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
  obtain ⟨-, j, u, hu, e, he⟩ := mem_explorationA_succ.mp hw
  rw [explorationA_zero, mem_initAOfVertex] at hu
  rcases (toCompartmentGraph_isLink σ e u w).mp he with ⟨h₁, h₂, -, -, -, -, ⟨h, _⟩ | ⟨_, h⟩⟩
  · exact Fin.elim0 (hv ▸ (hu.2 ▸ h) ▸ h₁.2)
  · exact Fin.elim0 (hv ▸ (hu.2 ▸ h) ▸ h₂.2)

/-- **Erratum #3 (Proposition 4.1 counterexample)**: for `D = (1/3) δ₀ + (2/3) δ₃`, `D` satisfies
Theorem 2.2's supercriticality and exponential-moment hypotheses, yet starting at any degree-0
vertex `v` gives `‖A₁‖ = 0` identically; moreover, for every `d ≥ 1`, there exist sequences
`k, m, deg` satisfying all Theorem 2.2 scaling and degree-convergence hypotheses (`k n → ∞`,
`m n → ∞`, `k n ^ d * m n / n → 1`, `∃ κ, n / m n ^ κ → 0`, and `ConvergentDegreeSeq k m deg D`)
for which exposing the degree-3 vertices (`≤ (3/4) m` per compartment) leaves `0` active neighbors
from every unexposed vertex. -/
theorem exists_prop_exploration_lower_bound_counterexample :
    let D : Measure ℕ := (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 3
    IsProbabilityMeasure D ∧ (0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D) ∧
      (∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D) ∧
      (∀ (d k m : ℕ) [NeZero k] (deg : CompartmentVertex d k m → ℕ)
        (v : CompartmentVertex d k m), deg v = 0 →
        (∀ σ : Equiv.Perm (SimpleGraph.HalfEdge deg),
          totalActiveNorm σ (fun _ ↦ ∅) (initAOfVertex v) 1 = 0) ∧
        (compartmentModelMeasure deg).real
          {σ | 1 ≤ totalActiveNorm σ (fun _ ↦ ∅) (initAOfVertex v) 1} = 0 ∧
        (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S₁ : Ω → ℕ},
          0 < P.real {ω | 1 ≤ S₁ ω} → ¬ ∀ a : ℕ, P.real {ω | a ≤ S₁ ω} ≤
            (compartmentModelMeasure deg).real
              {σ | a ≤ totalActiveNorm σ (fun _ ↦ ∅) (initAOfVertex v) 1})) ∧
      (∀ d : ℕ, 1 ≤ d → ∃ (k m : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n),
        ∃ (deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ)
        (S_exp : ∀ n, CompartmentIdx d (k n) → Finset (CompartmentVertex d (k n) (m n))),
        ConvergentDegreeSeq k m deg D ∧ (∀ᶠ n in atTop, 3 ≤ k n) ∧
        Tendsto k atTop atTop ∧
        Tendsto (fun n ↦ (m n : ℝ)) atTop atTop ∧
        Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1) ∧
        (∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0)) ∧
        ∀ n i, S_exp n i ⊆ compartmentFinset d (k n) (m n) i ∧
          1 ≤ (3 / 4 : ℝ) * (m n : ℝ) ∧ (#(S_exp n i) : ℝ) ≤ (3 / 4 : ℝ) * (m n : ℝ) ∧
          (∀ x ∈ compartmentFinset d (k n) (m n) i \ S_exp n i, deg n x = 0) ∧
          ∀ (v : CompartmentVertex d (k n) (m n)) (σ), v ∉ S_exp n v.1 →
            @totalActiveNorm d (k n) (m n) ⟨Nat.pos_iff_ne_zero.mp (hk n)⟩ (deg n) σ
              (S_exp n) (initAOfVertex v) 1 = 0) := by
  let D : Measure ℕ := (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 3
  have h13 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h23 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure D := ⟨by
    simp only [D, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.add_div]
    rw [show (1 + 2 : ℝ≥0∞) = 3 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hint (f : ℕ → ℝ) : Integrable f D := ((integrable_dirac (by simp)).smul_measure
    h13).add_measure ((integrable_dirac (by simp)).smul_measure h23)
  have heq (f : ℕ → ℝ) : ∫ r, f r ∂D = (1 / 3 : ℝ) * f 0 + (2 / 3 : ℝ) * f 3 := by
    rw [show D = _ from rfl, integral_add_measure ((integrable_dirac (by simp)).smul_measure h13)
      ((integrable_dirac (by simp)).smul_measure h23), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    simp [ENNReal.toReal_div]
  refine ⟨hprob, by rw [heq]; norm_num, ⟨1, one_pos, hint _⟩, fun d k m _ deg v hv ↦ ?_,
    fun d _ ↦ ?_⟩
  · have h0 := totalActiveNorm_one_eq_zero_of_deg_zero hv (fun _ ↦ ∅)
    exact ⟨h0, by simp [h0], fun hpos hdom ↦ by have h1 := hdom 1; simp [h0] at h1; linarith⟩
  · let α : ℝ := 1 / ((d : ℝ) + 1)
    let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ α
    let k : ℕ → ℕ := fun n ↦ max 3 (Nat.floor (f n))
    let q : ℕ → ℕ := fun n ↦ max 1 (n / (3 * (k n) ^ d))
    let m : ℕ → ℕ := fun n ↦ 3 * q n
    let deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ :=
      fun n x ↦ if x.2.1 < 2 * q n then 3 else 0
    let S_exp : ∀ n, CompartmentIdx d (k n) → Finset (CompartmentVertex d (k n) (m n)) :=
      fun n i ↦ (compartmentFinset d (k n) (m n) i).filter (fun x ↦ deg n x = 3)
    have hq1 (n : ℕ) : 1 ≤ q n := le_max_left 1 _
    have hk1 (n : ℕ) : 1 ≤ k n := le_trans (by decide : 1 ≤ 3) (le_max_left 3 _)
    have hf_pow (n : ℕ) : (f n) ^ (d + 1) = (n : ℝ) := by
      dsimp only [f, α]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), Nat.cast_add, Nat.cast_one,
        one_div_mul_cancel (by positivity : (d : ℝ) + 1 ≠ 0), Real.rpow_one]
    have hf_top : Tendsto f atTop atTop := tendsto_atTop.mpr fun B ↦
      eventually_atTop.mpr ⟨Nat.ceil ((max B 0) ^ (d + 1)), fun n hn ↦ (le_max_left B 0).trans <|
        le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (Real.rpow_nonneg (Nat.cast_nonneg n) α) <| by
          rw [hf_pow]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)⟩
    have hk_top : Tendsto k atTop atTop := tendsto_atTop.mpr fun b ↦
      (hf_top.eventually_ge_atTop (b : ℝ)).mono fun n hn ↦
        (Nat.le_floor hn).trans (le_max_right _ _)
    have hbound : ∀ᶠ n in atTop,
        1 - 3 * (f n)⁻¹ ≤ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) ∧
        ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) ≤ 1 ∧
        f n / 2 ≤ (m n : ℝ) ∧
        (n : ℝ) / ((m n : ℝ) ^ (d + 2)) ≤ (2 : ℝ) ^ (d + 2) * (f n)⁻¹ := by
      filter_upwards [hf_top.eventually_ge_atTop 6] with n hf6
      have hf_pos : 0 < f n := by linarith
      have hfd_pos : 0 < (f n) ^ d := pow_pos hf_pos d
      have hn_eq : (n : ℝ) = (f n) ^ d * f n := by rw [← hf_pow n, pow_succ]
      have hn_pos : 0 < (n : ℝ) := by rw [hn_eq]; positivity
      have hk_eq : k n = Nat.floor (f n) :=
        max_eq_right (Nat.le_floor (by norm_num; linarith))
      have hk_le : (k n : ℝ) ≤ f n := by rw [hk_eq]; exact Nat.floor_le hf_pos.le
      have hkd_le : (k n : ℝ) ^ d ≤ (f n) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le d
      have h3kd_half : 3 * (k n : ℝ) ^ d ≤ (n : ℝ) / 2 := by nlinarith
      have h3kd_pos : 0 < 3 * (k n) ^ d := Nat.mul_pos (by decide) (pow_pos (hk1 n) d)
      have h3kd_le_n : 3 * (k n) ^ d ≤ n := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
      have hq_eq : q n = n / (3 * (k n) ^ d) :=
        max_eq_right (Nat.div_pos h3kd_le_n h3kd_pos)
      have hprod_nat : (k n) ^ d * m n = (3 * (k n) ^ d) * (n / (3 * (k n) ^ d)) := by
        dsimp only [m]; rw [hq_eq]; ring
      have hprod_le : (k n : ℝ) ^ d * (m n : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hprod_nat.le.trans (Nat.mul_div_le n (3 * (k n) ^ d))
      have hprod_gt : (n : ℝ) < (k n : ℝ) ^ d * (m n : ℝ) + 3 * (k n : ℝ) ^ d := by
        have hlt_nat : n < (k n) ^ d * m n + 3 * (k n) ^ d := by
          rw [hprod_nat]
          have hdiv := Nat.div_add_mod n (3 * (k n) ^ d)
          have hmod := Nat.mod_lt n h3kd_pos
          omega
        exact_mod_cast hlt_nat
      have hm_ge : f n / 2 ≤ (m n : ℝ) := by
        have h1 : (f n) ^ d * (f n / 2) ≤ (f n) ^ d * (m n : ℝ) := by
          rw [← mul_div_assoc, ← hn_eq]
          have h2 : (n : ℝ) / 2 ≤ (k n : ℝ) ^ d * (m n : ℝ) := by linarith
          have h3 : (k n : ℝ) ^ d * (m n : ℝ) ≤ (f n) ^ d * (m n : ℝ) :=
            mul_le_mul_of_nonneg_right hkd_le (Nat.cast_nonneg _)
          linarith
        exact le_of_mul_le_mul_left h1 hfd_pos
      refine ⟨?_, (div_le_one hn_pos).mpr hprod_le, hm_ge, ?_⟩
      · have h3_div : 3 * (k n : ℝ) ^ d / (n : ℝ) ≤ 3 * (f n)⁻¹ := by
          rw [hn_eq, div_le_iff₀ (mul_pos hfd_pos hf_pos)]
          calc 3 * (k n : ℝ) ^ d ≤ 3 * (f n) ^ d := by linarith
            _ = 3 * (f n)⁻¹ * ((f n) ^ d * f n) := by field_simp [hf_pos.ne']
        have hsub : 1 - 3 * (k n : ℝ) ^ d / (n : ℝ) ≤
            ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) := by
          rw [sub_le_iff_le_add, ← add_div, one_le_div hn_pos]; linarith
        linarith
      · have hpow_le : (f n / 2) ^ (d + 2) ≤ (m n : ℝ) ^ (d + 2) :=
          pow_le_pow_left₀ (by positivity) hm_ge (d + 2)
        have hpow_eq : (f n / 2) ^ (d + 2) = (n : ℝ) * f n / (2 : ℝ) ^ (d + 2) := by
          rw [div_pow, pow_succ, hf_pow n]
        have hdiv_le : (n : ℝ) / ((m n : ℝ) ^ (d + 2)) ≤
            (n : ℝ) / ((n : ℝ) * f n / (2 : ℝ) ^ (d + 2)) := by
          rw [← hpow_eq]
          exact div_le_div_of_nonneg_left hn_pos.le (by positivity) hpow_le
        have hsimp : (n : ℝ) / ((n : ℝ) * f n / (2 : ℝ) ^ (d + 2)) =
            (2 : ℝ) ^ (d + 2) * (f n)⁻¹ := by
          field_simp [hn_pos.ne', hf_pos.ne']
        exact hdiv_le.trans_eq hsimp
    have hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop (hbound.mono fun _ h ↦ h.2.2.1)
        (hf_top.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hfinv : Tendsto (fun n ↦ (f n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hf_top
    have hlow_lim : Tendsto (fun n ↦ 1 - 3 * (f n)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hfinv.const_mul 3)
    have hkm_lim : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
        (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2.1)
    have hpoly_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ (d + 2))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hfinv.const_mul ((2 : ℝ) ^ (d + 2)))
        (Eventually.of_forall fun n ↦ by positivity) (hbound.mono fun _ h ↦ h.2.2.2)
    have hcnt3 (n) (i : CompartmentIdx d (k n)) : degCount (deg n) i 3 = 2 * q n := by
      rw [degCount_def, ← Finset.card_fin (2 * q n)]; symm
      refine Finset.card_bij (fun s _ ↦ (i, ⟨s.1, by dsimp [m]; omega⟩))
        (fun s _ ↦ Finset.mem_filter.mpr ⟨mem_compartmentFinset.mpr rfl, by simp [deg, s.2]⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x ↦ x.2.1) h)) fun x hx ↦ ?_
      obtain ⟨hj, hb⟩ := Finset.mem_filter.mp hx; simp only [deg] at hb
      split_ifs at hb with hlt
      exact ⟨⟨x.2.1, hlt⟩, Finset.mem_univ _, Prod.ext (mem_compartmentFinset.mp hj).symm
        (Fin.ext rfl)⟩
    have hcnt0 (n) (i : CompartmentIdx d (k n)) : degCount (deg n) i 0 = q n := by
      have hp := (compartmentFinset d (k n) (m n) i).card_filter_add_card_filter_not (deg n · = 3)
      have hne : (compartmentFinset d (k n) (m n) i).filter (deg n · ≠ 3) =
          (compartmentFinset d (k n) (m n) i).filter (deg n · = 0) := by
        ext x; simp only [Finset.mem_filter, deg]; split_ifs <;> simp_all
      rw [hne, ← degCount_def, ← degCount_def, hcnt3, card_compartmentFinset] at hp
      dsimp [m] at hp; omega
    have hcnt_o (n i j) (h0 : j ≠ 0) (h3 : j ≠ 3) : degCount (deg n) i j = 0 := by
      rw [degCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; dsimp [deg]; split_ifs <;> [exact h3.symm; exact h0.symm]
    refine ⟨k, m, hk1, deg, S_exp, convergentDegreeSeq_iff.mpr ⟨?_, ?_⟩,
      Eventually.of_forall fun n ↦ le_max_left 3 _, hk_top, hm_top, hkm_lim, ⟨d + 2, hpoly_lim⟩,
      fun n i ↦ ?_⟩
    · refine fun ε _ ↦ ⟨0, fun n _ i j ↦ ?_⟩
      have hqn : (q n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq1 n; omega)
      by_cases hj0 : j = 0
      · subst hj0; rw [hcnt0, show D.real {0} = 1 / 3 by rw [Measure.real]; simp [D]]
        dsimp only [m]; push_cast
        rw [show (q n : ℝ) / (3 * (q n : ℝ)) - 1 / 3 = 0 by field_simp; ring]; simpa
      · by_cases hj3 : j = 3
        · subst hj3; rw [hcnt3, show D.real {3} = 2 / 3 by
            rw [Measure.real]; simp [D, ENNReal.toReal_div]]
          dsimp only [m]; push_cast
          rw [show 2 * (q n : ℝ) / (3 * (q n : ℝ)) - 2 / 3 = 0 by field_simp; ring]; simpa
        · rw [hcnt_o n i j hj0 hj3, show D.real {j} = 0 by simp [D, Measure.real, hj0, hj3]]; simpa
    · refine fun ε _ ↦ ⟨0, fun n _ i ↦ ?_⟩
      have hqn : (q n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq1 n; omega)
      rw [halfTotalDeg_eq_tsum_degCount, tsum_eq_sum (s := ({3} : Finset ℕ))]
      · rw [Finset.sum_singleton, hcnt3, heq]; dsimp only [m]; push_cast
        rw [show 1 / 2 * (3 * (2 * (q n : ℝ))) / (3 * (q n : ℝ)) -
          (1 / 3 * 0 + 2 / 3 * 3) / 2 = 0 by field_simp; ring]; simpa
      · intro j hj; by_cases hj0 : j = 0; · simp [hj0]
        · simp [hcnt_o n i j hj0 (by simpa using hj)]
    · have hS_eq : #(S_exp n i) = 2 * q n := by simpa [S_exp, degCount_def] using hcnt3 n i
      have hq1r : (1 : ℝ) ≤ (q n : ℝ) := Nat.one_le_cast.mpr (hq1 n)
      refine ⟨Finset.filter_subset _ _, by dsimp only [m]; push_cast; linarith,
        by rw [hS_eq]; dsimp only [m]; push_cast; linarith, fun x hx ↦ ?_, fun v σ hv ↦ ?_⟩
      · have hx' := Finset.mem_sdiff.mp hx; simp only [S_exp, Finset.mem_filter, deg] at hx' ⊢
        split_ifs with h <;> [exact (hx'.2 ⟨hx'.1, by simp [h]⟩).elim; rfl]
      · have : NeZero (k n) := ⟨Nat.pos_iff_ne_zero.mp (hk1 n)⟩
        refine totalActiveNorm_one_eq_zero_of_deg_zero ?_ _ σ
        simp only [S_exp, Finset.mem_filter, mem_compartmentFinset, not_and, deg] at hv ⊢
        split_ifs with h <;> [exact (hv trivial (by simp [h])).elim; rfl]

/-- **Erratum #4 (Proposition 4.3 counterexample)**: on every finite compartment graph (`1 ≤ m`),
every realization hits `totalActiveNorm = 0` in at most `k ^ d * m` steps, so the unconditional
hitting probability equals `1`, exceeding `2 * m ^ (-K)` whenever `2 ≤ m` and `2 ≤ K`. -/
theorem exists_prop_component_bound_hitting_time_counterexample {d k m : ℕ} [NeZero k]
    (_hm : 1 ≤ m) (deg : CompartmentVertex d k m → ℕ) (v : CompartmentVertex d k m) :
    (∀ σ : Equiv.Perm (SimpleGraph.HalfEdge deg),
        ∃ l ≤ k ^ d * m, totalActiveNorm σ (fun _ ↦ ∅) (initAOfVertex v) l = 0) ∧
      (compartmentModelMeasure deg).real
        {σ | ∃ l : ℕ, totalActiveNorm σ (fun _ ↦ ∅) (initAOfVertex v) l = 0} = 1 ∧
      ∀ K : ℕ, 2 ≤ m → 2 ≤ K → 2 * (m : ℝ) ^ (-(K : ℝ)) <
        (compartmentModelMeasure deg).real
          {σ | ∃ l : ℕ, totalActiveNorm σ (fun _ ↦ ∅) (initAOfVertex v) l = 0} := by
  have hall (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
      ∃ l ≤ k ^ d * m, totalActiveNorm σ (fun _ ↦ ∅) (initAOfVertex v) l = 0 :=
    let ⟨l, hl, hemp⟩ := exists_explorationA_eq_empty σ v
    ⟨l, hl, by simp [totalActiveNorm_def, hemp]⟩
  have hone : (compartmentModelMeasure deg).real
      {σ | ∃ l : ℕ, totalActiveNorm σ (fun _ ↦ ∅) (initAOfVertex v) l = 0} = 1 := by
    rw [show {σ | ∃ l : ℕ, totalActiveNorm σ (fun _ ↦ ∅) (initAOfVertex v) l = 0} = Set.univ from
      Set.eq_univ_iff_forall.mpr fun σ ↦ let ⟨l, _, hl⟩ := hall σ; ⟨l, hl⟩, probReal_univ]
  refine ⟨hall, hone, fun K hm2 hK2 ↦ hone ▸ ?_⟩
  have h4 : (4 : ℝ) ≤ (m : ℝ) ^ (K : ℝ) := (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num).trans_le
    ((Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm2) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m))
        (by exact_mod_cast hK2)))
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ m)]
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4]

end ErrataProp41Prop43

/-! ### 2. Truncated Size-Biased Offspring Law and One-Step Domination (`Prop 4.1` Core) -/

section TruncatedOffspring

/-- Truncated new active stubs revealed by querying half-edge `h'` outside `(A, V_seen)`. -/
def stepOffspring {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (_A : Finset (SimpleGraph.HalfEdge deg))
    (V_seen : Finset (CompartmentVertex d k m)) (B_max : ℕ) (h' : SimpleGraph.HalfEdge deg) : ℕ :=
  if σ h' ≠ h' ∧ (σ h').1 ∉ V_seen then min (deg (σ h').1 - 1) B_max else 0

theorem stepOffspring_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (A : Finset (SimpleGraph.HalfEdge deg))
    (V_seen : Finset (CompartmentVertex d k m)) (B_max : ℕ) (h' : SimpleGraph.HalfEdge deg) :
    stepOffspring deg σ A V_seen B_max h' =
      if σ h' ≠ h' ∧ (σ h').1 ∉ V_seen then min (deg (σ h').1 - 1) B_max else 0 := by rfl

theorem stepOffspring_le {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (A : Finset (SimpleGraph.HalfEdge deg))
    (V_seen : Finset (CompartmentVertex d k m)) (B_max : ℕ) (h' : SimpleGraph.HalfEdge deg) :
    stepOffspring deg σ A V_seen B_max h' ≤ B_max := by
  rw [stepOffspring_def]; split_ifs <;> [exact min_le_right _ _; exact Nat.zero_le _]

/-- Signed active-stub drift increment `Δ(σ)` (`-2` on collisions/self-loops). -/
def stepDelta {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (A : Finset (SimpleGraph.HalfEdge deg))
    (V_seen : Finset (CompartmentVertex d k m)) (B_max : ℕ) (h' : SimpleGraph.HalfEdge deg) : ℤ :=
  if σ h' ≠ h' ∧ (σ h').1 ∉ V_seen then (stepOffspring deg σ A V_seen B_max h' : ℤ) - 1 else -2

theorem stepDelta_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (A : Finset (SimpleGraph.HalfEdge deg))
    (V_seen : Finset (CompartmentVertex d k m)) (B_max : ℕ) (h' : SimpleGraph.HalfEdge deg) :
    stepDelta deg σ A V_seen B_max h' =
      if σ h' ≠ h' ∧ (σ h').1 ∉ V_seen then (stepOffspring deg σ A V_seen B_max h' : ℤ) - 1
      else -2 := by rfl

private lemma nat_prob_sum_range_eq_one {ν : Measure ℕ} [IsProbabilityMeasure ν] {B : ℕ}
    (hνB : ν (Set.Ioi B) = 0) : ∑ k ∈ Finset.range (B + 1), ν.real {k} = 1 := by
  rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _),
    show (⋃ k ∈ Finset.range (B + 1), ({k} : Set ℕ)) = (Set.Ioi B)ᶜ by ext k; simp,
    probReal_compl_eq_one_sub .of_discrete, Measure.real, hνB, ENNReal.toReal_zero, sub_zero]

private lemma nat_prob_Ioi_eq_sum {ν : Measure ℕ} [IsProbabilityMeasure ν] {B : ℕ}
    (hνB : ν (Set.Ioi B) = 0) (r : ℕ) :
    ν.real (Set.Ioi r) = ∑ k ∈ (Finset.range (B + 1)).filter (r < ·), ν.real {k} := by
  let S := ⋃ k ∈ (Finset.range (B + 1)).filter (r < ·), ({k} : Set ℕ)
  have hset : Set.Ioi r = S ∪ (Set.Ioi r ∩ Set.Ioi B) := by
    ext k; simp only [S, Set.mem_Ioi, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_range, Set.mem_singleton_iff, exists_prop, exists_eq_right', Set.mem_inter_iff]
    omega
  rw [hset, measureReal_union (Set.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [S, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, Set.mem_singleton_iff,
      exists_prop, exists_eq_right', Set.mem_inter_iff, Set.mem_Ioi] at h1 h2; omega)
    .of_discrete (measure_ne_top _ _) (measure_ne_top _ _),
    show ν.real (Set.Ioi r ∩ Set.Ioi B) = 0 by
      rw [Measure.real, measure_mono_null Set.inter_subset_right hνB, ENNReal.toReal_zero],
    add_zero]
  exact measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)

private lemma nat_prob_integral_eq_sum {ν : Measure ℕ} [IsProbabilityMeasure ν] {B : ℕ}
    (hνB : ν (Set.Ioi B) = 0) (g : ℕ → ℝ) :
    ∫ k : ℕ, g k ∂ν = ∑ k ∈ Finset.range (B + 1), ν.real {k} * g k := by
  rw [integral_countable (integrable_natCast_of_Ioi_eq_zero hνB g),
    tsum_eq_sum (s := Finset.range (B + 1)) fun k hk ↦ by
      simp [Measure.real, measure_mono_null (Set.singleton_subset_iff.mpr
        (Nat.not_lt.mp (Finset.mem_range.not.mp hk))) hνB]]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _

private lemma integral_discrete_antitone_le {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (E : Set α)
    (X : α → ℕ) {B : ℕ} (hX : ∀ a, X a ≤ B) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hνB : ν (Set.Ioi B) = 0)
    (hdom : ∀ r : ℕ, ν.real (Set.Ioi r) * μ.real E ≤ μ.real (E ∩ {a | r < X a}))
    {g : ℕ → ℝ} (hg : Antitone g) :
    ∫ a in E, g (X a) ∂μ ≤ (∫ k : ℕ, g k ∂ν) * μ.real E := by
  classical
  have hg_ab (n : ℕ) (hn : n ≤ B) :
      g n = g 0 - ∑ r ∈ Finset.range B, if r < n then g r - g (r + 1) else 0 := by
    rw [show ∑ r ∈ Finset.range B, (if r < n then g r - g (r + 1) else 0) =
        ∑ r ∈ Finset.range n, (g r - g (r + 1)) from by
      rw [← Finset.sum_filter]; refine Finset.sum_congr (Finset.ext fun r ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.sum_range_sub' g n]; ring
  have hX_eq (a : α) : g (X a) = g 0 - ∑ r ∈ Finset.range B,
      ({a' | r < X a'} : Set α).indicator (fun _ ↦ g r - g (r + 1)) a := by
    rw [hg_ab (X a) (hX a)]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Set.indicator_apply]
  have hLHS : ∫ a in E, g (X a) ∂μ = g 0 * μ.real E - ∑ r ∈ Finset.range B,
      (g r - g (r + 1)) * μ.real (E ∩ {a | r < X a}) := by
    simp_rw [hX_eq]
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun r _ ↦
        (integrable_const _).indicator .of_discrete), integral_const, smul_eq_mul,
      mul_comm ((μ.restrict E).real Set.univ),
      show (μ.restrict E).real Set.univ = μ.real E by simp [Measure.real],
      integral_finsetSum _ fun r _ ↦ (integrable_const _).indicator .of_discrete]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply .of_discrete, Set.inter_comm _ E, ← Measure.real, mul_comm]
  have hRHS :
      ∫ k : ℕ, g k ∂ν = g 0 - ∑ r ∈ Finset.range B, (g r - g (r + 1)) * ν.real (Set.Ioi r) := by
    rw [nat_prob_integral_eq_sum hνB]
    have hrew : ∑ k ∈ Finset.range (B + 1), ν.real {k} * g k =
        ∑ k ∈ Finset.range (B + 1), (ν.real {k} * g 0 -
          ∑ r ∈ Finset.range B, if r < k then ν.real {k} * (g r - g (r + 1)) else 0) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [hg_ab k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
    rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, nat_prob_sum_range_eq_one hνB, one_mul,
      Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul, nat_prob_Ioi_eq_sum hνB r, mul_comm]
  rw [hLHS, hRHS, sub_mul, Finset.sum_mul]
  refine sub_le_sub_left (Finset.sum_le_sum fun r _ ↦ ?_) _
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdom r) (sub_nonneg.mpr (hg (Nat.le_succ r)))

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → Measure α) (t : Set α) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma exists_trunc_offspring_law (D : Measure ℕ)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D) :
    ∃ (B_max : ℕ) (η_trim : ℝ) (ν_sub : Measure ℕ) (ε_coll q_root s_step ρ_step : ℝ),
      2 ≤ B_max ∧ η_trim ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ IsProbabilityMeasure ν_sub ∧
      ν_sub (Set.Ioi B_max) = 0 ∧ 0 < ν_sub.real {0} ∧ 1 < offspringMean ν_sub ∧
      ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧ q_root ∈ Set.Ioo (0 : ℝ) 1 ∧
      s_step ∈ Set.Ioo q_root 1 ∧ ρ_step ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ r < B_max, ν_sub.real (Set.Ioi r) = (1 - η_trim) *
        ∑ j ∈ Finset.Icc (r + 1) B_max, (shiftedNatSizeBias D).real {j}) ∧
      ((1 - ε_coll) * (∑ j ∈ Finset.range (B_max + 1),
        ν_sub.real {j} * q_root ^ ((j : ℤ) - 1)) + ε_coll * q_root ^ (-2 : ℤ) = 1) ∧
      ((1 - ε_coll) * (∑ j ∈ Finset.range (B_max + 1),
        ν_sub.real {j} * s_step ^ ((j : ℤ) - 1)) + ε_coll * s_step ^ (-2 : ℤ) = ρ_step) ∧
      0 < (1 - ε_coll) * (offspringMean ν_sub - 1) - 4 * ε_coll := by
  let Z := shiftedNatSizeBias D
  obtain ⟨⟨hprobZ, hIntZ⟩, hμZ_gt1⟩ := (isSupercriticalOffspring_iff _).mp
    (isSupercriticalOffspring_shiftedNatSizeBias hmgf hsuper)
  have : IsProbabilityMeasure Z := hprobZ; let μ_Z := offspringMean Z
  have htsum_Z : HasSum (fun j : ℕ ↦ (j : ℝ) * Z.real {j}) μ_Z := by
    have hu : (⋃ j : ℕ, ({j} : Set ℕ)) = Set.univ := by ext j; simp
    have h1 := hasSum_integral_iUnion (fun _ ↦ .of_discrete)
      (fun _ _ h ↦ Set.disjoint_singleton.mpr h) (by rw [hu]; exact integrableOn_univ.mpr hIntZ)
    rw [hu, Measure.restrict_univ, ← offspringMean_def] at h1
    refine h1.congr_fun fun j ↦ ((setIntegral_congr_fun .of_discrete
      (g := fun _ : ℕ ↦ (j : ℝ)) fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]).trans ?_).symm
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  obtain ⟨B₀, hB₀⟩ := (Metric.tendsto_atTop.mp htsum_Z.tendsto_sum_nat) ((μ_Z - 1) / 2)
    (by linarith)
  let B_max : ℕ := max B₀ 2
  have hsum_Z_ge : (μ_Z + 1) / 2 < ∑ j ∈ Finset.range (B_max + 1), (j : ℝ) * Z.real {j} := by
    have h1 := (abs_lt.mp (hB₀ B₀ le_rfl)).1
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ ↦ (j : ℝ) * Z.real {j})
      (Finset.range_mono (Nat.le_succ_of_le (le_max_left B₀ 2)))
      (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg); linarith
  let η_trim : ℝ := (μ_Z - 1) / (2 * (μ_Z + 1))
  have hη_pos : 0 < η_trim := div_pos (by linarith) (by positivity)
  have hη_lt : η_trim < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let S_tail : ℝ := ∑ r ∈ Finset.Icc 1 B_max, (1 - η_trim) * Z.real {r}
  have hS_tail_le : S_tail ≤ 1 - η_trim := by
    rw [show S_tail = (1 - η_trim) * ∑ r ∈ Finset.Icc 1 B_max, Z.real {r} by
        simp only [S_tail, Finset.mul_sum],
      ← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)]
    exact mul_le_of_le_one_right (by linarith)
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  let p_r (k : ℕ) : ℝ := if k = 0 then 1 - S_tail else (1 - η_trim) * Z.real {k}
  have hp_nn (k : ℕ) : 0 ≤ p_r k := by
    dsimp [p_r]; split_ifs; · linarith
    · exact mul_nonneg (by linarith) measureReal_nonneg
  have hp_sum1 : ∑ j ∈ Finset.range (B_max + 1), p_r j = 1 := by
    have hIcc : Finset.Icc 1 B_max = (Finset.range B_max).image (· + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨a, ha, e⟩ ↦ by omega⟩
    rw [Finset.sum_range_succ', show ∑ x ∈ Finset.range B_max, p_r (x + 1) = S_tail from by
      simp only [S_tail, hIcc]; rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]; simp [p_r]]
    simp [p_r]
  let ν_sub : Measure ℕ := ∑ j ∈ Finset.range (B_max + 1), ENNReal.ofReal (p_r j) • Measure.dirac j
  have hprobν : IsProbabilityMeasure ν_sub := ⟨by
    simp only [ν_sub, measure_finset_sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hp_nn j, hp_sum1, ENNReal.ofReal_one]⟩
  have hν_B : ν_sub (Set.Ioi B_max) = 0 := by
    simp only [ν_sub, measure_finset_sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem (by
        simp [Nat.not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]), mul_zero]
  have hν_apply (k : ℕ) : ν_sub.real {k} = if k < B_max + 1 then p_r k else 0 := by
    rw [Measure.real, show ν_sub {k} = ∑ j ∈ Finset.range (B_max + 1),
        ENNReal.ofReal (p_r j) * (Measure.dirac j) {k} by
      simp only [ν_sub, measure_finset_sum_apply, smul_apply, smul_eq_mul]]
    split_ifs with hk
    · rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ (h (Finset.mem_range.mpr hk)).elim)]; simp [ENNReal.toReal_ofReal (hp_nn k)]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [show k ≠ j from fun e ↦ hk (e ▸ Finset.mem_range.mp hj)], ENNReal.toReal_zero]
  have hν0 : 0 < ν_sub.real {0} := by simp [hν_apply 0, p_r]; linarith
  have hν_sing {j : ℕ} (hj1 : 1 ≤ j) (hjB : j ≤ B_max) :
      ν_sub.real {j} = (1 - η_trim) * Z.real {j} := by
    rw [hν_apply j, ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_succ_of_le hjB)).elim]
    dsimp [p_r]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have hν_mean_eq : offspringMean ν_sub = ∑ j ∈ Finset.range (B_max + 1), ν_sub.real {j} * j := by
    rw [offspringMean_def, nat_prob_integral_eq_sum hν_B]
  have hμ_sub_gt : 1 < offspringMean ν_sub := by
    have hsum_eq : offspringMean ν_sub =
        (1 - η_trim) * ∑ j ∈ Finset.range (B_max + 1), (j : ℝ) * Z.real {j} := by
      rw [hν_mean_eq, Finset.sum_range_succ', Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hν_sing (by omega) (by have := Finset.mem_range.mp hj; omega)]; ring
    have h1 : (μ_Z + 3) / 4 = (1 - η_trim) * ((μ_Z + 1) / 2) := by
      have hne : μ_Z + 1 ≠ 0 := by linarith
      dsimp only [η_trim]; field_simp; ring
    linarith [mul_lt_mul_of_pos_left hsum_Z_ge (show 0 < 1 - η_trim by linarith)]
  have hIoi (r : ℕ) (hr : r < B_max) :
      ν_sub.real (Set.Ioi r) = (1 - η_trim) * ∑ j ∈ Finset.Icc (r + 1) B_max, Z.real {j} := by
    rw [nat_prob_Ioi_eq_sum hν_B r, Finset.mul_sum, show (Finset.range (B_max + 1)).filter
      (r < ·) = Finset.Icc (r + 1) B_max from by ext; simp; omega]
    exact Finset.sum_congr rfl fun j hj ↦ hν_sing (by have := (Finset.mem_Icc.mp hj).1; omega)
      (Finset.mem_Icc.mp hj).2
  let μ_sub := offspringMean ν_sub
  let ε_coll : ℝ := min (1 / 16) ((μ_sub - 1) / (4 * (μ_sub + 1)))
  have hε_pos : 0 < ε_coll := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hε_lt : ε_coll < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  let Φ (t : ℝ) : ℝ := (1 - ε_coll) * (∑ j ∈ Finset.range (B_max + 1),
    ν_sub.real {j} * t ^ ((j : ℤ) - 1)) + ε_coll * t ^ (-2 : ℤ)
  have hsum_ν := nat_prob_sum_range_eq_one hν_B; have hΦ1 : Φ 1 = 1 := by simp [Φ, hsum_ν]
  have hΦd : HasDerivAt Φ ((1 - ε_coll) * (μ_sub - 1) - 2 * ε_coll) 1 := by
    have hsum_eq : ∑ j ∈ Finset.range (B_max + 1), ν_sub.real {j} * ((j : ℝ) - 1) = μ_sub - 1 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_ν]
      rw [show μ_sub = ∑ j ∈ Finset.range (B_max + 1), ν_sub.real {j} * (j : ℝ) from hν_mean_eq]
    convert ((HasDerivAt.fun_sum (u := Finset.range (B_max + 1)) fun j _ ↦ by
      simpa using (hasDerivAt_zpow ((j : ℤ) - 1) 1 (Or.inl one_ne_zero)).const_mul
        (ν_sub.real {j})).const_mul (1 - ε_coll)).add
      ((hasDerivAt_zpow (-2) 1 (Or.inl one_ne_zero)).const_mul ε_coll) using 1
    push_cast; rw [hsum_eq]; ring
  have hd4_pos : 0 < (1 - ε_coll) * (μ_sub - 1) - 4 * ε_coll := by
    have h1 : ε_coll ≤ 1 / 16 := min_le_left _ _
    have h2 : ε_coll * (4 * (μ_sub + 1)) ≤ μ_sub - 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h3 : 1 < μ_sub := hμ_sub_gt
    nlinarith
  have hd_pos : 0 < (1 - ε_coll) * (μ_sub - 1) - 2 * ε_coll := by linarith
  obtain ⟨δ_s, _, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hΦd).eventually (lt_mem_nhds hd_pos)))
  let q₀ : ℝ := min (1 / 2) ((1 - ε_coll) * ν_sub.real {0} / 2)
  have h1mε : 0 < 1 - ε_coll := by linarith only [hε_lt]
  have hq₀_pos : 0 < q₀ := lt_min (by norm_num) (by positivity)
  have hq₀_le : q₀ ≤ 1 / 2 := min_le_left _ _
  let s_step : ℝ := max ((1 + q₀) / 2) (1 - δ_s / 2)
  have hq₀_lt_s : q₀ < s_step := lt_max_of_lt_left (by linarith only [hq₀_le])
  have hs_lt1 : s_step < 1 := max_lt (by linarith only [hq₀_le]) (by linarith)
  have hΦs_lt : Φ s_step < 1 := by
    have h1 := hball (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt1)]
                         linarith [le_max_right ((1 + q₀) / 2) (1 - δ_s / 2)]) hs_lt1.ne
    simp only [slope_def_field, hΦ1] at h1
    by_contra! hge; linarith [div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge)
      (sub_neg.mpr hs_lt1).le]
  have hΦq₀_gt : 1 < Φ q₀ := by
    have h0 : 2 ≤ (1 - ε_coll) * (ν_sub.real {0} * q₀ ^ ((0 : ℤ) - 1)) := by
      rw [zero_sub, zpow_neg_one, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hq₀_pos]
      linarith [min_le_right (1 / 2 : ℝ) ((1 - ε_coll) * ν_sub.real {0} / 2)]
    have hsum : ν_sub.real {0} * q₀ ^ ((0 : ℤ) - 1) ≤
        ∑ j ∈ Finset.range (B_max + 1), ν_sub.real {j} * q₀ ^ ((j : ℤ) - 1) := by
      simpa using Finset.single_le_sum
        (f := fun j : ℕ ↦ ν_sub.real {j} * q₀ ^ ((j : ℤ) - 1))
        (fun j _ ↦ mul_nonneg measureReal_nonneg (zpow_nonneg hq₀_pos.le _))
        (Finset.mem_range.mpr (Nat.succ_pos B_max))
    linarith [mul_le_mul_of_nonneg_left hsum h1mε.le,
      mul_nonneg hε_pos.le (zpow_nonneg hq₀_pos.le (-2 : ℤ))]
  have hcont : ContinuousOn Φ (Set.Icc q₀ s_step) := fun t ht ↦
    (((HasDerivAt.fun_sum (u := Finset.range (B_max + 1)) fun j _ ↦
      (hasDerivAt_zpow ((j : ℤ) - 1) t (Or.inl (hq₀_pos.trans_le ht.1).ne')).const_mul
        (ν_sub.real {j})).const_mul (1 - ε_coll)).add ((hasDerivAt_zpow (-2) t
      (Or.inl (hq₀_pos.trans_le ht.1).ne')).const_mul ε_coll)).continuousAt.continuousWithinAt
  obtain ⟨q_root, hq_mem, hq_eq⟩ :=
    intermediate_value_Icc' hq₀_lt_s.le hcont ⟨hΦs_lt.le, hΦq₀_gt.le⟩
  have hq_gt_q₀ : q₀ < q_root := hq_mem.1.lt_of_ne' fun h ↦ by linarith [h ▸ hq_eq]
  have hq_lt_s : q_root < s_step := hq_mem.2.lt_of_ne fun h ↦ by linarith [h ▸ hq_eq]
  have hΦs_pos : 0 < Φ s_step := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (B_max + 1), ν_sub.real {j} * s_step ^ ((j : ℤ) - 1) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg measureReal_nonneg (zpow_nonneg (hq₀_pos.trans hq₀_lt_s).le _)
    linarith [mul_nonneg h1mε.le hsum_nn,
      mul_pos hε_pos (zpow_pos (hq₀_pos.trans hq₀_lt_s) (-2 : ℤ))]
  exact ⟨B_max, η_trim, ν_sub, ε_coll, q_root, s_step, Φ s_step, le_max_right B₀ 2,
    ⟨hη_pos, hη_lt⟩, hprobν, hν_B, hν0, hμ_sub_gt, ⟨hε_pos, hε_lt⟩,
    ⟨hq₀_pos.trans hq_gt_q₀, hq_lt_s.trans hs_lt1⟩, ⟨hq_lt_s, hs_lt1⟩, ⟨hΦs_pos, hΦs_lt⟩,
    hIoi, hq_eq, rfl, hd4_pos⟩

section FiberBounds
variable {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
local notation "HE" => SimpleGraph.HalfEdge deg

private abbrev balSet' (θ : ℝ) (A : Finset HE) (f : HE → HE) :
    Set (Equiv.Perm HE) := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ}
private abbrev balEv' (θ : ℝ) (A : Finset HE) (f : HE → HE)
    (P : Equiv.Perm HE → Prop) : Set (Equiv.Perm HE) :=
  {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧ P σ}

private lemma measureReal_eq_sum_fintype' (S : Set (Equiv.Perm HE)) :
    (compartmentModelMeasure deg).real S =
      ∑ σ : Equiv.Perm HE, S.indicator (fun σ ↦ (compartmentModelPMF deg σ).toReal) σ := by
  classical rw [Measure.real, compartmentModelMeasure_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ .of_discrete, PMF.toOuterMeasure_apply,
    tsum_fintype, ENNReal.toReal_sum fun σ _ ↦ by
      by_cases hσ : σ ∈ S <;> simp [hσ, PMF.apply_ne_top]]
  exact Finset.sum_congr rfl fun σ _ ↦ by by_cases hσ : σ ∈ S <;> simp [hσ]

private lemma measureReal_agreesOn_bal_fixed_le {θ : ℝ} {A : Finset HE} {f : HE → HE}
    {h' : HE} {i : CompartmentIdx d k} (hh' : h' ∈ unexposedComp A i) (hfA : ∀ h ∈ A, f h ∈ A) :
    (#(unexposedComp A i) : ℝ) *
        (compartmentModelMeasure deg).real (balEv' θ A f (fun σ ↦ σ h' = h')) ≤
      (compartmentModelMeasure deg).real (balSet' θ A f) := by
  let μ := compartmentModelMeasure deg
  have hsym (h'' : HE) (hh'' : h'' ∈ unexposedComp A i) :
      μ.real (balEv' θ A f (fun σ ↦ σ h' = h')) =
        μ.real (balEv' θ A f (fun σ ↦ σ h'' = h'')) := by
    obtain ⟨hi', hA'⟩ := mem_unexposedComp.mp hh'
    obtain ⟨hi'', hA''⟩ := mem_unexposedComp.mp hh''
    let π := Equiv.swap h' h''
    have hπ : ∀ h, (π h).1.1 = h.1.1 := fun h ↦ by
      by_cases h1 : h = h' <;> by_cases h2 : h = h'' <;>
        simp [π, Equiv.swap_apply_def, h1, h2, hi', hi'']
    rw [← congrArg (fun ν : Measure _ ↦ ν.real _)
        (compartmentModelMeasure_map_conj_of_compartmentPreserving hπ), measureReal_def,
      measureReal_def, Measure.map_apply Measurable.of_discrete .of_discrete]
    congr 2; ext σ; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [isMacroBalancedMatching_conj_of_compartmentPreserving (deg := deg) (θ := θ) hπ,
      agreesOn_conj_of_swap hA' hA'' hfA]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    change π (σ (π h')) = h' ↔ σ h'' = h''; rw [Equiv.swap_apply_left]
    exact ⟨fun e ↦ by simpa [π] using congrArg π e, fun e ↦ by rw [e]; simp [π]⟩
  rw [show (#(unexposedComp A i) : ℝ) * μ.real (balEv' θ A f (fun σ ↦ σ h' = h')) =
      ∑ h'' ∈ unexposedComp A i, μ.real (balEv' θ A f (fun σ ↦ σ h'' = h'')) by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun h'' hh'' ↦ hsym h'' hh'']
  dsimp only [μ]; simp_rw [measureReal_eq_sum_fintype']; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  by_cases hσ : σ ∈ balSet' θ A f
  · have hcard : #((unexposedComp A i).filter (fun h'' ↦ σ h'' = h'')) ≤ 1 :=
      (Finset.card_le_card fun h'' hh'' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_unexposedComp.mp (Finset.mem_filter.mp hh'').1).1,
        (Finset.mem_filter.mp hh'').2⟩).trans
        (card_unmatched_compartment_le_one (isMacroBalancedMatching_iff.mp hσ.1).1 i)
    classical
    have hsum_ind : ∑ h'' ∈ unexposedComp A i, (balEv' θ A f (fun σ ↦ σ h'' = h'')).indicator
          (fun σ ↦ (compartmentModelPMF deg σ).toReal) σ =
        (#((unexposedComp A i).filter (fun h'' ↦ σ h'' = h'')) : ℝ) *
          (compartmentModelPMF deg σ).toReal := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hσ.1, hσ.2, true_and,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ind, Set.indicator_of_mem hσ]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (by exact_mod_cast hcard)
  · rw [Set.indicator_of_notMem hσ]
    exact (Finset.sum_eq_zero fun h'' _ ↦
      Set.indicator_of_notMem (fun (hm : σ ∈ balEv' θ A f _) ↦ hσ ⟨hm.1, hm.2.1⟩) _).le

private lemma card_halfEdge_filter_vertex (S : Finset (CompartmentVertex d k m)) :
    #(Finset.univ.filter (fun u : HE ↦ u.1 ∈ S)) = ∑ x ∈ S, deg x := by
  let T := S.sigma fun x ↦ (Finset.univ : Finset (Fin (deg x)))
  have himg : Finset.univ.filter (fun u : HE ↦ u.1 ∈ S) = T.image fun p ↦ ⟨p.1, p.2⟩ := by
    ext ⟨x, r⟩; simp [T]
  rw [himg, Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl),
    Finset.card_sigma]; simp

private lemma comp_unexposed_bds {μ_D η_trim c_err : ℝ}
    (hInt_pos : 0 < μ_D) (hη : η_trim ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (_hc_pos : 0 < c_err) (hc_le : c_err ≤ η_trim * μ_D / 16)
    (hm_pos : 0 < (m : ℝ)) (hcm : 1 ≤ c_err * (m : ℝ))
    (hN₂ : ∀ c, |halfTotalDeg deg c / (m : ℝ) - μ_D / 2| < c_err)
    {A : Finset HE} (h' : HE) (hA_cap : ∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ c_err * (m : ℝ))
    (c : CompartmentIdx d k) :
    ((1 - η_trim / 8) * μ_D * (m : ℝ) ≤ 2 * halfTotalDeg deg c ∧
      2 * halfTotalDeg deg c ≤ (1 + η_trim / 8) * μ_D * (m : ℝ) ∧
      (μ_D / 2) * (m : ℝ) ≤ 2 * halfTotalDeg deg c) ∧
    (2 * halfTotalDeg deg c - c_err * (m : ℝ) ≤ (#(unexposedComp A c) : ℝ) ∧
      (μ_D / 2) * (m : ℝ) ≤ (#(unexposedComp A c) : ℝ) ∧
      (#(unexposedComp A c) : ℝ) ≤ 2 * halfTotalDeg deg c) ∧
    ((μ_D / 2) * (m : ℝ) ≤ (#(unexposedDest A h' c) : ℝ) ∧
      (#(unexposedDest A h' c) : ℝ) ≤ 2 * halfTotalDeg deg c) := by
  have h2 := abs_lt.mp (hN₂ c)
  have hlo : (μ_D - 2 * c_err) * (m : ℝ) ≤ 2 * halfTotalDeg deg c := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith only [h2.1] : μ_D / 2 - c_err ≤ halfTotalDeg deg c / (m : ℝ)) hm_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hm_pos.ne'] at h1; linarith only [h1]
  have hhi : 2 * halfTotalDeg deg c ≤ (μ_D + 2 * c_err) * (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith only [h2.2] : halfTotalDeg deg c / (m : ℝ) ≤ μ_D / 2 + c_err) hm_pos.le
    rw [add_mul, div_mul_cancel₀ _ hm_pos.ne'] at h1; linarith only [h1]
  have hdeg1 : (1 - η_trim / 8) * μ_D * (m : ℝ) ≤ 2 * halfTotalDeg deg c :=
    (mul_le_mul_of_nonneg_right (by linarith only [hc_le]) hm_pos.le).trans hlo
  have hdeg2 : 2 * halfTotalDeg deg c ≤ (1 + η_trim / 8) * μ_D * (m : ℝ) :=
    hhi.trans (mul_le_mul_of_nonneg_right (by linarith only [hc_le]) hm_pos.le)
  have hdeg3 : (μ_D / 2) * (m : ℝ) ≤ 2 * halfTotalDeg deg c :=
    (mul_le_mul_of_nonneg_right (by nlinarith only [hη.2, hInt_pos]) hm_pos.le).trans hdeg1
  have hpart : #(Finset.univ.filter (fun h : HE ↦ h.1.1 = c)) =
      #(unexposedComp A c) + #(A.filter (·.1.1 = c)) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun h h1 h2 ↦
      (mem_unexposedComp.mp h1).2 (Finset.mem_filter.mp h2).1)]
    congr 1; ext h; simp [mem_unexposedComp]; tauto
  have hcast : 2 * halfTotalDeg deg c =
      (#(unexposedComp A c) : ℝ) + (#(A.filter (·.1.1 = c)) : ℝ) := by
    rw [← card_halfEdge_compartment_eq]; exact_mod_cast hpart
  have hu1 : 2 * halfTotalDeg deg c - c_err * (m : ℝ) ≤ (#(unexposedComp A c) : ℝ) := by
    linarith only [hcast, hA_cap c]
  have h3 : (2 : ℝ) * c_err ≤ (1 - η_trim / 8) * μ_D - μ_D / 2 := by
    nlinarith only [hη.2, hInt_pos, hc_le]
  have hu3 : (μ_D / 2) * (m : ℝ) ≤ (#(unexposedComp A c) : ℝ) := by
    nlinarith only [hdeg1, hu1, mul_le_mul_of_nonneg_right h3 hm_pos.le, hcm]
  have hu2 : (#(unexposedComp A c) : ℝ) ≤ 2 * halfTotalDeg deg c := by
    rw [← card_halfEdge_compartment_eq]; exact_mod_cast Finset.card_le_card fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_unexposedComp.mp hu).1⟩
  have hd_nat : #(unexposedComp A c) ≤ #(unexposedDest A h' c) + 1 := by
    have := (Finset.card_sdiff_add_card_inter (unexposedComp A c) {h'}).symm
    have : #(unexposedComp A c ∩ {h'}) ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
      (Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2).trans
        (Finset.mem_singleton.mp (Finset.mem_inter.mp hy).2).symm
    have : #(unexposedComp A c \ {h'}) ≤ #(unexposedDest A h' c) :=
      Finset.card_le_card fun u hu ↦ by
        simp only [Finset.mem_sdiff, mem_unexposedComp, Finset.mem_singleton] at hu
        exact mem_unexposedDest.mpr ⟨hu.1.1, hu.1.2, hu.2⟩
    omega
  have hd1 : (μ_D / 2) * (m : ℝ) ≤ (#(unexposedDest A h' c) : ℝ) := by
    have h_r : (#(unexposedComp A c) : ℝ) ≤ (#(unexposedDest A h' c) : ℝ) + 1 := by
      exact_mod_cast hd_nat
    nlinarith only [hdeg1, hu1, h_r, hcm, mul_le_mul_of_nonneg_right h3 hm_pos.le]
  have hd2 : (#(unexposedDest A h' c) : ℝ) ≤ 2 * halfTotalDeg deg c := by
    rw [← card_halfEdge_compartment_eq]; exact_mod_cast Finset.card_le_card fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_unexposedDest.mp hu).1⟩
  exact ⟨⟨hdeg1, hdeg2, hdeg3⟩, ⟨hu1, hu3, hu2⟩, ⟨hd1, hd2⟩⟩

private lemma stepOffspring_tail_bound {B_max : ℕ} {D ν_sub : Measure ℕ}
    (hInt1 : Integrable (fun r : ℕ ↦ (r : ℝ)) D)
    (hInt_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D) (hB2 : 2 ≤ B_max) {η_trim θ c_err m_pos : ℝ}
    (hη : η_trim ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hc_pos : 0 < c_err) (hm_pos : 0 < (m : ℝ))
    (hcm : 1 ≤ c_err * (m : ℝ)) (hk3 : 3 ≤ k)
    (hIoi : ∀ r < B_max, ν_sub.real (Set.Ioi r) = (1 - η_trim) *
      ∑ j ∈ Finset.Icc (r + 1) B_max, (shiftedNatSizeBias D).real {j})
    (hνB : ν_sub (Set.Ioi B_max) = 0)
    (hm_pos_def : ∀ r < B_max, 0 < ∑ j ∈ Finset.Icc (r + 1) B_max,
      (shiftedNatSizeBias D).real {j} → m_pos ≤ ∑ j ∈ Finset.Icc (r + 1) B_max,
        (shiftedNatSizeBias D).real {j})
    (hm_le1 : 0 < m_pos ∧ m_pos ≤ 1)
    (hc_le_η : c_err ≤ η_trim * m_pos * (∫ r : ℕ, (r : ℝ) ∂D) /
      (16 * ((B_max : ℝ) + 2) ^ 2 * (2 * (d : ℝ) + 1)))
    (hθ_le : θ ≤ η_trim / 16)
    (hN₁ : ∀ i j, |(degCount deg i j : ℝ) / (m : ℝ) - D.real {j}| < c_err)
    (hN₂ : ∀ i, |halfTotalDeg deg i / (m : ℝ) - (∫ r : ℕ, (r : ℝ) ∂D) / 2| < c_err)
    {i : CompartmentIdx d k} {A : Finset HE} {f : HE → HE}
    {V_seen : Finset (CompartmentVertex d k m)} {h' : HE}
    (hfA : ∀ h ∈ A, f h ∈ A) (hh' : h' ∈ unexposedComp A i)
    (hA_cap : ∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ c_err * (m : ℝ))
    (hV_sum : ∀ c, ∑ x ∈ (compartmentFinset d k m c).filter (· ∈ V_seen), (deg x : ℝ) ≤
      c_err * (m : ℝ)) :
    ∀ r : ℕ,
      (∀ j ∈ torusBall i 1,
        (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) *
            (compartmentModelMeasure deg).real (balSet' θ A f) ≤
          (compartmentModelMeasure deg).real
            (balSet' θ A f ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ V_seen ∧ (σ h').1.1 = j ∧
              r < stepOffspring deg σ A V_seen B_max h'})) ∧
      (ν_sub.real (Set.Ioi r) * (compartmentModelMeasure deg).real (balSet' θ A f) ≤
        (compartmentModelMeasure deg).real
          (balSet' θ A f ∩ {σ | r < stepOffspring deg σ A V_seen B_max h'})) := by
  let μ := compartmentModelMeasure deg; let μ_D := ∫ r : ℕ, (r : ℝ) ∂D
  let Z := shiftedNatSizeBias D; let B_R : ℝ := 2 * (d : ℝ) + 1
  have hBR_pos : 0 < B_R := by dsimp [B_R]; positivity
  have hBR1 : (1 : ℝ) ≤ B_R := by dsimp [B_R]; linarith [show (0 : ℝ) ≤ d by positivity]
  have hB2r : (2 : ℝ) ≤ B_max := by exact_mod_cast hB2
  have hc_le2 : c_err ≤ η_trim * μ_D / 16 := hc_le_η.trans <| by
    have h16 : (16 : ℝ) ≤ 16 * ((B_max : ℝ) + 2) ^ 2 * B_R := by nlinarith only [hB2r, hBR1]
    have hnum : η_trim * m_pos * μ_D ≤ η_trim * μ_D :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le1.2 hη.1.le)
        hInt_pos.le).trans_eq (by ring)
    calc η_trim * m_pos * μ_D / (16 * ((B_max : ℝ) + 2) ^ 2 * B_R)
        ≤ η_trim * μ_D / (16 * ((B_max : ℝ) + 2) ^ 2 * B_R) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ η_trim * μ_D / 16 :=
          div_le_div_of_nonneg_left (mul_nonneg hη.1.le hInt_pos.le) (by norm_num) h16
  have hbds := comp_unexposed_bds hInt_pos hη hc_pos hc_le2 hm_pos hcm hN₂ h' hA_cap
  intro r; by_cases hrB : B_max ≤ r
  · rw [Measure.real, measure_mono_null (Set.Ioi_subset_Ioi hrB) hνB, ENNReal.toReal_zero,
      zero_div, zero_mul]
    exact ⟨fun _ _ ↦ measureReal_nonneg, measureReal_nonneg⟩
  have hr : r < B_max := Nat.lt_of_not_le hrB
  let S_Z := ∑ j ∈ Finset.Icc (r + 1) B_max, Z.real {j}
  by_cases hr_pos : S_Z ≤ 0
  · have hSZ0 : S_Z = 0 := le_antisymm hr_pos (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    rw [hIoi r hr]; simp only [S_Z] at hSZ0; rw [hSZ0, mul_zero, zero_div, zero_mul]
    exact ⟨fun _ _ ↦ measureReal_nonneg, measureReal_nonneg⟩
  have hm_le_SZ : m_pos ≤ S_Z := hm_pos_def r hr (not_le.mp hr_pos)
  let S_dest (j : CompartmentIdx d k) : Finset HE :=
    (unexposedDest A h' j).filter (fun u ↦ u.1 ∉ V_seen ∧ r + 2 ≤ deg u.1)
  let F_j (j : CompartmentIdx d k) := balEv' θ A f (fun σ ↦ σ h' ∈ S_dest j)
  have hdisj_F : (↑(torusBall i 1) : Set (CompartmentIdx d k)).PairwiseDisjoint F_j :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne <|
      (mem_unexposedDest.mp (Finset.mem_filter.mp h1.2.2).1).1.symm.trans
        (mem_unexposedDest.mp (Finset.mem_filter.mp h2.2.2).1).1
  have hunion_eq : ∑ j ∈ torusBall i 1, μ.real (F_j j) ≤
      μ.real (balSet' θ A f ∩ {σ | r < stepOffspring deg σ A V_seen B_max h'}) := by
    rw [← measureReal_biUnion_finset hdisj_F (fun _ _ ↦ .of_discrete)
      (fun _ _ ↦ measure_ne_top _ _)]
    refine measureReal_mono (fun σ hσ ↦ ?_) (measure_ne_top _ _)
    rcases Set.mem_iUnion₂.mp hσ with ⟨j, -, hσE, hσA, hσS⟩
    obtain ⟨hdest, hnotV, hdeg⟩ := Finset.mem_filter.mp hσS
    refine ⟨⟨hσE, hσA⟩, ?_⟩
    rw [Set.mem_ofPred_eq, stepOffspring_def,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨(mem_unexposedDest.mp hdest).2.2, hnotV⟩).elim, lt_min_iff]
    exact ⟨by omega, hr⟩
  have hj_term : ∀ j ∈ torusBall i 1,
      ((1 - η_trim) / B_R) * S_Z * μ.real (balSet' θ A f) ≤ μ.real (F_j j) := fun j hj ↦ by
    have hij := mem_torusBall_one_iff_areAllowedCompartments.mp hj
    have hS_ge : (1 - η_trim / 8) * μ_D * S_Z * (m : ℝ) ≤ (#(S_dest j) : ℝ) := by
      let H_s (s : ℕ) := Finset.univ.filter (fun u : HE ↦ u.1.1 = j ∧ deg u.1 = s + 1)
      let H_all := (Finset.Icc (r + 1) B_max).biUnion H_s
      have hH_disj : (↑(Finset.Icc (r + 1) B_max) : Set ℕ).PairwiseDisjoint H_s :=
        fun _ _ _ _ hab ↦ Finset.disjoint_left.mpr fun u hu1 hu2 ↦ hab <| by
          have := (Finset.mem_filter.mp hu1).2.2; have := (Finset.mem_filter.mp hu2).2.2; omega
      have hH_sub : H_all \ S_dest j ⊆ insert h' (A.filter (·.1.1 = j)) ∪
          Finset.univ.filter
            (fun u : HE ↦ u.1 ∈ (compartmentFinset d k m j).filter (· ∈ V_seen)) :=
        fun u hu ↦ by
          rw [Finset.mem_sdiff, Finset.mem_biUnion] at hu; rcases hu with ⟨⟨s, hs, hus⟩, hnot⟩
          obtain ⟨hj_eq, _⟩ := (Finset.mem_filter.mp hus).2
          have hr_deg : r + 2 ≤ deg u.1 := by have := (Finset.mem_Icc.mp hs).1; omega
          simp only [S_dest, Finset.mem_filter, mem_unexposedDest, not_and] at hnot
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, mem_compartmentFinset,
            Finset.mem_univ, true_and]
          by_cases huA : u ∈ A; · exact .inl (.inr ⟨huA, hj_eq⟩)
          · by_cases huh : u = h'; · exact .inl (.inl huh)
            · exact .inr ⟨hj_eq, by by_contra hnv; exact hnot ⟨hj_eq, huA, huh⟩ hnv hr_deg⟩
      have hcast_S : (#H_all : ℝ) ≤ (#(S_dest j) : ℝ) + (1 + (#(A.filter (·.1.1 = j)) : ℝ) +
          ∑ x ∈ (compartmentFinset d k m j).filter (· ∈ V_seen), (deg x : ℝ)) := by
        have := Finset.card_sdiff_add_card_inter H_all (S_dest j)
        have := Finset.card_le_card (Finset.inter_subset_right : H_all ∩ S_dest j ⊆ S_dest j)
        have := (Finset.card_le_card hH_sub).trans (Finset.card_union_le _ _)
        have := Finset.card_insert_le h' (A.filter (·.1.1 = j))
        have hnat : (#H_all : ℝ) ≤ (#(S_dest j) + (1 + #(A.filter (·.1.1 = j)) +
            #(Finset.univ.filter (fun u : HE ↦
              u.1 ∈ (compartmentFinset d k m j).filter (· ∈ V_seen)))) : ℕ) := by
          exact_mod_cast (by omega : #H_all ≤ _)
        rwa [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one,
          card_halfEdge_filter_vertex, Nat.cast_sum] at hnat
      have hterm_ge (s : ℕ) (hs : s ∈ Finset.Icc (r + 1) B_max) :
          (μ_D * Z.real {s} - ((B_max : ℝ) + 2) * c_err) * (m : ℝ) ≤ (#(H_s s) : ℝ) := by
        let V_s := (compartmentFinset d k m j).filter (fun x ↦ deg x = s + 1)
        have hHs : (#(H_s s) : ℝ) = ((s + 1 : ℕ) : ℝ) * (degCount deg j (s + 1) : ℝ) := by
          rw [show H_s s = Finset.univ.filter (fun u : HE ↦ u.1 ∈ V_s) from by
              ext u; simp [H_s, V_s, mem_compartmentFinset], card_halfEdge_filter_vertex,
            Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
            smul_eq_mul, ← degCount_def]; push_cast; ring
        have hmul : (D.real {s + 1} - c_err) * (m : ℝ) ≤ (degCount deg j (s + 1) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right (by linarith only [(abs_lt.mp (hN₁ j (s + 1))).1] :
            D.real {s + 1} - c_err ≤ (degCount deg j (s + 1) : ℝ) / (m : ℝ)) hm_pos.le
          rwa [div_mul_cancel₀ _ hm_pos.ne'] at h1
        have hZ : ((s + 1 : ℕ) : ℝ) * D.real {s + 1} = μ_D * Z.real {s} := by
          rw [shiftedNatSizeBias_real_singleton_of_integrable hInt1 s]
          change _ = μ_D * (((s + 1 : ℕ) : ℝ) * D.real {s + 1} / μ_D)
          rw [mul_div_cancel₀ _ hInt_pos.ne']
        have hs_le : ((s + 1 : ℕ) : ℝ) ≤ (B_max : ℝ) + 2 := by
          exact_mod_cast (show s + 1 ≤ B_max + 2 by have := (Finset.mem_Icc.mp hs).2; omega)
        rw [hHs]; nlinarith only [mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (s + 1)),
          mul_le_mul_of_nonneg_right hs_le hc_pos.le, hZ, hm_pos]
      have hcard_Icc : (#(Finset.Icc (r + 1) B_max) : ℝ) ≤ (B_max : ℝ) + 2 := by
        exact_mod_cast (show #(Finset.Icc (r + 1) B_max) ≤ B_max + 2 by rw [Nat.card_Icc]; omega)
      have hH_ge : (μ_D * S_Z - ((B_max : ℝ) + 2) ^ 2 * c_err) * (m : ℝ) ≤ (#H_all : ℝ) := by
        rw [Finset.card_biUnion hH_disj, Nat.cast_sum]
        have hsum := Finset.sum_le_sum hterm_ge
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_mul] at hsum; rw [← Finset.mul_sum] at hsum
        have hIcc_mul := mul_le_mul_of_nonneg_right hcard_Icc
          (show 0 ≤ ((B_max : ℝ) + 2) * c_err * (m : ℝ) by positivity)
        nlinarith only [hsum, hIcc_mul]
      have hc1 : c_err * (16 * ((B_max : ℝ) + 2) ^ 2 * B_R) ≤ η_trim * m_pos * μ_D :=
        (le_div_iff₀ (by positivity)).mp hc_le_η
      have hc2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBR1
        (show 0 ≤ 16 * ((B_max : ℝ) + 2) ^ 2 by positivity)) hc_pos.le
      have hc_sz : (((B_max : ℝ) + 2) ^ 2 + 3) * c_err ≤ η_trim * S_Z * μ_D / 8 := by
        have hB2_sq : (3 : ℝ) ≤ ((B_max : ℝ) + 2) ^ 2 := by nlinarith only [hB2r]
        have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le_SZ hη.1.le)
          hInt_pos.le
        nlinarith only [hc1, hc2, hB2_sq, hc_pos, hm1]
      nlinarith only [hcast_S, hH_ge, hA_cap j, hV_sum j, hcm,
        mul_le_mul_of_nonneg_right hc_sz hm_pos.le]
    have hcard_eq := card_unexposedDest_mul_measureReal_mem (deg := deg) (θ := θ)
      (mem_unexposedComp.mp hh').2 hfA (Finset.filter_subset _ _ : S_dest j ⊆ _)
    have hdest_pos : 0 < (#(unexposedDest A h' j) : ℝ) :=
      lt_of_lt_of_le (mul_pos (half_pos hInt_pos) hm_pos) (hbds j).2.2.1
    have hSZ_nn : 0 ≤ S_Z := le_trans hm_le1.1.le hm_le_SZ
    have hη8 : 0 ≤ 1 - η_trim / 8 := by linarith only [hη.2]
    have hden : 0 < 1 + η_trim / 8 := by linarith only [hη.1]
    have h1 : ((1 - η_trim / 8) / (1 + η_trim / 8)) * S_Z * (#(unexposedDest A h' j) : ℝ) ≤
        (#(S_dest j) : ℝ) := by
      calc _ ≤ ((1 - η_trim / 8) / (1 + η_trim / 8)) * S_Z * ((1 + η_trim / 8) * μ_D * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left ((hbds j).2.2.2.trans (hbds j).1.2.1)
              (mul_nonneg (div_nonneg hη8 hden.le) hSZ_nn)
        _ = ((1 - η_trim / 8) / (1 + η_trim / 8) * (1 + η_trim / 8)) * μ_D * S_Z * (m : ℝ) := by
              ring
        _ = (1 - η_trim / 8) * μ_D * S_Z * (m : ℝ) := by rw [div_mul_cancel₀ _ hden.ne']
        _ ≤ _ := hS_ge
    have hratio_dest : ((1 - η_trim / 8) / (1 + η_trim / 8)) * S_Z *
        μ.real (balEv' θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j)) ≤ μ.real (F_j j) :=
      le_of_mul_le_mul_right (by
        calc _ = ((1 - η_trim / 8) / (1 + η_trim / 8) * S_Z * (#(unexposedDest A h' j) : ℝ)) *
              μ.real (balEv' θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j)) := by ring
          _ ≤ (#(S_dest j) : ℝ) *
              μ.real (balEv' θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j)) :=
              mul_le_mul_of_nonneg_right h1 measureReal_nonneg
          _ = μ.real (F_j j) * (#(unexposedDest A h' j) : ℝ) := hcard_eq.symm.trans (mul_comm _ _))
        hdest_pos
    have hsrc : ((1 - η_trim / 8) / B_R) * μ.real (balSet' θ A f) ≤
        μ.real (balEv' θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j)) := by
      have hc_br : c_err * B_R ≤ (η_trim / 16) * (μ_D / 2) := by
        have hc1 : c_err * (16 * ((B_max : ℝ) + 2) ^ 2 * B_R) ≤ η_trim * m_pos * μ_D :=
          (le_div_iff₀ (by positivity)).mp hc_le_η
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by nlinarith only [hB2r] : (32 : ℝ) ≤ 16 * ((B_max : ℝ) + 2) ^ 2) hBR_pos.le)
          hc_pos.le
        have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le1.2 hη.1.le)
          hInt_pos.le
        linarith only [hc1, h2, hm']
      have h4 : c_err * (m : ℝ) ≤ (η_trim / 16 / B_R) * (2 * halfTotalDeg deg i) := by
        calc c_err * (m : ℝ) = (c_err * B_R) / B_R * (m : ℝ) := by
              rw [mul_div_cancel_right₀ _ hBR_pos.ne']
          _ ≤ ((η_trim / 16) * (μ_D / 2)) / B_R * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_br hBR_pos.le) hm_pos.le
          _ = (η_trim / 16 / B_R) * ((μ_D / 2) * (m : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hbds i).1.2.2
              (div_nonneg (div_nonneg hη.1.le (by norm_num)) hBR_pos.le)
      have h6 : (η_trim / 16 / B_R) * (2 * halfTotalDeg deg i) ≤
          ((η_trim / 8 - θ) / B_R) * (2 * halfTotalDeg deg i) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hθ_le, hη.1])
          hBR_pos.le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (halfTotalDeg_nonneg _ _))
      have h7 := mul_le_mul_of_nonneg_left (hbds i).2.1.2.2 (div_nonneg hη8 hBR_pos.le)
      have hAi : (#(Finset.univ.filter (fun h : HE ↦ h.1.1 = i ∧ h ∈ A)) : ℝ) ≤
          c_err * (m : ℝ) := by
        convert hA_cap i using 3; ext h; simp [and_comm]
      have hnum : ((1 - η_trim / 8) / B_R) * (#(unexposedComp A i) : ℝ) ≤
          (1 - θ) / B_R * (2 * halfTotalDeg deg i) -
            (#(Finset.univ.filter (fun h : HE ↦ h.1.1 = i ∧ h ∈ A)) : ℝ) := by
        linarith only [h7, h4, h6, hAi, show ((1 - η_trim / 8) / B_R) * (2 * halfTotalDeg deg i) +
          ((η_trim / 8 - θ) / B_R) * (2 * halfTotalDeg deg i) =
          (1 - θ) / B_R * (2 * halfTotalDeg deg i) by ring]
      have hun_pos : 0 < (#(unexposedComp A i) : ℝ) :=
        lt_of_lt_of_le (mul_pos (half_pos hInt_pos) hm_pos) (hbds i).2.1.2.1
      exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hun_pos).mpr hnum) measureReal_nonneg).trans
        (compartmentModelMeasure_real_agreesOn_bal_dest_ge (deg := deg) (θ := θ) hh' hfA hij)
    have hη_ineq : 1 - η_trim ≤ ((1 - η_trim / 8) * (1 - η_trim / 8)) / (1 + η_trim / 8) := by
      rw [le_div_iff₀ hden]; nlinarith only [hη.1, hη.2]
    calc ((1 - η_trim) / B_R) * S_Z * μ.real (balSet' θ A f)
        ≤ (((1 - η_trim / 8) * (1 - η_trim / 8)) / (1 + η_trim / 8) / B_R) * S_Z *
            μ.real (balSet' θ A f) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hη_ineq hBR_pos.le) hSZ_nn) measureReal_nonneg
      _ = ((1 - η_trim / 8) / (1 + η_trim / 8)) * S_Z *
            (((1 - η_trim / 8) / B_R) * μ.real (balSet' θ A f)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsrc (mul_nonneg (div_nonneg hη8 hden.le) hSZ_nn)).trans
            hratio_dest
  have hsum_all : (1 - η_trim) * S_Z * μ.real (balSet' θ A f) ≤
      ∑ j ∈ torusBall i 1, μ.real (F_j j) := by
    have hcard : (#(torusBall i 1) : ℝ) = B_R := by
      rw [torusBall_one_card_eq hk3 i]; push_cast [B_R]; ring
    calc (1 - η_trim) * S_Z * μ.real (balSet' θ A f)
        = ∑ _j ∈ torusBall i 1, ((1 - η_trim) / B_R) * S_Z * μ.real (balSet' θ A f) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hBR_pos.ne']
      _ ≤ _ := Finset.sum_le_sum hj_term
  rw [hIoi r hr]
  refine ⟨fun j hj ↦ ?_, hsum_all.trans hunion_eq⟩
  refine ((hj_term j hj).trans' (le_of_eq (by ring))).trans
    (measureReal_mono (fun σ ⟨hbal, hagr, hS⟩ ↦ ?_) (measure_ne_top _ _))
  obtain ⟨hdest, hnotV, hdeg⟩ := Finset.mem_filter.mp hS
  refine ⟨⟨hbal, hagr⟩, (mem_unexposedDest.mp hdest).2.2, hnotV, (mem_unexposedDest.mp hdest).1, ?_⟩
  rw [stepOffspring_def,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨(mem_unexposedDest.mp hdest).2.2, hnotV⟩).elim, lt_min_iff]
  exact ⟨by omega, hr⟩

private lemma stepColl_bound {μ_D θ c_err ε_coll : ℝ}
    (hInt_pos : 0 < μ_D) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθ_le : θ ≤ 1 / (2 * (d : ℝ) + 1))
    (hεc : ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8)) (hc_le : c_err ≤ ε_coll * μ_D / 64)
    (hc_pos : 0 < c_err) (hm_pos : 0 < (m : ℝ)) (hcm : 1 ≤ c_err * (m : ℝ))
    (hm_coll : 4 / (ε_coll * μ_D) ≤ (m : ℝ)) (hk3 : 3 ≤ k)
    (hN₂ : ∀ c, |halfTotalDeg deg c / (m : ℝ) - μ_D / 2| < c_err)
    {i : CompartmentIdx d k} {A : Finset HE} {f : HE → HE}
    {V_seen : Finset (CompartmentVertex d k m)} {h' : HE}
    (hfA : ∀ h ∈ A, f h ∈ A) (hh' : h' ∈ unexposedComp A i)
    (hA_cap : ∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ c_err * (m : ℝ))
    (hV_sum : ∀ c, ∑ x ∈ (compartmentFinset d k m c).filter (· ∈ V_seen), (deg x : ℝ) ≤
      c_err * (m : ℝ)) :
    (compartmentModelMeasure deg).real
        (balSet' θ A f ∩ {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
      ε_coll * (compartmentModelMeasure deg).real (balSet' θ A f) := by
  let μ := compartmentModelMeasure deg; let B_R : ℝ := 2 * (d : ℝ) + 1
  have hBR_pos : 0 < B_R := by dsimp [B_R]; positivity
  have hc16 : c_err ≤ (1 / 4 : ℝ) * μ_D / 16 := hc_le.trans (by nlinarith only [hεc.2, hInt_pos])
  have hbds := comp_unexposed_bds hInt_pos (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2))
    hc_pos hc16 hm_pos hcm hN₂ h' hA_cap
  let T_j (j : CompartmentIdx d k) : Finset HE := (unexposedDest A h' j).filter (·.1 ∈ V_seen)
  have hsub : balSet' θ A f ∩ {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen} ⊆
      balEv' θ A f (fun σ ↦ σ h' = h') ∪
        ⋃ j ∈ torusBall i 1, balEv' θ A f (fun σ ↦ σ h' ∈ T_j j) := by
    intro σ ⟨⟨hbal, hagr⟩, hcoll⟩
    by_cases hfix : σ h' = h'; · exact .inl ⟨hbal, hagr, hfix⟩
    have hinv : Function.Involutive σ := (isAllowedPartialMatching_iff.mp
      (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1).1
    have hnoA : σ h' ∉ A := fun hm ↦ (mem_unexposedComp.mp hh').2
      (((hinv h').symm.trans (agreesOn_iff.mp hagr (σ h') hm)) ▸ hfA (σ h') hm)
    have hallow : AreAllowedCompartments i (σ h').1.1 := by
      rw [← (mem_unexposedComp.mp hh').1]
      exact (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hbal).1).1).2 h' hfix
    exact .inr (Set.mem_iUnion₂.mpr ⟨(σ h').1.1,
      mem_torusBall_one_iff_areAllowedCompartments.mpr hallow, hbal, hagr,
      Finset.mem_filter.mpr ⟨mem_unexposedDest.mpr ⟨rfl, hnoA, hfix⟩, hcoll.resolve_left hfix⟩⟩)
  have hε2 : 0 ≤ ε_coll / 2 := by linarith only [hεc.1]
  have hε8 : 0 ≤ ε_coll / 8 := by linarith only [hεc.1]
  have hfix_le : μ.real (balEv' θ A f (fun σ ↦ σ h' = h')) ≤
      (ε_coll / 2) * μ.real (balSet' θ A f) := by
    have h1 := measureReal_agreesOn_bal_fixed_le (deg := deg) (θ := θ) hh' hfA
    have h2 : 1 ≤ (ε_coll / 2) * (#(unexposedComp A i) : ℝ) := by
      calc (1 : ℝ) = (ε_coll / 2) * ((μ_D / 2) * (4 / (ε_coll * μ_D))) := by
            field_simp [hInt_pos.ne', hεc.1.ne']; norm_num
        _ ≤ (ε_coll / 2) * ((μ_D / 2) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_coll (half_pos hInt_pos).le) hε2
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbds i).2.1.2.1 hε2
    calc μ.real (balEv' θ A f (fun σ ↦ σ h' = h'))
        ≤ μ.real (balEv' θ A f (fun σ ↦ σ h' = h')) *
            ((ε_coll / 2) * (#(unexposedComp A i) : ℝ)) :=
          le_mul_of_one_le_right measureReal_nonneg h2
      _ = (ε_coll / 2) * ((#(unexposedComp A i) : ℝ) *
            μ.real (balEv' θ A f (fun σ ↦ σ h' = h'))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hε2
  have hj_coll : ∀ j ∈ torusBall i 1,
      μ.real (balEv' θ A f (fun σ ↦ σ h' ∈ T_j j)) ≤
        (ε_coll / (2 * B_R)) * μ.real (balSet' θ A f) := fun j hj ↦ by
    have hij := mem_torusBall_one_iff_areAllowedCompartments.mp hj
    have hT_card : (#(T_j j) : ℝ) ≤ c_err * (m : ℝ) := by
      have hsubT : T_j j ⊆ Finset.univ.filter (fun u : HE ↦
          u.1 ∈ (compartmentFinset d k m j).filter (· ∈ V_seen)) := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨mem_compartmentFinset.mpr (mem_unexposedDest.mp (Finset.mem_filter.mp hu).1).1,
            (Finset.mem_filter.mp hu).2⟩⟩
      exact ((Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hsubT).trans_eq
        (card_halfEdge_filter_vertex _))).trans (by simpa using hV_sum j)
    have hcard_eq := card_unexposedDest_mul_measureReal_mem (deg := deg) (θ := θ)
      (mem_unexposedComp.mp hh').2 hfA (Finset.filter_subset _ _ : T_j j ⊆ _)
    have hdest_le := compartmentModelMeasure_real_agreesOn_bal_dest_le (deg := deg) hk3
      (θ := θ) hh' hfA hij
    have hθ_bd : 1 + 2 * (d : ℝ) * θ ≤ 2 := by
      have h1 : θ * B_R ≤ 1 := (le_div_iff₀ hBR_pos).mp hθ_le
      dsimp only [B_R] at h1; linarith only [hθ.1, h1]
    have hcomp_ratio : 2 * halfTotalDeg deg i / (#(unexposedComp A i) : ℝ) ≤ 2 := by
      have hun_pos : 0 < (#(unexposedComp A i) : ℝ) :=
        lt_of_lt_of_le (mul_pos (half_pos hInt_pos) hm_pos) (hbds i).2.1.2.1
      rw [div_le_iff₀ hun_pos]; nlinarith only [(hbds i).1.1, (hbds i).1.2.1, (hbds i).2.1.1,
        mul_le_mul_of_nonneg_right (by nlinarith only [hc_le, hεc.2, hInt_pos] : c_err ≤ μ_D / 64)
          hm_pos.le]
    have h2 : μ.real (balEv' θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j)) ≤
        (4 / B_R) * μ.real (balSet' θ A f) := by
      refine hdest_le.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      calc (1 + 2 * (d : ℝ) * θ) / (2 * (d : ℝ) + 1) * (2 * halfTotalDeg deg i) /
            #(unexposedComp A i)
          = ((1 + 2 * (d : ℝ) * θ) / B_R) * (2 * halfTotalDeg deg i / #(unexposedComp A i)) := by
            simp [B_R]; ring
        _ ≤ (2 / B_R) * 2 := mul_le_mul (div_le_div_of_nonneg_right hθ_bd hBR_pos.le) hcomp_ratio
            (div_nonneg (mul_nonneg (by norm_num) (halfTotalDeg_nonneg _ _))
              (Nat.cast_nonneg _)) (div_nonneg (by norm_num) hBR_pos.le)
        _ = 4 / B_R := by ring
    have hdest_pos : 0 < (#(unexposedDest A h' j) : ℝ) :=
      lt_of_lt_of_le (mul_pos (half_pos hInt_pos) hm_pos) (hbds j).2.2.1
    have hfrac : (#(T_j j) : ℝ) / (#(unexposedDest A h' j) : ℝ) ≤ ε_coll / 8 := by
      rw [div_le_iff₀ hdest_pos]
      calc (#(T_j j) : ℝ) ≤ c_err * (m : ℝ) := hT_card
        _ ≤ (ε_coll / 8 * (μ_D / 2)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hc_le, mul_pos hεc.1 hInt_pos]) hm_pos.le
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbds j).2.2.1 hε8
    have h5 : μ.real (balEv' θ A f (fun σ ↦ σ h' ∈ T_j j)) ≤
        ((#(T_j j) : ℝ) / (#(unexposedDest A h' j) : ℝ)) *
          μ.real (balEv' θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hdest_pos, mul_comm _ (#(unexposedDest A h' j) : ℝ)]
      exact hcard_eq.le
    exact (h5.trans (mul_le_mul hfrac h2 measureReal_nonneg
      (div_nonneg hεc.1.le (by norm_num)))).trans_eq (by field_simp [hBR_pos.ne']; ring)
  have hdisj_T : (↑(torusBall i 1) : Set (CompartmentIdx d k)).PairwiseDisjoint
      (fun j ↦ balEv' θ A f (fun σ ↦ σ h' ∈ T_j j)) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne ((mem_unexposedDest.mp
      (Finset.mem_filter.mp h1.2.2).1).1.symm.trans
      (mem_unexposedDest.mp (Finset.mem_filter.mp h2.2.2).1).1)
  have hsum_T : μ.real (⋃ j ∈ torusBall i 1, balEv' θ A f (fun σ ↦ σ h' ∈ T_j j)) ≤
      (ε_coll / 2) * μ.real (balSet' θ A f) := by
    rw [measureReal_biUnion_finset hdisj_T (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)]
    calc ∑ j ∈ torusBall i 1, μ.real (balEv' θ A f (fun σ ↦ σ h' ∈ T_j j))
        ≤ ∑ _j ∈ torusBall i 1, (ε_coll / (2 * B_R)) * μ.real (balSet' θ A f) :=
          Finset.sum_le_sum hj_coll
      _ = _ := by
          rw [Finset.sum_const, torusBall_one_card_eq hk3 i, nsmul_eq_mul,
            show ((2 * d + 1 : ℕ) : ℝ) = B_R by push_cast [B_R]; ring]; field_simp [hBR_pos.ne']
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (by linarith only [hfix_le, hsum_T]))

private lemma stepSubset_bound {μ_D θ c_err : ℝ}
    (hInt_pos : 0 < μ_D) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθ_le : θ ≤ 1 / (2 * (d : ℝ) + 1))
    (hc_le : c_err ≤ μ_D / 64) (hc_pos : 0 < c_err) (hm_pos : 0 < (m : ℝ))
    (hcm : 1 ≤ c_err * (m : ℝ)) (hk3 : 3 ≤ k)
    (hN₂ : ∀ c, |halfTotalDeg deg c / (m : ℝ) - μ_D / 2| < c_err)
    {i : CompartmentIdx d k} {A : Finset HE} {f : HE → HE} {h' : HE}
    (hfA : ∀ h ∈ A, f h ∈ A) (hh' : h' ∈ unexposedComp A i)
    (hA_cap : ∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ c_err * (m : ℝ)) (S : Finset HE) :
    (compartmentModelMeasure deg).real (balSet' θ A f ∩ {σ | σ h' ∈ S}) ≤
      (8 * ((#S : ℝ) + 1) / (μ_D * (m : ℝ))) *
        (compartmentModelMeasure deg).real (balSet' θ A f) := by
  let μ := compartmentModelMeasure deg; let B_R : ℝ := 2 * (d : ℝ) + 1
  have hBR_pos : 0 < B_R := by dsimp [B_R]; positivity
  have hBR1 : (1 : ℝ) ≤ B_R := by dsimp [B_R]; linarith [show (0 : ℝ) ≤ d by positivity]
  have hc16 : c_err ≤ (1 / 4 : ℝ) * μ_D / 16 := by linarith
  have hbds := comp_unexposed_bds hInt_pos (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2))
    hc_pos hc16 hm_pos hcm hN₂ h' hA_cap
  let T_j (j : CompartmentIdx d k) : Finset HE := (unexposedDest A h' j).filter (· ∈ S)
  have hsub : balSet' θ A f ∩ {σ | σ h' ∈ S} ⊆
      balEv' θ A f (fun σ ↦ σ h' = h') ∪
        ⋃ j ∈ torusBall i 1, balEv' θ A f (fun σ ↦ σ h' ∈ T_j j) := by
    intro σ ⟨⟨hbal, hagr⟩, hS⟩
    by_cases hfix : σ h' = h'; · exact .inl ⟨hbal, hagr, hfix⟩
    have hinv : Function.Involutive σ := (isAllowedPartialMatching_iff.mp
      (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1).1
    have hnoA : σ h' ∉ A := fun hm ↦ (mem_unexposedComp.mp hh').2
      (((hinv h').symm.trans (agreesOn_iff.mp hagr (σ h') hm)) ▸ hfA (σ h') hm)
    have hallow : AreAllowedCompartments i (σ h').1.1 := by
      rw [← (mem_unexposedComp.mp hh').1]
      exact (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hbal).1).1).2 h' hfix
    exact .inr (Set.mem_iUnion₂.mpr ⟨(σ h').1.1,
      mem_torusBall_one_iff_areAllowedCompartments.mpr hallow, hbal, hagr,
      Finset.mem_filter.mpr ⟨mem_unexposedDest.mpr ⟨rfl, hnoA, hfix⟩, hS⟩⟩)
  have hfix_le : μ.real (balEv' θ A f (fun σ ↦ σ h' = h')) ≤
      (2 / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) := by
    have hun_pos : 0 < (#(unexposedComp A i) : ℝ) :=
      lt_of_lt_of_le (mul_pos (half_pos hInt_pos) hm_pos) (hbds i).2.1.2.1
    calc μ.real (balEv' θ A f (fun σ ↦ σ h' = h'))
        ≤ (1 / (#(unexposedComp A i) : ℝ)) * μ.real (balSet' θ A f) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hun_pos, mul_comm]
          exact measureReal_agreesOn_bal_fixed_le hh' hfA
      _ ≤ (1 / ((μ_D / 2) * (m : ℝ))) * μ.real (balSet' θ A f) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
            (mul_pos (half_pos hInt_pos) hm_pos) (hbds i).2.1.2.1) measureReal_nonneg
      _ = (2 / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) := by ring
  have hj_coll : ∀ j ∈ torusBall i 1,
      μ.real (balEv' θ A f (fun σ ↦ σ h' ∈ T_j j)) ≤
        (8 * (#(T_j j) : ℝ) / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) := fun j hj ↦ by
    have hij := mem_torusBall_one_iff_areAllowedCompartments.mp hj
    have hcard_eq := card_unexposedDest_mul_measureReal_mem (deg := deg) (θ := θ)
      (mem_unexposedComp.mp hh').2 hfA (Finset.filter_subset _ _ : T_j j ⊆ _)
    have hdest_le := compartmentModelMeasure_real_agreesOn_bal_dest_le (deg := deg) hk3
      (θ := θ) hh' hfA hij
    have hθ_bd : 1 + 2 * (d : ℝ) * θ ≤ 2 := by
      have h1 : θ * B_R ≤ 1 := (le_div_iff₀ hBR_pos).mp hθ_le
      dsimp only [B_R] at h1; linarith only [hθ.1, h1]
    have hcomp_ratio : 2 * halfTotalDeg deg i / (#(unexposedComp A i) : ℝ) ≤ 2 := by
      have hun_pos : 0 < (#(unexposedComp A i) : ℝ) :=
        lt_of_lt_of_le (mul_pos (half_pos hInt_pos) hm_pos) (hbds i).2.1.2.1
      rw [div_le_iff₀ hun_pos]
      nlinarith only [(hbds i).1.1, (hbds i).1.2.1, (hbds i).2.1.1,
        mul_le_mul_of_nonneg_right hc_le hm_pos.le]
    have h2 : μ.real (balEv' θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j)) ≤
        (4 / B_R) * μ.real (balSet' θ A f) := by
      refine hdest_le.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      calc (1 + 2 * (d : ℝ) * θ) / (2 * (d : ℝ) + 1) * (2 * halfTotalDeg deg i) /
            #(unexposedComp A i)
          = ((1 + 2 * (d : ℝ) * θ) / B_R) * (2 * halfTotalDeg deg i / #(unexposedComp A i)) := by
            simp [B_R]; ring
        _ ≤ (2 / B_R) * 2 := mul_le_mul (div_le_div_of_nonneg_right hθ_bd hBR_pos.le) hcomp_ratio
            (div_nonneg (mul_nonneg (by norm_num) (halfTotalDeg_nonneg _ _))
              (Nat.cast_nonneg _)) (div_nonneg (by norm_num) hBR_pos.le)
        _ = 4 / B_R := by ring
    have hdest_pos : 0 < (#(unexposedDest A h' j) : ℝ) :=
      lt_of_lt_of_le (mul_pos (half_pos hInt_pos) hm_pos) (hbds j).2.2.1
    have hfrac : (#(T_j j) : ℝ) / (#(unexposedDest A h' j) : ℝ) ≤
        (#(T_j j) : ℝ) / ((μ_D / 2) * (m : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (mul_pos (half_pos hInt_pos) hm_pos) (hbds j).2.2.1
    have h5 : μ.real (balEv' θ A f (fun σ ↦ σ h' ∈ T_j j)) ≤
        ((#(T_j j) : ℝ) / (#(unexposedDest A h' j) : ℝ)) *
          μ.real (balEv' θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hdest_pos, mul_comm _ (#(unexposedDest A h' j) : ℝ)]
      exact hcard_eq.le
    refine (h5.trans (mul_le_mul hfrac h2 measureReal_nonneg (by positivity))).trans ?_
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have h4B : (4 : ℝ) / B_R ≤ 4 := div_le_self (by norm_num) hBR1
    calc (#(T_j j) : ℝ) / ((μ_D / 2) * (m : ℝ)) * (4 / B_R)
        ≤ (#(T_j j) : ℝ) / ((μ_D / 2) * (m : ℝ)) * 4 :=
          mul_le_mul_of_nonneg_left h4B (by positivity)
      _ = 8 * (#(T_j j) : ℝ) / (μ_D * (m : ℝ)) := by ring
  have hdisj_T : (↑(torusBall i 1) : Set (CompartmentIdx d k)).PairwiseDisjoint
      (fun j ↦ balEv' θ A f (fun σ ↦ σ h' ∈ T_j j)) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne ((mem_unexposedDest.mp
      (Finset.mem_filter.mp h1.2.2).1).1.symm.trans
      (mem_unexposedDest.mp (Finset.mem_filter.mp h2.2.2).1).1)
  have hsum_card : (∑ j ∈ torusBall i 1, #(T_j j) : ℕ) ≤ #S := by
    rw [← Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun u h1 h2 ↦
      hne ((mem_unexposedDest.mp (Finset.mem_filter.mp h1).1).1.symm.trans
        (mem_unexposedDest.mp (Finset.mem_filter.mp h2).1).1)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ _ hu ↦
      (Finset.mem_filter.mp hu).2)
  have hsum_T : μ.real (⋃ j ∈ torusBall i 1, balEv' θ A f (fun σ ↦ σ h' ∈ T_j j)) ≤
      (8 * (#S : ℝ) / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) := by
    rw [measureReal_biUnion_finset hdisj_T (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)]
    calc ∑ j ∈ torusBall i 1, μ.real (balEv' θ A f (fun σ ↦ σ h' ∈ T_j j))
        ≤ ∑ j ∈ torusBall i 1, (8 * (#(T_j j) : ℝ) / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) :=
          Finset.sum_le_sum hj_coll
      _ = (8 * ((∑ j ∈ torusBall i 1, #(T_j j) : ℕ) : ℝ) / (μ_D * (m : ℝ))) *
            μ.real (balSet' θ A f) := by
          rw [← Finset.sum_mul, Nat.cast_sum, ← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr hsum_card) (by norm_num)) (by positivity)) measureReal_nonneg
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  calc μ.real (balEv' θ A f (fun σ ↦ σ h' = h')) +
        μ.real (⋃ j ∈ torusBall i 1, balEv' θ A f (fun σ ↦ σ h' ∈ T_j j))
      ≤ (2 / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) +
          (8 * (#S : ℝ) / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) := add_le_add hfix_le hsum_T
    _ ≤ (8 / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) +
          (8 * (#S : ℝ) / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8)
            (mul_nonneg hInt_pos.le hm_pos.le))
          measureReal_nonneg) le_rfl
    _ = (8 * ((#S : ℝ) + 1) / (μ_D * (m : ℝ))) * μ.real (balSet' θ A f) := by ring

private lemma stepDelta_antitone_expectation {B_max : ℕ}
    {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hνB : ν_sub (Set.Ioi B_max) = 0) {ε_coll : ℝ} (hεc : 0 ≤ ε_coll)
    (E : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)))
    (V_seen : Finset (CompartmentVertex d k m))
    (A : Finset (SimpleGraph.HalfEdge deg)) (h' : SimpleGraph.HalfEdge deg)
    (hpart2 : ∀ {g : ℕ → ℝ}, Antitone g →
      ∫ σ in E, g (stepOffspring deg σ A V_seen B_max h') ∂(compartmentModelMeasure deg) ≤
        (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure deg).real E)
    (hpart3 : (compartmentModelMeasure deg).real (E ∩ {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
      ε_coll * (compartmentModelMeasure deg).real E)
    {φ : ℤ → ℝ} (hφ : Antitone φ) :
    ∫ σ in E, φ (stepDelta deg σ A V_seen B_max h') ∂(compartmentModelMeasure deg) ≤
      ((1 - ε_coll) * (∫ j : ℕ, φ ((j : ℤ) - 1) ∂ν_sub) + ε_coll * φ (-2)) *
        (compartmentModelMeasure deg).real E := by
  let μ := compartmentModelMeasure deg
  let C_set : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) := {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}
  let g : ℕ → ℝ := fun r ↦ φ ((r : ℤ) - 1)
  have hg : Antitone g := fun _ _ h ↦ hφ (by omega)
  have hsplit (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
      φ (stepDelta deg σ A V_seen B_max h') =
        g (stepOffspring deg σ A V_seen B_max h') +
          C_set.indicator (fun _ ↦ φ (-2) - φ (-1)) σ := by
    rw [stepDelta_def]; by_cases hfresh : σ h' ≠ h' ∧ (σ h').1 ∉ V_seen
    · have hnotC : σ ∉ C_set := fun h ↦ h.elim hfresh.1 hfresh.2
      rw [ite_eq_left_iff.mpr fun h ↦ (h hfresh).elim, Set.indicator_of_notMem hnotC, add_zero]
    · have hC : σ ∈ C_set := not_and_or.mp hfresh |>.imp not_not.mp not_not.mp
      rw [ite_eq_right_iff.mpr fun h ↦ (hfresh h).elim, Set.indicator_of_mem hC, stepOffspring_def,
        ite_eq_right_iff.mpr fun h ↦ (hfresh h).elim]; simp [g]
  simp_rw [hsplit]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_indicator .of_discrete,
    setIntegral_const, smul_eq_mul, Measure.real, Measure.restrict_apply .of_discrete,
    Set.inter_comm _ E, ← Measure.real]
  have hle : ∫ j : ℕ, g j ∂ν_sub ≤ φ (-1) :=
    (integral_mono (integrable_natCast_of_Ioi_eq_zero hνB g) (integrable_const _)
      fun j ↦ hφ (show (-1 : ℤ) ≤ (j : ℤ) - 1 by omega)).trans_eq (by simp)
  have h1 := hpart2 hg
  have h2 := mul_le_mul_of_nonneg_left hpart3 (sub_nonneg.mpr (hφ (show (-2 : ℤ) ≤ -1 by omega)))
  have h3 := mul_le_mul_of_nonneg_right (show (∫ j : ℕ, g j ∂ν_sub) +
      ε_coll * (φ (-2) - φ (-1)) ≤ (1 - ε_coll) * (∫ j : ℕ, g j ∂ν_sub) + ε_coll * φ (-2) by
    nlinarith only [hεc, hle]) (measureReal_nonneg (μ := μ) (s := E))
  nlinarith only [h1, h2, h3]

private lemma stepDelta_supermartingale {B_max : ℕ} {ν_sub : Measure ℕ}
    [IsProbabilityMeasure ν_sub] (hνB : ν_sub (Set.Ioi B_max) = 0)
    {ε_coll q_root s_step ρ_step : ℝ} (hεc : ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hq : q_root ∈ Set.Ioo (0 : ℝ) 1) (hs : s_step ∈ Set.Ioo q_root 1)
    (hΦq : (1 - ε_coll) * (∑ j ∈ Finset.range (B_max + 1),
      ν_sub.real {j} * q_root ^ ((j : ℤ) - 1)) + ε_coll * q_root ^ (-2 : ℤ) = 1)
    (hΦs : (1 - ε_coll) * (∑ j ∈ Finset.range (B_max + 1),
      ν_sub.real {j} * s_step ^ ((j : ℤ) - 1)) + ε_coll * s_step ^ (-2 : ℤ) = ρ_step)
    (E : Set (Equiv.Perm HE)) (V_seen : Finset (CompartmentVertex d k m)) (A : Finset HE) (h' : HE)
    (hpart2 : ∀ {g : ℕ → ℝ}, Antitone g →
      ∫ σ in E, g (stepOffspring deg σ A V_seen B_max h') ∂(compartmentModelMeasure deg) ≤
        (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure deg).real E)
    (hpart3 : (compartmentModelMeasure deg).real (E ∩ {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
      ε_coll * (compartmentModelMeasure deg).real E)
    {t_base : ℝ} (ht_mem : t_base ∈ ({q_root, s_step} : Set ℝ)) :
    ∫ σ in E, t_base ^ stepDelta deg σ A V_seen B_max h' ∂(compartmentModelMeasure deg) ≤
      (if t_base = q_root then 1 else ρ_step) * (compartmentModelMeasure deg).real E := by
  have ht : 0 < t_base ∧ t_base < 1 := by
    rcases Set.mem_insert_iff.mp ht_mem with rfl | hmem; · exact hq
    · rw [Set.mem_singleton_iff.mp hmem]; exact ⟨hq.1.trans hs.1, hs.2⟩
  have hanti : Antitone (fun z : ℤ ↦ t_base ^ z) := fun a b hab ↦ by
    dsimp only; rw [← Real.rpow_intCast t_base a, ← Real.rpow_intCast t_base b]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (Int.cast_le.mpr hab)
  refine (stepDelta_antitone_expectation hνB hεc.1.le E V_seen A h' hpart2 hpart3 hanti).trans_eq
    (congrArg (· * _) ?_)
  rw [nat_prob_integral_eq_sum hνB]
  rcases Set.mem_insert_iff.mp ht_mem with rfl | hmem
  · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; exact hΦq
  · rw [Set.mem_singleton_iff.mp hmem, ite_eq_right_iff.mpr fun h ↦ (hs.1.ne' h).elim]
    exact hΦs

end FiberBounds

/-- **Proposition 4.1 (Repaired one-step truncated size-biased domination and exponential
supermartingale)**: under Theorem 2.2 assumptions, there exist a bounded supercritical offspring
law `ν_sub`, balance `θ ∈ (0, 1)`, budget caps `δ_exp, ε_A > 0`, collision rate `ε_coll ∈ (0, 1/8)`,
and parameters `0 < q_root < s_step < 1`, `ρ_step ∈ (0, 1)` such that on any balanced fiber `E`:
(1) `stepOffspring` stochastically dominates `ν_sub` directionally per neighbor compartment and in
    total tail (and antitone expectations),
(2) collision probability is at most `ε_coll`,
(3) `t_base ^ stepDelta` has conditional expectation `≤ 1` at `q_root` and `≤ ρ_step` at `s_step`,
(4) any target stub subset `S` is hit with conditional probability `≤ 8 * (#S + 1) / (μ_D * m)`. -/
theorem exists_truncated_sizeBiased_offspring {d : ℕ} (_hd : 1 ≤ d)
    {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop) :
    ∃ (B_max : ℕ) (ν_sub : Measure ℕ), 2 ≤ B_max ∧ IsProbabilityMeasure ν_sub ∧
      ν_sub (Set.Ioi B_max) = 0 ∧ 0 < ν_sub.real {0} ∧ 1 < offspringMean ν_sub ∧
      ∃ (θ δ_exp ε_A ε_coll q_root s_step ρ_step : ℝ),
        θ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < δ_exp ∧ δ_exp < 1 / 4 ∧ 0 < ε_A ∧
        ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧ q_root ∈ Set.Ioo (0 : ℝ) 1 ∧
        s_step ∈ Set.Ioo q_root 1 ∧ ρ_step ∈ Set.Ioo (0 : ℝ) 1 ∧
        0 < (1 - ε_coll) * (offspringMean ν_sub - 1) - 4 * ε_coll ∧
        0 < (∫ r : ℕ, (r : ℝ) ∂D) ∧
        ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 ≤ k n ∧ 1 ≤ m n ∧
          (∀ c S, S ⊆ compartmentFinset d (k n) (m n) c → (#S : ℝ) ≤ δ_exp * (m n : ℝ) →
            ∑ x ∈ S, (deg n x : ℝ) ≤ ε_A * (m n : ℝ)) ∧
          ∀ (i : CompartmentIdx d (k n))
            (A : Finset (SimpleGraph.HalfEdge (deg n)))
            (f : SimpleGraph.HalfEdge (deg n) → SimpleGraph.HalfEdge (deg n))
            (V_seen : Finset (CompartmentVertex d (k n) (m n)))
            (h' : SimpleGraph.HalfEdge (deg n)),
            (∀ h ∈ A, f h ∈ A) →
            (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m n : ℝ)) →
            (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m n : ℝ)) →
            h' ∈ unexposedComp A i →
            let μ := compartmentModelMeasure (deg n)
            let E := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ}
            (∀ r : ℕ, ∀ j ∈ torusBall i 1,
              (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * μ.real E ≤
                μ.real (E ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ V_seen ∧ (σ h').1.1 = j ∧
                  r < stepOffspring (deg n) σ A V_seen B_max h'})) ∧
            (∀ r : ℕ, ν_sub.real (Set.Ioi r) * μ.real E ≤
              μ.real (E ∩ {σ | r < stepOffspring (deg n) σ A V_seen B_max h'})) ∧
            (∀ {g : ℕ → ℝ}, Antitone g →
              ∫ σ in E, g (stepOffspring (deg n) σ A V_seen B_max h') ∂μ ≤
                (∫ j : ℕ, g j ∂ν_sub) * μ.real E) ∧
            μ.real (E ∩ {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤ ε_coll * μ.real E ∧
            (∀ t_base ∈ ({q_root, s_step} : Set ℝ),
              ∫ σ in E, t_base ^ stepDelta (deg n) σ A V_seen B_max h' ∂μ ≤
                (if t_base = q_root then 1 else ρ_step) * μ.real E) ∧
            (∀ S : Finset (SimpleGraph.HalfEdge (deg n)),
              μ.real (E ∩ {σ | σ h' ∈ S}) ≤
                (8 * ((#S : ℝ) + 1) / ((∫ r : ℕ, (r : ℝ) ∂D) * (m n : ℝ))) * μ.real E) := by
  obtain ⟨B_max, η_trim, ν_sub, ε_coll, q_root, s_step, ρ_step, hB2, hη, hprobν, hνB, hν0, hμν,
    hεc, hq, hs, hρ, hIoi, hΦq, hΦs, hdrift⟩ := exists_trunc_offspring_law D hmgf hsuper
  obtain ⟨hInt1, -, -⟩ := integrable_moments_of_exp hmgf
  let Z := shiftedNatSizeBias D; let μ_D := ∫ r : ℕ, (r : ℝ) ∂D
  have hμD_pos : 0 < μ_D := (integral_nonneg fun _ ↦ Nat.cast_nonneg _).lt_of_ne' fun hz ↦
    hsuper.ne' (integral_eq_zero_of_ae (by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ Nat.cast_nonneg _) hInt1).mp hz]
        with r hr; simp [hr]))
  let S_Z (r : ℕ) := ∑ j ∈ Finset.Icc (r + 1) B_max, Z.real {j}
  have hSZ_le1 (r : ℕ) : S_Z r ≤ 1 := by
    rw [show S_Z r = Z.real (⋃ j ∈ Finset.Icc (r + 1) B_max, ({j} : Set ℕ)) from
      (measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)).symm]; exact measureReal_le_one
  have hSZ0_pos : 0 < S_Z 0 := by
    by_contra! hle; have h1 := hIoi 0 (by omega)
    have hS0 : S_Z 0 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    rw [show ∑ j ∈ Finset.Icc (0 + 1) B_max, Z.real {j} = S_Z 0 from rfl, hS0, mul_zero] at h1
    have hmean0 : offspringMean ν_sub = 0 := by
      rw [offspringMean_def, nat_prob_integral_eq_sum hνB, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact Finset.sum_eq_zero fun r _ ↦ by
        have hνr : ν_sub.real {r + 1} = 0 := le_antisymm ((measureReal_mono
          (Set.singleton_subset_iff.mpr (by simp : r + 1 ∈ Set.Ioi 0))
          (measure_ne_top _ _)).trans_eq h1) measureReal_nonneg; simp [hνr]
    linarith
  let S_pos := (Finset.range B_max).filter (fun r ↦ 0 < S_Z r)
  have hS_pos_ne : S_pos.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hSZ0_pos⟩⟩
  let m_pos := S_pos.inf' hS_pos_ne S_Z
  have hm_pos_lt : 0 < m_pos :=
    (Finset.lt_inf'_iff hS_pos_ne).mpr fun r hr ↦ (Finset.mem_filter.mp hr).2
  have hm_le1 : m_pos ≤ 1 := (Finset.inf'_le S_Z (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hSZ0_pos⟩)).trans (hSZ_le1 0)
  let B_R : ℝ := 2 * (d : ℝ) + 1; have hBR_pos : 0 < B_R := by dsimp [B_R]; positivity
  let θ : ℝ := min (η_trim / 16) (1 / B_R)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by linarith [hη.1]) (by positivity),
    (min_le_left _ _).trans_lt (by linarith [hη.2])⟩
  let c_err := min (η_trim * m_pos * μ_D / (16 * ((B_max : ℝ) + 2) ^ 2 * B_R)) (ε_coll * μ_D / 64)
  have hc_pos : 0 < c_err := lt_min (div_pos (mul_pos (mul_pos hη.1 hm_pos_lt) hμD_pos)
    (by positivity)) (div_pos (mul_pos hεc.1 hμD_pos) (by norm_num))
  obtain ⟨δ_v, hδv_pos, N_sub, hN_sub⟩ :=
    exists_subset_deg_sum_le_of_convergentDegreeSeq hconv hInt1 (ε := c_err) hc_pos
  obtain ⟨N₁, hN₁⟩ := (convergentDegreeSeq_iff.mp hconv).1 c_err hc_pos
  obtain ⟨N₂, hN₂⟩ := (convergentDegreeSeq_iff.mp hconv).2 c_err hc_pos
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hm_top.eventually_ge_atTop
    (max 1 (max (1 / c_err) (4 / (ε_coll * μ_D)))))
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp hk_top
  refine ⟨B_max, ν_sub, hB2, hprobν, hνB, hν0, hμν, θ, min δ_v (1 / 8), c_err, ε_coll, q_root,
    s_step, ρ_step, hθ_mem, lt_min hδv_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    hc_pos, hεc, hq, hs, hρ, hdrift, hμD_pos,
    max N_sub (max N₁ (max N₂ (max N₃ N₄))), fun n hn ↦ ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (m n : ℝ) := (le_max_left _ _).trans (hN₃ n (by omega))
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith
  have hcm : 1 ≤ c_err * (m n : ℝ) := by
    have h1 := (le_max_left (1 / c_err) _).trans ((le_max_right 1 _).trans (hN₃ n (by omega)))
    rwa [one_div, inv_le_iff_one_le_mul₀' hc_pos] at h1
  have hm_coll : 4 / (ε_coll * μ_D) ≤ (m n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right 1 _).trans (hN₃ n (by omega)))
  refine ⟨hN₄ n (by omega), by exact_mod_cast hm_ge1, fun c S hS hSc ↦ hN_sub n (by omega) c S hS
    (hSc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos.le)),
    fun i A f V_seen h' hfA hA_cap hV_cap hh' ↦ ?_⟩
  have hV_sum (c : CompartmentIdx d (k n)) :
      ∑ x ∈ (compartmentFinset d (k n) (m n) c).filter (· ∈ V_seen), (deg n x : ℝ) ≤
        c_err * (m n : ℝ) := by
    refine hN_sub n (by omega) c _ (Finset.filter_subset _ _) ?_
    rw [show #((compartmentFinset d (k n) (m n) c).filter (· ∈ V_seen)) =
        #(V_seen.filter (·.1 = c)) from by
      congr 1; ext x; simp [Finset.mem_filter, mem_compartmentFinset, and_comm]]
    exact (hV_cap c).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos.le)
  have hp1 := stepOffspring_tail_bound (θ := θ) hInt1 hμD_pos hB2 hη hc_pos hm_pos hcm
    (hN₄ n (by omega)) hIoi hνB (fun r hr hp ↦ Finset.inf'_le S_Z (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hr, hp⟩)) ⟨hm_pos_lt, hm_le1⟩ (min_le_left _ _) (min_le_left _ _)
    (hN₁ n (by omega)) (hN₂ n (by omega)) hfA hh' hA_cap hV_sum
  have hp1_dir (r : ℕ) := (hp1 r).1
  have hp1_tot (r : ℕ) := (hp1 r).2
  have hp2 : ∀ {g : ℕ → ℝ}, Antitone g →
      ∫ σ in {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ},
        g (stepOffspring (deg n) σ A V_seen B_max h') ∂(compartmentModelMeasure (deg n)) ≤
      (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure (deg n)).real
        {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn A f σ} := fun hg ↦
    integral_discrete_antitone_le _ _ _ (fun σ ↦ stepOffspring_le _ _ _ _ _ _) ν_sub hνB
      hp1_tot hg
  have hp3 := stepColl_bound hμD_pos hθ_mem (min_le_right _ _) hεc (min_le_right _ _) hc_pos hm_pos
    hcm hm_coll (hN₄ n (by omega)) (hN₂ n (by omega)) hfA hh' hA_cap hV_sum
  have hp5 := stepSubset_bound hμD_pos hθ_mem (min_le_right _ _)
    ((min_le_right _ _).trans (by nlinarith [hεc.2, hμD_pos] : ε_coll * μ_D / 64 ≤ μ_D / 64))
    hc_pos hm_pos hcm (hN₄ n (by omega)) (hN₂ n (by omega)) hfA hh' hA_cap
  exact ⟨hp1_dir, hp1_tot, hp2, hp3, fun t_base ht_mem ↦
    stepDelta_supermartingale hνB hεc hq hs hΦq hΦs _ V_seen A h' hp2 hp3 ht_mem, hp5⟩

end TruncatedOffspring

end Papers.arxiv_2108_04112

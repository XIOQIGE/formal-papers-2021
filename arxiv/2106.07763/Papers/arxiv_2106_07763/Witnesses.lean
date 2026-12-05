module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boisseau, Paweł Sobociński,
   "String Diagrammatic Electrical Circuit Theory", arXiv:2106.07763,
   https://arxiv.org/abs/2106.07763, DOI: https://doi.org/10.4204/EPTCS.372.13. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07763.Measurement
public import Papers.arxiv_2106_07763.Expressivity
public import Papers.arxiv_2106_07763.Thevenin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Degenerate Witnesses for Main Theorems

This module provides concrete, non-degenerate electrical circuits witnessing joint satisfiability
of all hypotheses of the headline theorems of Guillaume Boisseau and Paweł Sobociński,
*String Diagrammatic Electrical Circuit Theory* (`arXiv:2106.07763`):

- `twoBranchLoop`: a closed two-branch parallel resistor loop (`2 Ω` and `3 Ω` in parallel driven
  by a controlled voltage source and probed by two ammeters) jointly inhabiting all hypotheses of
  **Theorem `thm:im`** (`independent_measurement_eq`) with `n = 2` distinct nonzero outputs.
- `twoSourceLoop`: a closed two-source resistive loop (`2 Ω` resistor driven by two controlled
  voltage sources and measured by an ammeter) jointly inhabiting all hypotheses of
  **Theorem `thm:superposition`** (`superposition_eq`) with `m = 2` inputs, as well as the
  independent-source superposition theorem `superposition_with_independent_sources`
  (`m = 1, k = 1`).
- `affineControlledResistorRel`: a non-degenerate affine relation on `[.info, .elec] → [.elec]`
  with nontrivial gain (`3`), resistance (`2`), and voltage offset (`5`) jointly inhabiting
  `RespectsRelativePotentials` and `RespectsConservationCurrents` for **Theorem `thm:expressivity`**
  (`expressivity_theorem`).
- `seriesParallelResistors`: a 3-resistor series-parallel network `2 Ω + (3 Ω ∥ 6 Ω) = 4 Ω`
  witnessing **Lemma `thm:passive-thevenin`** (`passive_thevenin`).
- `witness_thevenin_vsource_resistor`, `witness_thevenin_csource`, and `witness_thevenin_empty`:
  three multi-element resistor-source networks witnessing all three disjuncts of
  **Theorem `thm:theveninFull`** (`thevenin_theorem`).
- `independent_measurement_eq_zero_counterexample` and `superposition_eq_zero_counterexample`:
  sharpness counterexamples showing `0 < n` and `0 < m` are necessary in the equality clauses of
  **Theorem `thm:im`** and **Theorem `thm:superposition`**.
-/

namespace Papers.arxiv_2106_07763

public section

section HeadlineWitnesses

private theorem ratFunc_C_two_ne_zero : (RatFunc.C (2 : ℝ)) ≠ 0 := by
  intro h
  have := RatFunc.C_injective (h.trans (map_zero RatFunc.C).symm)
  norm_num at this

private theorem ratFunc_C_three_ne_zero : (RatFunc.C (3 : ℝ)) ≠ 0 := by
  intro h
  have := RatFunc.C_injective (h.trans (map_zero RatFunc.C).symm)
  norm_num at this

/-! ### 1. Independent Measurement Theorem (`thm:im`, `n = 2`) -/

/-- A closed two-branch parallel resistive circuit (`2 Ω` and `3 Ω` branches driven by one
controlled voltage source `u 0`, with ammeters reading both branch currents `v 0 = -u 0 / 2` and
`v 1 = -u 0 / 3`). -/
def twoBranchLoop : EECirc (List.replicate 1 .info) (List.replicate 2 .info) :=
  let s1 : EECirc [.elec, .elec] [.info, .elec, .info, .elec] :=
    .tensor (.comp (.resistor 2) .ampmeter) (.comp (.resistor 3) .ampmeter)
  let s2 : EECirc [.info, .elec, .info, .elec] [.info, .info, .elec, .elec] :=
    .tensor (.id [.info]) (.tensor (.swap [.elec] [.info]) (.id [.elec]))
  let s3 : EECirc [.info, .info, .elec, .elec] [.info, .info, .elec] :=
    .tensor (.id [.info, .info]) .cojunction
  loopInfo (.comp .cvsource (.comp .junction (.comp s1 (.comp s2 s3))))

theorem isTextbookCircuit_twoBranchLoop : twoBranchLoop.IsTextbookCircuit :=
  isTextbookCircuit_loopInfo (.comp .cvsource (.comp .junction
    (.comp (.tensor (.comp (.resistor 2) .ampmeter) (.comp (.resistor 3) .ampmeter))
      (.comp (.tensor (.id _) (.tensor (.swap _ _) (.id _)))
        (.tensor (.id _) .cojunction)))))

theorem mem_eval_twoBranchLoop {u : Fin 1 → RatFunc ℝ} {v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ twoBranchLoop.eval ↔
      v 0 = -u 0 / RatFunc.C 2 ∧ v 1 = -u 0 / RatFunc.C 3 := by
  dsimp only [twoBranchLoop]
  rw [mem_eval_loopInfo]
  have h2 : (RatFunc.C ((2 : NNReal) : ℝ)) = RatFunc.C 2 := rfl
  have h3 : (RatFunc.C ((3 : NNReal) : ℝ)) = RatFunc.C 3 := rfl
  have h2ne : RatFunc.C (2 : ℝ) ≠ 0 := ratFunc_C_two_ne_zero
  have h3ne : RatFunc.C (3 : ℝ) ≠ 0 := ratFunc_C_three_ne_zero
  constructor
  · rintro ⟨φ, i, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₁, hcv, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₂, hj, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₃, hs1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₄, hs2, hcoj⟩
    have ⟨_, hcv_v⟩ := mem_eval_cvsource.mp hcv
    have ⟨hj0, hj2, _⟩ := mem_eval_junction.mp hj
    have ⟨hb1, hb2⟩ := mem_eval_circ_tensor.mp hs1
    rw [mem_eval_circ_comp] at hb1 hb2
    rcases hb1 with ⟨m₁, hr1, ha1⟩
    rcases hb2 with ⟨m₂, hr2, ha2⟩
    have ⟨hr1_i, hr1_v⟩ := (mem_eval_resistor 2).mp hr1
    have ⟨_, ha1_o, ha1_p⟩ := mem_eval_ampmeter.mp ha1
    have ⟨hr2_i, hr2_v⟩ := (mem_eval_resistor 3).mp hr2
    have ⟨_, ha2_o, ha2_p⟩ := mem_eval_ampmeter.mp ha2
    have ⟨h2id', h2mid⟩ := mem_eval_circ_tensor.mp hs2
    have h2id := mem_eval_circ_id.mp h2id'
    have ⟨hsw', h2R'⟩ := mem_eval_circ_tensor.mp h2mid
    have ⟨hswL, hswR⟩ := mem_eval_circ_swap.mp hsw'
    have h2R := mem_eval_circ_id.mp h2R'
    have ⟨h3id', hcoj'⟩ := mem_eval_circ_tensor.mp hcoj
    have h3id := mem_eval_circ_id.mp h3id'
    have ⟨hc0, hc2, _⟩ := mem_eval_cojunction.mp hcoj'
    have hphi_in : z₁ 0 - φ = u 0 := by
      simpa [vecCast_apply, vecAppend_apply, Fin.append, Fin.addCases] using hcv_v
    have hv0 : v 0 = z₂ 1 := by
      have h1 : z₄ 0 = v 0 := by
        simpa [vecLeft_apply, vecCast_apply, vecAppend_apply, Fin.append, Fin.addCases] using
          congrFun h3id 0
      have h2' : z₃ 0 = z₄ 0 := by simpa [vecLeft_apply, vecCast_apply] using congrFun h2id 0
      have h3' : z₃ 0 = m₁ 1 := by simpa [vecLeft_apply, vecCast_apply] using ha1_o
      have h4' : z₂ 1 = m₁ 1 := by simpa [vecLeft_apply, vecCast_apply] using hr1_i
      rw [← h1, ← h2', h3', ← h4']
    have hv1 : v 1 = z₂ 3 := by
      have h1 : z₄ 1 = v 1 := by
        simpa [vecLeft_apply, vecCast_apply, vecAppend_apply, Fin.append, Fin.addCases] using
          congrFun h3id 1
      have h2' : z₃ 3 = z₄ 1 := by
        simpa [vecLeft_apply, vecRight_apply, vecCast_apply] using congrFun hswR 0
      have h3' : z₃ 3 = m₂ 1 := by simpa [vecRight_apply, vecCast_apply] using ha2_o
      have h4' : z₂ 3 = m₂ 1 := by simpa [vecRight_apply, vecCast_apply] using hr2_i
      rw [← h1, ← h2', h3', ← h4']
    have hphi1_out : m₁ 0 = φ := by
      have h1 : z₃ 1 = m₁ 0 := by simpa [vecLeft_apply, vecCast_apply] using ha1_p
      have h2' : z₃ 1 = z₄ 2 := by
        simpa [vecLeft_apply, vecRight_apply, vecCast_apply] using congrFun hswL 0
      have h3' : z₄ 2 = φ := by
        simpa [vecRight_apply, vecCast_apply, vecAppend_apply, Fin.append, Fin.addCases] using hc0
      rw [← h1, h2', h3']
    have hphi2_out : m₂ 0 = φ := by
      have h1 : z₃ 4 = m₂ 0 := by simpa [vecRight_apply, vecCast_apply] using ha2_p
      have h2' : z₃ 4 = z₄ 4 := by simpa [vecRight_apply, vecCast_apply] using congrFun h2R 0
      have h3' : z₄ 4 = φ := by
        simpa [vecRight_apply, vecCast_apply, vecAppend_apply, Fin.append, Fin.addCases] using hc2
      rw [← h1, h2', h3']
    have heq1 : RatFunc.C 2 * v 0 = -u 0 := by
      have hr : m₁ 0 - z₂ 0 = RatFunc.C ((2 : NNReal) : ℝ) * z₂ 1 := by
        simpa [vecLeft_apply, vecCast_apply] using hr1_v
      rw [hv0, ← h2]
      rw [hphi1_out, hj0] at hr
      linear_combination -hr - hphi_in
    have heq2 : RatFunc.C 3 * v 1 = -u 0 := by
      have hr : m₂ 0 - z₂ 2 = RatFunc.C ((3 : NNReal) : ℝ) * z₂ 3 := by
        simpa [vecRight_apply, vecCast_apply] using hr2_v
      rw [hv1, ← h3]
      rw [hphi2_out, hj2] at hr
      linear_combination -hr - hphi_in
    exact ⟨(eq_div_iff h2ne).mpr (by linear_combination heq1),
      (eq_div_iff h3ne).mpr (by linear_combination heq2)⟩
  · rintro ⟨hv0, hv1⟩
    let i1 : RatFunc ℝ := -u 0 / RatFunc.C 2
    let i2 : RatFunc ℝ := -u 0 / RatFunc.C 3
    let z₁ : Fin 2 → RatFunc ℝ := vec2 (u 0) (i1 + i2)
    let z₂ : Fin 4 → RatFunc ℝ := vecAppend (vec2 (u 0) i1) (vec2 (u 0) i2)
    let z₃ : Fin 6 → RatFunc ℝ :=
      vecAppend (vecAppend (vec1 i1) (vec2 0 i1)) (vecAppend (vec1 i2) (vec2 0 i2))
    let z₄ : Fin 6 → RatFunc ℝ :=
      vecAppend (vec2 i1 i2) (vecAppend (vec2 0 i1) (vec2 0 i2))
    refine ⟨0, i1 + i2, mem_eval_circ_comp.mpr ⟨z₁, ?_,
      mem_eval_circ_comp.mpr ⟨z₂, ?_,
      mem_eval_circ_comp.mpr ⟨z₃, ?_,
      mem_eval_circ_comp.mpr ⟨z₄, ?_, ?_⟩⟩⟩⟩⟩
    · rw [mem_eval_cvsource]
      exact ⟨rfl, by change u 0 - 0 = u 0; ring⟩
    · rw [mem_eval_junction]
      exact ⟨rfl, rfl, rfl⟩
    · rw [mem_eval_circ_tensor]
      refine ⟨mem_eval_circ_comp.mpr ⟨vec2 0 i1, (mem_eval_resistor 2).mpr ⟨rfl, ?_⟩,
          mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩⟩,
        mem_eval_circ_comp.mpr ⟨vec2 0 i2, (mem_eval_resistor 3).mpr ⟨rfl, ?_⟩,
          mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩⟩⟩
      · change (0 : RatFunc ℝ) - u 0 = RatFunc.C ((2 : NNReal) : ℝ) * i1
        rw [h2]; dsimp only [i1]; field_simp [h2ne]; ring
      · change (0 : RatFunc ℝ) - u 0 = RatFunc.C ((3 : NNReal) : ℝ) * i2
        rw [h3]; dsimp only [i2]; field_simp [h3ne]; ring
    · rw [mem_eval_circ_tensor]
      refine ⟨mem_eval_circ_id.mpr ?_, mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_id.mpr ?_⟩⟩
      · ext r; fin_cases r; rfl
      · ext r; fin_cases r <;> rfl
      · ext r; fin_cases r; rfl
      · ext r; fin_cases r <;> rfl
    · rw [mem_eval_circ_tensor]
      refine ⟨mem_eval_circ_id.mpr ?_, mem_eval_cojunction.mpr ⟨rfl, rfl, rfl⟩⟩
      ext r; fin_cases r
      · exact hv0.symm
      · exact hv1.symm

/-- Unconditional non-degenerate witness for **Theorem `thm:im`** (`independent_measurement_eq`)
with `n = 2` distinct ammeter readings (`v 0 = -u 0 / 2`, `v 1 = -u 0 / 3`). -/
theorem witness_independent_measurement_eq :
    SemEq twoBranchLoop (independentMeasurementsCirc twoBranchLoop) ∧
      (vec1 (RatFunc.C 6), vec2 (RatFunc.C (-3)) (RatFunc.C (-2))) ∈ twoBranchLoop.eval := by
  have hfun : ∀ j : Fin 2, (singleMeasurementCirc twoBranchLoop j).eval.IsFunction := by
    intro j u
    change Fin 1 → RatFunc ℝ at u
    fin_cases j
    · refine ⟨vec1 (-u 0 / RatFunc.C 2), ?_, ?_⟩
      · dsimp only
        rw [mem_eval_singleMeasurementCirc]
        exact ⟨vec2 (-u 0 / RatFunc.C 2) (-u 0 / RatFunc.C 3),
          mem_eval_twoBranchLoop.mpr ⟨rfl, rfl⟩, rfl⟩
      · intro y hy
        dsimp only at hy
        rw [mem_eval_singleMeasurementCirc] at hy
        rcases hy with ⟨v, hv, hy0⟩
        have ⟨hv0, _⟩ := mem_eval_twoBranchLoop.mp hv
        ext r; fin_cases r; exact hy0.symm.trans hv0
    · refine ⟨vec1 (-u 0 / RatFunc.C 3), ?_, ?_⟩
      · dsimp only
        rw [mem_eval_singleMeasurementCirc]
        exact ⟨vec2 (-u 0 / RatFunc.C 2) (-u 0 / RatFunc.C 3),
          mem_eval_twoBranchLoop.mpr ⟨rfl, rfl⟩, rfl⟩
      · intro y hy
        dsimp only at hy
        rw [mem_eval_singleMeasurementCirc] at hy
        rcases hy with ⟨v, hv, hy0⟩
        have ⟨_, hv1⟩ := mem_eval_twoBranchLoop.mp hv
        ext r; fin_cases r; exact hy0.symm.trans hv1
  refine ⟨independent_measurement_eq (by decide : 0 < 2) twoBranchLoop hfun, ?_⟩
  rw [mem_eval_twoBranchLoop]
  have h2ne : RatFunc.C (2 : ℝ) ≠ 0 := ratFunc_C_two_ne_zero
  have h3ne : RatFunc.C (3 : ℝ) ≠ 0 := ratFunc_C_three_ne_zero
  constructor
  · change RatFunc.C (-3) = -RatFunc.C 6 / RatFunc.C 2
    rw [eq_div_iff h2ne, ← map_mul, ← map_neg]; norm_num
  · change RatFunc.C (-2) = -RatFunc.C 6 / RatFunc.C 3
    rw [eq_div_iff h3ne, ← map_mul, ← map_neg]; norm_num

/-! ### 2. Superposition Theorem (`thm:superposition`, `m = 2`) and Independent Sources -/

/-- A closed two-source resistive loop (`2 Ω` resistor driven by two series controlled voltage
sources `u 0, u 1` and probed by an ammeter reading `v 0 = -(u 0 + u 1) / 2`). -/
def twoSourceLoop : EECirc (List.replicate 2 .info) (List.replicate 1 .info) :=
  let s1 : EECirc [.info, .info] [.info, .info, .elec, .elec] :=
    .tensor (.id [.info, .info]) (.comp .circunit .junction)
  let body1 : EECirc [.info, .info, .elec] [.info, .elec] :=
    .tensor (.id [.info]) .cvsource
  let body : EECirc [.info, .info, .elec] [.info, .elec] :=
    .comp body1 (.comp .cvsource (.comp (.resistor 2) .ampmeter))
  let s2 : EECirc [.info, .info, .elec, .elec] [.info, .elec, .elec] :=
    .tensor body (.id [.elec])
  let s3 : EECirc [.info, .elec, .elec] [.info] :=
    .tensor (.id [.info]) (.comp .cojunction .circcounit)
  .comp s1 (.comp s2 s3)

theorem isSourceFree_twoSourceLoop : twoSourceLoop.IsSourceFree :=
  .comp (.tensor (.id _) (.comp .circunit .junction))
    (.comp (.tensor
        (.comp (.tensor (.id _) .cvsource)
          (.comp .cvsource (.comp (.resistor 2) .ampmeter)))
        (.id _))
      (.tensor (.id _) (.comp .cojunction .circcounit)))

theorem mem_eval_twoSourceLoop {u : Fin 2 → RatFunc ℝ} {v : Fin 1 → RatFunc ℝ} :
    (u, v) ∈ twoSourceLoop.eval ↔ v 0 = -(u 0 + u 1) / RatFunc.C 2 := by
  dsimp only [twoSourceLoop]
  have h2 : (RatFunc.C ((2 : NNReal) : ℝ)) = RatFunc.C 2 := rfl
  have h2ne : RatFunc.C (2 : ℝ) ≠ 0 := ratFunc_C_two_ne_zero
  rw [mem_eval_circ_comp]
  constructor
  · rintro ⟨w₁, h1, hrest⟩
    rw [mem_eval_circ_comp] at hrest
    rcases hrest with ⟨w₂, h2m, h3⟩
    have ⟨h1id', h1R⟩ := mem_eval_circ_tensor.mp h1
    have h1id := mem_eval_circ_id.mp h1id'
    rw [mem_eval_circ_comp] at h1R
    rcases h1R with ⟨p₁, _, hj⟩
    have ⟨hj0, hj2, _⟩ := mem_eval_junction.mp hj
    have ⟨hbody, h2id'⟩ := mem_eval_circ_tensor.mp h2m
    have h2id := mem_eval_circ_id.mp h2id'
    have ⟨h3id', h3R⟩ := mem_eval_circ_tensor.mp h3
    have h3id := mem_eval_circ_id.mp h3id'
    rw [mem_eval_circ_comp] at h3R
    rcases h3R with ⟨p₂, hcoj, _⟩
    have ⟨hc0, hc2, _⟩ := mem_eval_cojunction.mp hcoj
    rw [mem_eval_circ_comp] at hbody; rcases hbody with ⟨z₁, hs1, hbody⟩
    rw [mem_eval_circ_comp] at hbody; rcases hbody with ⟨z₂, hcv2, hbody⟩
    rw [mem_eval_circ_comp] at hbody; rcases hbody with ⟨z₃, hr, ha⟩
    have ⟨hid', hcv1'⟩ := mem_eval_circ_tensor.mp hs1
    have hid := mem_eval_circ_id.mp hid'
    have ⟨_, hcv1_v⟩ := mem_eval_cvsource.mp hcv1'
    have ⟨_, hcv2_v⟩ := mem_eval_cvsource.mp hcv2
    have ⟨hr_i, hr_v⟩ := (mem_eval_resistor 2).mp hr
    have ⟨_, ha_o, ha_p⟩ := mem_eval_ampmeter.mp ha
    have hw1_0 : w₁ 0 = u 0 := by simpa [vecLeft_apply, vecCast_apply] using (congrFun h1id 0).symm
    have hw1_1 : w₁ 1 = u 1 := by simpa [vecLeft_apply, vecCast_apply] using (congrFun h1id 1).symm
    have hw1_2 : w₁ 2 = w₁ 4 := by
      have ha' : w₁ 2 = p₁ 0 := by simpa [vecRight_apply, vecCast_apply] using hj0
      have hb' : w₁ 4 = p₁ 0 := by simpa [vecRight_apply, vecCast_apply] using hj2
      exact ha'.trans hb'.symm
    have hw2_3 : w₂ 3 = w₁ 4 := by
      simpa [vecRight_apply, vecCast_apply] using (congrFun h2id 0).symm
    have hw2_1 : w₂ 1 = w₂ 3 := by
      have ha' : w₂ 1 = p₂ 0 := by simpa [vecRight_apply, vecCast_apply] using hc0
      have hb' : w₂ 3 = p₂ 0 := by simpa [vecRight_apply, vecCast_apply] using hc2
      exact ha'.trans hb'.symm
    have hz1_0 : z₁ 0 = u 0 := by
      have : w₁ 0 = z₁ 0 := by simpa [vecLeft_apply, vecCast_apply] using congrFun hid 0
      exact this.symm.trans hw1_0
    have hphi1 : z₁ 1 - w₁ 2 = u 1 := by
      have : z₁ 1 - w₁ 2 = w₁ 1 := by
        simpa [vecLeft_apply, vecRight_apply, vecCast_apply] using hcv1_v
      rwa [hw1_1] at this
    have hphi2 : z₂ 0 - z₁ 1 = u 0 := by
      have : z₂ 0 - z₁ 1 = z₁ 0 := hcv2_v
      rwa [hz1_0] at this
    have hz3_0 : z₃ 0 = w₁ 2 := by
      have : w₂ 1 = z₃ 0 := by simpa [vecLeft_apply, vecCast_apply] using ha_p
      rw [← this, hw2_1, hw2_3, ← hw1_2]
    have hphi3 : w₁ 2 - z₂ 0 = RatFunc.C 2 * z₂ 1 := by
      rw [← h2, ← hz3_0]; exact hr_v
    have hv0 : v 0 = z₂ 1 := by
      have h30 : w₂ 0 = v 0 := by simpa [vecLeft_apply, vecCast_apply] using congrFun h3id 0
      have ha0 : w₂ 0 = z₃ 1 := by simpa [vecLeft_apply, vecCast_apply] using ha_o
      rw [← h30, ha0, ← hr_i]
    rw [hv0]
    exact (eq_div_iff h2ne).mpr (by linear_combination -(hphi1 + hphi2 + hphi3))
  · intro hv0
    let i : RatFunc ℝ := -(u 0 + u 1) / RatFunc.C 2
    let w₁ : Fin 6 → RatFunc ℝ := vecAppend u (vecAppend (vec2 0 i) (vec2 0 (-i)))
    let w₂ : Fin 5 → RatFunc ℝ := vecAppend (vecAppend v (vec2 0 i)) (vec2 0 (-i))
    let z₁ : Fin 3 → RatFunc ℝ := vecAppend (vec1 (u 0)) (vec2 (u 1) i)
    let z₂ : Fin 2 → RatFunc ℝ := vec2 (u 0 + u 1) i
    let z₃ : Fin 2 → RatFunc ℝ := vec2 0 i
    refine ⟨w₁, mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr ?_,
        mem_eval_circ_comp.mpr ⟨vec2 0 0, mem_eval_circunit.mpr rfl,
          mem_eval_junction.mpr ⟨rfl, rfl, by change (0 : RatFunc ℝ) = i + -i; ring⟩⟩⟩,
      mem_eval_circ_comp.mpr ⟨w₂, mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_comp.mpr ⟨z₁, mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_id.mpr ?_,
              mem_eval_cvsource.mpr ⟨rfl, by change u 1 - 0 = u 1; ring⟩⟩,
          mem_eval_circ_comp.mpr ⟨z₂,
            mem_eval_cvsource.mpr ⟨rfl, by change (u 0 + u 1) - u 1 = u 0; ring⟩,
          mem_eval_circ_comp.mpr ⟨z₃, (mem_eval_resistor 2).mpr ⟨rfl, ?_⟩,
            mem_eval_ampmeter.mpr ⟨rfl, hv0, rfl⟩⟩⟩⟩,
          mem_eval_circ_id.mpr ?_⟩,
        mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr ?_,
          mem_eval_circ_comp.mpr ⟨vec2 0 0,
            mem_eval_cojunction.mpr ⟨rfl, rfl, by change (0 : RatFunc ℝ) = i + -i; ring⟩,
            mem_eval_circcounit.mpr rfl⟩⟩⟩⟩
    · ext r; fin_cases r <;> rfl
    · ext r; fin_cases r; rfl
    · change (0 : RatFunc ℝ) - (u 0 + u 1) = RatFunc.C ((2 : NNReal) : ℝ) * i
      rw [h2]; dsimp only [i]; field_simp [h2ne]; ring
    · ext r; fin_cases r <;> rfl
    · ext r; fin_cases r; rfl

/-- Unconditional non-degenerate witness for **Theorem `thm:superposition`** (`superposition_eq`)
with `m = 2` sources and a concrete nonzero point `u = (4, 6) ↦ v = -5`. -/
theorem witness_superposition_eq :
    SemEq (superpositionCirc twoSourceLoop) twoSourceLoop ∧
      (vec2 (RatFunc.C 4) (RatFunc.C 6), vec1 (RatFunc.C (-5))) ∈ twoSourceLoop.eval := by
  have hfun : ∀ i : Fin 2, (singleSourceCirc twoSourceLoop i).eval.IsFunction := by
    intro i x
    fin_cases i
    · refine ⟨vec1 (-x 0 / RatFunc.C 2), ?_, ?_⟩
      · dsimp only
        rw [mem_eval_singleSourceCirc, mem_eval_twoSourceLoop]
        simp
      · intro y hy
        dsimp only at hy
        rw [mem_eval_singleSourceCirc, mem_eval_twoSourceLoop] at hy
        ext r; fin_cases r
        simpa using hy
    · refine ⟨vec1 (-x 0 / RatFunc.C 2), ?_, ?_⟩
      · dsimp only
        rw [mem_eval_singleSourceCirc, mem_eval_twoSourceLoop]
        simp
      · intro y hy
        dsimp only at hy
        rw [mem_eval_singleSourceCirc, mem_eval_twoSourceLoop] at hy
        ext r; fin_cases r
        simpa using hy
  refine ⟨superposition_eq (by decide : 0 < 2) twoSourceLoop isSourceFree_twoSourceLoop hfun, ?_⟩
  rw [mem_eval_twoSourceLoop]
  have h2ne : RatFunc.C (2 : ℝ) ≠ 0 := ratFunc_C_two_ne_zero
  change RatFunc.C (-5) = -(RatFunc.C 4 + RatFunc.C 6) / RatFunc.C 2
  rw [eq_div_iff h2ne, ← map_mul, ← map_add, ← map_neg]; norm_num

/-- Unconditional non-degenerate witness for `superposition_with_independent_sources` (`m = 1`,
`k = 1`, `n = 1`) fixing the second source of `twoSourceLoop` to an independent `10 V` battery. -/
theorem witness_superposition_with_independent_sources :
    ∃ (C Czero : EECirc (List.replicate 1 .info) (List.replicate 1 .info)),
      (∀ u v : Fin 1 → RatFunc ℝ,
        (u, v) ∈ C.eval ↔ v 0 = -(u 0 + RatFunc.C 10) / RatFunc.C 2) ∧
      (∀ u v : Fin 1 → RatFunc ℝ,
        (u, v) ∈ Czero.eval ↔ v 0 = -u 0 / RatFunc.C 2) ∧
      (∀ u v : Fin (semObj (List.replicate 1 .info)) → RatFunc ℝ, (u, v) ∈ C.eval ↔
        ∃ (v₀ : Fin (semObj (List.replicate 1 .info)) → RatFunc ℝ)
          (vs : Fin 1 → Fin (semObj (List.replicate 1 .info)) → RatFunc ℝ),
          (0, v₀) ∈ C.eval ∧
          (∀ i : Fin 1,
            (vec1 (vecCast (semObj_replicate_info 1) u i), vs i) ∈
              (singleSourceCirc Czero i).eval) ∧
          v = v₀ + ∑ i : Fin 1, vs i) := by
  let C : EECirc (List.replicate 1 .info) (List.replicate 1 .info) :=
    .comp (.tensor (.id [.info]) (.ofGAA (GAA.const (RatFunc.C 10)))) twoSourceLoop
  let Czero : EECirc (List.replicate 1 .info) (List.replicate 1 .info) :=
    .comp (.tensor (.id [.info]) (.ofGAA .wunit)) twoSourceLoop
  have hC : ∀ u v, (u, v) ∈ C.eval ↔
      (vecCast (semObj_replicate_info (1 + 1)).symm
        (vecAppend (vecCast (semObj_replicate_info 1) u) (vec1 (RatFunc.C 10))), v) ∈
        twoSourceLoop.eval := by
    intro u v
    dsimp only [C]
    rw [mem_eval_circ_comp]
    constructor
    · rintro ⟨w, hw1, hw2⟩
      have ⟨hid', hc'⟩ := mem_eval_circ_tensor.mp hw1
      have hid := mem_eval_circ_id.mp hid'
      have hc := mem_eval_const.mp ((mem_eval_ofGAA _).mp hc')
      have hw : w = vecCast (semObj_replicate_info (1 + 1)).symm
          (vecAppend (vecCast (semObj_replicate_info 1) u) (vec1 (RatFunc.C 10))) := by
        ext r; fin_cases r
        · exact (congrFun hid 0).symm
        · exact hc
      rwa [← hw]
    · intro h
      refine ⟨vecCast (semObj_replicate_info (1 + 1)).symm
          (vecAppend (vecCast (semObj_replicate_info 1) u) (vec1 (RatFunc.C 10))),
        mem_eval_circ_tensor.mpr
          ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl),
            (mem_eval_ofGAA _).mpr (mem_eval_const.mpr rfl)⟩,
        h⟩
  have hCzero : ∀ u v, (u, v) ∈ Czero.eval ↔
      (vecCast (semObj_replicate_info (1 + 1)).symm
        (vecAppend (vecCast (semObj_replicate_info 1) u) (0 : Fin 1 → RatFunc ℝ)), v) ∈
        twoSourceLoop.eval := by
    intro u v
    dsimp only [Czero]
    rw [mem_eval_circ_comp]
    constructor
    · rintro ⟨w, hw1, hw2⟩
      have ⟨hid', hc'⟩ := mem_eval_circ_tensor.mp hw1
      have hid := mem_eval_circ_id.mp hid'
      have hc := mem_eval_wunit.mp ((mem_eval_ofGAA _).mp hc')
      have hw : w = vecCast (semObj_replicate_info (1 + 1)).symm
          (vecAppend (vecCast (semObj_replicate_info 1) u) (0 : Fin 1 → RatFunc ℝ)) := by
        ext r; fin_cases r
        · exact (congrFun hid 0).symm
        · exact hc
      rwa [← hw]
    · intro h
      refine ⟨vecCast (semObj_replicate_info (1 + 1)).symm
          (vecAppend (vecCast (semObj_replicate_info 1) u) (0 : Fin 1 → RatFunc ℝ)),
        mem_eval_circ_tensor.mpr
          ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl),
            (mem_eval_ofGAA _).mpr (mem_eval_wunit.mpr rfl)⟩,
        h⟩
  have hC_eval : ∀ u v : Fin 1 → RatFunc ℝ,
      (u, v) ∈ C.eval ↔ v 0 = -(u 0 + RatFunc.C 10) / RatFunc.C 2 := fun u v ↦ by
    rw [hC u v, mem_eval_twoSourceLoop]; rfl
  have hCz_eval : ∀ u v : Fin 1 → RatFunc ℝ,
      (u, v) ∈ Czero.eval ↔ v 0 = -u 0 / RatFunc.C 2 := fun u v ↦ by
    rw [hCzero u v, mem_eval_twoSourceLoop]
    change v 0 = -(u 0 + 0) / RatFunc.C 2 ↔ _
    rw [add_zero]
  have hsup := (superposition_with_independent_sources (m := 1) (k := 1) (n := 1)
    twoSourceLoop isSourceFree_twoSourceLoop (vec1 (RatFunc.C 10)) C Czero hC hCzero).2
  have huniq0 : ∃! v₀, (0, v₀) ∈ C.eval := by
    refine ⟨vec1 (-RatFunc.C 10 / RatFunc.C 2), (hC_eval _ _).mpr (by simp), fun y hy ↦ ?_⟩
    have hy' := (hC_eval _ _).mp hy
    ext r; fin_cases r; simpa using hy'
  have hfun0 : ∀ i : Fin 1, (singleSourceCirc Czero i).eval.IsFunction := by
    intro i x; fin_cases i
    refine ⟨vec1 (-x 0 / RatFunc.C 2), ?_, fun y hy ↦ ?_⟩
    · dsimp only
      rw [mem_eval_singleSourceCirc, hCz_eval]; simp
    · dsimp only at hy
      rw [mem_eval_singleSourceCirc, hCz_eval] at hy
      ext r; fin_cases r; simpa using hy
  exact ⟨C, Czero, hC_eval, hCz_eval, hsup huniq0 hfun0⟩

/-! ### 3. Expressivity Theorem (`thm:expressivity`) -/

/-- A non-degenerate affine relation on `[.info, .elec] → [.elec]` representing an active
controlled resistor with voltage gain `3`, resistance `2`, and offset `5`:
`i₁ = i₂` and `φ₂ - φ₁ = 3·x + 2·i₁ + 5`. -/
noncomputable def affineControlledResistorRel :
    AffRel (RatFunc ℝ) (semObj [.info, .elec]) (semObj [.elec]) where
  carrier := {q | q.1 2 = q.2 1 ∧
    q.2 0 - q.1 1 = RatFunc.C 3 * q.1 0 + RatFunc.C 2 * q.1 2 + RatFunc.C 5}
  smul_vsub_vadd_mem' := by
    rintro c ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨u₃, v₃⟩ ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_⟩
    · change c * (u₁ 2 - u₂ 2) + u₃ 2 = c * (v₁ 1 - v₂ 1) + v₃ 1
      rw [h1, h3, h5]
    · change (c * (v₁ 0 - v₂ 0) + v₃ 0) - (c * (u₁ 1 - u₂ 1) + u₃ 1) =
        RatFunc.C 3 * (c * (u₁ 0 - u₂ 0) + u₃ 0) + RatFunc.C 2 * (c * (u₁ 2 - u₂ 2) + u₃ 2) +
          RatFunc.C 5
      linear_combination c * h2 - c * h4 + h6

/-- Unconditional non-degenerate witness for **Theorem `thm:expressivity`**
(`expressivity_theorem`): `affineControlledResistorRel` satisfies both invariants and is therefore
realized by an `EECirc.IsTextbookCircuit`. -/
theorem witness_expressivity_theorem :
    ∃ C : EECirc [.info, .elec] [.elec],
      C.IsTextbookCircuit ∧ C.eval = affineControlledResistorRel := by
  have hpot : RespectsRelativePotentials affineControlledResistorRel := by
    intro δ u v ⟨hi, hv⟩
    dsimp only at hi hv
    change (shiftVolt δ u 2 = shiftVolt δ v 1) ∧
      shiftVolt δ v 0 - shiftVolt δ u 1 =
        RatFunc.C 3 * shiftVolt δ u 0 + RatFunc.C 2 * shiftVolt δ u 2 + RatFunc.C 5
    rw [shiftVolt_info_elec, shiftVolt_elec]
    refine ⟨hi, ?_⟩
    change (v 0 + δ) - (u 1 + δ) = RatFunc.C 3 * u 0 + RatFunc.C 2 * u 2 + RatFunc.C 5
    linear_combination hv
  have hcur : RespectsConservationCurrents affineControlledResistorRel := by
    intro u v ⟨hi, _⟩
    change u 2 = v 1 at hi
    rw [sumCurrents_info_elec, sumCurrents_elec]
    exact hi
  exact expressivity_theorem affineControlledResistorRel hpot hcur

/-! ### 4. Passive Thévenin (`thm:passive-thevenin`) and Full Thévenin (`thm:theveninFull`) -/

private theorem semEq_par_explicit (C₁ C₂ : EECirc [.elec] [.elec]) :
    SemEq (.comp .junction (.comp (.tensor C₁ C₂) .cojunction)) (.par C₁ C₂) := by
  ext ⟨u, v⟩
  rw [mem_eval_par, mem_eval_circ_comp]
  constructor
  · rintro ⟨w₁, hw₁, hrest⟩
    rw [mem_eval_circ_comp] at hrest
    rcases hrest with ⟨w₂, hw₂, hw₃⟩
    change Fin 4 → RatFunc ℝ at w₁ w₂
    have ⟨hj0, hj2, hji⟩ := mem_eval_junction.mp hw₁
    have ⟨hC₁, hC₂⟩ := mem_eval_circ_tensor.mp hw₂
    have ⟨hc0, hc2, hci⟩ := mem_eval_cojunction.mp hw₃
    refine ⟨w₁ 1, w₁ 3, w₂ 1, w₂ 3, hji, hci, ?_, ?_⟩
    · have hl : vecLeft (vecCast (semObj_append [.elec] [.elec]) w₁) = vec2 (u 0) (w₁ 1) := by
        ext r; fin_cases r <;> simp [vecLeft_apply, hj0]
      have hr : vecLeft (vecCast (semObj_append [.elec] [.elec]) w₂) = vec2 (v 0) (w₂ 1) := by
        ext r; fin_cases r <;> simp [vecLeft_apply, hc0]
      rwa [hl, hr] at hC₁
    · have hl : vecRight (vecCast (semObj_append [.elec] [.elec]) w₁) = vec2 (u 0) (w₁ 3) := by
        ext r; fin_cases r <;> simp [vecRight_apply, hj2]
      have hr : vecRight (vecCast (semObj_append [.elec] [.elec]) w₂) = vec2 (v 0) (w₂ 3) := by
        ext r; fin_cases r <;> simp [vecRight_apply, hc2]
      rwa [hl, hr] at hC₂
  · rintro ⟨i₁, i₂, j₁, j₂, hu, hv, hC₁, hC₂⟩
    refine ⟨vecAppend (vec2 (u 0) i₁) (vec2 (u 0) i₂),
      mem_eval_junction.mpr ⟨rfl, rfl, hu⟩,
      mem_eval_circ_comp.mpr ⟨vecAppend (vec2 (v 0) j₁) (vec2 (v 0) j₂),
        mem_eval_circ_tensor.mpr ⟨by simpa [vecLeft_apply, vecCast_apply] using hC₁,
          by simpa [vecRight_apply, vecCast_apply] using hC₂⟩,
        mem_eval_cojunction.mpr ⟨rfl, rfl, hv⟩⟩⟩

/-- A 3-resistor series-parallel one-port network `2 Ω + (3 Ω ∥ 6 Ω) = 4 Ω`. -/
def seriesParallelResistors : EECirc [.elec] [.elec] :=
  .comp (.resistor 2) (.comp .junction (.comp (.tensor (.resistor 3) (.resistor 6)) .cojunction))

/-- Unconditional non-degenerate witness for **Lemma `thm:passive-thevenin`** (`passive_thevenin`):
`seriesParallelResistors` is `IsResistorOnly` and simplifies to `EECirc.resistor 4`. -/
theorem witness_passive_thevenin :
    seriesParallelResistors.IsResistorOnly ∧ SemEq seriesParallelResistors (.resistor 4) := by
  have hro : seriesParallelResistors.IsResistorOnly :=
    .comp (.resistor 2) (.comp .junction (.comp (.tensor (.resistor 3) (.resistor 6)) .cojunction))
  have hpar : SemEq (.par (.resistor 3) (.resistor 6)) (.resistor 2) := by
    have h2 : (RatFunc.C ((2 : NNReal) : ℝ)) = RatFunc.C 2 := rfl
    have h3 : (RatFunc.C ((3 : NNReal) : ℝ)) = RatFunc.C 3 := rfl
    have h6 : (RatFunc.C ((6 : NNReal) : ℝ)) = RatFunc.C 6 := rfl
    have h3ne : RatFunc.C (3 : ℝ) ≠ 0 := ratFunc_C_three_ne_zero
    have h23 : (RatFunc.C (2 : ℝ) * RatFunc.C 3 = RatFunc.C 6) := by
      rw [← map_mul]; norm_num
    have h21 : (RatFunc.C (2 : ℝ) + 1 = RatFunc.C 3) := by
      rw [← map_one RatFunc.C, ← map_add]; norm_num
    ext ⟨u, v⟩
    rw [mem_eval_par, mem_eval_resistor]
    constructor
    · rintro ⟨i₁, i₂, j₁, j₂, hu, hv, hr1, hr2⟩
      have ⟨h1i, h1v⟩ := (mem_eval_resistor 3).mp hr1
      have ⟨h2i, h2v⟩ := (mem_eval_resistor 6).mp hr2
      simp only [vec2_zero, vec2_one, h3, h6] at h1i h1v h2i h2v
      refine ⟨by linear_combination hu - hv + h1i + h2i, ?_⟩
      rw [h2]
      have hmul : RatFunc.C 3 * ((v 0 - u 0) - RatFunc.C 2 * u 1) = 0 := by
        linear_combination RatFunc.C 2 * h1v + h2v - RatFunc.C 6 * hu
          - (v 0 - u 0) * h21 - (u 1 - i₁) * h23
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h3ne)
    · rintro ⟨hi, hv⟩
      rw [h2] at hv
      let i₁ : RatFunc ℝ := RatFunc.C 2 * u 1 / RatFunc.C 3
      let i₂ : RatFunc ℝ := u 1 / RatFunc.C 3
      refine ⟨i₁, i₂, i₁, i₂, ?_, ?_, (mem_eval_resistor 3).mpr ⟨rfl, ?_⟩,
        (mem_eval_resistor 6).mpr ⟨rfl, ?_⟩⟩
      · dsimp only [i₁, i₂]; field_simp [h3ne]; linear_combination -u 1 * h21
      · rw [← hi]; dsimp only [i₁, i₂]; field_simp [h3ne]; linear_combination -u 1 * h21
      · simp only [vec2_zero, vec2_one, h3, i₁]; field_simp [h3ne]; linear_combination hv
      · simp only [vec2_zero, vec2_one, h6, i₂]; field_simp [h3ne]
        linear_combination RatFunc.C 3 * hv + u 1 * h23
  have h1 : SemEq (.comp .junction (.comp (.tensor (.resistor 3) (.resistor 6)) .cojunction))
      (.resistor 2) :=
    semEq_trans (semEq_par_explicit (.resistor 3) (.resistor 6)) hpar
  have h2 : SemEq seriesParallelResistors (.comp (.resistor 2) (.resistor 2)) :=
    semEq_comp_congr (semEq_refl _) h1
  have h3 : SemEq (.comp (.resistor 2) (.resistor 2)) (.resistor 4) := by
    have := resistors_series 2 2
    norm_num at this
    exact this
  exact ⟨hro, semEq_trans h2 h3⟩

/-- Unconditional non-degenerate witness for branch (i) of **Theorem `thm:theveninFull`**
(`thevenin_theorem`): a `3 A` current source in parallel with a `4 Ω` resistor is `IsResistorSource`
and equivalent to `.comp (.vsource (-12)) (.resistor 4)`. -/
theorem witness_thevenin_vsource_resistor :
    let C : EECirc [.elec] [.elec] :=
      .comp .junction (.comp (.tensor (.csource 3) (.resistor 4)) .cojunction)
    C.IsResistorSource ∧ SemEq C (.comp (.vsource (-12)) (.resistor 4)) := by
  refine ⟨.comp .junction (.comp (.tensor (.csource 3) (.resistor 4)) .cojunction), ?_⟩
  have h := csource_par_resistor 3 4
  norm_num at h
  exact semEq_trans (semEq_par_explicit (.csource 3) (.resistor 4)) h

/-- Unconditional non-degenerate witness for branch (ii) of **Theorem `thm:theveninFull`**
(`thevenin_theorem`): a `5 Ω` resistor in series with a `2 A` current source is `IsResistorSource`
and equivalent to `.csource 2`. -/
theorem witness_thevenin_csource :
    let C : EECirc [.elec] [.elec] := .comp (.resistor 5) (.csource 2)
    C.IsResistorSource ∧ SemEq C (.csource 2) := by
  refine ⟨.comp (.resistor 5) (.csource 2), ?_⟩
  ext ⟨u, v⟩
  rw [mem_eval_circ_comp, mem_eval_csource]
  constructor
  · rintro ⟨w, hr, hc⟩
    have ⟨hri, _⟩ := (mem_eval_resistor 5).mp hr
    have ⟨hci, hc2⟩ := (mem_eval_csource 2).mp hc
    exact ⟨hri.trans hci, hri.trans hc2⟩
  · rintro ⟨hi, hu2⟩
    refine ⟨vec2 (u 0 + RatFunc.C ((5 : NNReal) : ℝ) * u 1) (u 1),
      (mem_eval_resistor 5).mpr ⟨rfl, by simp⟩,
      (mem_eval_csource 2).mpr ⟨hi, hu2⟩⟩

/-- Unconditional non-degenerate witness for branch (iii) of **Theorem `thm:theveninFull`**
(`thevenin_theorem`): two unequal voltage sources `1 V` and `2 V` in parallel form an
`IsResistorSource` circuit denoting `⊥`. -/
theorem witness_thevenin_empty :
    let C : EECirc [.elec] [.elec] :=
      .comp .junction (.comp (.tensor (.vsource 1) (.vsource 2)) .cojunction)
    C.IsResistorSource ∧ C.eval = ⊥ :=
  ⟨.comp .junction (.comp (.tensor (.vsource 1) (.vsource 2)) .cojunction),
    (semEq_par_explicit (.vsource 1) (.vsource 2)).trans
      (vsources_parallel_ne (by norm_num : (1 : ℝ) ≠ 2))⟩

/-! ### 5. Sharpness Counterexamples for `n = 0` (`thm:im`) and `m = 0` (`thm:superposition`) -/

/-- Counterexample showing that the equality clause of **Theorem `thm:im`** (`main.tex:749-750`)
requires `0 < n`: for `m = 1, n = 0`, the textbook circuit
`C = bcounitCirc ; oneCirc ; wcounitCirc` vacuously satisfies the single-meter function hypothesis
for all `j : Fin 0`, yet `C.eval = ⊥` while `(independentMeasurementsCirc C).eval = ⊤`, so
`¬ SemEq C (independentMeasurementsCirc C)`. -/
theorem independent_measurement_eq_zero_counterexample :
    ∃ C : EECirc (List.replicate 1 .info) (List.replicate 0 .info),
      C.IsTextbookCircuit ∧
      (∀ j : Fin 0, (singleMeasurementCirc C j).eval.IsFunction) ∧
      ¬ SemEq C (independentMeasurementsCirc C) := by
  let C : EECirc (List.replicate 1 .info) (List.replicate 0 .info) :=
    .comp bcounitCirc (.comp oneCirc wcounitCirc)
  refine ⟨C, .comp isTextbookCircuit_bcounitCirc
      (.comp isTextbookCircuit_oneCirc isTextbookCircuit_wcounitCirc),
    fun j ↦ j.elim0, fun hEq ↦ ?_⟩
  have hmem : ((0 : Fin 1 → RatFunc ℝ), Fin.elim0) ∈ (independentMeasurementsCirc C).eval := by
    rw [mem_eval_independentMeasurementsCirc]
    intro j
    exact j.elim0
  have hC : ((0 : Fin 1 → RatFunc ℝ), Fin.elim0) ∈ C.eval := hEq ▸ hmem
  dsimp only [C] at hC
  rw [mem_eval_circ_comp] at hC
  rcases hC with ⟨_, _, h10⟩
  rw [mem_eval_circ_comp] at h10
  rcases h10 with ⟨w, hone, hzero⟩
  have h1 : w 0 = 1 := mem_eval_oneCirc.mp hone
  have h0 : w 0 = 0 := mem_eval_wcounitCirc.mp hzero
  exact one_ne_zero (h1.symm.trans h0)

/-- Counterexample showing that the equality clause of **Theorem `thm:superposition`**
(`main.tex:824-826`) requires `0 < m`: for `m = 0, n = 1`, the source-free circuit
`C = .ofGAA .bunit` vacuously satisfies the single-source function hypothesis for all `i : Fin 0`,
yet `(Fin.elim0, vec1 1) ∈ C.eval` while `(superpositionCirc C).eval` only contains
`(Fin.elim0, 0)`, so `¬ SemEq (superpositionCirc C) C`. -/
theorem superposition_eq_zero_counterexample :
    ∃ C : EECirc (List.replicate 0 .info) (List.replicate 1 .info),
      C.IsSourceFree ∧
      (∀ i : Fin 0, (singleSourceCirc C i).eval.IsFunction) ∧
      ¬ SemEq (superpositionCirc C) C := by
  let C : EECirc (List.replicate 0 .info) (List.replicate 1 .info) := .ofGAA .bunit
  refine ⟨C, .ofGAA .bunit, fun i ↦ i.elim0, fun hEq ↦ ?_⟩
  have hmem : (Fin.elim0, vec1 (1 : RatFunc ℝ)) ∈ C.eval := by
    dsimp only [C]
    rw [mem_eval_ofGAA, mem_eval_bunit]
    trivial
  have hsup : (Fin.elim0, vec1 (1 : RatFunc ℝ)) ∈ (superpositionCirc C).eval := hEq.symm ▸ hmem
  rw [mem_eval_superpositionCirc] at hsup
  rcases hsup with ⟨_, _, hv⟩
  have h0 : (1 : RatFunc ℝ) = 0 := by
    simpa [vecCast_apply] using congrFun hv 0
  exact one_ne_zero h0

end HeadlineWitnesses

end

end Papers.arxiv_2106_07763

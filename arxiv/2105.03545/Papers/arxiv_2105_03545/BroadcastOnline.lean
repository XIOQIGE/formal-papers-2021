module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales Ponce, "The Pony Express Communication Problem", arXiv:2105.03545,
   https://arxiv.org/abs/2105.03545. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03545.Broadcast

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.1 (cont.): Two-Robot Competitive Ratio and Refutation of Theorem 4.4

This module formalizes Lemma 4.3 (`thm:andtwo`, `main.tex:807`), the literal-pseudocode
discrepancy witness at `main.tex:792`, and the Case-2 refutation of Theorem 4.4 (`thm:br_online`,
`main.tex:1001`) via an explicit 3-robot counterexample.

## Main definitions

- `brCounterexample`: explicit 3-robot instance refuting `thm:br_online` (`3001 / 2000` vs
  `21407 / 26000`, ratio `39013 / 21407 > 9 / 5`).

## Main results

- `thm_andtwo`: repaired Algorithm 4 achieves competitive ratio at most `9 / 5` for all `n = 2`.
- `thm_andtwo_literal_discrepancy`: 2-robot witness showing literal `main.tex:792` fails
  `CR ≤ 9 / 5`.
- `brCounterexample_spec`, `thm_br_online_refuted`: refutation of Theorem 4.4 (`thm:br_online`)
  for general `n ≥ 3`.
-/

public section

namespace Papers.arxiv_2105_03545

/-! ### Exact Evaluation of `brSideReverseTime` and `ponyTime` for `m = 1, 2` -/

private theorem brSide_one_spec {m : ℕ} (r : Fin m → Robot) (hm : m = 1)
    (hpos : ∀ k, 0 ≤ (r k).pos) :
    ponyTime r (by omega) = ((r ⟨0, by omega⟩).pos + 1) / (r ⟨0, by omega⟩).speed ∧
    brSideReverseTime r (by omega) = ((r ⟨0, by omega⟩).pos + 3) / (r ⟨0, by omega⟩).speed := by
  have hm' : 0 < m := by omega
  obtain ⟨rest, hch⟩ := ponyChain_head r hm'
  have hval := ponyChain_valid r hm' hpos
  rw [hch] at hval
  have hnil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons seg' _ =>
      have hvlt := hval.2.2.2.2.2.1
      have heq : firstRobot r hm' = seg'.rob := Fin.ext (by omega)
      rw [heq] at hvlt; exact False.elim (lt_irrefl _ hvlt)
  subst hnil
  have hfirst : firstRobot r hm' = ⟨0, hm'⟩ := Fin.ext (by omega)
  have hfzt : firstZeroTime r hm' = (r ⟨0, hm'⟩).pos / (r ⟨0, hm'⟩).speed := by
    rw [← firstRobot_arrival r hm', hfirst]
  have hv := (r ⟨0, hm'⟩).speed_pos
  have hpt : ponyTime r hm' = ((r ⟨0, hm'⟩).pos + 1) / (r ⟨0, hm'⟩).speed := by
    rw [ponyTime_eq_evalDeliverTime, hch, evalDeliverTime_singleton, hfirst, hfzt]
    field_simp [hv.ne']; ring
  have hrev : brSideReverseTime r hm' = ((r ⟨0, hm'⟩).pos + 3) / (r ⟨0, hm'⟩).speed := by
    have hinf : brSideReverseTime r hm' = brSideRobotRevTime r hm' ⟨0, hm'⟩ := by
      apply le_antisymm (brSideReverseTime_le r hm' ⟨0, hm'⟩)
      apply le_brSideReverseTime r hm'
      intro k; have : k = ⟨0, hm'⟩ := Fin.ext (by omega); rw [this]
    rw [hinf]
    have hI : segInterval r (ponyChain r hm') ⟨0, hm'⟩ =
        some (firstZeroTime r hm', firstZeroTime r hm' + (1 - 0) / (r ⟨0, hm'⟩).speed) := by
      rw [hch, segInterval_singleton, hfirst]; simp
    rw [brSideRobotRevTime_of_some r hm' ⟨0, hm'⟩ hI, hfzt]
    field_simp [hv.ne']; ring
  exact ⟨hpt, hrev⟩

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private theorem fin2_ne_cases {a b c : Fin 2} (hab : a ≠ b) : c = a ∨ c = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem fin2_pair_eq {a b c d : Fin 2} (hab : a ≠ b) (hcd : c ≠ d) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private theorem fin2_symm_min_max (f g : Fin 2 → ℝ) {u v : Fin 2} (huv : u ≠ v) :
    min (max (f 0) (f 1)) (min (g 0) (g 1)) = min (max (f u) (f v)) (min (g u) (g v)) := by
  rcases fin2_pair_eq (show (0 : Fin 2) ≠ 1 by decide) huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [max_comm, min_comm (g 0) (g 1)]

private theorem brSide_two_spec {m : ℕ} (r : Fin m → Robot) (hm : m = 2)
    (hi : OnUnitInterval r) :
    let hm' : 0 < m := by omega
    let i := firstRobot r hm'
    let j : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    i ≠ j ∧
    (r i).pos / (r i).speed ≤ (r j).pos / (r j).speed ∧
    (((r j).speed ≤ (r i).speed ∧
      ponyTime r hm' = ((r i).pos + 1) / (r i).speed ∧
      brSideReverseTime r hm' =
        min (((r i).pos + 3) / (r i).speed) (((r j).pos + 1) / (r j).speed)) ∨
     ((r i).speed < (r j).speed ∧
      let tm := ((r i).pos + (r j).pos) / ((r i).speed + (r j).speed)
      let x := ((r i).speed * (r j).pos - (r j).speed * (r i).pos) /
        ((r i).speed + (r j).speed)
      ponyTime r hm' = tm + (1 - x) / (r j).speed ∧
      brSideReverseTime r hm' =
        min (2 * tm + (1 - (r i).pos) / (r i).speed)
            (2 * tm + (3 - (r j).pos) / (r j).speed))) := by
  have hm' : 0 < m := by omega
  set i := firstRobot r hm'
  set j : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro heq
    have hv := congrArg Fin.val heq
    have hiLt := i.isLt
    by_cases h0 : i.val = 0 <;> simp [j, h0] at hv
  have hother : ∀ k : Fin m, k = i ∨ k = j := by
    intro k
    have hiLt := i.isLt
    have hkLt := k.isLt
    by_cases h0 : i.val = 0
    · have hj1 : j.val = 1 := by simp [j, h0]
      by_cases hk : k.val = 0
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
    · have hi1 : i.val = 1 := by omega
      have hj0 : j.val = 0 := by simp [j, h0]
      by_cases hk : k.val = 1
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
  have hfzt : firstZeroTime r hm' = (r i).pos / (r i).speed := (firstRobot_arrival r hm').symm
  have harr_le : (r i).pos / (r i).speed ≤ (r j).pos / (r j).speed := by
    rw [← hfzt]; exact firstZeroTime_le r hm' j
  have hinf_ij : brSideReverseTime r hm' =
      min (brSideRobotRevTime r hm' i) (brSideRobotRevTime r hm' j) := by
    apply le_antisymm
    · exact le_min (brSideReverseTime_le r hm' i) (brSideReverseTime_le r hm' j)
    · apply le_brSideReverseTime r hm'
      intro k
      rcases hother k with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  obtain ⟨rest, hch⟩ := ponyChain_head r hm'
  have hval := ponyChain_valid r hm' hi.nonneg
  rw [hch] at hval
  have hvi := (r i).speed_pos
  have hvj := (r j).speed_pos
  refine ⟨hij, harr_le, ?_⟩
  by_cases hsp : (r j).speed ≤ (r i).speed
  · left
    have hnil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons seg' _ =>
        have hvlt : (r i).speed < (r seg'.rob).speed := hval.2.2.2.2.2.1
        rcases hother seg'.rob with heq | heq
        · rw [heq] at hvlt; exact False.elim (lt_irrefl _ hvlt)
        · rw [heq] at hvlt; linarith
    subst hnil
    have hpt : ponyTime r hm' = ((r i).pos + 1) / (r i).speed := by
      rw [ponyTime_eq_evalDeliverTime, hch, evalDeliverTime_singleton, hfzt]
      change (r i).pos / (r i).speed + (1 - 0) / (r i).speed = ((r i).pos + 1) / (r i).speed
      field_simp [hvi.ne']; ring
    have hri : brSideRobotRevTime r hm' i = ((r i).pos + 3) / (r i).speed := by
      have hI : segInterval r (ponyChain r hm') i =
          some (firstZeroTime r hm', firstZeroTime r hm' + (1 - 0) / (r i).speed) := by
        rw [hch, segInterval_singleton]; simp [i]
      rw [brSideRobotRevTime_of_some r hm' i hI, hfzt]
      field_simp [hvi.ne']; ring
    have hrj : brSideRobotRevTime r hm' j = ((r j).pos + 1) / (r j).speed := by
      have hI : segInterval r (ponyChain r hm') j = none := by
        rw [hch, segInterval_singleton]; simp [i, hij]
      exact brSideRobotRevTime_of_none r hm' j hI
    exact ⟨hsp, hpt, by rw [hinf_ij, hri, hrj]⟩
  · right
    have hvlt : (r i).speed < (r j).speed := not_le.mp hsp
    cases rest with
    | nil =>
      have hmax := hval.2.2.2 j
      linarith
    | cons seg' rest' =>
      have hseg'_lt : (r i).speed < (r seg'.rob).speed := hval.2.2.2.2.2.1
      have hseg'_rob : seg'.rob = j := by
        rcases hother seg'.rob with heq | heq
        · rw [heq] at hseg'_lt; exact False.elim (lt_irrefl _ hseg'_lt)
        · exact heq
      have hrest'_nil : rest' = [] := by
        cases rest' with
        | nil => rfl
        | cons seg'' _ =>
          have hvlt2 := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [hseg'_rob] at hvlt2
          rcases hother seg''.rob with heq | heq
          · rw [heq] at hvlt2; linarith
          · rw [heq] at hvlt2; exact False.elim (lt_irrefl _ hvlt2)
      subst hrest'_nil
      set tm := ((r i).pos + (r j).pos) / ((r i).speed + (r j).speed)
      set x := ((r i).speed * (r j).pos - (r j).speed * (r i).pos) /
        ((r i).speed + (r j).speed)
      have hsum : 0 < (r i).speed + (r j).speed := by linarith
      have hmeq : seg'.mStart = 0 + (r i).speed * (seg'.tStart - firstZeroTime r hm') :=
        hval.2.2.2.2.1
      have hpos' : (r j).pos - (r j).speed * seg'.tStart = seg'.mStart := by
        rw [← hseg'_rob]; exact hval.2.2.2.2.2.2.2.2.2.2.1
      have ht_eq : seg'.tStart = tm := by
        have h1 : (r i).speed * firstZeroTime r hm' = (r i).pos := by
          rw [hfzt]; field_simp [hvi.ne']
        have h2 : ((r i).speed + (r j).speed) * seg'.tStart = (r i).pos + (r j).pos := by linarith
        simp only [tm]; field_simp [hsum.ne']; linarith
      have hm_eq : seg'.mStart = x := by
        rw [hmeq, ht_eq, hfzt]
        simp only [tm, x]; field_simp [hsum.ne', hvi.ne']; ring
      have hx_lt1 : x < 1 := by
        have hpi0 := hi.nonneg i
        have hpj1 := hi.le_one j
        rw [div_lt_one hsum]; nlinarith
      have hnotx : ¬(1 ≤ x) := by linarith
      have hpt : ponyTime r hm' = tm + (1 - x) / (r j).speed := by
        rw [ponyTime_eq_evalDeliverTime, hch, evalDeliverTime_cons_cons, hm_eq]
        simp only [hnotx, ↓reduceIte, evalDeliverTime_singleton, hseg'_rob, ht_eq, hm_eq]
      have hri : brSideRobotRevTime r hm' i = 2 * tm + (1 - (r i).pos) / (r i).speed := by
        have hI : segInterval r (ponyChain r hm') i = some (firstZeroTime r hm', tm) := by
          rw [hch, segInterval_cons_cons, hm_eq]; simp [hnotx, i, ht_eq]
        rw [brSideRobotRevTime_of_some r hm' i hI, hfzt]
        field_simp [hvi.ne']; ring
      have hrj : brSideRobotRevTime r hm' j = 2 * tm + (3 - (r j).pos) / (r j).speed := by
        have hI : segInterval r (ponyChain r hm') j = some (tm, tm + (1 - x) / (r j).speed) := by
          rw [hch, segInterval_cons_cons, segInterval_singleton, hm_eq]
          simp [hnotx, i, hij, hseg'_rob, ht_eq]
        rw [brSideRobotRevTime_of_some r hm' j hI]
        have hxm : x = (r j).pos - (r j).speed * tm := by rw [← hm_eq, ← ht_eq, hpos']
        rw [hxm]; field_simp [hvj.ne']; ring
      exact ⟨hvlt, hpt, by rw [hinf_ij, hri, hrj]⟩

/-! ### Algebraic Certificates for Lemma 4.3 (`thm:andtwo`, `main.tex:807`) -/

/-- Core `9 / 5` polynomial certificate for Formula 1 in the collaboration case. -/
private theorem br_two_collab_f1 {a b m k T : ℝ}
    (ha0 : 0 ≤ a) (hm0 : 0 < m) (hm1 : m < 1) (hk : 0 < k) (hT : 0 < T)
    (hA : a + 2 * m + 1 ≤ k * T)
    (hBD : a + m + k * (1 - m) ≤ k * T)
    (hCD : b + 1 - 2 * m ≤ T) :
    min (b + 1) ((a + 3) / k) ≤ (9 / 5 : ℝ) * T := by
  by_contra hlt
  push Not at hlt
  have h1 : (9 / 5 : ℝ) * T < b + 1 := (lt_min_iff.mp hlt).1
  have h2 : (9 / 5 : ℝ) * T < (a + 3) / k := (lt_min_iff.mp hlt).2
  have h2' : (9 / 5 : ℝ) * (k * T) < a + 3 := by
    have := (lt_div_iff₀ hk).mp h2; nlinarith
  have h2T : 2 * T < 5 * m := by linarith
  have h2kT : 2 * (k * T) < 5 * (1 - m) := by linarith
  have hm3 : 3 * m < 1 := by linarith
  have hBD' : 2 * m * T ≤ (2 * (k * T)) * (T - (1 - m)) := by nlinarith
  by_cases hTle : T ≤ 1 - m
  · have : (2 * (k * T)) * (T - (1 - m)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    nlinarith
  · have hTgt : 0 < T - (1 - m) := by linarith
    have hstep1 : 2 * m * T < 5 * (1 - m) * (T - (1 - m)) := by nlinarith
    have hstep2 : 5 * (1 - m) ^ 2 < T * (5 - 7 * m) := by linarith
    have hpos57 : 0 < 5 - 7 * m := by linarith
    have hstep3 : 10 * (1 - m) ^ 2 < 5 * m * (5 - 7 * m) := by nlinarith
    have hid : 10 * (1 - m) ^ 2 - 5 * m * (5 - 7 * m) = 5 * (3 * m - 1) * (3 * m - 2) := by ring
    nlinarith

/-- Core `5 / 3 ≤ 9 / 5` certificate for Formula 2 in the disjoint independent case. -/
private theorem br_two_disjoint_f2 {a b k : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hk : 1 < k) :
    2 * (a + b) / (1 + k) + (1 - a) ≤ (5 / 3 : ℝ) * max (a + 1) ((b + 1) / k) := by
  have h1k : 0 < 1 + k := by linarith
  have hk0 : 0 < k := by linarith
  by_cases hk2 : 2 ≤ k
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    rw [show 2 * (a + b) / (1 + k) + (1 - a) =
        (2 * (a + b) + (1 - a) * (1 + k)) / (1 + k) by field_simp [h1k.ne']]
    rw [div_le_iff₀ h1k]
    nlinarith
  · have hk_lt2 : k < 2 := not_le.mp hk2
    by_cases hcmp : b + 1 ≤ k * (a + 1)
    · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      rw [show 2 * (a + b) / (1 + k) + (1 - a) =
          (2 * (a + b) + (1 - a) * (1 + k)) / (1 + k) by field_simp [h1k.ne']]
      rw [div_le_iff₀ h1k]
      nlinarith
    · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      have hgt : k * (a + 1) < b + 1 := not_le.mp hcmp
      rw [show 2 * (a + b) / (1 + k) + (1 - a) =
          (2 * (a + b) + (1 - a) * (1 + k)) / (1 + k) by field_simp [h1k.ne']]
      rw [mul_div_assoc', div_le_div_iff₀ h1k hk0]
      nlinarith

/-- Core `9 / 5` certificate for Formula 2 when the faster robot helps the slower one. -/
private theorem br_two_collab_f2_fast {a b m k T : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hk : 1 < k) (hkab : k * a ≤ b)
    (hA : b + 2 * m + 1 ≤ k * T) (hBD : b + m + k * (1 - m) ≤ k * T) :
    min (2 * (a + b) / (1 + k) + (1 - a)) (2 * (a + b) / (1 + k) + (3 - b) / k) ≤
      (9 / 5 : ℝ) * T := by
  have h1k : 0 < 1 + k := by linarith
  have hk0 : 0 < k := by linarith
  have hT_lb : (k + 1) * b + 3 * k - 1 ≤ (k + 1) * (k * T) := by nlinarith
  by_cases hk2 : 2 ≤ k
  · apply le_trans (min_le_right _ _)
    have hmul_b2 : k * (1 + k) * (2 * (a + b) / (1 + k) + (3 - b) / k) =
        2 * k * (a + b) + (1 + k) * (3 - b) := by field_simp [h1k.ne', hk0.ne']
    have hgoal : k * (1 + k) * (2 * (a + b) / (1 + k) + (3 - b) / k) ≤
        k * (1 + k) * ((9 / 5 : ℝ) * T) := by
      rw [hmul_b2]; nlinarith
    exact le_of_mul_le_mul_left hgoal (by positivity)
  · have hk_lt2 : k < 2 := not_le.mp hk2
    apply le_trans (min_le_left _ _)
    have hmul_b1 : k * (1 + k) * (2 * (a + b) / (1 + k) + (1 - a)) =
        2 * k * (a + b) + k * (1 + k) * (1 - a) := by field_simp [h1k.ne']
    have hgoal : k * (1 + k) * (2 * (a + b) / (1 + k) + (1 - a)) ≤
        k * (1 + k) * ((9 / 5 : ℝ) * T) := by
      rw [hmul_b1]
      have hquad : 0 ≤ -5 * k ^ 2 + 22 * k - 9 := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left hgoal (by positivity)

/-- Subcase `cNeg.lastRobot = v` of `br_two_formula1_collab`. -/
private theorem br_two_formula1_collab_v (r' : Fin 2 → Robot) (hi' : OnSymmInterval r')
    (s' : Schedule r') (T T₁ T₂ t0 tm m : ℝ) {u v : Fin 2}
    (hcPe : T₁ ≤ T) (hcNe : T₂ ≤ T)
    (ht0_nn : 0 ≤ t0) (ht0_tm : t0 ≤ tm) (htm_T1 : tm ≤ T₁)
    (hT_pos : 0 < T) (hv_init_pos : 0 < (r' v).pos)
    (hv_pos1 : s'.traj v T₁ = 1) (hv_neg1 : s'.traj v T₂ = -1) (hm_eq : s'.traj v tm = m)
    (hv_nz : ∀ t ∈ Set.Icc (0 : ℝ) T₁, s'.traj v t ≠ 0)
    (hT2_nn : 0 ≤ T₂)
    (hu_init : |(r' u).pos| ≤ (r' u).speed * t0)
    (hu_to_m : m ≤ (r' u).speed * (tm - t0))
    (hv_to_m : (r' v).pos - m ≤ (r' v).speed * tm)
    (hv_to_1 : 1 - m ≤ (r' v).speed * (T₁ - tm)) :
    min (max ((|(r' u).pos| + 1) / (r' u).speed) ((|(r' v).pos| + 1) / (r' v).speed))
        (min ((|(r' u).pos| + 3) / (r' u).speed) ((|(r' v).pos| + 3) / (r' v).speed)) ≤
      (9 / 5 : ℝ) * T := by
  have hvu := (r' u).speed_pos
  have hvv := (r' v).speed_pos
  have htm_T : tm ≤ T := le_trans htm_T1 hcPe
  have hT1_lt_T2 : T₁ < T₂ := by
    by_contra hle
    have h0mem : (0 : ℝ) ∈ Set.Icc (s'.traj v T₂) (s'.traj v 0) := by
      rw [hv_neg1, s'.init]; exact ⟨by norm_num, hv_init_pos.le⟩
    obtain ⟨tz, htz_mem, htz_eq⟩ := intermediate_value_Icc' hT2_nn
      (s'.continuous_traj v).continuousOn h0mem
    exact hv_nz tz ⟨htz_mem.1, le_trans htz_mem.2 (not_lt.mp hle)⟩ htz_eq
  have hv_1_to_m1 : 2 ≤ (r' v).speed * (T₂ - T₁) := by
    have h := s'.sub_le_mul' v hT1_lt_T2.le; rw [hv_pos1, hv_neg1] at h; linarith
  have hv_m_to_m1 : m + 1 ≤ (r' v).speed * (T₂ - tm) := by
    have h := s'.sub_le_mul' v (le_trans htm_T1 hT1_lt_T2.le); rw [hm_eq, hv_neg1] at h; linarith
  have htm_le_T_u : (r' u).speed * tm ≤ (r' u).speed * T :=
    mul_le_mul_of_nonneg_left htm_T hvu.le
  have hT2_le_T_v : (r' v).speed * T₂ ≤ (r' v).speed * T :=
    mul_le_mul_of_nonneg_left hcNe hvv.le
  by_cases hm1 : 1 ≤ m
  · have hSu : (|(r' u).pos| + 1) / (r' u).speed ≤ T := by
      rw [div_le_iff₀ hvu]; linarith [hu_init, hu_to_m, htm_le_T_u]
    have hSv : (|(r' v).pos| + 1) / (r' v).speed ≤ T := by
      rw [div_le_iff₀ hvv, abs_of_pos hv_init_pos]
      have hle1 : (r' v).pos ≤ 1 := hi'.le_one v
      have htm_nn_v : 0 ≤ (r' v).speed * tm := mul_nonneg hvv.le (le_trans ht0_nn ht0_tm)
      linarith [hv_m_to_m1, hT2_le_T_v, hle1, htm_nn_v]
    exact le_trans (min_le_left _ _) (max_le (by linarith) (by linarith))
  · have hm_lt1 : m < 1 := not_le.mp hm1
    have hSv : (|(r' v).pos| + 1) / (r' v).speed ≤ T := by
      rw [div_le_iff₀ hvv, abs_of_pos hv_init_pos]
      linarith [hv_to_m, hv_m_to_m1, hT2_le_T_v]
    by_cases hSu : (|(r' u).pos| + 1) / (r' u).speed ≤ (9 / 5 : ℝ) * T
    · exact le_trans (min_le_left _ _) (max_le hSu (by linarith))
    · apply le_trans (min_le_right _ _) (le_trans (min_le_right _ _) _)
      by_contra hDv
      have h1 : (9 / 5 : ℝ) * ((r' u).speed * T) < |(r' u).pos| + 1 := by
        have := (lt_div_iff₀ hvu).mp (not_le.mp hSu); linarith
      have h2 : (9 / 5 : ℝ) * ((r' v).speed * T) < (r' v).pos + 3 := by
        have := (lt_div_iff₀ hvv).mp (not_le.mp hDv)
        rw [abs_of_pos hv_init_pos] at this; linarith
      have htm_nn_v : 0 ≤ (r' v).speed * tm := mul_nonneg hvv.le (le_trans ht0_nn ht0_tm)
      have hlow1 : 3 - m ≤ (r' v).speed * T := by
        linarith [hv_to_1, hv_1_to_m1, hT2_le_T_v, htm_nn_v]
      have hlow2 : (r' v).pos + 3 - 2 * m ≤ (r' v).speed * T := by
        linarith [hv_to_m, hv_to_1, hv_1_to_m1, hT2_le_T_v]
      have hm_gt67 : 6 / 7 < m := by linarith
      have hku : |(r' u).pos| + m ≤ (r' u).speed * T := by
        linarith [hu_init, hu_to_m, htm_le_T_u]
      have hm_lt59 : m < 5 / 9 := by linarith [abs_nonneg (r' u).pos]
      linarith

/-- Collaboration case (`cPos.len = 1`) for Formula 1 on `Fin 2`. -/
private theorem br_two_formula1_collab (r' : Fin 2 → Robot) (hi' : OnSymmInterval r')
    (s' : Schedule r') (T : ℝ) (hs' : SolvesBroadcast s' T)
    (cPos : RelayChain s') (cNeg : RelayChain s'.reflect)
    (hcPp : s'.traj cPos.lastRobot cPos.endTime = 1) (hcPe : cPos.endTime ≤ T)
    (hcNp : s'.traj cNeg.lastRobot cNeg.endTime = -1) (hcNe : cNeg.endTime ≤ T)
    (hinjP : Function.Injective cPos.rob)
    (hnzP : ∀ k : Fin (cPos.len + 1), 0 < k.val →
      ∀ t ∈ Set.Icc (0 : ℝ) (cPos.tEnd k), s'.traj (cPos.rob k) t ≠ 0)
    (hinitP : ∀ k : Fin (cPos.len + 1), 0 < k.val → 0 < (r' (cPos.rob k)).pos)
    (hlen1 : cPos.len = 1) :
    min (max ((|(r' 0).pos| + 1) / (r' 0).speed) ((|(r' 1).pos| + 1) / (r' 1).speed))
        (min ((|(r' 0).pos| + 3) / (r' 0).speed) ((|(r' 1).pos| + 3) / (r' 1).speed)) ≤
      (9 / 5 : ℝ) * T := by
  have hT_pos : 0 < T := by
    have h1 := inv_maxSpeed_le_optBroadcast r' (by omega)
    have hopt : optBroadcast r' ≤ T := optBroadcast_le hs'
    have hpos : 0 < 1 / maxSpeed r' (by omega) := div_pos one_pos (maxSpeed_pos r' (by omega))
    linarith
  set T₁ := cPos.endTime
  set T₂ := cNeg.endTime
  let k1 : Fin (cPos.len + 1) := ⟨1, by omega⟩
  set u := cPos.rob 0
  set v := cPos.rob k1
  have huv : u ≠ v := fun h ↦ by
    have := hinjP h; simp only [Fin.ext_iff, Fin.val_zero, k1] at this; omega
  have hk1_last : k1 = Fin.last cPos.len := Fin.ext (by simp [k1, hlen1])
  have hv_last : cPos.lastRobot = v := by
    simp [RelayChain.lastRobot_eq_rob_last, v, hk1_last]
  have hv_end : cPos.tEnd k1 = T₁ := by
    simp [RelayChain.endTime_eq_tEnd_last, T₁, hk1_last]
  have hv_pos1 : s'.traj v T₁ = 1 := by rw [← hv_last]; exact hcPp
  have hv_nz : ∀ t ∈ Set.Icc (0 : ℝ) T₁, s'.traj v t ≠ 0 := by
    rw [← hv_end]; exact hnzP k1 Nat.zero_lt_one
  have hv_init_pos : 0 < (r' v).pos := hinitP k1 Nat.zero_lt_one
  set t0 := cPos.tStart 0
  set tm := cPos.tEnd 0
  set m := s'.traj u tm
  have ht0_nn : 0 ≤ t0 := cPos.start_nonneg
  have ht0_tm : t0 ≤ tm := cPos.leg_le 0
  have htm_link : cPos.tStart k1 = tm := (cPos.time_link ⟨0, by omega⟩).symm
  have htm_T1 : tm ≤ T₁ := by rw [← hv_end, ← htm_link]; exact cPos.leg_le k1
  have htm_T : tm ≤ T := le_trans htm_T1 hcPe
  have hm_eq : s'.traj v tm = m := by
    have hp := cPos.pos_link ⟨0, by omega⟩
    have hi1 : (⟨0, by omega⟩ : Fin cPos.len).castSucc = 0 := rfl
    have hi2 : (⟨0, by omega⟩ : Fin cPos.len).succ = k1 := rfl
    rw [hi1, hi2, htm_link] at hp; exact hp.symm
  have hm_pos : 0 < m := by
    by_contra hle
    have h0mem : (0 : ℝ) ∈ Set.Icc (s'.traj v tm) (s'.traj v 0) := by
      rw [hm_eq, s'.init]; exact ⟨not_lt.mp hle, hv_init_pos.le⟩
    obtain ⟨tz, htz_mem, htz_eq⟩ := intermediate_value_Icc' (le_trans ht0_nn ht0_tm)
      (s'.continuous_traj v).continuousOn h0mem
    exact hv_nz tz ⟨htz_mem.1, le_trans htz_mem.2 htm_T1⟩ htz_eq
  rw [fin2_symm_min_max (fun i ↦ (|(r' i).pos| + 1) / (r' i).speed)
    (fun i ↦ (|(r' i).pos| + 3) / (r' i).speed) huv]
  have hvu := (r' u).speed_pos
  have hvv := (r' v).speed_pos
  have hu_init : |(r' u).pos| ≤ (r' u).speed * t0 := by
    have h := s'.abs_sub_init_le u ht0_nn
    rw [cPos.start_at_zero, zero_sub, abs_neg] at h; exact h
  have hu_to_m : m ≤ (r' u).speed * (tm - t0) := by
    have h := s'.sub_le_mul u ht0_tm; rw [cPos.start_at_zero, sub_zero] at h; exact h
  have hv_to_m : (r' v).pos - m ≤ (r' v).speed * tm := by
    have h := s'.init_sub_le_traj v (le_trans ht0_nn ht0_tm); rw [hm_eq] at h; linarith
  have hv_to_1 : 1 - m ≤ (r' v).speed * (T₁ - tm) := by
    have h := s'.sub_le_mul v htm_T1; rw [hv_pos1, hm_eq] at h; exact h
  have hv_to_1T : 1 - m ≤ (r' v).speed * (T - tm) :=
    le_trans hv_to_1 (mul_le_mul_of_nonneg_left (by linarith) hvv.le)
  by_cases hcN_last_u : cNeg.lastRobot = u
  · have hu_neg1 : s'.traj u T₂ = -1 := by rw [← hcN_last_u]; exact hcNp
    have hu_bound : (1 ≤ m → |(r' u).pos| + 3 ≤ (r' u).speed * T) ∧
        (m < 1 → |(r' u).pos| + 2 * m + 1 ≤ (r' u).speed * T ∧
          |(r' u).pos| + 1 ≤ (r' u).speed * T) := by
      by_cases htm_T2 : tm ≤ T₂
      · have hu_to_neg1 : m + 1 ≤ (r' u).speed * (T₂ - tm) := by
          have h := s'.sub_le_mul' u htm_T2; rw [hu_neg1] at h; linarith
        exact ⟨fun hm1 ↦ by nlinarith, fun hm_lt1 ↦ ⟨by nlinarith, by nlinarith⟩⟩
      · have hT2_lt_tm : T₂ < tm := not_le.mp htm_T2
        have hT2_le_T1 : T₂ ≤ T₁ := le_trans hT2_lt_tm.le htm_T1
        have hN0_u : cNeg.rob 0 = u := by
          by_contra hne
          have h1 : cNeg.rob 0 = v :=
            (fin2_ne_cases huv (c := cNeg.rob 0)).resolve_left hne
          have hz : s'.traj v (cNeg.tStart 0) = 0 := by
            have h := cNeg.start_at_zero; simp only [Schedule.reflect_traj, neg_eq_zero, h1] at h
            exact h
          have hle : cNeg.tStart 0 ≤ T₁ := le_trans (le_trans (cNeg.tStart_mono (Fin.zero_le _))
            (cNeg.leg_le (Fin.last cNeg.len))) hT2_le_T1
          exact hv_nz (cNeg.tStart 0) ⟨cNeg.start_nonneg, hle⟩ hz
        have hz_u : s'.traj u (cNeg.tStart 0) = 0 := by
          have h := cNeg.start_at_zero; simp only [Schedule.reflect_traj, neg_eq_zero, hN0_u] at h
          exact h
        have hts_T2 : cNeg.tStart 0 ≤ T₂ :=
          le_trans (cNeg.tStart_mono (Fin.zero_le _)) (cNeg.leg_le (Fin.last cNeg.len))
        have h1 : |(r' u).pos| ≤ (r' u).speed * cNeg.tStart 0 := by
          have h := s'.abs_sub_init_le u cNeg.start_nonneg
          rw [hz_u, zero_sub, abs_neg] at h; exact h
        have h2 : 1 ≤ (r' u).speed * (T₂ - cNeg.tStart 0) := by
          have h := s'.sub_le_mul' u hts_T2; rw [hz_u, hu_neg1] at h; linarith
        have h3 : m + 1 ≤ (r' u).speed * (tm - T₂) := by
          have h := s'.sub_le_mul u hT2_lt_tm.le; rw [hu_neg1] at h; linarith
        exact ⟨fun hm1 ↦ by nlinarith, fun hm_lt1 ↦ ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hm1 : 1 ≤ m
    · have hDu : (|(r' u).pos| + 3) / (r' u).speed ≤ T := by
        rw [div_le_iff₀ hvu]; linarith [hu_bound.1 hm1]
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
    · have hm_lt1 : m < 1 := not_le.mp hm1
      obtain ⟨hAu, hSu'⟩ := hu_bound.2 hm_lt1
      have hSu_le : (|(r' u).pos| + 1) / (r' u).speed ≤ T :=
        (div_le_iff₀ hvu).mpr (by linarith)
      set k := (r' u).speed / (r' v).speed
      set T' := (r' v).speed * T
      have hk : 0 < k := div_pos hvu hvv
      have hT' : 0 < T' := mul_pos hvv hT_pos
      have hkT' : k * T' = (r' u).speed * T := by simp only [k, T']; field_simp [hvv.ne']
      have hA : |(r' u).pos| + 2 * m + 1 ≤ k * T' := by rw [hkT']; exact hAu
      have hBD : |(r' u).pos| + m + k * (1 - m) ≤ k * T' := by
        rw [hkT']
        have h1 : k * (1 - m) ≤ (r' u).speed * (T - tm) := by
          have : k * ((r' v).speed * (T - tm)) = (r' u).speed * (T - tm) := by
            simp only [k]; field_simp [hvv.ne']
          nlinarith
        nlinarith
      have hCD : (r' v).pos + 1 - 2 * m ≤ T' := by simp only [T']; nlinarith
      have hcert := br_two_collab_f1 (abs_nonneg _) hm_pos hm_lt1 hk hT' hA hBD hCD
      have hmin_eq : (r' v).speed *
          min ((|(r' v).pos| + 1) / (r' v).speed) ((|(r' u).pos| + 3) / (r' u).speed) =
          min ((r' v).pos + 1) ((|(r' u).pos| + 3) / k) := by
        rw [mul_min_of_nonneg _ _ hvv.le, abs_of_pos hv_init_pos]
        congr 1
        · field_simp [hvv.ne']
        · simp only [k]; field_simp [hvu.ne', hvv.ne']
      have hmin_le : min ((|(r' v).pos| + 1) / (r' v).speed)
          ((|(r' u).pos| + 3) / (r' u).speed) ≤ (9 / 5 : ℝ) * T := by
        have : (r' v).speed * min ((|(r' v).pos| + 1) / (r' v).speed)
            ((|(r' u).pos| + 3) / (r' u).speed) ≤ (r' v).speed * ((9 / 5 : ℝ) * T) := by
          rw [hmin_eq]; simp only [T'] at hcert; linarith
        exact le_of_mul_le_mul_left this hvv
      rcases le_total ((|(r' v).pos| + 1) / (r' v).speed) ((|(r' u).pos| + 3) / (r' u).speed) with
          hle | hle
      · rw [min_eq_left hle] at hmin_le
        exact le_trans (min_le_left _ _) (max_le (by linarith) hmin_le)
      · rw [min_eq_right hle] at hmin_le
        exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hmin_le)
  · have hlast_v : cNeg.lastRobot = v :=
      (fin2_ne_cases huv (c := cNeg.lastRobot)).resolve_left hcN_last_u
    exact br_two_formula1_collab_v r' hi' s' T T₁ T₂ t0 tm m hcPe hcNe ht0_nn ht0_tm htm_T1
      hT_pos hv_init_pos hv_pos1 (by rw [← hlast_v]; exact hcNp) hm_eq hv_nz (cNeg.tEnd_nonneg _)
      hu_init hu_to_m hv_to_m hv_to_1

/-- Formula 1 upper bound against any Broadcast schedule on `Fin 2`. -/
private theorem br_two_formula1_le (r : Fin 2 → Robot) (hi : OnSymmInterval r)
    (s : Schedule r) (T : ℝ) (hs : SolvesBroadcast s T) :
    min (max ((|(r 0).pos| + 1) / (r 0).speed) ((|(r 1).pos| + 1) / (r 1).speed))
        (min ((|(r 0).pos| + 3) / (r 0).speed) ((|(r 1).pos| + 3) / (r 1).speed)) ≤
      (9 / 5 : ℝ) * T := by
  let S : Fin 2 → ℝ := fun i ↦ (|(r i).pos| + 1) / (r i).speed
  let D : Fin 2 → ℝ := fun i ↦ (|(r i).pos| + 3) / (r i).speed
  have hsolo_bound : ∀ (u : Fin 2) (t0 t1 tm1 : ℝ),
      0 ≤ t0 → t0 ≤ t1 → t0 ≤ tm1 → t1 ≤ T → tm1 ≤ T →
      s.traj u t0 = 0 → s.traj u t1 = 1 → s.traj u tm1 = -1 →
      (|(r u).pos| + 3) / (r u).speed ≤ T := by
    intro u t0 t1 tm1 ht0 h01 h0m1 h1T hm1T hz hp hm
    rw [div_le_iff₀ (r u).speed_pos]
    have hinit := s.abs_sub_init_le u ht0
    rw [hz, zero_sub, abs_neg] at hinit
    rcases le_total t1 tm1 with hle | hle
    · have h1 := s.sub_le_mul u h01; rw [hz, hp, sub_zero] at h1
      have h2 := s.sub_le_mul' u hle; rw [hp, hm] at h2
      nlinarith [(r u).speed_pos]
    · have h1 := s.sub_le_mul' u h0m1; rw [hz, hm] at h1
      have h2 := s.sub_le_mul u hle; rw [hp, hm] at h2
      nlinarith [(r u).speed_pos]
  obtain ⟨cPos, cNeg, hcPp, hcPe, hcNp, hcNe, hinjP, hinjN, hnzP, hnzN, hinitP, hinitN, _⟩ :=
    lemma_b_helper_of_schedule hs
  have hclenP : cPos.len ≤ 1 := by
    have := Fintype.card_le_of_injective cPos.rob hinjP; simp at this; omega
  have hclenN : cNeg.len ≤ 1 := by
    have := Fintype.card_le_of_injective cNeg.rob hinjN; simp at this; omega
  by_cases hP1 : cPos.len = 1
  · exact br_two_formula1_collab r hi s T hs cPos cNeg hcPp hcPe hcNp hcNe hinjP hnzP hinitP hP1
  · by_cases hN1 : cNeg.len = 1
    · have hPos_refl : ∃ cPos' : RelayChain s.reflect.reflect,
          s.reflect.traj cPos'.lastRobot cPos'.endTime = -1 ∧ cPos'.endTime ≤ T := by
        let cPos' : RelayChain s.reflect.reflect := {
          len := cPos.len, rob := cPos.rob, tStart := cPos.tStart, tEnd := cPos.tEnd
          start_nonneg := cPos.start_nonneg
          start_at_zero := by simp [cPos.start_at_zero]
          leg_le := cPos.leg_le, time_link := cPos.time_link
          pos_link := fun k ↦ by simp [cPos.pos_link k] }
        exact ⟨cPos', by
          simp only [cPos', RelayChain.lastRobot_eq_rob_last, RelayChain.endTime_eq_tEnd_last,
            Schedule.reflect_traj,
            neg_inj]
          exact hcPp, hcPe⟩
      obtain ⟨cPos', hcPp', hcPe'⟩ := hPos_refl
      have hcol := br_two_formula1_collab (reflectRobots r) hi.reflect s.reflect T hs.reflect cNeg
        cPos' (by simp [hcNp]) hcNe hcPp' hcPe' hinjN
        (fun k hk t ht h0 ↦
          hnzN k hk t ht (by simp only [Schedule.reflect_traj, neg_eq_zero] at h0; exact h0))
        (fun k hk ↦ by simp [reflectRobots_apply]; linarith [hinitN k hk]) hN1
      simpa [reflectRobots_apply, abs_neg] using hcol
    · have hP0 : cPos.len = 0 := by omega
      have hN0 : cNeg.len = 0 := by omega
      have hT_nn : 0 ≤ T := (solvesBroadcast_iff.mp hs).1
      have hlastP : (0 : Fin (cPos.len + 1)) = Fin.last cPos.len := Fin.ext (by simp [hP0])
      have hlastN : (0 : Fin (cNeg.len + 1)) = Fin.last cNeg.len := Fin.ext (by simp [hN0])
      have hpos_u : s.traj (cPos.rob 0) cPos.endTime = 1 := by
        simpa [RelayChain.lastRobot_eq_rob_last, ← hlastP] using hcPp
      have hneg_v : s.traj (cNeg.rob 0) cNeg.endTime = -1 := by
        simpa [RelayChain.lastRobot_eq_rob_last, ← hlastN] using hcNp
      have h0_u : s.traj (cPos.rob 0) (cPos.tStart 0) = 0 := cPos.start_at_zero
      have h0_v : s.traj (cNeg.rob 0) (cNeg.tStart 0) = 0 := by
        have h := cNeg.start_at_zero; simp only [Schedule.reflect_traj, neg_eq_zero] at h; exact h
      have hle_u : cPos.tStart 0 ≤ cPos.endTime := by
        rw [RelayChain.endTime_eq_tEnd_last, ← hlastP]; exact cPos.leg_le 0
      have hle_v : cNeg.tStart 0 ≤ cNeg.endTime := by
        rw [RelayChain.endTime_eq_tEnd_last, ← hlastN]; exact cNeg.leg_le 0
      by_cases heq : cPos.rob 0 = cNeg.rob 0
      · have hD : D (cPos.rob 0) ≤ T := by
          rcases le_total (cPos.tStart 0) (cNeg.tStart 0) with hle | hle
          · exact hsolo_bound (cPos.rob 0) (cPos.tStart 0) cPos.endTime cNeg.endTime
              cPos.start_nonneg hle_u (le_trans hle hle_v) hcPe hcNe h0_u hpos_u (heq ▸ hneg_v)
          · exact hsolo_bound (cPos.rob 0) (cNeg.tStart 0) cPos.endTime cNeg.endTime
              cNeg.start_nonneg (le_trans hle hle_u) hle_v hcPe hcNe (heq ▸ h0_v) hpos_u
              (heq ▸ hneg_v)
        rcases fin2_eq_zero_or_one (cPos.rob 0) with h0 | h0
        · rw [h0] at hD
          exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
        · rw [h0] at hD
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
      · have hSu : S (cPos.rob 0) ≤ T := by
          rw [show S (cPos.rob 0) = (|(r (cPos.rob 0)).pos| + 1) / (r (cPos.rob 0)).speed from rfl,
            div_le_iff₀ (r (cPos.rob 0)).speed_pos]
          have h1 := s.abs_sub_init_le (cPos.rob 0) cPos.start_nonneg
          rw [h0_u, zero_sub, abs_neg] at h1
          have h2 := s.sub_le_mul (cPos.rob 0) hle_u; rw [h0_u, hpos_u, sub_zero] at h2
          nlinarith [(r (cPos.rob 0)).speed_pos]
        have hSv : S (cNeg.rob 0) ≤ T := by
          rw [show S (cNeg.rob 0) = (|(r (cNeg.rob 0)).pos| + 1) / (r (cNeg.rob 0)).speed from rfl,
            div_le_iff₀ (r (cNeg.rob 0)).speed_pos]
          have h1 := s.abs_sub_init_le (cNeg.rob 0) cNeg.start_nonneg
          rw [h0_v, zero_sub, abs_neg] at h1
          have h2 := s.sub_le_mul' (cNeg.rob 0) hle_v; rw [h0_v, hneg_v] at h2
          nlinarith [(r (cNeg.rob 0)).speed_pos]
        rw [fin2_symm_min_max S D heq]
        exact le_trans (min_le_left _ _) (max_le (by linarith) (by linarith))

/-- Subconfig 2b (`v_u < v_v`, both robots in `[0, 1]`): Formula 2 reverse-time `9 / 5` bound
against any Broadcast schedule `s` on `r'`. -/
private theorem br_two_same_side_fast (r' : Fin 2 → Robot) (hi' : OnSymmInterval r')
    (hnn : ∀ k : Fin 2, 0 ≤ (r' k).pos) {u v : Fin 2} (hei_ne : u ≠ v)
    (harr_le : (r' u).pos / (r' u).speed ≤ (r' v).pos / (r' v).speed)
    (hsp_lt : (r' u).speed < (r' v).speed)
    (s : Schedule r') (T : ℝ) (hs : SolvesBroadcast s T) :
    let tm := ((r' u).pos + (r' v).pos) / ((r' u).speed + (r' v).speed)
    min (2 * tm + (1 - (r' u).pos) / (r' u).speed)
        (2 * tm + (3 - (r' v).pos) / (r' v).speed) ≤ (9 / 5 : ℝ) * T := by
  intro tm
  obtain ⟨cPos, cNeg, hcPp, hcPe, hcNp, hcNe, hinjP, _, hnzP, _, hinitP, hinitN, _⟩ :=
    lemma_b_helper_of_schedule hs
  have hclenP : cPos.len ≤ 1 := by
    have := Fintype.card_le_of_injective cPos.rob hinjP; simp at this; omega
  have hclenN0 : cNeg.len = 0 := by
    by_contra hne
    have hneg := hinitN ⟨1, by omega⟩ Nat.zero_lt_one
    linarith [hnn (cNeg.rob ⟨1, by omega⟩)]
  have hvu := (r' u).speed_pos
  have hvv := (r' v).speed_pos
  have hsum : 0 < (r' u).speed + (r' v).speed := by linarith
  have hT_nn : 0 ≤ T := (solvesBroadcast_iff.mp hs).1
  set T₁ := cPos.endTime
  set T₂ := cNeg.endTime
  have hlastN : (0 : Fin (cNeg.len + 1)) = Fin.last cNeg.len := Fin.ext (by simp [hclenN0])
  have h0_N : s.traj (cNeg.rob 0) (cNeg.tStart 0) = 0 := by
    have h := cNeg.start_at_zero; simp only [Schedule.reflect_traj, neg_eq_zero] at h; exact h
  have hneg_N : s.traj (cNeg.rob 0) T₂ = -1 := by
    simpa [RelayChain.lastRobot_eq_rob_last, T₂, ← hlastN] using hcNp
  have hle_N : cNeg.tStart 0 ≤ T₂ := by
    rw [show T₂ = cNeg.endTime from rfl, RelayChain.endTime_eq_tEnd_last, ← hlastN]
    exact cNeg.leg_le 0
  have hS_N : ((r' (cNeg.rob 0)).pos + 1) / (r' (cNeg.rob 0)).speed ≤ T := by
    rw [div_le_iff₀ (r' (cNeg.rob 0)).speed_pos]
    have h1 := s.abs_sub_init_le (cNeg.rob 0) cNeg.start_nonneg
    rw [h0_N, zero_sub, abs_neg, abs_of_nonneg (hnn _)] at h1
    have h2 := s.sub_le_mul' (cNeg.rob 0) hle_N; rw [h0_N, hneg_N] at h2
    nlinarith [(r' (cNeg.rob 0)).speed_pos]
  have htm_le_u : 2 * tm + (1 - (r' u).pos) / (r' u).speed ≤ 2 / (r' u).speed := by
    have hpv1 := hi'.le_one v
    have h1 : 2 * tm ≤ ((r' u).pos + 1) / (r' u).speed := by
      simp only [tm]; rw [mul_div_assoc', div_le_div_iff₀ hsum hvu]; nlinarith [hnn u]
    have h2 : ((r' u).pos + 1) / (r' u).speed + (1 - (r' u).pos) / (r' u).speed =
        2 / (r' u).speed := by field_simp [hvu.ne']; ring
    linarith
  have htm_le_v : tm ≤ (r' v).pos / (r' v).speed := by
    rw [div_le_div_iff₀ hvu hvv] at harr_le
    simp only [tm]; rw [div_le_div_iff₀ hsum hvv]; nlinarith
  by_cases hP0 : cPos.len = 0
  · have hlastP : (0 : Fin (cPos.len + 1)) = Fin.last cPos.len := Fin.ext (by simp [hP0])
    have hpos_P : s.traj (cPos.rob 0) T₁ = 1 := by
      simpa [RelayChain.lastRobot_eq_rob_last, T₁, ← hlastP] using hcPp
    have hle_P : cPos.tStart 0 ≤ T₁ := by
      rw [show T₁ = cPos.endTime from rfl, RelayChain.endTime_eq_tEnd_last, ← hlastP]
      exact cPos.leg_le 0
    have hS_P : ((r' (cPos.rob 0)).pos + 1) / (r' (cPos.rob 0)).speed ≤ T := by
      rw [div_le_iff₀ (r' (cPos.rob 0)).speed_pos]
      have h1 := s.abs_sub_init_le (cPos.rob 0) cPos.start_nonneg
      rw [cPos.start_at_zero, zero_sub, abs_neg, abs_of_nonneg (hnn _)] at h1
      have h2 := s.sub_le_mul (cPos.rob 0) hle_P
      rw [cPos.start_at_zero, hpos_P, sub_zero] at h2
      nlinarith [(r' (cPos.rob 0)).speed_pos]
    by_cases hne_PN : cPos.rob 0 = cNeg.rob 0
    · set w := cPos.rob 0
      have hw_neg : s.traj w T₂ = -1 := by rw [show w = cNeg.rob 0 from hne_PN]; exact hneg_N
      have hw_zN : s.traj w (cNeg.tStart 0) = 0 := by
        rw [show w = cNeg.rob 0 from hne_PN]; exact h0_N
      have hDw : ((r' w).pos + 3) / (r' w).speed ≤ T := by
        rw [div_le_iff₀ (r' w).speed_pos]
        have hstep : ∀ t0, 0 ≤ t0 → t0 ≤ T₁ → t0 ≤ T₂ → s.traj w t0 = 0 →
            (r' w).pos + 3 ≤ T * (r' w).speed := by
          intro t0 ht0 h01 h02 hz
          have hi0 := s.abs_sub_init_le w ht0
          rw [hz, zero_sub, abs_neg, abs_of_nonneg (hnn w)] at hi0
          rcases le_total T₁ T₂ with h12 | h21
          · have ha := s.sub_le_mul w h01; rw [hz, hpos_P, sub_zero] at ha
            have hb := s.sub_le_mul' w h12; rw [hpos_P, hw_neg] at hb
            nlinarith [(r' w).speed_pos]
          · have ha := s.sub_le_mul' w h02; rw [hz, hw_neg] at ha
            have hb := s.sub_le_mul w h21; rw [hpos_P, hw_neg] at hb
            nlinarith [(r' w).speed_pos]
        rcases le_total (cPos.tStart 0) (cNeg.tStart 0) with hle | hle
        · exact hstep (cPos.tStart 0) cPos.start_nonneg hle_P (le_trans hle hle_N)
            cPos.start_at_zero
        · exact hstep (cNeg.tStart 0) cNeg.start_nonneg (le_trans hle hle_P) hle_N hw_zN
      rcases fin2_ne_cases hei_ne (c := w) with hw | hw
      · rw [hw] at hDw
        apply le_trans (min_le_left _ _)
        have h23 : 2 / (r' u).speed ≤ ((r' u).pos + 3) / (r' u).speed :=
          div_le_div_of_nonneg_right (by linarith [hnn u]) hvu.le
        linarith
      · rw [hw] at hDw
        apply le_trans (min_le_right _ _)
        have hle_D : 2 * tm + (3 - (r' v).pos) / (r' v).speed ≤
            ((r' v).pos + 3) / (r' v).speed := by
          have : 2 * ((r' v).pos / (r' v).speed) + (3 - (r' v).pos) / (r' v).speed =
              ((r' v).pos + 3) / (r' v).speed := by field_simp [hvv.ne']; ring
          linarith
        linarith
    · have hmax_uv : max (((r' u).pos + 1) / (r' u).speed)
          (((r' v).pos + 1) / (r' v).speed) ≤ T := by
        rcases fin2_pair_eq hei_ne hne_PN with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hS_P; rw [h2] at hS_N; exact max_le hS_P hS_N
        · rw [h1] at hS_P; rw [h2] at hS_N; exact max_le hS_N hS_P
      set k := (r' v).speed / (r' u).speed
      have hk : 1 < k := (one_lt_div hvu).mpr hsp_lt
      have hcert := br_two_disjoint_f2 (hnn u) (hi'.le_one v) hk
      have h1k_ne : (1 : ℝ) + (r' v).speed / (r' u).speed ≠ 0 := by positivity
      have hlhs : (r' u).speed * (2 * tm + (1 - (r' u).pos) / (r' u).speed) =
          2 * ((r' u).pos + (r' v).pos) / (1 + k) + (1 - (r' u).pos) := by
        simp only [tm, k]; field_simp [hvu.ne', hsum.ne', h1k_ne]
      have hrhs : (r' u).speed * max (((r' u).pos + 1) / (r' u).speed)
          (((r' v).pos + 1) / (r' v).speed) =
          max ((r' u).pos + 1) (((r' v).pos + 1) / k) := by
        rw [mul_max_of_nonneg _ _ hvu.le]
        congr 1
        · field_simp [hvu.ne']
        · simp only [k]; field_simp [hvu.ne', hvv.ne']
      have hfin : (r' u).speed * (2 * tm + (1 - (r' u).pos) / (r' u).speed) ≤
          (r' u).speed * ((9 / 5 : ℝ) * T) := by
        rw [hlhs]
        have hstep : (5 / 3 : ℝ) * max ((r' u).pos + 1) (((r' v).pos + 1) / k) ≤
            (r' u).speed * ((9 / 5 : ℝ) * T) := by
          rw [← hrhs]
          have hmul : (r' u).speed * max (((r' u).pos + 1) / (r' u).speed)
              (((r' v).pos + 1) / (r' v).speed) ≤ (r' u).speed * T :=
            mul_le_mul_of_nonneg_left hmax_uv hvu.le
          have hnnT : 0 ≤ (r' u).speed * T := mul_nonneg hvu.le hT_nn
          linarith
        exact le_trans hcert hstep
      exact le_trans (min_le_left _ _) (le_of_mul_le_mul_left hfin hvu)
  · have hP1 : cPos.len = 1 := by omega
    let k1 : Fin (cPos.len + 1) := ⟨1, by omega⟩
    set p0 := cPos.rob 0
    set p1 := cPos.rob k1
    have hp01 : p0 ≠ p1 := fun h ↦ by
      have := hinjP h; simp only [Fin.ext_iff, Fin.val_zero, k1] at this; omega
    have hk1_last : k1 = Fin.last cPos.len := Fin.ext (by simp [k1, hP1])
    have hp1_last : cPos.lastRobot = p1 := by
      simp [RelayChain.lastRobot_eq_rob_last, p1, hk1_last]
    have hp1_end : cPos.tEnd k1 = T₁ := by
      simp [RelayChain.endTime_eq_tEnd_last, T₁, hk1_last]
    have hp1_pos1 : s.traj p1 T₁ = 1 := by rw [← hp1_last]; exact hcPp
    set t0 := cPos.tStart 0
    set tm' := cPos.tEnd 0
    set m := s.traj p0 tm'
    have ht0_nn : 0 ≤ t0 := cPos.start_nonneg
    have ht0_tm' : t0 ≤ tm' := cPos.leg_le 0
    have htm'_link : cPos.tStart k1 = tm' := (cPos.time_link ⟨0, by omega⟩).symm
    have htm'_T1 : tm' ≤ T₁ := by rw [← hp1_end, ← htm'_link]; exact cPos.leg_le k1
    have htm'_T : tm' ≤ T := le_trans htm'_T1 hcPe
    have hm_eq : s.traj p1 tm' = m := by
      have hp := cPos.pos_link ⟨0, by omega⟩
      have hi1 : (⟨0, by omega⟩ : Fin cPos.len).castSucc = 0 := rfl
      have hi2 : (⟨0, by omega⟩ : Fin cPos.len).succ = k1 := rfl
      rw [hi1, hi2, htm'_link] at hp; exact hp.symm
    have hp1_init_pos : 0 < (r' p1).pos := hinitP k1 Nat.zero_lt_one
    have hm_pos : 0 < m := by
      by_contra hle
      have h0mem : (0 : ℝ) ∈ Set.Icc (s.traj p1 tm') (s.traj p1 0) := by
        rw [hm_eq, s.init]; exact ⟨not_lt.mp hle, hp1_init_pos.le⟩
      obtain ⟨tz, htz_mem, htz_eq⟩ := intermediate_value_Icc' (le_trans ht0_nn ht0_tm')
        (s.continuous_traj p1).continuousOn h0mem
      exact hnzP k1 Nat.zero_lt_one tz
        ⟨htz_mem.1, by rw [hp1_end]; exact le_trans htz_mem.2 htm'_T1⟩ htz_eq
    have hpair : (p0 = u ∧ p1 = v) ∨ (p0 = v ∧ p1 = u) := fin2_pair_eq hei_ne hp01
    have hT2_T_u : (r' u).speed * T₂ ≤ (r' u).speed * T := mul_le_mul_of_nonneg_left hcNe hvu.le
    have hT2_T_v : (r' v).speed * T₂ ≤ (r' v).speed * T := mul_le_mul_of_nonneg_left hcNe hvv.le
    have hT1_T_u : (r' u).speed * T₁ ≤ (r' u).speed * T := mul_le_mul_of_nonneg_left hcPe hvu.le
    have hT1_T_v : (r' v).speed * T₁ ≤ (r' v).speed * T := mul_le_mul_of_nonneg_left hcPe hvv.le
    have htm'_T_u : (r' u).speed * tm' ≤ (r' u).speed * T := mul_le_mul_of_nonneg_left htm'_T hvu.le
    have htm'_T_v : (r' v).speed * tm' ≤ (r' v).speed * T := mul_le_mul_of_nonneg_left htm'_T hvv.le
    by_cases hN0_eq : cNeg.rob 0 = p0
    · rw [hN0_eq] at h0_N hneg_N
      by_cases htm_T2 : tm' ≤ T₂
      · rcases hpair with ⟨hp0u, hp1v⟩ | ⟨hp0v, hp1u⟩
        · have hu_init : (r' u).pos ≤ (r' u).speed * t0 := by
            have h := s.abs_sub_init_le p0 ht0_nn
            rw [cPos.start_at_zero, zero_sub, abs_neg, hp0u, abs_of_nonneg (hnn u)] at h; exact h
          have hu_m : m ≤ (r' u).speed * (tm' - t0) := by
            have h := s.sub_le_mul p0 ht0_tm'
            rw [cPos.start_at_zero, sub_zero, show s.traj p0 tm' = m from rfl, hp0u] at h; exact h
          have hv_m : (r' v).pos - m ≤ (r' v).speed * tm' := by
            have h := s.init_sub_le_traj p1 (le_trans ht0_nn ht0_tm')
            rw [hm_eq, hp1v] at h; linarith
          have htm_le : tm ≤ tm' := by
            simp only [tm]; rw [div_le_iff₀ hsum]; linarith
          have hu_neg : m + 1 ≤ (r' u).speed * (T₂ - tm') := by
            have h := s.sub_le_mul' p0 htm_T2
            rw [show s.traj p0 tm' = m from rfl, hneg_N, hp0u] at h; linarith
          have hT_lb : tm + 1 / (r' u).speed ≤ T := by
            have : 1 / (r' u).speed ≤ T - tm' := (div_le_iff₀' hvu).mpr (by linarith)
            linarith
          set xAlg := ((r' u).speed * (r' v).pos - (r' v).speed * (r' u).pos) /
            ((r' u).speed + (r' v).speed)
          have hxAlg_lt : xAlg < 1 / 2 := by
            have hpv1 := hi'.le_one v; have hpu0 := hnn u
            simp only [xAlg]; rw [div_lt_iff₀ hsum]
            have h1 : (r' u).speed * (r' v).pos ≤ (r' u).speed := by nlinarith
            have h2 : 0 ≤ (r' v).speed * (r' u).pos := mul_nonneg hvv.le hpu0
            linarith
          have hbranch1 : 2 * tm + (1 - (r' u).pos) / (r' u).speed =
              tm + (xAlg + 1) / (r' u).speed := by
            simp only [tm, xAlg]; field_simp [hvu.ne', hsum.ne']; ring
          have htm_nn : 0 ≤ tm := div_nonneg (by linarith [hnn u, hnn v]) hsum.le
          have h1 : (xAlg + 1) / (r' u).speed ≤ (3 / 2 : ℝ) * (1 / (r' u).speed) := by
            rw [show (3 / 2 : ℝ) * (1 / (r' u).speed) = (3 / 2) / (r' u).speed by ring]
            exact div_le_div_of_nonneg_right (by linarith) hvu.le
          apply le_trans (min_le_left _ _)
          rw [hbranch1]; linarith
        · have hv_init : (r' v).pos ≤ (r' v).speed * t0 := by
            have h := s.abs_sub_init_le p0 ht0_nn
            rw [cPos.start_at_zero, zero_sub, abs_neg, hp0v, abs_of_nonneg (hnn v)] at h; exact h
          have hv_m : m ≤ (r' v).speed * (tm' - t0) := by
            have h := s.sub_le_mul p0 ht0_tm'
            rw [cPos.start_at_zero, sub_zero, show s.traj p0 tm' = m from rfl, hp0v] at h; exact h
          have hv_neg : m + 1 ≤ (r' v).speed * (T₂ - tm') := by
            have h := s.sub_le_mul' p0 htm_T2
            rw [show s.traj p0 tm' = m from rfl, hneg_N, hp0v] at h; linarith
          have hu_1 : 1 - m ≤ (r' u).speed * (T₁ - tm') := by
            have h := s.sub_le_mul p1 htm'_T1
            rw [hp1_pos1, hm_eq, hp1u] at h; exact h
          set k := (r' v).speed / (r' u).speed
          set T' := (r' u).speed * T
          have hk : 1 < k := (one_lt_div hvu).mpr hsp_lt
          have hkab : k * (r' u).pos ≤ (r' v).pos := by
            rw [div_le_div_iff₀ hvu hvv] at harr_le
            simp only [k]; rw [div_mul_eq_mul_div, div_le_iff₀ hvu]; linarith
          have hkT' : k * T' = (r' v).speed * T := by simp only [k, T']; field_simp [hvu.ne']
          have hA : (r' v).pos + 2 * m + 1 ≤ k * T' := by rw [hkT']; linarith
          have hBD : (r' v).pos + m + k * (1 - m) ≤ k * T' := by
            rw [hkT']
            have h1 : k * (1 - m) ≤ (r' v).speed * (T - tm') := by
              have hle1 : 1 - m ≤ (r' u).speed * (T - tm') := by linarith
              have hmul := mul_le_mul_of_nonneg_left hle1 (by linarith : 0 ≤ k)
              have heq : k * ((r' u).speed * (T - tm')) = (r' v).speed * (T - tm') := by
                simp only [k]; field_simp [hvu.ne']
              linarith
            linarith
          have hcert := br_two_collab_f2_fast (hnn u) (hnn v) hk hkab hA hBD
          have hlhs : (r' u).speed *
              min (2 * tm + (1 - (r' u).pos) / (r' u).speed)
                  (2 * tm + (3 - (r' v).pos) / (r' v).speed) =
              min (2 * ((r' u).pos + (r' v).pos) / (1 + k) + (1 - (r' u).pos))
                  (2 * ((r' u).pos + (r' v).pos) / (1 + k) + (3 - (r' v).pos) / k) := by
            rw [mul_min_of_nonneg _ _ hvu.le]
            have h1k_ne : (1 : ℝ) + (r' v).speed / (r' u).speed ≠ 0 := by positivity
            congr 1
            · simp only [tm, k]; field_simp [hvu.ne', hsum.ne', h1k_ne]
            · simp only [tm, k]; field_simp [hvu.ne', hvv.ne', hsum.ne', h1k_ne]
          have hfin : (r' u).speed *
              min (2 * tm + (1 - (r' u).pos) / (r' u).speed)
                  (2 * tm + (3 - (r' v).pos) / (r' v).speed) ≤
              (r' u).speed * ((9 / 5 : ℝ) * T) := by
            rw [hlhs]; simp only [T'] at hcert; linarith
          exact le_of_mul_le_mul_left hfin hvu
      · have hT2_lt : T₂ < tm' := not_le.mp htm_T2
        have h1 := s.abs_sub_init_le p0 cNeg.start_nonneg
        rw [h0_N, zero_sub, abs_neg, abs_of_nonneg (hnn p0)] at h1
        have h2 := s.sub_le_mul' p0 hle_N; rw [h0_N, hneg_N] at h2
        have h3 := s.sub_le_mul p0 hT2_lt.le; rw [hneg_N, show s.traj p0 tm' = m from rfl] at h3
        have hp0_tm : (r' p0).pos + 2 + m ≤ (r' p0).speed * tm' := by linarith
        rcases hpair with ⟨hp0u, _⟩ | ⟨hp0v, hp1u⟩
        · rw [hp0u] at hp0_tm
          have h2u : 2 / (r' u).speed ≤ T := by
            rw [div_le_iff₀ hvu]; linarith [hnn u]
          exact le_trans (min_le_left _ _) (by linarith)
        · rw [hp0v] at hp0_tm
          have hu_1 : 1 - m ≤ (r' u).speed * (T₁ - tm') := by
            have h := s.sub_le_mul p1 htm'_T1; rw [hp1_pos1, hm_eq, hp1u] at h; exact h
          have hv_1 : 1 - m ≤ (r' v).speed * (T₁ - tm') :=
            le_trans hu_1 (mul_le_mul_of_nonneg_right hsp_lt.le (sub_nonneg.mpr htm'_T1))
          have hDv : ((r' v).pos + 3) / (r' v).speed ≤ T := by
            rw [div_le_iff₀ hvv]; linarith
          have hle_D : 2 * tm + (3 - (r' v).pos) / (r' v).speed ≤
              ((r' v).pos + 3) / (r' v).speed := by
            have : 2 * ((r' v).pos / (r' v).speed) + (3 - (r' v).pos) / (r' v).speed =
                ((r' v).pos + 3) / (r' v).speed := by field_simp [hvv.ne']; ring
            linarith
          exact le_trans (min_le_right _ _) (by linarith)
    · have hN0_p1 : cNeg.rob 0 = p1 := (fin2_ne_cases hp01 (c := cNeg.rob 0)).resolve_left hN0_eq
      rw [hN0_p1] at h0_N hneg_N
      have hT1_lt_T2 : T₁ < T₂ := by
        by_contra hle
        exact hnzP k1 Nat.zero_lt_one (cNeg.tStart 0)
          ⟨cNeg.start_nonneg, by rw [hp1_end]; exact le_trans hle_N (not_lt.mp hle)⟩ h0_N
      have hp1_1_m1 : 2 ≤ (r' p1).speed * (T₂ - T₁) := by
        have h := s.sub_le_mul' p1 hT1_lt_T2.le; rw [hp1_pos1, hneg_N] at h; linarith
      have hp1_m_1 : 1 - m ≤ (r' p1).speed * (T₁ - tm') := by
        have h := s.sub_le_mul p1 htm'_T1; rw [hp1_pos1, hm_eq] at h; exact h
      rcases hpair with ⟨hp0u, hp1v⟩ | ⟨hp0v, hp1u⟩
      · rw [hp1v] at hp1_1_m1 hp1_m_1
        have hu_init : (r' u).pos ≤ (r' u).speed * t0 := by
          have h := s.abs_sub_init_le p0 ht0_nn
          rw [cPos.start_at_zero, zero_sub, abs_neg, hp0u, abs_of_nonneg (hnn u)] at h; exact h
        have hu_m : m ≤ (r' u).speed * (tm' - t0) := by
          have h := s.sub_le_mul p0 ht0_tm'
          rw [cPos.start_at_zero, sub_zero, show s.traj p0 tm' = m from rfl, hp0u] at h; exact h
        have hm_le_v : m ≤ (r' v).speed * tm' := by
          have h1 : m ≤ (r' u).speed * tm' := by linarith [hnn u]
          exact le_trans h1 (mul_le_mul_of_nonneg_right hsp_lt.le (le_trans ht0_nn ht0_tm'))
        have h3v : 3 / (r' v).speed ≤ T := by
          rw [div_le_iff₀ hvv]; linarith
        have htm1 : tm ≤ 1 / (r' v).speed :=
          le_trans htm_le_v (div_le_div_of_nonneg_right (hi'.le_one v) hvv.le)
        have hle4 : 2 * tm + (3 - (r' v).pos) / (r' v).speed ≤ 4 / (r' v).speed := by
          have : (r' v).pos / (r' v).speed + (3 - (r' v).pos) / (r' v).speed =
              3 / (r' v).speed := by field_simp [hvv.ne']; ring
          have : 1 / (r' v).speed + 3 / (r' v).speed = 4 / (r' v).speed := by
            field_simp [hvv.ne']; ring
          linarith
        have h49 : 4 / (r' v).speed ≤ (9 / 5 : ℝ) * (3 / (r' v).speed) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) hvv.le
        exact le_trans (min_le_right _ _) (by linarith)
      · rw [hp1u] at hp1_1_m1 hp1_m_1
        have hT1_nn_u : 0 ≤ (r' u).speed * T₁ :=
          mul_nonneg hvu.le (le_trans (le_trans ht0_nn ht0_tm') htm'_T1)
        have h2u : 2 / (r' u).speed ≤ T := by
          rw [div_le_iff₀ hvu]; linarith
        exact le_trans (min_le_left _ _) (by linarith)

/-- One-sided (`∀ k, 0 ≤ (r' k).pos`) `9 / 5` bound for any 2-robot permutation family `fam`. -/
private theorem br_two_one_side_le (r' : Fin 2 → Robot) (hi' : OnSymmInterval r')
    (hnn : ∀ k : Fin 2, 0 ≤ (r' k).pos) {m : ℕ} (hm : m = 2) (fam : Fin m → Robot)
    (e : Fin m ≃ Fin 2) (he : ∀ k, fam k = r' (e k)) :
    max (ponyTime fam (by omega)) (brSideReverseTime fam (by omega)) ≤
      (9 / 5 : ℝ) * optBroadcast r' := by
  have hm' : 0 < m := by omega
  have hiR : OnUnitInterval fam := by
    rw [onUnitInterval_iff]; intro k
    rw [he k]; exact ⟨hnn (e k), (onSymmInterval_iff.mp hi' (e k)).2⟩
  have hopt_pe : ponyTime fam hm' ≤ optBroadcast r' := by
    rw [thm_pony_online fam hm' hiR.nonneg]
    apply le_optBroadcast (by omega)
    intro s T hs
    rcases solvesBroadcast_iff.mp hs with ⟨_, ⟨T₁, hT1_le, hd1⟩, _⟩
    let sR : Schedule fam := {
      traj := fun k t ↦ s.traj (e k) t
      init := fun k ↦ by rw [he k]; exact s.init (e k)
      speed_bound := fun k ↦ by rw [he k]; exact s.speed_bound (e k) }
    rcases delivered_iff.mp hd1 with ⟨i0, hm0, hx0⟩
    have hlift : ∀ j t, HasMessage s j t → HasMessage sR (e.symm j) t := by
      intro j t hm
      induction hm with
      | source j t ht h0 => exact .source _ t ht (by simp [sR, h0])
      | wait j hle _ ih => exact .wait _ hle ih
      | relay _ hmeet ih => exact .relay ih (by simp [sR, hmeet])
    exact le_trans (optPonyExpress_le (solvesPonyExpress_iff.mpr
      ⟨hm0.nonneg_time, delivered_iff.mpr ⟨e.symm i0, hlift i0 T₁ hm0, by simp [sR, hx0]⟩⟩)) hT1_le
  obtain ⟨hij, harr_le, hcases⟩ := brSide_two_spec fam hm hiR
  set iR := firstRobot fam hm'
  set jR : Fin m := if iR.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hei_ne : e iR ≠ e jR := fun h ↦ hij (e.injective h)
  rcases hcases with ⟨hsp_le, hpt_eq, hrev_eq⟩ | ⟨hsp_lt, _, hrev_eq⟩
  · have hmax_eq : max (ponyTime fam hm') (brSideReverseTime fam hm') =
        min (max ((|(r' 0).pos| + 1) / (r' 0).speed) ((|(r' 1).pos| + 1) / (r' 1).speed))
            (min ((|(r' 0).pos| + 3) / (r' 0).speed) ((|(r' 1).pos| + 3) / (r' 1).speed)) := by
      rw [hpt_eq, hrev_eq, he iR, he jR]
      have hDi_le_Dj : ((r' (e iR)).pos + 3) / (r' (e iR)).speed ≤
          ((r' (e jR)).pos + 3) / (r' (e jR)).speed := by
        rw [he iR, he jR] at harr_le hsp_le
        have h3 : 3 / (r' (e iR)).speed ≤ 3 / (r' (e jR)).speed :=
          div_le_div_of_nonneg_left (by norm_num) (r' (e jR)).speed_pos hsp_le
        rw [add_div, add_div]; linarith
      have hSi_le_Di : ((r' (e iR)).pos + 1) / (r' (e iR)).speed ≤
          ((r' (e iR)).pos + 3) / (r' (e iR)).speed :=
        div_le_div_of_nonneg_right (by linarith) (r' (e iR)).speed_pos.le
      have hstep : max (((r' (e iR)).pos + 1) / (r' (e iR)).speed)
          (min (((r' (e iR)).pos + 3) / (r' (e iR)).speed)
               (((r' (e jR)).pos + 1) / (r' (e jR)).speed)) =
          min (max (((r' (e iR)).pos + 1) / (r' (e iR)).speed)
                   (((r' (e jR)).pos + 1) / (r' (e jR)).speed))
              (min (((r' (e iR)).pos + 3) / (r' (e iR)).speed)
                   (((r' (e jR)).pos + 3) / (r' (e jR)).speed)) := by
        rw [min_eq_left hDi_le_Dj, max_min_distrib_left, max_eq_right hSi_le_Di, min_comm]
      rw [hstep, ← abs_of_nonneg (hnn (e iR)), ← abs_of_nonneg (hnn (e jR))]
      exact (fin2_symm_min_max (fun i ↦ (|(r' i).pos| + 1) / (r' i).speed)
        (fun i ↦ (|(r' i).pos| + 3) / (r' i).speed) hei_ne).symm
    rw [hmax_eq]
    have hbound : (5 / 9 : ℝ) *
        min (max ((|(r' 0).pos| + 1) / (r' 0).speed) ((|(r' 1).pos| + 1) / (r' 1).speed))
            (min ((|(r' 0).pos| + 3) / (r' 0).speed) ((|(r' 1).pos| + 3) / (r' 1).speed)) ≤
        optBroadcast r' := by
      apply le_optBroadcast (by omega)
      intro s T hs; linarith [br_two_formula1_le r' hi' s T hs]
    linarith
  · have hopt_nn : 0 ≤ optBroadcast r' := optBroadcast_nonneg r'
    apply max_le (by linarith)
    rw [hrev_eq, he iR, he jR]
    rw [he iR, he jR] at harr_le hsp_lt
    set u := e iR
    set v := e jR
    set tm := ((r' u).pos + (r' v).pos) / ((r' u).speed + (r' v).speed)
    have hbound : (5 / 9 : ℝ) *
        min (2 * tm + (1 - (r' u).pos) / (r' u).speed)
            (2 * tm + (3 - (r' v).pos) / (r' v).speed) ≤ optBroadcast r' := by
      apply le_optBroadcast (by omega)
      intro s T hs
      linarith [br_two_same_side_fast r' hi' hnn hei_ne harr_le hsp_lt s T hs]
    linarith

/-- **Lemma 4.3 (`thm:andtwo`, `main.tex:807`)**: For `n = 2` robots on `[-1, 1]`, repaired
Algorithm 4 achieves competitive ratio at most `9 / 5`. -/
theorem thm_andtwo (r : Fin 2 → Robot) (hi : OnSymmInterval r) :
    brOnlineTime r (by omega) ≤ (9 / 5 : ℝ) * optBroadcast r := by
  by_cases hallR : ∀ k : Fin 2, 0 ≤ (r k).pos
  · have hL0 : (leftIdxList r).length = 0 := by
      rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      intro k hm; exact not_lt.mpr (hallR k) ((mem_leftIdxList_iff r k).mp hm)
    have hR2 : (rightIdxList r).length = 2 := by
      have := rightIdxList_length_add_leftIdxList_length r; omega
    have hRpos : 0 < (rightIdxList r).length := by omega
    rw [brOnlineTime_right_only r (by omega) hRpos hL0]
    have hbi : Function.Bijective (rightIdxList r).get :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨List.nodup_iff_injective_get.mp (rightIdxList_nodup r), by simp [hR2]⟩
    exact br_two_one_side_le r hi hallR hR2 (hbRightRobots r) (Equiv.ofBijective _ hbi)
      (fun _ ↦ rfl)
  · by_cases hallL : ∀ k : Fin 2, (r k).pos < 0
    · have hrefl_nn : ∀ k : Fin 2, 0 ≤ (reflectRobots r k).pos := fun k ↦ by
        simp [reflectRobots_apply]; linarith [hallL k]
      have hR0 : (rightIdxList r).length = 0 := by
        rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
        intro k hm; exact not_le.mpr (hallL k) ((mem_rightIdxList_iff r k).mp hm)
      have hL2 : (leftIdxList r).length = 2 := by
        have := rightIdxList_length_add_leftIdxList_length r; omega
      have hLpos : 0 < (leftIdxList r).length := by omega
      rw [brOnlineTime_left_only r (by omega) hR0 hLpos, ← optBroadcast_reflect r]
      have hbi : Function.Bijective (leftIdxList r).get :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨List.nodup_iff_injective_get.mp (leftIdxList_nodup r), by simp [hL2]⟩
      exact br_two_one_side_le (reflectRobots r) hi.reflect hrefl_nn hL2 (hbLeftRobotsRefl r)
        (Equiv.ofBijective _ hbi) (fun _ ↦ rfl)
    · push Not at hallR hallL
      obtain ⟨iL, hiL⟩ := hallR
      obtain ⟨iR, hiR⟩ := hallL
      have hne_LR : iL ≠ iR := fun h ↦ by rw [h] at hiL; linarith
      have hR_pos : 0 < (rightIdxList r).length :=
        List.length_pos_of_mem ((mem_rightIdxList_iff r iR).mpr hiR)
      have hL_pos : 0 < (leftIdxList r).length :=
        List.length_pos_of_mem ((mem_leftIdxList_iff r iL).mpr hiL)
      have hsum := rightIdxList_length_add_leftIdxList_length r
      have hR1 : (rightIdxList r).length = 1 := by omega
      have hL1 : (leftIdxList r).length = 1 := by omega
      have hR_get : (rightIdxList r).get ⟨0, hR_pos⟩ = iR := by
        obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp ((mem_rightIdxList_iff r iR).mpr hiR)
        have : k = ⟨0, hR_pos⟩ := Fin.ext (by omega)
        rwa [this] at hkeq
      have hL_get : (leftIdxList r).get ⟨0, hL_pos⟩ = iL := by
        obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp ((mem_leftIdxList_iff r iL).mpr hiL)
        have : k = ⟨0, hL_pos⟩ := Fin.ext (by omega)
        rwa [this] at hkeq
      obtain ⟨hptR, hrevR⟩ := brSide_one_spec (hbRightRobots r) hR1 (hbRightRobots_nonneg r)
      obtain ⟨hptL, hrevL⟩ := brSide_one_spec (hbLeftRobotsRefl r) hL1 (hbLeftRobotsRefl_nonneg r)
      have hR0_eq : hbRightRobots r ⟨0, hR_pos⟩ = r iR := by
        simp only [hbRightRobots_apply, hR_get]
      have hL0_eq : hbLeftRobotsRefl r ⟨0, hL_pos⟩ = (r iL).reflect := by
        simp only [hbLeftRobotsRefl_apply, hL_get]
      rw [hR0_eq] at hptR hrevR
      rw [hL0_eq, Robot.reflect_pos, Robot.reflect_speed] at hptL hrevL
      have habs_R : |(r iR).pos| = (r iR).pos := abs_of_nonneg hiR
      have habs_L : |(r iL).pos| = -(r iL).pos := abs_of_neg hiL
      have hbr_eq : brOnlineTime r (by omega) =
          min (max ((|(r 0).pos| + 1) / (r 0).speed) ((|(r 1).pos| + 1) / (r 1).speed))
              (min ((|(r 0).pos| + 3) / (r 0).speed) ((|(r 1).pos| + 3) / (r 1).speed)) := by
        rw [brOnlineTime_both r (by omega) hR_pos hL_pos, hptR, hrevR, hptL, hrevL,
          ← habs_R, ← habs_L]
        set sR := (|(r iR).pos| + 1) / (r iR).speed
        set dR := (|(r iR).pos| + 3) / (r iR).speed
        set sL := (|(r iL).pos| + 1) / (r iL).speed
        set dL := (|(r iL).pos| + 3) / (r iL).speed
        have hsdR : sR ≤ dR := div_le_div_of_nonneg_right (by linarith) (r iR).speed_pos.le
        have hsdL : sL ≤ dL := div_le_div_of_nonneg_right (by linarith) (r iL).speed_pos.le
        have hlat : max (min sR dL) (min sL dR) = min (max sR sL) (min dR dL) := by
          rcases le_total dR sL with h1 | h1
          · have h2 : sR ≤ dL := le_trans hsdR (le_trans h1 hsdL)
            rw [min_eq_left h2, min_eq_right h1, max_eq_right hsdR,
              max_eq_right (le_trans hsdR h1), min_eq_left (le_trans h1 hsdL), min_eq_right h1]
          · rcases le_total dL sR with h2 | h2
            · rw [min_eq_right h2, min_eq_left h1, max_eq_left hsdL,
                max_eq_left (le_trans hsdL h2), min_eq_right (le_trans h2 hsdR), min_eq_right h2]
            · rw [min_eq_left h2, min_eq_left h1,
                min_eq_left (le_min (max_le hsdR h1) (max_le h2 hsdL))]
        rw [hlat]
        exact (fin2_symm_min_max (fun i ↦ (|(r i).pos| + 1) / (r i).speed)
          (fun i ↦ (|(r i).pos| + 3) / (r i).speed) hne_LR.symm).symm
      rw [hbr_eq]
      have hbound : (5 / 9 : ℝ) *
          min (max ((|(r 0).pos| + 1) / (r 0).speed) ((|(r 1).pos| + 1) / (r 1).speed))
              (min ((|(r 0).pos| + 3) / (r 0).speed) ((|(r 1).pos| + 3) / (r 1).speed)) ≤
          optBroadcast r := by
        apply le_optBroadcast (by omega)
        intro s T hs; linarith [br_two_formula1_le r hi s T hs]
      linarith

/-! ### Formalization Note Witness: Literal Line 792 of Algorithm 4 (`main.tex:792`) -/

/-- Concrete 2-robot witness for the literal pseudocode omission in Algorithm 4 (`main.tex:792`):
on `r₀ = (-101/10000, 102/100)` and `r₁ = (-1/100, 1)`, `r₀` overtakes `r₁` before `0`, bounces
at `0` toward `-1`, and passes `r₁` without transmitting under literal line 792 (`v(r₀) > v(r₁)`).
Both robots then deliver to `-1` before reversing to `+1`, taking `30101 / 10200`, whereas an
offline schedule delivers in `101 / 100` (ratio `> 9 / 5`). -/
theorem thm_andtwo_literal_discrepancy :
    let r : Fin 2 → Robot :=
      ![⟨-101 / 10000, 102 / 100, by norm_num⟩, ⟨-1 / 100, 1, by norm_num⟩]
    let tLit : ℝ := min ((|(r 0).pos| + 3) / (r 0).speed) ((|(r 1).pos| + 3) / (r 1).speed)
    OnSymmInterval r ∧ DistinctPos r ∧
    |(r 0).pos| / (r 0).speed < |(r 1).pos| / (r 1).speed ∧
    (r 1).speed < (r 0).speed ∧
    tLit = 30101 / 10200 ∧
    optBroadcast r ≤ 101 / 100 ∧
    (9 / 5 : ℝ) * optBroadcast r < tLit := by
  intro r tLit
  have hi : OnSymmInterval r := by
    rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [r]
  have hd : DistinctPos r := by
    rw [distinctPos_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [r] at hij)
  have htLit : tLit = 30101 / 10200 := by simp only [tLit, r]; norm_num
  -- Offline schedule: `r₀` delivers solo to `-1` (`10101/10200`) and `r₁` to `+1` (`101/100`).
  let f0 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then -101 / 10000
    else if t ≤ 101 / 10200 then -101 / 10000 + (102 / 100) * t
    else if t ≤ 10101 / 10200 then -(102 / 100) * (t - 101 / 10200)
    else -1
  let f1 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then -1 / 100
    else if t ≤ 101 / 100 then -1 / 100 + t
    else 1
  have hf0 : LipschitzWith (r 0).nnSpeed f0 := by
    have h3 : LipschitzWith (r 0).nnSpeed
        (fun t : ℝ ↦ if t ≤ 10101 / 10200 then -(102 / 100) * (t - 101 / 10200) else -1) := by
      apply lipschitzWith_ite_le (10101 / 10200)
      · have hl : LipschitzWith (r 0).nnSpeed
            (fun t : ℝ ↦ (-(102 / 100)) * t + (102 / 100) * (101 / 10200)) :=
          lipschitzWith_affine (by simp [r]; norm_num)
        convert hl using 1; ext t; ring
      · exact lipschitzWith_const_real _
      · norm_num
    have h2 : LipschitzWith (r 0).nnSpeed
        (fun t : ℝ ↦ if t ≤ 101 / 10200 then -101 / 10000 + (102 / 100) * t
                     else if t ≤ 10101 / 10200 then -(102 / 100) * (t - 101 / 10200) else -1) := by
      apply lipschitzWith_ite_le (101 / 10200)
      · have hl : LipschitzWith (r 0).nnSpeed
            (fun t : ℝ ↦ (102 / 100) * t + (-101 / 10000)) :=
          lipschitzWith_affine (by simp [r]; norm_num)
        convert hl using 1; ext t; ring
      · exact h3
      · norm_num
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) h2
    norm_num
  have hf1 : LipschitzWith (r 1).nnSpeed f1 := by
    have h2 : LipschitzWith (r 1).nnSpeed
        (fun t : ℝ ↦ if t ≤ 101 / 100 then -1 / 100 + t else 1) := by
      apply lipschitzWith_ite_le (101 / 100)
      · have hl : LipschitzWith (r 1).nnSpeed (fun t : ℝ ↦ 1 * t + (-1 / 100)) :=
          lipschitzWith_affine (by simp [r])
        convert hl using 1; ext t; ring
      · exact lipschitzWith_const_real _
      · norm_num
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) h2
    norm_num
  let s : Schedule r := {
    traj := fun i t ↦ match i with | ⟨0, _⟩ => f0 t | ⟨1, _⟩ => f1 t
    init := fun i ↦ by fin_cases i <;> simp [r, f0, f1]
    speed_bound := fun i ↦ match i with | ⟨0, _⟩ => hf0 | ⟨1, _⟩ => hf1 }
  have hm0 : HasMessage s 0 (101 / 100) :=
    .wait 0 (by norm_num) (.source 0 (101 / 10200) (by norm_num) (by simp [s, f0]; norm_num))
  have hm1 : HasMessage s 1 (101 / 100) :=
    .wait 1 (by norm_num) (.source 1 (1 / 100) (by norm_num) (by simp [s, f1]; norm_num))
  have hopt : optBroadcast r ≤ 101 / 100 :=
    optBroadcast_le (solvesBroadcast_iff.mpr ⟨by norm_num,
      ⟨101 / 100, le_rfl, delivered_iff.mpr ⟨1, hm1, by simp [s, f1]; norm_num⟩⟩,
      ⟨101 / 100, le_rfl, delivered_iff.mpr ⟨0, hm0, by simp [s, f0]; norm_num⟩⟩⟩)
  exact ⟨hi, hd, by norm_num [r], by norm_num [r], htLit, hopt, by linarith⟩

/-! ### Case 2 Refutation of Theorem 4.4 (`thm:br_online`, `main.tex:1001`) -/

/-- Explicit 3-robot counterexample refuting Theorem 4.4 (`thm:br_online`, `main.tex:1001`):
`r₀ = (-1/1000, 2)`, `r₁ = (21/50, 3/5)`, `r₂ = (99/100, 32/25)`. Note that on `[0, 1]`,
`v(r₁) < v(r₂)` and `r₁` hits `0` before `r₂`, so literal and repaired Algorithm 4 execute
identically on this instance. -/
noncomputable def brCounterexample : Fin 3 → Robot :=
  ![⟨-1 / 1000, 2, by norm_num⟩, ⟨21 / 50, 3 / 5, by norm_num⟩, ⟨99 / 100, 32 / 25, by norm_num⟩]

/-- Concrete verification of `brCounterexample`: standing hypotheses hold, Algorithm 4 takes time
`3001 / 2000`, an explicit offline schedule solves Broadcast in time `21407 / 26000`, and the
competitive ratio exceeds `9 / 5` (`39013 / 21407 > 9 / 5`). -/
theorem brCounterexample_spec :
    OnSymmInterval brCounterexample ∧
    DistinctPos brCounterexample ∧
    brOnlineTime brCounterexample (by omega) = 3001 / 2000 ∧
    optBroadcast brCounterexample ≤ 21407 / 26000 ∧
    (9 / 5 : ℝ) * optBroadcast brCounterexample < brOnlineTime brCounterexample (by omega) := by
  have hi : OnSymmInterval brCounterexample := by
    rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [brCounterexample]
  have hd : DistinctPos brCounterexample := by
    rw [distinctPos_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; norm_num [brCounterexample] at hij)
  -- Step 1: Partition `brCounterexample` into left (`{0}`) and right (`{1, 2}`) via `mem_*`.
  have h0L : (0 : Fin 3) ∈ leftIdxList brCounterexample :=
    (mem_leftIdxList_iff brCounterexample 0).mpr (by norm_num [brCounterexample])
  have h1R : (1 : Fin 3) ∈ rightIdxList brCounterexample :=
    (mem_rightIdxList_iff brCounterexample 1).mpr (by norm_num [brCounterexample])
  have h2R : (2 : Fin 3) ∈ rightIdxList brCounterexample :=
    (mem_rightIdxList_iff brCounterexample 2).mpr (by norm_num [brCounterexample])
  have h0_notR : (0 : Fin 3) ∉ rightIdxList brCounterexample := fun hm ↦ by
    have := (mem_rightIdxList_iff brCounterexample 0).mp hm; norm_num [brCounterexample] at this
  have h1_notL : (1 : Fin 3) ∉ leftIdxList brCounterexample := fun hm ↦ by
    have := (mem_leftIdxList_iff brCounterexample 1).mp hm; norm_num [brCounterexample] at this
  have h2_notL : (2 : Fin 3) ∉ leftIdxList brCounterexample := fun hm ↦ by
    have := (mem_leftIdxList_iff brCounterexample 2).mp hm; norm_num [brCounterexample] at this
  have hL_pos : 0 < (leftIdxList brCounterexample).length := List.length_pos_of_mem h0L
  have hR_ge2 : 2 ≤ (rightIdxList brCounterexample).length := by
    obtain ⟨k1, hk1⟩ := List.mem_iff_get.mp h1R
    obtain ⟨k2, hk2⟩ := List.mem_iff_get.mp h2R
    have hne : k1 ≠ k2 := fun h ↦ by rw [h, hk2] at hk1; exact absurd hk1 (by decide)
    have h1 := k1.isLt; have h2 := k2.isLt
    have hval : k1.val ≠ k2.val := fun h ↦ hne (Fin.ext h)
    omega
  have hsum_len := rightIdxList_length_add_leftIdxList_length brCounterexample
  have hR_len : (rightIdxList brCounterexample).length = 2 := by omega
  have hL_len : (leftIdxList brCounterexample).length = 1 := by omega
  have hR_pos : 0 < (rightIdxList brCounterexample).length := by omega
  have hL_get0 : (leftIdxList brCounterexample).get ⟨0, hL_pos⟩ = 0 := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h0L
    have : k = ⟨0, hL_pos⟩ := Fin.ext (by omega)
    rwa [this] at hk
  have hL0 : hbLeftRobotsRefl brCounterexample ⟨0, hL_pos⟩ = ⟨1 / 1000, 2, by norm_num⟩ := by
    ext
    · simp only [hbLeftRobotsRefl_apply, Robot.reflect_pos, hL_get0]
      norm_num [brCounterexample]
    · simp only [hbLeftRobotsRefl_apply, Robot.reflect_speed, hL_get0]
      norm_num [brCounterexample]
  obtain ⟨hptL, hrevL⟩ := brSide_one_spec (hbLeftRobotsRefl brCounterexample) hL_len
    (hbLeftRobotsRefl_nonneg brCounterexample)
  rw [hL0] at hptL hrevL
  norm_num at hptL hrevL
  have hiR : OnUnitInterval (hbRightRobots brCounterexample) := by
    rw [onUnitInterval_iff]; intro k
    exact ⟨hbRightRobots_nonneg brCounterexample k, (onSymmInterval_iff.mp hi _).2⟩
  obtain ⟨hij, harr_le, hcasesR⟩ := brSide_two_spec (hbRightRobots brCounterexample) hR_len hiR
  set iR := firstRobot (hbRightRobots brCounterexample) hR_pos
  set jR : Fin (rightIdxList brCounterexample).length :=
    if iR.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hR_mem_12 : ∀ k : Fin (rightIdxList brCounterexample).length,
      (rightIdxList brCounterexample).get k = 1 ∨ (rightIdxList brCounterexample).get k = 2 := by
    intro k
    have hm : (rightIdxList brCounterexample).get k ∈ rightIdxList brCounterexample :=
      List.get_mem ..
    match h : (rightIdxList brCounterexample).get k with
    | ⟨0, _⟩ =>
      have h0 : (rightIdxList brCounterexample).get k = 0 := h
      exact False.elim (h0_notR (h0 ▸ hm))
    | ⟨1, _⟩ => exact Or.inl rfl
    | ⟨2, _⟩ => exact Or.inr rfl
  have hget_ne : (rightIdxList brCounterexample).get iR ≠
      (rightIdxList brCounterexample).get jR := fun h ↦
    hij (List.nodup_iff_injective_get.mp (rightIdxList_nodup brCounterexample) h)
  have hR_pair :
      (hbRightRobots brCounterexample iR = ⟨21 / 50, 3 / 5, by norm_num⟩ ∧
       hbRightRobots brCounterexample jR = ⟨99 / 100, 32 / 25, by norm_num⟩) := by
    rcases hR_mem_12 iR with hi1 | hi2 <;> rcases hR_mem_12 jR with hj1 | hj2
    · exact False.elim (hget_ne (hi1.trans hj1.symm))
    · exact ⟨by simp only [hbRightRobots_apply, hi1]; rfl,
             by simp only [hbRightRobots_apply, hj2]; rfl⟩
    · exfalso
      have h1 : hbRightRobots brCounterexample iR = ⟨99 / 100, 32 / 25, by norm_num⟩ := by
        simp only [hbRightRobots_apply, hi2]; rfl
      have h2 : hbRightRobots brCounterexample jR = ⟨21 / 50, 3 / 5, by norm_num⟩ := by
        simp only [hbRightRobots_apply, hj1]; rfl
      rw [h1, h2] at harr_le; norm_num at harr_le
    · exact False.elim (hget_ne (hi2.trans hj2.symm))
  have hptR : ponyTime (hbRightRobots brCounterexample) hR_pos = 193 / 128 := by
    rcases hcasesR with ⟨hsp, _, _⟩ | ⟨_, hpt, _⟩
    · rw [hR_pair.1, hR_pair.2] at hsp; norm_num at hsp
    · rw [hR_pair.1, hR_pair.2] at hpt; norm_num at hpt; exact hpt
  have hrevR : brSideReverseTime (hbRightRobots brCounterexample) hR_pos = 37 / 15 := by
    rcases hcasesR with ⟨hsp, _, _⟩ | ⟨_, _, hrev⟩
    · rw [hR_pair.1, hR_pair.2] at hsp; norm_num at hsp
    · rw [hR_pair.1, hR_pair.2] at hrev; norm_num at hrev; exact hrev
  have hAlg : brOnlineTime brCounterexample (by omega) = 3001 / 2000 := by
    rw [brOnlineTime_both brCounterexample (by omega) hR_pos hL_pos, hptR, hrevR, hptL, hrevL]
    norm_num
  -- Step 2: Explicit offline Broadcast schedule finishing at `T = 21407 / 26000`.
  -- `r₀` hits `0` at `1/2000`, meets `r₁` at `(4197/13000, 421/2600)`, ends at `-1`.
  -- `r₁` meets `r₂` at `(143469/305500, 1242/3055)`, `r₂` reaches `+1` at `321007/391040`.
  let f0 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then -1 / 1000
    else if t ≤ 421 / 2600 then -1 / 1000 + 2 * t
    else if t ≤ 21407 / 26000 then 4197 / 13000 - 2 * (t - 421 / 2600)
    else -1
  let f1 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 21 / 50
    else if t ≤ 421 / 2600 then 21 / 50 - (3 / 5) * t
    else 4197 / 13000 + (3 / 5) * (t - 421 / 2600)
  let f2 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 99 / 100
    else if t ≤ 1242 / 3055 then 99 / 100 - (32 / 25) * t
    else if t ≤ 321007 / 391040 then 143469 / 305500 + (32 / 25) * (t - 1242 / 3055)
    else 1
  have hf0 : LipschitzWith (brCounterexample 0).nnSpeed f0 := by
    have h3 : LipschitzWith (brCounterexample 0).nnSpeed
        (fun t : ℝ ↦ if t ≤ 21407 / 26000 then 4197 / 13000 - 2 * (t - 421 / 2600) else -1) := by
      apply lipschitzWith_ite_le (21407 / 26000)
      · have hl : LipschitzWith (brCounterexample 0).nnSpeed
            (fun t : ℝ ↦ (-2) * t + (4197 / 13000 + 2 * (421 / 2600))) :=
          lipschitzWith_affine (by simp [brCounterexample])
        convert hl using 1; ext t; ring
      · exact lipschitzWith_const_real _
      · norm_num
    have h2 : LipschitzWith (brCounterexample 0).nnSpeed
        (fun t : ℝ ↦ if t ≤ 421 / 2600 then -1 / 1000 + 2 * t
                     else if t ≤ 21407 / 26000 then 4197 / 13000 - 2 * (t - 421 / 2600)
                     else -1) := by
      apply lipschitzWith_ite_le (421 / 2600)
      · have hl : LipschitzWith (brCounterexample 0).nnSpeed (fun t : ℝ ↦ 2 * t + (-1 / 1000)) :=
          lipschitzWith_affine (by simp [brCounterexample])
        convert hl using 1; ext t; ring
      · exact h3
      · norm_num
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) h2
    norm_num
  have hf1 : LipschitzWith (brCounterexample 1).nnSpeed f1 := by
    have h2 : LipschitzWith (brCounterexample 1).nnSpeed
        (fun t : ℝ ↦ if t ≤ 421 / 2600 then 21 / 50 - (3 / 5) * t
                     else 4197 / 13000 + (3 / 5) * (t - 421 / 2600)) := by
      apply lipschitzWith_ite_le (421 / 2600)
      · have hl : LipschitzWith (brCounterexample 1).nnSpeed
            (fun t : ℝ ↦ (-(3 / 5)) * t + 21 / 50) :=
          lipschitzWith_affine (by simp [brCounterexample]; norm_num)
        convert hl using 1; ext t; ring
      · have hl : LipschitzWith (brCounterexample 1).nnSpeed
            (fun t : ℝ ↦ (3 / 5) * t + (4197 / 13000 - (3 / 5) * (421 / 2600))) :=
          lipschitzWith_affine (by simp [brCounterexample]; norm_num)
        convert hl using 1; ext t; ring
      · norm_num
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) h2
    norm_num
  have hf2 : LipschitzWith (brCounterexample 2).nnSpeed f2 := by
    have h3 : LipschitzWith (brCounterexample 2).nnSpeed
        (fun t : ℝ ↦ if t ≤ 321007 / 391040 then
                       143469 / 305500 + (32 / 25) * (t - 1242 / 3055)
                     else 1) := by
      apply lipschitzWith_ite_le (321007 / 391040)
      · have hl : LipschitzWith (brCounterexample 2).nnSpeed
            (fun t : ℝ ↦ (32 / 25) * t + (143469 / 305500 - (32 / 25) * (1242 / 3055))) :=
          lipschitzWith_affine (by simp [brCounterexample]; norm_num)
        convert hl using 1; ext t; ring
      · exact lipschitzWith_const_real _
      · norm_num
    have h2 : LipschitzWith (brCounterexample 2).nnSpeed
        (fun t : ℝ ↦ if t ≤ 1242 / 3055 then 99 / 100 - (32 / 25) * t
                     else if t ≤ 321007 / 391040 then
                       143469 / 305500 + (32 / 25) * (t - 1242 / 3055)
                     else 1) := by
      apply lipschitzWith_ite_le (1242 / 3055)
      · have hl : LipschitzWith (brCounterexample 2).nnSpeed
            (fun t : ℝ ↦ (-(32 / 25)) * t + 99 / 100) :=
          lipschitzWith_affine (by simp [brCounterexample]; norm_num)
        convert hl using 1; ext t; ring
      · exact h3
      · norm_num
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) h2
    norm_num
  let s : Schedule brCounterexample := {
    traj := fun i t ↦ match i with | ⟨0, _⟩ => f0 t | ⟨1, _⟩ => f1 t | ⟨2, _⟩ => f2 t
    init := fun i ↦ by fin_cases i <;> simp [brCounterexample, f0, f1, f2]
    speed_bound := fun i ↦ match i with | ⟨0, _⟩ => hf0 | ⟨1, _⟩ => hf1 | ⟨2, _⟩ => hf2 }
  have hm0_a : HasMessage s 0 (421 / 2600) :=
    .wait 0 (by norm_num) (.source 0 (1 / 2000) (by norm_num) (by simp [s, f0]; norm_num))
  have hm0_T : HasMessage s 0 (21407 / 26000) := .wait 0 (by norm_num) hm0_a
  have hmeet01 : s.traj 0 (421 / 2600) = s.traj 1 (421 / 2600) := by simp [s, f0, f1]; norm_num
  have hm1_b : HasMessage s 1 (1242 / 3055) := .wait 1 (by norm_num) (.relay hm0_a hmeet01)
  have hmeet12 : s.traj 1 (1242 / 3055) = s.traj 2 (1242 / 3055) := by simp [s, f1, f2]; norm_num
  have hm2_T : HasMessage s 2 (21407 / 26000) := .wait 2 (by norm_num) (.relay hm1_b hmeet12)
  have hopt_le : optBroadcast brCounterexample ≤ 21407 / 26000 :=
    optBroadcast_le (solvesBroadcast_iff.mpr ⟨by norm_num,
      ⟨21407 / 26000, le_rfl, delivered_iff.mpr ⟨2, hm2_T, by simp [s, f2]; norm_num⟩⟩,
      ⟨21407 / 26000, le_rfl, delivered_iff.mpr ⟨0, hm0_T, by simp [s, f0]; norm_num⟩⟩⟩)
  exact ⟨hi, hd, hAlg, hopt_le, by linarith⟩

/-- **Refutation of Theorem 4.4 (`thm:br_online`, `main.tex:1001`)**: Algorithm 4 does *not*
achieve competitive ratio `≤ 9 / 5` for general `n ≥ 3` (even under all standing hypotheses
`0 < n`, `OnSymmInterval r`, `DistinctPos r`). -/
theorem thm_br_online_refuted :
    ¬ (∀ (n : ℕ) (r : Fin n → Robot) (hn : 0 < n),
      OnSymmInterval r → DistinctPos r →
      brOnlineTime r hn ≤ (9 / 5 : ℝ) * optBroadcast r) := by
  intro hall
  obtain ⟨hi, hd, _, _, hstrict⟩ := brCounterexample_spec
  have h := hall 3 brCounterexample (by omega) hi hd
  linarith

end Papers.arxiv_2105_03545

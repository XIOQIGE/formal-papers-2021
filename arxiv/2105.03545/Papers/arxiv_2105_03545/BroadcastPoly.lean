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

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 4.2 Exact `O(1)` 2D Linear-Polygon Feasibility

This module implements the exact `O(1)` 2D affine feasibility test used by the Section 4.2
Broadcast decision procedure (`BroadcastDecision.lean`) to test whether a shared robot `w` can
hand off to a robot `z` (or deliver directly to `+1`) while returning to the origin by its return
deadline `tRet`.

## Main definitions

- `evalAff`, `maxAff`, `minAff`, `pairCrossings`, `affinePolyFeasible`: general exact feasibility
  test for `∃ t ∈ [tLo, tHi], max_{l ∈ ls} l(t) ≤ min_{u ∈ us} u(t)` via endpoints and pairwise
  slope intersections.
- `canWHandToZ`: `O(1)` 2D polygon test (4 lower lines vs. 3 upper lines) for handoff from `w` to
  `z`.
- `canWDeliverToOne`: `O(1)` test for direct delivery to `+1` by `w`.

## Main results

- `affinePolyFeasible_iff`: exact iff characterization of `affinePolyFeasible`.
- `canWHandToZ_iff`, `canWDeliverToOne_iff`: exact iff characterizations of `canWHandToZ` and
  `canWDeliverToOne`.
-/

public section

namespace Papers.arxiv_2105_03545

/-- Evaluate an affine function `line = (a, b)` at `t`: `a * t + b`. -/
def evalAff (line : ℝ × ℝ) (t : ℝ) : ℝ :=
  line.1 * t + line.2

/-- Maximum of a nonempty list of affine functions at `t` (returns `0` on `[]`). -/
noncomputable def maxAff : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [l], t => evalAff l t
  | l :: ls, t => max (evalAff l t) (maxAff ls t)

/-- Minimum of a nonempty list of affine functions at `t` (returns `0` on `[]`). -/
noncomputable def minAff : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [u], t => evalAff u t
  | u :: us, t => min (evalAff u t) (minAff us t)

private theorem le_maxAff {ls : List (ℝ × ℝ)} {l : ℝ × ℝ} (h : l ∈ ls) (t : ℝ) :
    evalAff l t ≤ maxAff ls t := by
  induction ls with
  | nil => cases h
  | cons a tl ih =>
    cases tl with
    | nil => rw [List.mem_singleton.mp h]; exact le_rfl
    | cons b tl' =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact le_max_left _ _
      · exact le_trans (ih h') (le_max_right _ _)

private theorem exists_eq_maxAff {ls : List (ℝ × ℝ)} (hne : ls ≠ []) (t : ℝ) :
    ∃ l ∈ ls, maxAff ls t = evalAff l t := by
  induction ls with
  | nil => exact False.elim (hne rfl)
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨a, List.mem_cons_self, rfl⟩
    | cons b tl' =>
      obtain ⟨l, hl, heq⟩ := ih (List.cons_ne_nil _ _)
      rcases le_total (evalAff a t) (maxAff (b :: tl') t) with hle | hle
      · refine ⟨l, List.mem_cons_of_mem _ hl, ?_⟩
        change max (evalAff a t) (maxAff (b :: tl') t) = evalAff l t
        rw [max_eq_right hle, heq]
      · refine ⟨a, List.mem_cons_self, ?_⟩
        change max (evalAff a t) (maxAff (b :: tl') t) = evalAff a t
        rw [max_eq_left hle]

private theorem minAff_le {us : List (ℝ × ℝ)} {u : ℝ × ℝ} (h : u ∈ us) (t : ℝ) :
    minAff us t ≤ evalAff u t := by
  induction us with
  | nil => cases h
  | cons a tl ih =>
    cases tl with
    | nil => rw [List.mem_singleton.mp h]; exact le_rfl
    | cons b tl' =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih h')

private theorem exists_eq_minAff {us : List (ℝ × ℝ)} (hne : us ≠ []) (t : ℝ) :
    ∃ u ∈ us, minAff us t = evalAff u t := by
  induction us with
  | nil => exact False.elim (hne rfl)
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨a, List.mem_cons_self, rfl⟩
    | cons b tl' =>
      obtain ⟨u, hu, heq⟩ := ih (List.cons_ne_nil _ _)
      rcases le_total (evalAff a t) (minAff (b :: tl') t) with hle | hle
      · refine ⟨a, List.mem_cons_self, ?_⟩
        change min (evalAff a t) (minAff (b :: tl') t) = evalAff a t
        rw [min_eq_left hle]
      · refine ⟨u, List.mem_cons_of_mem _ hu, ?_⟩
        change min (evalAff a t) (minAff (b :: tl') t) = evalAff u t
        rw [min_eq_right hle, heq]

/-- All pairwise intersection `t`-coordinates of lines with distinct slopes in a list. -/
noncomputable def pairCrossings : List (ℝ × ℝ) → List ℝ
  | [] => []
  | l :: ls =>
    (ls.filterMap (fun l' ↦
      if l.1 = l'.1 then none else some ((l'.2 - l.2) / (l.1 - l'.1)))) ++
    pairCrossings ls

private theorem mem_pairCrossings {l₁ l₂ : ℝ × ℝ} {ls : List (ℝ × ℝ)}
    (h1 : l₁ ∈ ls) (h2 : l₂ ∈ ls) (hne : l₁.1 ≠ l₂.1) :
    (l₂.2 - l₁.2) / (l₁.1 - l₂.1) ∈ pairCrossings ls := by
  induction ls with
  | nil => cases h1
  | cons a tl ih =>
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · exact False.elim (hne rfl)
    · apply List.mem_append_left
      exact List.mem_filterMap.mpr ⟨l₂, h2', by simp [hne]⟩
    · apply List.mem_append_left
      have hne' : l₂.1 ≠ l₁.1 := Ne.symm hne
      have heq : (l₁.2 - l₂.2) / (l₂.1 - l₁.1) = (l₂.2 - l₁.2) / (l₁.1 - l₂.1) := by
        have h1s : l₂.1 - l₁.1 ≠ 0 := sub_ne_zero.mpr hne'
        have h2s : l₁.1 - l₂.1 ≠ 0 := sub_ne_zero.mpr hne
        field_simp [h1s, h2s]; ring
      exact List.mem_filterMap.mpr ⟨l₁, h1', by simp [hne', heq]⟩
    · exact List.mem_append_right _ (ih h1' h2')

/-- Exact feasibility test for `∃ t ∈ [tLo, tHi], maxAff ls t ≤ minAff us t` by evaluating at
endpoints `tLo`, `tHi` and all pairwise line crossings of `ls` and `us`. -/
noncomputable def affinePolyFeasible (tLo tHi : ℝ) (ls us : List (ℝ × ℝ)) : Bool :=
  let cands := [tLo, tHi] ++ pairCrossings ls ++ pairCrossings us
  cands.any (fun t ↦ decide (tLo ≤ t ∧ t ≤ tHi ∧ maxAff ls t ≤ minAff us t))

private theorem exists_list_max_le {K : List ℝ} {t₀ : ℝ}
    (hex : ∃ x ∈ K, x ≤ t₀) :
    ∃ tL ∈ K, tL ≤ t₀ ∧ ∀ x ∈ K, x ≤ t₀ → x ≤ tL := by
  induction K with
  | nil => obtain ⟨_, hm, _⟩ := hex; cases hm
  | cons a tl ih =>
    by_cases ha : a ≤ t₀
    · by_cases htl : ∃ x ∈ tl, x ≤ t₀
      · obtain ⟨m, hm, hmle, hmax⟩ := ih htl
        rcases le_total a m with hle | hle
        · refine ⟨m, List.mem_cons_of_mem _ hm, hmle, fun x hx hxt ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hle
          · exact hmax x hx' hxt
        · refine ⟨a, List.mem_cons_self, ha, fun x hx hxt ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_rfl
          · exact le_trans (hmax x hx' hxt) hle
      · refine ⟨a, List.mem_cons_self, ha, fun x hx hxt ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact False.elim (htl ⟨x, hx', hxt⟩)
    · have htl : ∃ x ∈ tl, x ≤ t₀ := by
        obtain ⟨x, hx, hxt⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact False.elim (ha hxt)
        · exact ⟨x, hx', hxt⟩
      obtain ⟨m, hm, hmle, hmax⟩ := ih htl
      refine ⟨m, List.mem_cons_of_mem _ hm, hmle, fun x hx hxt ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact False.elim (ha hxt)
      · exact hmax x hx' hxt

private theorem exists_list_min_ge {K : List ℝ} {t₀ : ℝ}
    (hex : ∃ x ∈ K, t₀ ≤ x) :
    ∃ tR ∈ K, t₀ ≤ tR ∧ ∀ x ∈ K, t₀ ≤ x → tR ≤ x := by
  obtain ⟨m, hm, hmle, hmax⟩ :=
    exists_list_max_le (K := K.map Neg.neg) (t₀ := -t₀) (by
      obtain ⟨x, hx, hxt⟩ := hex
      exact ⟨-x, List.mem_map.mpr ⟨x, hx, rfl⟩, by linarith⟩)
  obtain ⟨tR, htR, rfl⟩ := List.mem_map.mp hm
  refine ⟨tR, htR, by linarith, fun x hx hxt ↦ ?_⟩
  have h1 := hmax (-x) (List.mem_map.mpr ⟨x, hx, rfl⟩) (by linarith)
  linarith

/-- Exact equivalence between `affinePolyFeasible` and existence of `(t, m)` satisfying all
lower/upper affine inequalities on `[tLo, tHi]`. -/
theorem affinePolyFeasible_iff {tLo tHi : ℝ} {ls us : List (ℝ × ℝ)}
    (hls : ls ≠ []) (hus : us ≠ []) :
    affinePolyFeasible tLo tHi ls us = true ↔
      ∃ t m : ℝ, tLo ≤ t ∧ t ≤ tHi ∧
        (∀ l ∈ ls, evalAff l t ≤ m) ∧ (∀ u ∈ us, m ≤ evalAff u t) := by
  set cands := [tLo, tHi] ++ pairCrossings ls ++ pairCrossings us
  constructor
  · intro h
    simp only [affinePolyFeasible, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨t, _, hlo, hhi, hle⟩ := h
    exact ⟨t, maxAff ls t, hlo, hhi, fun l hl ↦ le_maxAff hl t,
      fun u hu ↦ le_trans hle (minAff_le hu t)⟩
  · rintro ⟨t₀, m₀, hlo, hhi, hl_all, hu_all⟩
    simp only [affinePolyFeasible, List.any_eq_true, decide_eq_true_eq]
    have htLo_mem : tLo ∈ cands := by simp [cands]
    have htHi_mem : tHi ∈ cands := by simp [cands]
    obtain ⟨tL, htL_mem, htL_le, htL_max⟩ := exists_list_max_le ⟨tLo, htLo_mem, hlo⟩
    obtain ⟨tR, htR_mem, htR_ge, htR_min⟩ := exists_list_min_ge ⟨tHi, htHi_mem, hhi⟩
    have htL_lo : tLo ≤ tL := htL_max tLo htLo_mem hlo
    have htR_hi : tR ≤ tHi := htR_min tHi htHi_mem hhi
    have hno_between : ∀ x ∈ cands, ¬(tL < x ∧ x < tR) := by
      intro x hx ⟨h1, h2⟩
      rcases le_total x t₀ with hle | hle
      · linarith [htL_max x hx hle]
      · linarith [htR_min x hx hle]
    by_cases heq : tL = tR
    · have ht0_eq : t₀ = tL := le_antisymm (heq ▸ htR_ge) htL_le
      refine ⟨tL, htL_mem, htL_lo, le_trans (le_of_eq heq) htR_hi, ?_⟩
      obtain ⟨l, hl, hlm⟩ := exists_eq_maxAff hls tL
      obtain ⟨u, hu, hum⟩ := exists_eq_minAff hus tL
      rw [hlm, hum, ← ht0_eq]
      exact le_trans (hl_all l hl) (hu_all u hu)
    · have hlt : tL < tR := lt_of_le_of_ne (le_trans htL_le htR_ge) heq
      set tMid := (tL + tR) / 2
      have hMid_lo : tL < tMid := by simp only [tMid]; linarith
      have hMid_hi : tMid < tR := by simp only [tMid]; linarith
      obtain ⟨lStar, hlStar_mem, hlStar_eq⟩ := exists_eq_maxAff hls tMid
      obtain ⟨uStar, huStar_mem, huStar_eq⟩ := exists_eq_minAff hus tMid
      have hl_dom : ∀ l ∈ ls, ∀ t : ℝ, tL ≤ t → t ≤ tR → evalAff l t ≤ evalAff lStar t := by
        intro l hl t h1 h2
        by_contra hgt
        have hgt' : evalAff lStar t < evalAff l t := not_le.mp hgt
        have hmid_le : evalAff l tMid ≤ evalAff lStar tMid := by
          rw [← hlStar_eq]; exact le_maxAff hl tMid
        have hne_slope : l.1 ≠ lStar.1 := by
          intro heq_s
          simp only [evalAff, heq_s] at hgt' hmid_le
          linarith
        set tc := (lStar.2 - l.2) / (l.1 - lStar.1)
        have htc_mem : tc ∈ cands := by
          simp only [cands]
          exact List.mem_append_left _
            (List.mem_append_right _ (mem_pairCrossings hl hlStar_mem hne_slope))
        have htc_eq : (l.1 - lStar.1) * tc = lStar.2 - l.2 := by
          simp only [tc]; field_simp [sub_ne_zero.mpr hne_slope]
        have htc_in : tL < tc ∧ tc < tR := by
          simp only [evalAff] at hgt' hmid_le
          rcases lt_or_gt_of_ne hne_slope with hs | hs <;> constructor <;> nlinarith
        exact hno_between tc htc_mem htc_in
      have hu_dom : ∀ u ∈ us, ∀ t : ℝ, tL ≤ t → t ≤ tR → evalAff uStar t ≤ evalAff u t := by
        intro u hu t h1 h2
        by_contra hgt
        have hgt' : evalAff u t < evalAff uStar t := not_le.mp hgt
        have hmid_le : evalAff uStar tMid ≤ evalAff u tMid := by
          rw [← huStar_eq]; exact minAff_le hu tMid
        have hne_slope : u.1 ≠ uStar.1 := by
          intro heq_s
          simp only [evalAff, heq_s] at hgt' hmid_le
          linarith
        set tc := (uStar.2 - u.2) / (u.1 - uStar.1)
        have htc_mem : tc ∈ cands := by
          simp only [cands]
          exact List.mem_append_right _ (mem_pairCrossings hu huStar_mem hne_slope)
        have htc_eq : (u.1 - uStar.1) * tc = uStar.2 - u.2 := by
          simp only [tc]; field_simp [sub_ne_zero.mpr hne_slope]
        have htc_in : tL < tc ∧ tc < tR := by
          simp only [evalAff] at hgt' hmid_le
          rcases lt_or_gt_of_ne hne_slope with hs | hs <;> constructor <;> nlinarith
        exact hno_between tc htc_mem htc_in
      have h0_le : evalAff lStar t₀ ≤ evalAff uStar t₀ :=
        le_trans (hl_all lStar hlStar_mem) (hu_all uStar huStar_mem)
      have hend : evalAff lStar tL ≤ evalAff uStar tL ∨ evalAff lStar tR ≤ evalAff uStar tR := by
        by_contra hboth
        push Not at hboth
        simp only [evalAff] at h0_le hboth
        have h1 : (tR - t₀) * (uStar.1 * tL + uStar.2 - (lStar.1 * tL + lStar.2)) +
            (t₀ - tL) * (uStar.1 * tR + uStar.2 - (lStar.1 * tR + lStar.2)) =
            (tR - tL) * (uStar.1 * t₀ + uStar.2 - (lStar.1 * t₀ + lStar.2)) := by ring
        have hnegL : uStar.1 * tL + uStar.2 - (lStar.1 * tL + lStar.2) < 0 := by linarith
        have hnegR : uStar.1 * tR + uStar.2 - (lStar.1 * tR + lStar.2) < 0 := by linarith
        have hnn0 : 0 ≤ (tR - tL) * (uStar.1 * t₀ + uStar.2 - (lStar.1 * t₀ + lStar.2)) :=
          mul_nonneg (by linarith) (by linarith)
        rcases eq_or_lt_of_le htL_le with rfl | hlt1
        · have hltR : 0 < tR - tL := sub_pos.mpr hlt
          have hprod : (tR - tL) * (uStar.1 * tL + uStar.2 - (lStar.1 * tL + lStar.2)) < 0 :=
            mul_neg_of_pos_of_neg hltR hnegL
          linarith
        · have hterm1 : (tR - t₀) * (uStar.1 * tL + uStar.2 - (lStar.1 * tL + lStar.2)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hnegL.le
          have hterm2 : (t₀ - tL) * (uStar.1 * tR + uStar.2 - (lStar.1 * tR + lStar.2)) < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.mpr hlt1) hnegR
          linarith
      rcases hend with hL_ok | hR_ok
      · refine ⟨tL, htL_mem, htL_lo, le_trans hlt.le htR_hi, ?_⟩
        obtain ⟨l, hl, hlm⟩ := exists_eq_maxAff hls tL
        obtain ⟨u, hu, hum⟩ := exists_eq_minAff hus tL
        rw [hlm, hum]
        exact le_trans (hl_dom l hl tL le_rfl hlt.le)
          (le_trans hL_ok (hu_dom u hu tL le_rfl hlt.le))
      · refine ⟨tR, htR_mem, le_trans htL_lo hlt.le, htR_hi, ?_⟩
        obtain ⟨l, hl, hlm⟩ := exists_eq_maxAff hls tR
        obtain ⟨u, hu, hum⟩ := exists_eq_minAff hus tR
        rw [hlm, hum]
        exact le_trans (hl_dom l hl tR hlt.le le_rfl)
          (le_trans hR_ok (hu_dom u hu tR hlt.le le_rfl))

/-- Exact `O(1)` 2D linear-polygon test for whether shared robot `w` (entering at `(tW, mW)` with
speed `vw` and return-to-origin deadline `tRet`) can hand off to robot `z` (`(pz, vz)`) at some
`(t, m)` with `t ∈ [max 0 tW, min tRet Tz]` and `m ≥ 0` so that `z` can reach `(X, Tz)`. -/
noncomputable def canWHandToZ (tW mW vw tRet pz vz X Tz : ℝ) : Bool :=
  affinePolyFeasible (max 0 tW) (min tRet Tz)
    [(0, 0), (-vw, mW + vw * tW), (-vz, pz), (vz, X - vz * Tz)]
    [(vw, mW - vw * tW), (-vw, vw * tRet), (vz, pz)]

/-- Exact iff characterization of `canWHandToZ`. -/
theorem canWHandToZ_iff (tW mW vw tRet pz vz X Tz : ℝ) :
    canWHandToZ tW mW vw tRet pz vz X Tz = true ↔
      ∃ t m : ℝ,
        0 ≤ t ∧ tW ≤ t ∧ t ≤ tRet ∧ t ≤ Tz ∧
        0 ≤ m ∧ |m - mW| ≤ vw * (t - tW) ∧ m ≤ vw * (tRet - t) ∧
        |m - pz| ≤ vz * t ∧ X - m ≤ vz * (Tz - t) := by
  unfold canWHandToZ
  rw [affinePolyFeasible_iff (by simp) (by simp)]
  constructor
  · rintro ⟨t, m, hlo, hhi, h1, h2⟩
    have hlo' := max_le_iff.mp hlo
    have hhi' := le_min_iff.mp hhi
    have hl0 := h1 (0, 0) (by simp); simp only [evalAff] at hl0
    have hl1 := h1 (-vw, mW + vw * tW) (by simp); simp only [evalAff] at hl1
    have hl2 := h1 (-vz, pz) (by simp); simp only [evalAff] at hl2
    have hl3 := h1 (vz, X - vz * Tz) (by simp); simp only [evalAff] at hl3
    have hu0 := h2 (vw, mW - vw * tW) (by simp); simp only [evalAff] at hu0
    have hu1 := h2 (-vw, vw * tRet) (by simp); simp only [evalAff] at hu1
    have hu2 := h2 (vz, pz) (by simp); simp only [evalAff] at hu2
    refine ⟨t, m, hlo'.1, hlo'.2, hhi'.1, hhi'.2, by linarith,
      abs_le.mpr ⟨by linarith, by linarith⟩, by linarith,
      abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨t, m, ht0, htw, htR, htZ, hm0, hwm, hret, hzm, hX⟩
    have hw_abs := abs_le.mp hwm
    have hz_abs := abs_le.mp hzm
    refine ⟨t, m, max_le ht0 htw, le_min htR htZ, ?_, ?_⟩
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> simp only [evalAff] <;> linarith
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp only [evalAff] <;> linarith

/-- Exact `O(1)` test for whether shared robot `w` (entering at `(tW, mW)` with speed `vw` and
return-to-origin deadline `tRet`) can deliver directly to `+1` by `T` and still return to `0` by
`tRet` (allowing `mW ≥ 1`, in which case delivery to `1` occurs by `tW`). -/
noncomputable def canWDeliverToOne (tW mW vw tRet T : ℝ) : Bool :=
  let t1 := tW + max 0 (1 - mW) / vw
  decide (0 ≤ tW ∧ t1 ≤ T ∧ t1 + 1 / vw ≤ tRet)

/-- Exact iff characterization of `canWDeliverToOne` when `0 < vw`. -/
theorem canWDeliverToOne_iff {tW mW vw tRet T : ℝ} (hvw : 0 < vw) :
    canWDeliverToOne tW mW vw tRet T = true ↔
      0 ≤ tW ∧
      (∃ t₁ : ℝ, tW ≤ t₁ ∧ t₁ ≤ T ∧ 1 - mW ≤ vw * (t₁ - tW) ∧ t₁ + 1 / vw ≤ tRet) := by
  simp only [canWDeliverToOne, decide_eq_true_eq]
  constructor
  · rintro ⟨htW, ht1T, ht1R⟩
    refine ⟨htW, tW + max 0 (1 - mW) / vw, ?_, ht1T, ?_, ht1R⟩
    · linarith [div_nonneg (le_max_left (0 : ℝ) (1 - mW)) hvw.le]
    · have h1 : vw * (tW + max 0 (1 - mW) / vw - tW) = max 0 (1 - mW) := by
        ring_nf; field_simp [hvw.ne']
      rw [h1]; exact le_max_right _ _
  · rintro ⟨htW, t₁, hle, ht1T, hreach, ht1R⟩
    have hdiv : max 0 (1 - mW) / vw ≤ t₁ - tW := by
      rw [div_le_iff₀ hvw]
      exact max_le (mul_nonneg (sub_nonneg.mpr hle) hvw.le) (by linarith)
    exact ⟨htW, by linarith, by linarith⟩

end Papers.arxiv_2105_03545

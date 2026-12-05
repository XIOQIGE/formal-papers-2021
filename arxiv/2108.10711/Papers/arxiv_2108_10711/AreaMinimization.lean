module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Nöllenburg, Anaïs Villedieu, Jules
   Wulms, "Layered Area-Proportional Rectangle Contact Representations", arXiv:2108.10711,
   https://arxiv.org/abs/2108.10711. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10711.AreaFlowNet
public import Papers.arxiv_2108_10711.Compactification
public import Papers.arxiv_2108_10711.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.OrderClosed

/-!
# Area Minimization via Network Flow: Repaired Theorem 1 and Witnesses

Completion of Section 2 (`main.tex:141–179`) and Appendix A (`main.tex:265–286`) of
*Layered Area-Proportional Rectangle Contact Representations* (`arXiv:2108.10711`).

## Main definitions

* `Papers.arxiv_2108_10711.flowOfRepr`: 1D interval-overlap coupling mapping any valid
  representation fitting inside `[0, B]` to a feasible flow in `areaNetwork G B`.
* `Papers.arxiv_2108_10711.flowCounterexampleGraph`: 6-vertex, 2-layer graph showing that the
  source supply `b(s) = w_max · K` (`main.tex:145, 163, 269`) can yield an infeasible network even
  when a valid zero-gap representation exists.
* `Papers.arxiv_2108_10711.positiveGapWitnessGraph`: non-degenerate witness with positive
  minimum total gap length `9`.

## Main results

* `Papers.arxiv_2108_10711.flowOfRepr_cost`: the cost of `flowOfRepr R hValid hBox` equals
  `R.totalGapLength`.
* `Papers.arxiv_2108_10711.exists_feasibleAreaFlow_iff_exists_validRepr_fitsInBox`: exact
  bounding-box feasibility equivalence for any supply `B : ℝ` (`main.tex:174–179`).
* `Papers.arxiv_2108_10711.exists_minCostAreaFlow`: existence of a minimum-cost flow for any
  supply `B ≥ G.totalWidth`.
* `Papers.arxiv_2108_10711.theorem_flow_repaired`: repaired Theorem 1 (`thm:flow`,
  `main.tex:157–159`) for any supply `B ≥ G.totalWidth`.
* `Papers.arxiv_2108_10711.flowCounterexample_infeasible_original`: infeasibility of the
  unrepaired supply `b(s) = w_max · K`.
* `Papers.arxiv_2108_10711.literalNoFalseAdj_zeroGap_exists`: without `F_L`/`F_R` constraints,
  every layered graph trivially admits a literal no-false-adjacency zero-gap representation.
* `Papers.arxiv_2108_10711.positiveGapWitness_minCost`: joint non-vacuity witness with
  minimum flow cost `9 > 0`.
-/

public section

namespace Papers.arxiv_2108_10711

open Finset

/-! ### 1D overlap coupling `flowOfRepr` (Valid representation in `[0, B]` → Feasible flow) -/

/-- Length of intersection `[a₁, a₂] ∩ [b₁, b₂]` of two intervals. -/
private def intervalOverlap (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  max 0 (min a₂ b₂ - max a₁ b₁)

private lemma intervalOverlap_eq_clamp_sub {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    intervalOverlap a₁ a₂ b₁ b₂ =
      min a₂ (max a₁ b₂) - min a₂ (max a₁ b₁) := by
  dsimp [intervalOverlap]
  rcases le_total b₂ a₁ with h1 | h1
  · have h1' : b₁ ≤ a₁ := le_trans hb h1
    rw [max_eq_left h1, max_eq_left h1', min_eq_right ha, sub_self, max_eq_left]
    have hm1 : min a₂ b₂ ≤ b₂ := min_le_right _ _
    have hm2 : a₁ ≤ max a₁ b₁ := le_max_left _ _
    linarith
  · rcases le_total a₂ b₁ with h2 | h2
    · have h2' : a₂ ≤ b₂ := le_trans h2 hb
      have hmax1 : a₁ ≤ b₁ := le_trans ha h2
      have hmax2 : a₁ ≤ b₂ := le_trans ha h2'
      rw [max_eq_right hmax1, max_eq_right hmax2, min_eq_left h2, min_eq_left h2', sub_self,
        max_eq_left]
      have hm1 : min a₂ b₂ ≤ a₂ := min_le_left _ _
      have hm2 : b₁ ≤ max a₁ b₁ := le_max_right _ _
      linarith
    · rw [max_eq_right h1, min_eq_right (max_le ha h2), max_eq_right]
      exact sub_nonneg.2 (le_min (max_le ha h2) (max_le h1 hb))

private lemma sum_intervalOverlap_right {q : ℕ} {a₁ a₂ B : ℝ} (ha0 : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (haB : a₂ ≤ B) (v : Fin (q + 1) → ℝ) (hv0 : v 0 = 0) (hvq : v (Fin.last q) = B)
    (hvm : ∀ k : Fin q, v k.castSucc ≤ v k.succ) :
    (∑ k : Fin q, intervalOverlap a₁ a₂ (v k.castSucc) (v k.succ)) = a₂ - a₁ := by
  have htele : ∀ (r : ℕ) (hr : r ≤ q),
      (∑ k : Fin r,
        (min a₂ (max a₁ (v ⟨k.1 + 1, by omega⟩)) - min a₂ (max a₁ (v ⟨k.1, by omega⟩)))) =
      min a₂ (max a₁ (v ⟨r, by omega⟩)) - min a₂ (max a₁ (v 0)) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      have hcast :
          (∑ k : Fin r,
            (min a₂ (max a₁ (v ⟨k.castSucc.1 + 1, by omega⟩)) -
             min a₂ (max a₁ (v ⟨k.castSucc.1, by omega⟩)))) =
          ∑ k : Fin r,
            (min a₂ (max a₁ (v ⟨k.1 + 1, by omega⟩)) -
             min a₂ (max a₁ (v ⟨k.1, by omega⟩))) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [Fin.val_castSucc]
      rw [hcast, hprev]
      simp only [Fin.val_last]
      ring
  have hsum : (∑ k : Fin q, intervalOverlap a₁ a₂ (v k.castSucc) (v k.succ)) =
      ∑ k : Fin q,
        (min a₂ (max a₁ (v ⟨k.1 + 1, by omega⟩)) - min a₂ (max a₁ (v ⟨k.1, by omega⟩))) :=
    Finset.sum_congr rfl fun k _ ↦ intervalOverlap_eq_clamp_sub ha (hvm k)
  rw [hsum, htele q le_rfl, hv0]
  have hlast : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) = Fin.last q := rfl
  rw [hlast, hvq, max_eq_right (le_trans ha haB), min_eq_left haB, max_eq_left ha0, min_eq_right ha]

private lemma intervalOverlap_comm (a₁ a₂ b₁ b₂ : ℝ) :
    intervalOverlap a₁ a₂ b₁ b₂ = intervalOverlap b₁ b₂ a₁ a₂ := by
  dsimp [intervalOverlap]
  rw [min_comm a₂ b₂, max_comm a₁ b₁]

/-- Slot boundary points `0 = b₀ ≤ b₁ ≤ ... ≤ b_{2 n_i + 1} = B` for a representation `R`
fitting inside `[0, B]`. -/
private def slotBound {G : LayeredGraph} (R : Representation G) (B : ℝ)
    (i : Fin G.numLayers) (k : Fin (2 * G.layerSize i + 2)) : ℝ :=
  if h0 : k.1 = 0 then 0
  else if hlast : k.1 = 2 * G.layerSize i + 1 then B
  else if hodd : k.1 % 2 = 1 then R.x ⟨i, ⟨k.1 / 2, by omega⟩⟩
  else R.rightX ⟨i, ⟨(k.1 - 1) / 2, by omega⟩⟩

private lemma slotBound_odd {G : LayeredGraph} (R : Representation G) (B : ℝ)
    (i : Fin G.numLayers) (j : Fin (G.layerSize i)) :
    slotBound R B i ⟨2 * j.1 + 1, by omega⟩ = R.x ⟨i, j⟩ := by
  have h1 : 2 * j.1 + 1 ≠ 0 := by omega
  have h2 : 2 * j.1 + 1 ≠ 2 * G.layerSize i + 1 := by omega
  have h3 : (2 * j.1 + 1) % 2 = 1 := by omega
  simp only [slotBound, h1, h2, h3, ↓reduceDIte]
  congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))

private lemma slotBound_even {G : LayeredGraph} (R : Representation G) (B : ℝ)
    (i : Fin G.numLayers) (j : Fin (G.layerSize i)) :
    slotBound R B i ⟨2 * j.1 + 2, by omega⟩ = R.rightX ⟨i, j⟩ := by
  have h1 : 2 * j.1 + 2 ≠ 0 := by omega
  have h2 : 2 * j.1 + 2 ≠ 2 * G.layerSize i + 1 := by omega
  have h3 : (2 * j.1 + 2) % 2 ≠ 1 := by omega
  simp only [slotBound, h1, h2, h3, ↓reduceDIte]
  congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))

private lemma slotBound_mono {G : LayeredGraph} {R : Representation G} {B : ℝ}
    (hValid : R.IsValid) (hBox : R.FitsInBox B)
    (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)) :
    slotBound R B i a.castSucc ≤ slotBound R B i a.succ := by
  have hbox := (Representation.fitsInBox_iff R B).1 hBox
  have hov := (Representation.noHorizOverlap_iff R).1 hValid.noHorizOverlap
  by_cases ha0 : a.1 = 0
  · have h2 : (0 : ℕ) + 1 ≠ 2 * G.layerSize i + 1 := by have := G.layerSize_pos i; omega
    dsimp [slotBound, Fin.castSucc, Fin.succ]
    simp only [ha0, h2, ↓reduceDIte]
    exact (hbox _).1
  · by_cases haLast : a.1 = 2 * G.layerSize i
    · have h1 : a.1 ≠ 2 * G.layerSize i + 1 := by omega
      have h2 : a.1 % 2 ≠ 1 := by omega
      have h4 : a.1 + 1 = 2 * G.layerSize i + 1 := by omega
      dsimp [slotBound, Fin.castSucc, Fin.succ]
      simp only [ha0, h1, h2, h4, ↓reduceDIte]
      exact (hbox _).2
    · by_cases hodd : a.1 % 2 = 1
      · have h1 : a.1 ≠ 2 * G.layerSize i + 1 := by omega
        have h3 : a.1 + 1 ≠ 2 * G.layerSize i + 1 := by omega
        have h4 : (a.1 + 1) % 2 ≠ 1 := by omega
        dsimp [slotBound, Fin.castSucc, Fin.succ]
        simp only [ha0, h1, hodd, h3, h4, ↓reduceDIte]
        rw [Representation.rightX_eq]
        linarith [G.vWidth_pos ⟨i, ⟨a.1 / 2, by omega⟩⟩]
      · have h1 : a.1 ≠ 2 * G.layerSize i + 1 := by omega
        have h3 : a.1 + 1 ≠ 2 * G.layerSize i + 1 := by omega
        have h4 : (a.1 + 1) % 2 = 1 := by omega
        dsimp [slotBound, Fin.castSucc, Fin.succ]
        simp only [ha0, h1, hodd, h3, h4, ↓reduceDIte]
        let e : G.HorizEdge := ⟨i, ⟨(a.1 - 1) / 2, by omega⟩⟩
        have he := hov e
        rw [LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk] at he
        convert he using 2
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [e]; omega)))

private lemma slotBound_mono_le {G : LayeredGraph} {R : Representation G} {B : ℝ}
    (hValid : R.IsValid) (hBox : R.FitsInBox B) (i : Fin G.numLayers)
    {p q : Fin (2 * G.layerSize i + 2)} (hpq : p.1 ≤ q.1) :
    slotBound R B i p ≤ slotBound R B i q := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  induction q with
  | zero =>
    have : p = 0 := Nat.le_zero.mp hpq
    subst this; exact le_rfl
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (Nat.le_of_lt_succ hlt))
        (slotBound_mono hValid hBox i ⟨q, by omega⟩)

private lemma slotBound_ge_zero {G : LayeredGraph} {R : Representation G} {B : ℝ}
    (hValid : R.IsValid) (hBox : R.FitsInBox B)
    (i : Fin G.numLayers) (k : Fin (2 * G.layerSize i + 2)) :
    0 ≤ slotBound R B i k := by
  have h0 : slotBound R B i 0 = 0 := by simp [slotBound]
  rw [← h0]
  exact slotBound_mono_le hValid hBox i (Nat.zero_le k.1)

private lemma slotBound_le_B {G : LayeredGraph} {R : Representation G} {B : ℝ}
    (hValid : R.IsValid) (hBox : R.FitsInBox B)
    (i : Fin G.numLayers) (k : Fin (2 * G.layerSize i + 2)) :
    slotBound R B i k ≤ B := by
  have hlast : slotBound R B i ⟨2 * G.layerSize i + 1, by omega⟩ = B := by simp [slotBound]
  exact le_trans
    (slotBound_mono_le hValid hBox i (q := ⟨2 * G.layerSize i + 1, by omega⟩)
      (Nat.le_of_lt_succ k.2))
    (le_of_eq hlast)

private lemma slotBound_diff_rect {G : LayeredGraph} (R : Representation G) (B : ℝ)
    (i : Fin G.numLayers) (j : Fin (G.layerSize i)) :
    slotBound R B i ⟨2 * j.1 + 2, by omega⟩ - slotBound R B i ⟨2 * j.1 + 1, by omega⟩ =
      G.width i j := by
  rw [slotBound_even, slotBound_odd, Representation.rightX_eq, LayeredGraph.vWidth_mk]
  ring

private lemma slotBound_diff_gap {G : LayeredGraph} (R : Representation G) (B : ℝ)
    (e : G.HorizEdge) :
    slotBound R B e.1 ⟨2 * e.2.1 + 3, by have := G.layerSize_pos e.1; omega⟩ -
      slotBound R B e.1 ⟨2 * e.2.1 + 2, by have := G.layerSize_pos e.1; omega⟩ =
      R.gapWidth e := by
  rcases e with ⟨i, j⟩
  have hpos := G.layerSize_pos i
  have h1 : (⟨2 * j.1 + 3, by omega⟩ : Fin (2 * G.layerSize i + 2)) =
      ⟨2 * (j.1 + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1, slotBound_odd R B i ⟨j.1 + 1, by omega⟩, slotBound_even R B i ⟨j.1, by omega⟩,
    Representation.gapWidth_eq, LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk]

/-- Support lemma for 1D interval overlaps: outside `[slotLoAt, slotHiAt]`, the overlap is `0`. -/
private lemma intervalOverlap_slot_eq_zero_of_not_arc {G : LayeredGraph} {R : Representation G}
    {B : ℝ} (hValid : R.IsValid) (hBox : R.FitsInBox B)
    (s : Fin (G.numLayers - 1))
    (a : Fin (2 * G.layerSize (G.stripBot s) + 1))
    (b : Fin (2 * G.layerSize (G.stripTop s) + 1))
    (hnot : ¬ HasAreaArc G (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b)) :
    intervalOverlap
      (slotBound R B (G.stripBot s) a.castSucc) (slotBound R B (G.stripBot s) a.succ)
      (slotBound R B (G.stripTop s) b.castSucc) (slotBound R B (G.stripTop s) b.succ) = 0 := by
  rw [hasAreaArc_slotOutNode_slotIn_iff] at hnot
  dsimp [intervalOverlap]
  rw [max_eq_left]
  by_cases hlt : b.1 < slotLoAt G (G.stripBot s) (by rw [LayeredGraph.stripBot_val]; omega) a
  · have ha0 : a.1 ≠ 0 := by
      intro h; rw [slotLoAt_zero G _ _ a h] at hlt; omega
    rw [slotLoAt_pos G s a ha0] at hlt
    let j : Fin (G.layerSize (G.stripBot s)) := ⟨(a.1 - 1) / 2, by omega⟩
    have hlo_lt : b.1 < 2 * ((G.strip s).lo j).1 := hlt
    let k : Fin (G.layerSize (G.stripTop s)) :=
      ⟨((G.strip s).lo j).1 - 1, by
        have h2 : ((G.strip s).lo j).1 < G.layerSize (G.stripTop s) := ((G.strip s).lo j).2
        omega⟩
    have hfl : R.rightX ⟨G.stripTop s, k⟩ ≤ R.x ⟨G.stripBot s, j⟩ :=
      hValid.fl s j k (by rw [G.isFL_iff]; dsimp [k]; omega)
    have hle_b : slotBound R B (G.stripTop s) b.succ ≤ R.rightX ⟨G.stripTop s, k⟩ := by
      rw [← slotBound_even R B (G.stripTop s) k]
      exact slotBound_mono_le hValid hBox (G.stripTop s) (by dsimp [Fin.succ, k]; omega)
    have hle_a : R.x ⟨G.stripBot s, j⟩ ≤ slotBound R B (G.stripBot s) a.castSucc := by
      rw [← slotBound_odd R B (G.stripBot s) j]
      exact slotBound_mono_le hValid hBox (G.stripBot s) (by dsimp [Fin.castSucc, j]; omega)
    have hm1 : min (slotBound R B (G.stripBot s) a.succ) (slotBound R B (G.stripTop s) b.succ) ≤
        slotBound R B (G.stripTop s) b.succ := min_le_right _ _
    have hm2 : slotBound R B (G.stripBot s) a.castSucc ≤
        max (slotBound R B (G.stripBot s) a.castSucc) (slotBound R B (G.stripTop s) b.castSucc) :=
      le_max_left _ _
    linarith
  · have hgt : slotHiAt G (G.stripBot s) (by rw [LayeredGraph.stripBot_val]; omega) a < b.1 := by
      omega
    have haLast : a.1 ≠ 2 * G.layerSize (G.stripBot s) := by
      intro h; rw [slotHiAt_last G s a h] at hgt; have := b.2; omega
    rw [slotHiAt_ne_last G s a haLast] at hgt
    let j : Fin (G.layerSize (G.stripBot s)) := ⟨a.1 / 2, by omega⟩
    have hhi_lt : 2 * ((G.strip s).hi j).1 + 2 < b.1 := hgt
    let k : Fin (G.layerSize (G.stripTop s)) :=
      ⟨((G.strip s).hi j).1 + 1, by
        have := b.2; omega⟩
    have hfr : R.rightX ⟨G.stripBot s, j⟩ ≤ R.x ⟨G.stripTop s, k⟩ :=
      hValid.fr s j k (by rw [G.isFR_iff])
    have hle_a : slotBound R B (G.stripBot s) a.succ ≤ R.rightX ⟨G.stripBot s, j⟩ := by
      rw [← slotBound_even R B (G.stripBot s) j]
      exact slotBound_mono_le hValid hBox (G.stripBot s) (by dsimp [Fin.succ, j]; omega)
    have hle_b : R.x ⟨G.stripTop s, k⟩ ≤ slotBound R B (G.stripTop s) b.castSucc := by
      rw [← slotBound_odd R B (G.stripTop s) k]
      exact slotBound_mono_le hValid hBox (G.stripTop s) (by dsimp [Fin.castSucc, k]; omega)
    have hm1 : min (slotBound R B (G.stripBot s) a.succ) (slotBound R B (G.stripTop s) b.succ) ≤
        slotBound R B (G.stripBot s) a.succ := min_le_left _ _
    have hm2 : slotBound R B (G.stripTop s) b.castSucc ≤
        max (slotBound R B (G.stripBot s) a.castSucc) (slotBound R B (G.stripTop s) b.castSucc) :=
      le_max_right _ _
    linarith

/-- Non-crossing 1D overlap flow assignment constructed from a valid representation fitting inside
`[0, B]` (`main.tex:146, 283–285`). -/
private def flowFunOfRepr {G : LayeredGraph} (R : Representation G) (B : ℝ) :
    TauCeti.Assignment (AreaArc G) ℝ :=
  fun u v _ ↦ match u, v with
    | .source, .slotIn i a => slotBound R B i a.succ - slotBound R B i a.castSucc
    | .slotIn _ _, .rectOut i j => G.width i j
    | .slotIn i a, .slotIn i' b =>
        intervalOverlap
          (slotBound R B i a.castSucc) (slotBound R B i a.succ)
          (slotBound R B i' b.castSucc) (slotBound R B i' b.succ)
    | .rectOut i j, .slotIn i' b =>
        intervalOverlap
          (slotBound R B i ⟨2 * j.1 + 1, by omega⟩) (slotBound R B i ⟨2 * j.1 + 2, by omega⟩)
          (slotBound R B i' b.castSucc) (slotBound R B i' b.succ)
    | .slotIn i a, .sink => slotBound R B i a.succ - slotBound R B i a.castSucc
    | .rectOut i j, .sink => G.width i j
    | _, _ => 0

private lemma arcVal_flowFunOfRepr_strip {G : LayeredGraph} {R : Representation G} {B : ℝ}
    (hValid : R.IsValid) (hBox : R.FitsInBox B)
    (s : Fin (G.numLayers - 1))
    (a : Fin (2 * G.layerSize (G.stripBot s) + 1))
    (b : Fin (2 * G.layerSize (G.stripTop s) + 1)) :
    arcVal (flowFunOfRepr R B) (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b) =
      intervalOverlap
        (slotBound R B (G.stripBot s) a.castSucc) (slotBound R B (G.stripBot s) a.succ)
        (slotBound R B (G.stripTop s) b.castSucc) (slotBound R B (G.stripTop s) b.succ) := by
  by_cases h : HasAreaArc G (slotOutNode G (G.stripBot s) a) (.slotIn (G.stripTop s) b)
  · by_cases hodd : a.1 % 2 = 1
    · have hout := slotOutNode_of_odd G (G.stripBot s) a hodd
      rw [hout] at h ⊢
      rw [arcVal_of_arc _ h]
      dsimp [flowFunOfRepr]
      have h1 : (⟨2 * (a.1 / 2) + 1, by omega⟩ : Fin (2 * G.layerSize (G.stripBot s) + 2)) =
          a.castSucc := Fin.ext (by dsimp [Fin.castSucc]; omega)
      have h2 : (⟨2 * (a.1 / 2) + 2, by omega⟩ : Fin (2 * G.layerSize (G.stripBot s) + 2)) =
          a.succ := Fin.ext (by dsimp [Fin.succ]; omega)
      rw [h1, h2]
    · have hout := slotOutNode_of_even G (G.stripBot s) a hodd
      rw [hout] at h ⊢
      rw [arcVal_of_arc _ h]
      rfl
  · rw [arcVal_eq_zero _ h, intervalOverlap_slot_eq_zero_of_not_arc hValid hBox s a b h]

private lemma sum_in_flowFunOfRepr_slot {G : LayeredGraph} {R : Representation G} {B : ℝ}
    (hValid : R.IsValid) (hBox : R.FitsInBox B)
    (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)) :
    ∑ u : FlowNode G, arcVal (flowFunOfRepr R B) u (.slotIn i a) =
      slotBound R B i a.succ - slotBound R B i a.castSucc := by
  obtain ⟨k, hk⟩ := i
  cases k with
  | zero =>
    rw [sum_arcVal_in_layer0 (flowFunOfRepr R B) a]
    have harc : HasAreaArc G .source (.slotIn ⟨0, hk⟩ a) := rfl
    rw [arcVal_of_arc _ harc]; rfl
  | succ k =>
    let s : Fin (G.numLayers - 1) := ⟨k, by omega⟩
    change ∑ u : FlowNode G, arcVal (flowFunOfRepr R B) u (.slotIn (G.stripTop s) a) =
      slotBound R B (G.stripTop s) a.succ - slotBound R B (G.stripTop s) a.castSucc
    rw [sum_arcVal_in_strip (flowFunOfRepr R B) s a]
    have hconv : (∑ x : Fin (2 * G.layerSize (G.stripBot s) + 1),
        arcVal (flowFunOfRepr R B) (slotOutNode G (G.stripBot s) x) (.slotIn (G.stripTop s) a)) =
        ∑ x : Fin (2 * G.layerSize (G.stripBot s) + 1),
          intervalOverlap
            (slotBound R B (G.stripTop s) a.castSucc) (slotBound R B (G.stripTop s) a.succ)
            (slotBound R B (G.stripBot s) x.castSucc) (slotBound R B (G.stripBot s) x.succ) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [arcVal_flowFunOfRepr_strip hValid hBox s x a, intervalOverlap_comm]
    rw [hconv]
    exact sum_intervalOverlap_right
      (slotBound_ge_zero hValid hBox _ _) (slotBound_mono hValid hBox _ _)
      (slotBound_le_B hValid hBox _ _)
      (slotBound R B (G.stripBot s)) (by simp [slotBound]) (by simp [slotBound])
      (slotBound_mono hValid hBox (G.stripBot s))

/-- Construct a feasible (and crossing-free) flow in `areaNetwork G B` from any valid
representation `R` fitting inside `[0, B]`. -/
def flowOfRepr {G : LayeredGraph} {B : ℝ} (R : Representation G)
    (hValid : R.IsValid) (hBox : R.FitsInBox B) : FeasibleAreaFlow G B := by
  have hslotLen_nonneg : ∀ (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)),
      0 ≤ slotBound R B i a.succ - slotBound R B i a.castSucc :=
    fun i a ↦ sub_nonneg.2 (slotBound_mono hValid hBox i a)
  have hslotLen_le_B : ∀ (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)),
      slotBound R B i a.succ - slotBound R B i a.castSucc ≤ B := fun i a ↦ by
    linarith [slotBound_ge_zero hValid hBox i a.castSucc, slotBound_le_B hValid hBox i a.succ]
  have hB_nonneg : 0 ≤ B := by
    have hv : G.Vertex := ⟨⟨0, G.numLayers_pos⟩, ⟨0, G.layerSize_pos _⟩⟩
    have h1 := ((Representation.fitsInBox_iff R B).1 hBox hv)
    rw [Representation.rightX_eq] at h1
    linarith [G.vWidth_pos hv]
  have hov_le_B : ∀ {a₁ a₂ b₁ b₂ : ℝ},
      0 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ B → 0 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ B →
      intervalOverlap a₁ a₂ b₁ b₂ ≤ B := by
    intro a₁ a₂ b₁ b₂ ha0 ha haB hb0 hb hbB
    dsimp [intervalOverlap]
    refine max_le hB_nonneg ?_
    have hm1 : min a₂ b₂ ≤ a₂ := min_le_left _ _
    have hm2 : a₁ ≤ max a₁ b₁ := le_max_left _ _
    linarith
  have hsum_layer_len : ∀ i : Fin G.numLayers,
      (∑ a : Fin (2 * G.layerSize i + 1),
        (slotBound R B i a.succ - slotBound R B i a.castSucc)) = B := by
    intro i
    have htele : ∀ (r : ℕ) (hr : r ≤ 2 * G.layerSize i + 1),
        (∑ a : Fin r,
          (slotBound R B i ⟨a.1 + 1, by omega⟩ - slotBound R B i ⟨a.1, by omega⟩)) =
        slotBound R B i ⟨r, by omega⟩ - slotBound R B i 0 := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (by omega)
        have hc : (∑ a : Fin r,
            (slotBound R B i ⟨a.castSucc.1 + 1, by omega⟩ -
             slotBound R B i ⟨a.castSucc.1, by omega⟩)) =
            ∑ a : Fin r,
              (slotBound R B i ⟨a.1 + 1, by omega⟩ - slotBound R B i ⟨a.1, by omega⟩) :=
          Finset.sum_congr rfl fun a _ ↦ by simp [Fin.val_castSucc]
        rw [hc, hprev]; simp only [Fin.val_last]; ring
    have h0 : slotBound R B i 0 = 0 := by simp [slotBound]
    have hlast : slotBound R B i ⟨2 * G.layerSize i + 1, by omega⟩ = B := by simp [slotBound]
    have hmain := htele (2 * G.layerSize i + 1) le_rfl
    rw [h0, hlast, sub_zero] at hmain
    exact hmain
  have hout_slot : ∀ (i : Fin G.numLayers) (a : Fin (2 * G.layerSize i + 1)),
      ∑ w : FlowNode G, arcVal (flowFunOfRepr R B) (slotOutNode G i a) w =
        slotBound R B i a.succ - slotBound R B i a.castSucc := by
    intro i a
    by_cases hlast : i.1 + 1 = G.numLayers
    · rw [sum_arcVal_out_lastLayer (flowFunOfRepr R B) i hlast a]
      have harc := hasAreaArc_slotOutNode_sink G i hlast a
      by_cases hodd : a.1 % 2 = 1
      · have hout := slotOutNode_of_odd G i a hodd
        rw [hout] at harc ⊢
        rw [arcVal_of_arc _ harc]
        dsimp [flowFunOfRepr]
        have h1 := slotBound_diff_rect R B i ⟨a.1 / 2, by omega⟩
        have heq1 : (⟨2 * (a.1 / 2) + 2, by omega⟩ : Fin (2 * G.layerSize i + 2)) = a.succ :=
          Fin.ext (by dsimp [Fin.succ]; omega)
        have heq2 : (⟨2 * (a.1 / 2) + 1, by omega⟩ : Fin (2 * G.layerSize i + 2)) = a.castSucc :=
          Fin.ext (by dsimp [Fin.castSucc]; omega)
        rw [heq1, heq2] at h1
        exact h1.symm
      · have hout := slotOutNode_of_even G i a hodd
        rw [hout] at harc ⊢
        rw [arcVal_of_arc _ harc]
        rfl
    · let s : Fin (G.numLayers - 1) := ⟨i.1, by omega⟩
      change ∑ w : FlowNode G, arcVal (flowFunOfRepr R B) (slotOutNode G (G.stripBot s) a) w =
        slotBound R B (G.stripBot s) a.succ - slotBound R B (G.stripBot s) a.castSucc
      rw [sum_arcVal_out_strip (flowFunOfRepr R B) s a]
      have hconv : (∑ b : Fin (2 * G.layerSize (G.stripTop s) + 1),
          arcVal (flowFunOfRepr R B) (slotOutNode G (G.stripBot s) a)
            (.slotIn (G.stripTop s) b)) =
          ∑ b : Fin (2 * G.layerSize (G.stripTop s) + 1),
            intervalOverlap
              (slotBound R B (G.stripBot s) a.castSucc) (slotBound R B (G.stripBot s) a.succ)
              (slotBound R B (G.stripTop s) b.castSucc) (slotBound R B (G.stripTop s) b.succ) :=
        Finset.sum_congr rfl fun b _ ↦ arcVal_flowFunOfRepr_strip hValid hBox s a b
      rw [hconv]
      exact sum_intervalOverlap_right
        (slotBound_ge_zero hValid hBox _ _) (slotBound_mono hValid hBox _ _)
        (slotBound_le_B hValid hBox _ _)
        (slotBound R B (G.stripTop s)) (by simp [slotBound]) (by simp [slotBound])
        (slotBound_mono hValid hBox (G.stripTop s))
  refine ⟨⟨flowFunOfRepr R B, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro u v e
    exact areaLower_le_of_bounds (flowFunOfRepr R B)
      (fun _ _ _ _ ↦ le_rfl)
      (fun {u v} _ ↦ by
        cases u <;> cases v <;> dsimp [flowFunOfRepr]
        all_goals first
          | exact le_rfl
          | exact hslotLen_nonneg _ _
          | exact le_max_left 0 _
          | exact le_of_lt (G.width_pos _ _)) e
  · intro u v e
    exact areaUpper_ge_of_bounds (flowFunOfRepr R B)
      (fun _ _ _ _ ↦ le_rfl)
      (fun {u v} _ hne ↦ by
        cases u with
        | source =>
          cases v with
          | slotIn i a => exact le_trans (hslotLen_le_B i a) (le_max_left B 0)
          | source | sink | rectOut _ _ => exact le_max_right B 0
        | sink =>
          cases v <;> exact le_max_right B 0
        | slotIn i a =>
          cases v with
          | source => exact le_max_right B 0
          | sink => exact le_trans (hslotLen_le_B i a) (le_max_left B 0)
          | rectOut i' j' => exact absurd ⟨rfl, rfl⟩ (hne i a i' j')
          | slotIn i' b =>
            exact le_trans (hov_le_B (slotBound_ge_zero hValid hBox i a.castSucc)
              (slotBound_mono hValid hBox i a) (slotBound_le_B hValid hBox i a.succ)
              (slotBound_ge_zero hValid hBox i' b.castSucc) (slotBound_mono hValid hBox i' b)
              (slotBound_le_B hValid hBox i' b.succ)) (le_max_left B 0)
        | rectOut i j =>
          cases v with
          | source | rectOut _ _ => exact le_max_right B 0
          | sink =>
            have h1 := slotBound_diff_rect R B i j
            have h2 := hslotLen_le_B i ⟨2 * j.1 + 1, by omega⟩
            change slotBound R B i ⟨2 * j.1 + 2, by omega⟩ -
                slotBound R B i ⟨2 * j.1 + 1, by omega⟩ ≤ B at h2
            change G.width i j ≤ max B 0
            exact le_trans (by linarith) (le_max_left B 0)
          | slotIn i' b =>
            have hstep := slotBound_mono hValid hBox i ⟨2 * j.1 + 1, by omega⟩
            exact le_trans (hov_le_B
              (slotBound_ge_zero hValid hBox i ⟨2 * j.1 + 1, by omega⟩) hstep
              (slotBound_le_B hValid hBox i ⟨2 * j.1 + 2, by omega⟩)
              (slotBound_ge_zero hValid hBox i' b.castSucc) (slotBound_mono hValid hBox i' b)
              (slotBound_le_B hValid hBox i' b.succ)) (le_max_left B 0)) e
  · intro v hvs hvt
    rw [TauCeti.excessAt_def]
    change ∑ u : FlowNode G, arcVal (flowFunOfRepr R B) u v -
        ∑ w : FlowNode G, arcVal (flowFunOfRepr R B) v w = 0
    cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | slotIn i a =>
      rw [sum_in_flowFunOfRepr_slot hValid hBox i a]
      by_cases hodd : a.1 % 2 = 1
      · let j : Fin (G.layerSize i) := ⟨a.1 / 2, by omega⟩
        have harc : HasAreaArc G (.slotIn i a) (.rectOut i j) := ⟨rfl, by dsimp [j]; omega⟩
        rw [sum_arcVal_out_rectIn (flowFunOfRepr R B) i a hodd, arcVal_of_arc _ harc]
        change slotBound R B i a.succ - slotBound R B i a.castSucc - G.width i j = 0
        have h1 := slotBound_diff_rect R B i j
        have heq1 : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * G.layerSize i + 2)) = a.succ :=
          Fin.ext (by dsimp [Fin.succ, j]; omega)
        have heq2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * G.layerSize i + 2)) = a.castSucc :=
          Fin.ext (by dsimp [Fin.castSucc, j]; omega)
        rw [heq1, heq2] at h1
        linarith
      · rw [← slotOutNode_of_even G i a hodd, hout_slot i a, sub_self]
    | rectOut i j =>
      let a : Fin (2 * G.layerSize i + 1) := ⟨2 * j.1 + 1, by omega⟩
      have harc : HasAreaArc G (.slotIn i a) (.rectOut i j) := ⟨rfl, rfl⟩
      rw [sum_arcVal_in_rectOut (flowFunOfRepr R B) i j, arcVal_of_arc _ harc]
      have hout_eq : ∑ w : FlowNode G, arcVal (flowFunOfRepr R B) (.rectOut i j) w =
          slotBound R B i a.succ - slotBound R B i a.castSucc := by
        rw [← slotOutNode_rect G i j]
        exact hout_slot i a
      rw [hout_eq]
      change G.width i j - (slotBound R B i a.succ - slotBound R B i a.castSucc) = 0
      have h1 := slotBound_diff_rect R B i j
      have heq1 : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * G.layerSize i + 2)) = a.succ := Fin.ext rfl
      have heq2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * G.layerSize i + 2)) = a.castSucc :=
        Fin.ext rfl
      rw [heq1, heq2] at h1
      linarith
  · rw [TauCeti.BoundedFlow.val_def, TauCeti.excessAt_def]
    change ∑ u : FlowNode G, arcVal (flowFunOfRepr R B) u .sink -
        ∑ w : FlowNode G, arcVal (flowFunOfRepr R B) .sink w = B
    rw [sum_arcVal_out_sink (flowFunOfRepr R B), sub_zero, sum_arcVal_in_sink (flowFunOfRepr R B)]
    let iLast : Fin G.numLayers := ⟨G.numLayers - 1, Nat.sub_lt G.numLayers_pos Nat.one_pos⟩
    have hlast : iLast.1 + 1 = G.numLayers := by dsimp [iLast]; have := G.numLayers_pos; omega
    trans (∑ a : Fin (2 * G.layerSize iLast + 1),
      (slotBound R B iLast a.succ - slotBound R B iLast a.castSucc))
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← sum_arcVal_out_lastLayer (flowFunOfRepr R B) iLast hlast a]
      exact hout_slot iLast a
    · exact hsum_layer_len iLast

/-- The cost of `flowOfRepr R hValid hBox` equals `R.totalGapLength`. -/
theorem flowOfRepr_cost {G : LayeredGraph} {B : ℝ} (R : Representation G)
    (hValid : R.IsValid) (hBox : R.FitsInBox B) :
    (flowOfRepr R hValid hBox).cost = R.totalGapLength := by
  rw [flowCost_eq_sum_gaps, Representation.totalGapLength_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← slotBound_diff_gap R B ⟨i, j⟩]
  exact sum_in_flowFunOfRepr_slot hValid hBox i ⟨2 * j.1 + 2, by have := G.layerSize_pos i; omega⟩

/-! ### Bounding-box feasibility equivalence and repaired Theorem 1 -/

/-- **Bounding-box feasibility equivalence (`main.tex:174–179`)**: for any supply bound `B : ℝ`,
the flow network `areaNetwork G B` admits a feasible flow if and only if `G` admits a valid
representation fitting inside `[0, B]`. -/
theorem exists_feasibleAreaFlow_iff_exists_validRepr_fitsInBox (G : LayeredGraph) (B : ℝ) :
    Nonempty (FeasibleAreaFlow G B) ↔ ∃ R : Representation G, R.IsValid ∧ R.FitsInBox B :=
  ⟨fun ⟨f⟩ ↦ ⟨reprOfFlow f, reprOfFlow_isValid f, reprOfFlow_fitsInBox f⟩,
   fun ⟨R, hV, hB⟩ ↦ ⟨flowOfRepr R hV hB⟩⟩

/-- Existence of an area-minimal valid representation fitting inside `[0, G.totalWidth]`,
via compactness on `[0, G.totalWidth]^V` and gap-preserving component tightening. -/
theorem exists_areaMinimal_validRepr_fitsInBox (G : LayeredGraph) :
    ∃ R : Representation G, R.IsAreaMinimal ∧ R.FitsInBox G.totalWidth := by
  let S : Set (G.Vertex → ℝ) :=
    { x | (Representation.mk x).IsValid ∧ (Representation.mk x).FitsInBox G.totalWidth }
  let box : Set (G.Vertex → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 G.totalWidth
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_sub : S ⊆ box := by
    intro x hx v _
    have h1 := (Representation.fitsInBox_iff ⟨x⟩ G.totalWidth).1 hx.2 v
    rw [Representation.rightX_eq] at h1
    exact ⟨h1.1, by linarith [G.vWidth_pos v]⟩
  have hS_closed : IsClosed S := by
    have hvalid_closed : IsClosed { x : G.Vertex → ℝ | (Representation.mk x).IsValid } := by
      have heq : { x : G.Vertex → ℝ | (Representation.mk x).IsValid } =
          ⋂ u : G.Vertex, ⋂ v : G.Vertex,
            ⋂ (_ : ConstraintArc G u v), { x : G.Vertex → ℝ | x u + G.vWidth u ≤ x v } := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, isValid_iff_constraintArc,
          Representation.rightX_eq]
      rw [heq]
      refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_le ((continuous_apply u).add continuous_const) (continuous_apply v)
    have hbox_closed : IsClosed { x : G.Vertex → ℝ |
        (Representation.mk x).FitsInBox G.totalWidth } := by
      have heq : { x : G.Vertex → ℝ | (Representation.mk x).FitsInBox G.totalWidth } =
          ⋂ v : G.Vertex,
            ({ x : G.Vertex → ℝ | 0 ≤ x v } ∩
             { x : G.Vertex → ℝ | x v + G.vWidth v ≤ G.totalWidth }) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
          Representation.fitsInBox_iff, Representation.rightX_eq]
      rw [heq]
      refine isClosed_iInter fun v ↦ IsClosed.inter ?_ ?_
      · exact isClosed_le continuous_const (continuous_apply v)
      · exact isClosed_le ((continuous_apply v).add continuous_const) continuous_const
    exact hvalid_closed.inter hbox_closed
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    obtain ⟨R, hV, hB⟩ := exists_valid_fitsInBox_totalWidth G
    exact ⟨R.x, hV, hB⟩
  have hcont : Continuous (fun x : G.Vertex → ℝ ↦ (Representation.mk x).totalGapLength) := by
    have heq : (fun x : G.Vertex → ℝ ↦ (Representation.mk x).totalGapLength) =
        fun x ↦ ∑ e : G.HorizEdge,
          (x (G.horizRight e) - (x (G.horizLeft e) + G.vWidth (G.horizLeft e))) := by
      funext x
      rw [Representation.totalGapLength_eq]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Representation.gapWidth_eq, Representation.rightX_eq]
    rw [heq]
    have hcsum : ∀ s : Finset G.HorizEdge,
        Continuous (fun x : G.Vertex → ℝ ↦
          ∑ e ∈ s, (x (G.horizRight e) - (x (G.horizLeft e) + G.vWidth (G.horizLeft e)))) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simpa using continuous_const
      · intro a t hat ih
        have hstep : (fun x : G.Vertex → ℝ ↦
            ∑ e ∈ insert a t,
              (x (G.horizRight e) - (x (G.horizLeft e) + G.vWidth (G.horizLeft e)))) =
            fun x ↦ (x (G.horizRight a) - (x (G.horizLeft a) + G.vWidth (G.horizLeft a))) +
              ∑ e ∈ t, (x (G.horizRight e) - (x (G.horizLeft e) + G.vWidth (G.horizLeft e))) := by
          funext x; exact Finset.sum_insert hat
        rw [hstep]
        exact ((continuous_apply (G.horizRight a)).sub
          ((continuous_apply (G.horizLeft a)).add continuous_const)).add ih
    exact hcsum Finset.univ
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨⟨xStar⟩, (Representation.isAreaMinimal_iff ⟨xStar⟩).2 ⟨hxStar_mem.1, ?_⟩, hxStar_mem.2⟩
  intro R' hR'
  obtain ⟨R'', hV'', hBox'', hGap''⟩ := exists_valid_fitsInBox_le_totalGap R' hR'
  exact le_trans (hxStar_min ⟨hV'', hBox''⟩) hGap''

/-- **Existence of a minimum-cost flow** in the repaired network `areaNetwork G B` for any supply
`B ≥ G.totalWidth`. -/
theorem exists_minCostAreaFlow (G : LayeredGraph) {B : ℝ} (hB : G.totalWidth ≤ B) :
    ∃ f : FeasibleAreaFlow G B, IsMinCostAreaFlow f := by
  obtain ⟨RStar, hMin, hBox⟩ := exists_areaMinimal_validRepr_fitsInBox G
  rw [Representation.isAreaMinimal_iff] at hMin
  have hBoxB : RStar.FitsInBox B := by
    rw [Representation.fitsInBox_iff] at hBox ⊢
    intro v
    exact ⟨(hBox v).1, le_trans (hBox v).2 hB⟩
  refine ⟨flowOfRepr RStar hMin.1 hBoxB, (isMinCostAreaFlow_iff _).2 fun f' ↦ ?_⟩
  rw [flowOfRepr_cost, ← totalGapLength_reprOfFlow f']
  exact hMin.2 (reprOfFlow f') (reprOfFlow_isValid f')

/-- **Repaired Theorem 1 (`thm:flow`, `main.tex:157–159`)**: for any layered graph `G` and any
flow supply `B ≥ G.totalWidth` (repairing the source paper's `b(s) = w_max · K`), the cost of any
minimum-cost flow `f` in `areaNetwork G B` equals the minimum total gap length over all valid
representations of `G`, and `reprOfFlow f` is an area-minimal valid representation of `G`. -/
theorem theorem_flow_repaired (G : LayeredGraph) {B : ℝ} (hB : G.totalWidth ≤ B)
    (f : FeasibleAreaFlow G B) (hf : IsMinCostAreaFlow f) :
    IsLeast (Representation.totalGapLength '' { R : Representation G | R.IsValid }) f.cost ∧
      (reprOfFlow f).IsAreaMinimal := by
  rw [isMinCostAreaFlow_iff] at hf
  obtain ⟨RStar, hMin, hBox⟩ := exists_areaMinimal_validRepr_fitsInBox G
  rw [Representation.isAreaMinimal_iff] at hMin
  have hBoxB : RStar.FitsInBox B := by
    rw [Representation.fitsInBox_iff] at hBox ⊢
    intro v
    exact ⟨(hBox v).1, le_trans (hBox v).2 hB⟩
  have hle_opt : f.cost ≤ RStar.totalGapLength := by
    have h1 := hf (flowOfRepr RStar hMin.1 hBoxB)
    rwa [flowOfRepr_cost] at h1
  have hge_opt : RStar.totalGapLength ≤ f.cost := by
    rw [← totalGapLength_reprOfFlow f]
    exact hMin.2 (reprOfFlow f) (reprOfFlow_isValid f)
  have heq : f.cost = RStar.totalGapLength := le_antisymm hle_opt hge_opt
  refine ⟨⟨⟨reprOfFlow f, reprOfFlow_isValid f, totalGapLength_reprOfFlow f⟩, ?_⟩,
    (Representation.isAreaMinimal_iff _).2 ⟨reprOfFlow_isValid f, ?_⟩⟩
  · rintro _ ⟨R', hR', rfl⟩
    rw [heq]
    exact hMin.2 R' hR'
  · intro R' hR'
    rw [totalGapLength_reprOfFlow, heq]
    exact hMin.2 R' hR'

/-! ### Source Discrepancy Witnesses and Non-Vacuity Examples -/

/-- 6-vertex, 2-layer internally triangulated counterexample to the paper's supply
`b(s) = w_max · K` (`main.tex:145, 163, 269`): `n₀ = n₁ = 3`, widths `(2, 2, 1)` on layer `0`
and `(1, 2, 2)` on layer `1`, with inter-layer edges `(0,0)-(1,0)`, `(0,1)-(1,0)`,
`(0,2)-(1,0)`, `(0,2)-(1,1)`, `(0,2)-(1,2)`. Here `w_max = 2`, `K = 3`, `w_max · K = 6`, while
every valid representation has bounding-box span at least `8`. -/
def flowCounterexampleGraph : LayeredGraph where
  numLayers := 2
  numLayers_pos := by omega
  layerSize _ := 3
  layerSize_pos _ := by omega
  width i j :=
    if i.1 = 0 then (if j.1 = 2 then 1 else 2)
    else (if j.1 = 0 then 1 else 2)
  width_pos i j := by
    split_ifs <;> norm_num
  strip _ :=
    { lo := fun _ ↦ ⟨0, by omega⟩
      hi := fun j ↦ if j.1 = 2 then ⟨2, by omega⟩ else ⟨0, by omega⟩
      lo_le_hi := fun j ↦ by dsimp; split_ifs <;> omega
      lo_zero := rfl
      hi_last := rfl
      lo_succ := fun j hj ↦ by
        have : j ≠ 2 := by omega
        simp [this] }

/-- Explicit valid zero-gap representation of `flowCounterexampleGraph` fitting in `[0, 8]`. -/
def flowCounterexampleZeroGapRepr : Representation flowCounterexampleGraph where
  x v :=
    if v.1.1 = 0 then
      match v.2.1 with | 0 => 0 | 1 => 2 | _ => 4
    else
      match v.2.1 with | 0 => 3 | 1 => 4 | _ => 6

theorem flowCounterexample_zeroGap :
    flowCounterexampleZeroGapRepr.IsValid ∧
    flowCounterexampleZeroGapRepr.totalGapLength = 0 ∧
    flowCounterexampleZeroGapRepr.FitsInBox 8 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Representation.noHorizOverlap_iff]
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [Representation.rightX_eq, LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk,
      LayeredGraph.vWidth_mk]
    dsimp [flowCounterexampleZeroGapRepr, flowCounterexampleGraph] at hi hj ⊢
    interval_cases i <;> interval_cases j <;> norm_num
  · intro ⟨s, hs⟩ ⟨j, hj⟩ ⟨j', hj'⟩ hfl
    rw [LayeredGraph.isFL_iff] at hfl
    dsimp [flowCounterexampleGraph] at hfl
    omega
  · intro ⟨s, hs⟩ ⟨j, hj⟩ ⟨j', hj'⟩ hfr
    rw [LayeredGraph.isFR_iff] at hfr
    rw [Representation.rightX_eq, LayeredGraph.vWidth_mk]
    dsimp [flowCounterexampleGraph, flowCounterexampleZeroGapRepr] at hs hj hj' hfr ⊢
    interval_cases s
    interval_cases j <;> interval_cases j' <;> simp at hfr <;> norm_num
  · rw [Representation.totalGapLength_eq, Fintype.sum_sigma]
    have h0 : ∀ i : Fin flowCounterexampleGraph.numLayers,
        ∀ j : Fin (flowCounterexampleGraph.layerSize i - 1),
          flowCounterexampleZeroGapRepr.gapWidth ⟨i, j⟩ = 0 := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rw [Representation.gapWidth_eq, Representation.rightX_eq, LayeredGraph.horizLeft_mk,
        LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk]
      dsimp [flowCounterexampleZeroGapRepr, flowCounterexampleGraph] at hi hj ⊢
      interval_cases i <;> interval_cases j <;> norm_num
    simp [h0]
  · rw [Representation.fitsInBox_iff]
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [Representation.rightX_eq, LayeredGraph.vWidth_mk]
    dsimp [flowCounterexampleZeroGapRepr, flowCounterexampleGraph] at hi hj ⊢
    interval_cases i <;> interval_cases j <;> norm_num

/-- **Counterexample to the unrepaired Theorem 1 supply (`main.tex:145, 163, 269`)**:
on `flowCounterexampleGraph`, `w_max · K = 2 · 3 = 6`, yet `areaNetwork` with supply `w_max · K`
admits **no feasible flow at all**, even though a valid zero-gap representation exists. -/
theorem flowCounterexample_infeasible_original :
    flowCounterexampleGraph.maxWidth * (flowCounterexampleGraph.maxLayerSize : ℝ) = 6 ∧
    IsEmpty (FeasibleAreaFlow flowCounterexampleGraph
      (flowCounterexampleGraph.maxWidth * (flowCounterexampleGraph.maxLayerSize : ℝ))) := by
  have hK : flowCounterexampleGraph.maxLayerSize = 3 := by
    apply le_antisymm
    · rw [LayeredGraph.maxLayerSize_le_iff]; intro _; exact le_rfl
    · exact flowCounterexampleGraph.layerSize_le_maxLayerSize (0 : Fin 2)
  have hwmax : flowCounterexampleGraph.maxWidth = 2 := by
    apply le_antisymm
    · rw [LayeredGraph.maxWidth_le_iff]
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      rw [LayeredGraph.vWidth_mk]
      dsimp [flowCounterexampleGraph] at hi hj ⊢
      interval_cases i <;> interval_cases j <;> norm_num
    · let i0 : Fin flowCounterexampleGraph.numLayers := ⟨0, by decide⟩
      let j0 : Fin (flowCounterexampleGraph.layerSize i0) := ⟨0, by decide⟩
      have hmem := flowCounterexampleGraph.vWidth_le_maxWidth ⟨i0, j0⟩
      rw [LayeredGraph.vWidth_mk] at hmem
      have hval : flowCounterexampleGraph.width i0 j0 = 2 := by
        dsimp [flowCounterexampleGraph, i0, j0]
      linarith
  have hprod :
      flowCounterexampleGraph.maxWidth * (flowCounterexampleGraph.maxLayerSize : ℝ) = 6 := by
    rw [hwmax, hK]; norm_num
  refine ⟨hprod, ⟨fun f ↦ ?_⟩⟩
  rw [hprod] at f
  have hV := reprOfFlow_isValid f
  have hB := (Representation.fitsInBox_iff (reprOfFlow f) 6).1 (reprOfFlow_fitsInBox f)
  have hov := (Representation.noHorizOverlap_iff (reprOfFlow f)).1 hV.noHorizOverlap
  let s0 : Fin (flowCounterexampleGraph.numLayers - 1) := ⟨0, by decide⟩
  let i0 : Fin flowCounterexampleGraph.numLayers := flowCounterexampleGraph.stripBot s0
  let i1 : Fin flowCounterexampleGraph.numLayers := flowCounterexampleGraph.stripTop s0
  have h0 : 0 ≤ (reprOfFlow f).x ⟨i0, ⟨0, by decide⟩⟩ := (hB ⟨i0, ⟨0, by decide⟩⟩).1
  have h1 := hov ⟨i0, ⟨0, by decide⟩⟩
  have h2 := hV.fr s0 ⟨1, by decide⟩ ⟨1, by decide⟩ (by rw [LayeredGraph.isFR_iff]; rfl)
  have h3 := hov ⟨i1, ⟨1, by decide⟩⟩
  have h4 : (reprOfFlow f).rightX ⟨i1, ⟨2, by decide⟩⟩ ≤ 6 := (hB ⟨i1, ⟨2, by decide⟩⟩).2
  rw [Representation.rightX_eq, LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk,
    LayeredGraph.vWidth_mk] at h1 h3
  rw [Representation.rightX_eq, LayeredGraph.vWidth_mk] at h2 h4
  have hw00 : flowCounterexampleGraph.width i0 ⟨0, by decide⟩ = 2 := by
    dsimp [flowCounterexampleGraph, i0, s0]
  have hw01 : flowCounterexampleGraph.width i0 ⟨1, by decide⟩ = 2 := by
    dsimp [flowCounterexampleGraph, i0, s0]
  have hw11 : flowCounterexampleGraph.width i1 ⟨1, by decide⟩ = 2 := by
    dsimp [flowCounterexampleGraph, i1, s0]
  have hw12 : flowCounterexampleGraph.width i1 ⟨2, by decide⟩ = 2 := by
    dsimp [flowCounterexampleGraph, i1, s0]
  change (reprOfFlow f).x ⟨i0, ⟨0, by decide⟩⟩ +
      flowCounterexampleGraph.width i0 ⟨0, by decide⟩ ≤
      (reprOfFlow f).x ⟨i0, ⟨1, by decide⟩⟩ at h1
  change (reprOfFlow f).x ⟨i1, ⟨1, by decide⟩⟩ +
      flowCounterexampleGraph.width i1 ⟨1, by decide⟩ ≤
      (reprOfFlow f).x ⟨i1, ⟨2, by decide⟩⟩ at h3
  linarith

/-- Without the embedding-preserving `F_L`/`F_R` constraints, every layered graph trivially admits
a representation with `NoHorizOverlap`, literal `NoFalseAdjacency`, and `totalGapLength = 0`, by
packing each layer strictly to the right of all earlier layers. -/
theorem literalNoFalseAdj_zeroGap_exists (G : LayeredGraph) :
    ∃ R : Representation G,
      R.NoHorizOverlap ∧ R.NoFalseAdjacency ∧ R.totalGapLength = 0 := by
  let rowW : Fin G.numLayers → ℝ := fun i ↦ ∑ k : Fin (G.layerSize i), G.width i k
  let R : Representation G :=
    ⟨fun v ↦
      (∑ i' ∈ Finset.univ.filter (fun i' : Fin G.numLayers ↦ i'.1 < v.1.1), rowW i') +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (G.layerSize v.1) ↦ k.1 < v.2.1), G.width v.1 k)⟩
  have hgap : ∀ e : G.HorizEdge, R.gapWidth e = 0 := by
    rintro ⟨i, j⟩
    rw [Representation.gapWidth_eq, Representation.rightX_eq, LayeredGraph.horizLeft_mk,
      LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk]
    dsimp [R]
    have hfilt :
        (Finset.univ.filter fun k : Fin (G.layerSize i) ↦ k.1 < j.1 + 1) =
          insert ⟨j.1, by have := G.layerSize_pos i; omega⟩
            (Finset.univ.filter fun k : Fin (G.layerSize i) ↦ k.1 < j.1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨j.1, by have := G.layerSize_pos i; omega⟩ : Fin (G.layerSize i)) ∉
        Finset.univ.filter (fun k : Fin (G.layerSize i) ↦ k.1 < j.1) := by simp
    rw [hfilt, Finset.sum_insert hnot]
    ring
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [Representation.noHorizOverlap_iff]
    intro e
    have hg := hgap e
    rw [Representation.gapWidth_eq] at hg
    linarith
  · rw [Representation.noFalseAdjacency_iff]
    intro s j j' _ hpos
    rw [Representation.hasPosVertOverlap_iff, Representation.xOverlapLen_eq] at hpos
    have hsep : R.rightX ⟨G.stripBot s, j⟩ ≤ R.x ⟨G.stripTop s, j'⟩ := by
      rw [Representation.rightX_eq, LayeredGraph.vWidth_mk]
      dsimp [R]
      have hfilt :
          (Finset.univ.filter fun k : Fin (G.layerSize (G.stripBot s)) ↦ k.1 < j.1 + 1) =
            insert j (Finset.univ.filter fun k : Fin (G.layerSize (G.stripBot s)) ↦
              k.1 < j.1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : j ∉ Finset.univ.filter
          (fun k : Fin (G.layerSize (G.stripBot s)) ↦ k.1 < j.1) := by simp
      have hrow_le :
          (∑ k ∈ Finset.univ.filter (fun k : Fin (G.layerSize (G.stripBot s)) ↦ k.1 < j.1),
            G.width (G.stripBot s) k) + G.width (G.stripBot s) j ≤ rowW (G.stripBot s) := by
        rw [add_comm, ← Finset.sum_insert hnot, ← hfilt]
        exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ le_of_lt (G.width_pos _ k)
      have hfilt_lay :
          (Finset.univ.filter fun i' : Fin G.numLayers ↦ i'.1 < (G.stripTop s).1) =
            insert (G.stripBot s)
              (Finset.univ.filter fun i' : Fin G.numLayers ↦ i'.1 < (G.stripBot s).1) := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot_lay : G.stripBot s ∉
          Finset.univ.filter (fun i' : Fin G.numLayers ↦ i'.1 < (G.stripBot s).1) := by simp
      rw [hfilt_lay, Finset.sum_insert hnot_lay]
      have hnn : 0 ≤ ∑ k ∈ Finset.univ.filter
          (fun k : Fin (G.layerSize (G.stripTop s)) ↦ k.1 < j'.1), G.width (G.stripTop s) k :=
        Finset.sum_nonneg fun k _ ↦ le_of_lt (G.width_pos _ k)
      linarith
    have hm1 : min (R.rightX ⟨G.stripBot s, j⟩) (R.rightX ⟨G.stripTop s, j'⟩) ≤
        R.rightX ⟨G.stripBot s, j⟩ := min_le_left _ _
    have hm2 : R.x ⟨G.stripTop s, j'⟩ ≤
        max (R.x ⟨G.stripBot s, j⟩) (R.x ⟨G.stripTop s, j'⟩) := le_max_right _ _
    linarith
  · rw [Representation.totalGapLength_eq]
    exact Finset.sum_eq_zero fun e _ ↦ hgap e

/-- Non-degenerate intended-domain witness with positive minimum total gap length `9`:
`L = 2`, `n₀ = n₁ = 3`, widths `(1, 1, 1)` on layer `0` and `(1, 10, 1)` on layer `1`, with
`v_{0,1}` adjacent to all of layer `1`. -/
def positiveGapWitnessGraph : LayeredGraph where
  numLayers := 2
  numLayers_pos := by omega
  layerSize _ := 3
  layerSize_pos _ := by omega
  width i j :=
    if i.1 = 1 ∧ j.1 = 1 then 10 else 1
  width_pos i j := by split_ifs <;> norm_num
  strip _ :=
    { lo := fun j ↦ if j.1 = 2 then ⟨2, by omega⟩ else ⟨0, by omega⟩
      hi := fun j ↦ if j.1 = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
      lo_le_hi := fun j ↦ by dsimp; split_ifs <;> omega
      lo_zero := rfl
      hi_last := rfl
      lo_succ := fun j hj ↦ by
        match j with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega }

/-- Joint non-vacuity witness for `theorem_flow_repaired`: on `positiveGapWitnessGraph`, there
exists a minimum-cost flow of cost `9 > 0` in the repaired network `areaNetwork G G.totalWidth`. -/
theorem positiveGapWitness_minCost :
    ∃ f : FeasibleAreaFlow positiveGapWitnessGraph positiveGapWitnessGraph.totalWidth,
      IsMinCostAreaFlow f ∧ f.cost = 9 := by
  let Ropt : Representation positiveGapWitnessGraph :=
    ⟨fun v ↦
      if v.1.1 = 0 then
        match v.2.1 with | 0 => 0 | 1 => 1 | _ => 11
      else
        match v.2.1 with | 0 => 0 | 1 => 1 | _ => 11⟩
  have hV : Ropt.IsValid := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Representation.noHorizOverlap_iff]
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      rw [Representation.rightX_eq, LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk,
        LayeredGraph.vWidth_mk]
      dsimp [Ropt, positiveGapWitnessGraph] at hi hj ⊢
      interval_cases i <;> interval_cases j <;> norm_num
    · intro ⟨s, hs⟩ ⟨j, hj⟩ ⟨j', hj'⟩ hfl
      rw [LayeredGraph.isFL_iff] at hfl
      rw [Representation.rightX_eq, LayeredGraph.vWidth_mk]
      dsimp [positiveGapWitnessGraph, Ropt] at hs hj hj' hfl ⊢
      interval_cases s; interval_cases j <;> interval_cases j' <;> simp at hfl; norm_num
    · intro ⟨s, hs⟩ ⟨j, hj⟩ ⟨j', hj'⟩ hfr
      rw [LayeredGraph.isFR_iff] at hfr
      rw [Representation.rightX_eq, LayeredGraph.vWidth_mk]
      dsimp [positiveGapWitnessGraph, Ropt] at hs hj hj' hfr ⊢
      interval_cases s; interval_cases j <;> interval_cases j' <;> simp at hfr; norm_num
  have htot : positiveGapWitnessGraph.totalWidth = 15 := by
    rw [LayeredGraph.totalWidth_eq_sum, Fintype.sum_sigma]
    have hsum : ∀ i : Fin positiveGapWitnessGraph.numLayers,
        (∑ j : Fin (positiveGapWitnessGraph.layerSize i), positiveGapWitnessGraph.vWidth ⟨i, j⟩) =
          if i.1 = 0 then 3 else 12 := by
      rintro ⟨i, hi⟩
      have hw : ∀ j : Fin (positiveGapWitnessGraph.layerSize ⟨i, hi⟩),
          positiveGapWitnessGraph.vWidth ⟨⟨i, hi⟩, j⟩ = if i = 1 ∧ j.1 = 1 then 10 else 1 := by
        intro j; rw [LayeredGraph.vWidth_mk]; rfl
      simp_rw [hw]
      change ∑ j : Fin 3, (if i = 1 ∧ j.1 = 1 then (10 : ℝ) else 1) = if i = 0 then 3 else 12
      rw [Fin.sum_univ_three]
      dsimp [positiveGapWitnessGraph] at hi
      interval_cases i <;> norm_num
    simp_rw [hsum]
    change ∑ i : Fin 2, (if i.1 = 0 then (3 : ℝ) else 12) = 15
    rw [Fin.sum_univ_two]
    norm_num
  have hBox : Ropt.FitsInBox positiveGapWitnessGraph.totalWidth := by
    rw [htot, Representation.fitsInBox_iff]
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [Representation.rightX_eq, LayeredGraph.vWidth_mk]
    dsimp [Ropt, positiveGapWitnessGraph] at hi hj ⊢
    interval_cases i <;> interval_cases j <;> norm_num
  have hRopt_gap : Ropt.totalGapLength = 9 := by
    rw [Representation.totalGapLength_eq, Fintype.sum_sigma]
    have hg : ∀ (i : Fin positiveGapWitnessGraph.numLayers)
        (j : Fin (positiveGapWitnessGraph.layerSize i - 1)),
        Ropt.gapWidth ⟨i, j⟩ = if i.1 = 0 ∧ j.1 = 1 then 9 else 0 := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rw [Representation.gapWidth_eq, Representation.rightX_eq, LayeredGraph.horizLeft_mk,
        LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk]
      dsimp [Ropt, positiveGapWitnessGraph] at hi hj ⊢
      interval_cases i <;> interval_cases j <;> norm_num
    simp_rw [hg]
    change ∑ i : Fin 2, ∑ j : Fin 2, (if i.1 = 0 ∧ j.1 = 1 then (9 : ℝ) else 0) = 9
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hlower : ∀ R : Representation positiveGapWitnessGraph, R.IsValid → 9 ≤ R.totalGapLength := by
    intro R hRv
    let s0 : Fin (positiveGapWitnessGraph.numLayers - 1) := ⟨0, by decide⟩
    let i0 : Fin positiveGapWitnessGraph.numLayers := positiveGapWitnessGraph.stripBot s0
    let i1 : Fin positiveGapWitnessGraph.numLayers := positiveGapWitnessGraph.stripTop s0
    have hfr := hRv.fr s0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by rw [LayeredGraph.isFR_iff]; rfl)
    have hfl := hRv.fl s0 ⟨2, by decide⟩ ⟨1, by decide⟩ (by rw [LayeredGraph.isFL_iff]; rfl)
    have hg10 := Representation.gapWidth_nonneg hRv.noHorizOverlap ⟨i1, ⟨0, by decide⟩⟩
    have hg11 := Representation.gapWidth_nonneg hRv.noHorizOverlap ⟨i1, ⟨1, by decide⟩⟩
    rw [Representation.rightX_eq, LayeredGraph.vWidth_mk] at hfr hfl
    have hw00 : positiveGapWitnessGraph.width i0 ⟨0, by decide⟩ = 1 := by
      dsimp [positiveGapWitnessGraph, i0, s0]
    have hw01 : positiveGapWitnessGraph.width i0 ⟨1, by decide⟩ = 1 := by
      dsimp [positiveGapWitnessGraph, i0, s0]
    have hw11 : positiveGapWitnessGraph.width i1 ⟨1, by decide⟩ = 10 := by
      dsimp [positiveGapWitnessGraph, i1, s0]
    have htot_eq : R.totalGapLength =
        R.gapWidth ⟨i0, ⟨0, by decide⟩⟩ + R.gapWidth ⟨i0, ⟨1, by decide⟩⟩ +
        (R.gapWidth ⟨i1, ⟨0, by decide⟩⟩ + R.gapWidth ⟨i1, ⟨1, by decide⟩⟩) := by
      rw [Representation.totalGapLength_eq, Fintype.sum_sigma]
      change ∑ i : Fin 2, ∑ j : Fin 2, R.gapWidth ⟨i, j⟩ = _
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rfl
    have h00 := Representation.gapWidth_eq R ⟨i0, ⟨0, by decide⟩⟩
    have h01 := Representation.gapWidth_eq R ⟨i0, ⟨1, by decide⟩⟩
    rw [Representation.rightX_eq, LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk,
      LayeredGraph.vWidth_mk] at h00 h01
    change R.gapWidth ⟨i0, ⟨0, by decide⟩⟩ = R.x ⟨i0, ⟨1, by decide⟩⟩ -
        (R.x ⟨i0, ⟨0, by decide⟩⟩ + positiveGapWitnessGraph.width i0 ⟨0, by decide⟩) at h00
    change R.gapWidth ⟨i0, ⟨1, by decide⟩⟩ = R.x ⟨i0, ⟨2, by decide⟩⟩ -
        (R.x ⟨i0, ⟨1, by decide⟩⟩ + positiveGapWitnessGraph.width i0 ⟨1, by decide⟩) at h01
    linarith
  refine ⟨flowOfRepr Ropt hV hBox, (isMinCostAreaFlow_iff _).2 fun f' ↦ ?_, ?_⟩
  · rw [flowOfRepr_cost, hRopt_gap, ← totalGapLength_reprOfFlow f']
    exact hlower (reprOfFlow f') (reprOfFlow_isValid f')
  · rw [flowOfRepr_cost, hRopt_gap]

end Papers.arxiv_2108_10711

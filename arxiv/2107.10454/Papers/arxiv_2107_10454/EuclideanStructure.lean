module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanCellRuns
import Papers.arxiv_2107_10454.EuclideanGridWalk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arora Quadtree Cell Decomposition & Simultaneous Structure Theorem (`main.tex:507-510`)

This module extracts a portal-respecting quadtree cell decomposition (`AroraCellDecomp`) from any
3-phase-patched atomic walk (`fullAroraPatch`) via maximal contiguous cell runs (`maximalRuns`) and
proves the multi-segment simultaneous Arora structure theorem (`arora_structure_theorem`) by
averaging patching and snapping overheads over all shifts `(a, b) ∈ Fin (2^(D - 1))²`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

section CellDecomposition

/-- Extract an `AroraCellDecomp D m (12 * R + 49)` directly from any `ValidAtomicWalk W`
satisfying `fullAroraPatch`'s cell-side crossing and portal invariants. -/
theorem extractCellDecomp {D R m : ℕ} (hD : 1 ≤ D)
    (W : List (AtomicStep D)) (hW : ValidAtomicWalk W)
    (hV : ∀ u, 1 ≤ u → u < 2 ^ D → ∀ ℓ, lineLevel D u ≤ ℓ → ℓ ≤ D → ∀ q < 2 ^ ℓ,
      ((vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦
        t.1 = u ∧ q * 2 ^ (D - ℓ) ≤ t.2.1 ∧ t.2.1 < (q + 1) * 2 ^ (D - ℓ)).card ≤ 3 * R + 12 ∧
      (∀ t ∈ vertCrossRowList W, t.1 = u → q * 2 ^ (D - ℓ) ≤ t.2.1 →
        t.2.1 < (q + 1) * 2 ^ (D - ℓ) →
        ∃ j : Fin (m + 1), t.2.2 = portalCoord (cellYMin D ℓ q) (cellWidth D ℓ) m j))
    (hH : ∀ v, 1 ≤ v → v < 2 ^ D → ∀ ℓ, lineLevel D v ≤ ℓ → ℓ ≤ D → ∀ q < 2 ^ ℓ,
      ((horizCrossColList W : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦
        t.1 = v ∧ q * 2 ^ (D - ℓ) ≤ t.2.1 ∧ t.2.1 < (q + 1) * 2 ^ (D - ℓ)).card ≤ 3 * R + 12 ∧
      (∀ t ∈ horizCrossColList W, t.1 = v → q * 2 ^ (D - ℓ) ≤ t.2.1 →
        t.2.1 < (q + 1) * 2 ^ (D - ℓ) →
        ∃ j : Fin (m + 1), t.2.2 = portalCoord (cellXMin D ℓ q) (cellWidth D ℓ) m j)) :
    ∃ dec : AroraCellDecomp D m (12 * R + 49) (W.head hW.1).p (W.getLast hW.1).q,
      dec.len 0 0 0 = walkAtomicLen W ∧
      ∀ lx ly : Fin (2 ^ D), atomicWalkVisits W lx ly → dec.visitsLeaf lx ly = true := by
  classical
  set pStart := (W.head hW.1).p
  set pEnd := (W.getLast hW.1).q
  have hadj_all := consecutivePairs_adj W hW
  have hch_all : ∀ e ∈ W.consecutivePairs, e.1.q = e.2.p := fun e he ↦ (hadj_all e he).1
  -- Portal-tag existence for any crossing pair `(s₁, s₂)` entering/leaving cell.
  have hcross_tag : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ D → ∀ cx < 2 ^ ℓ, ∀ cy < 2 ^ ℓ,
      ∀ s₁ s₂, (s₁, s₂) ∈ W.consecutivePairs →
      (inCellBool D ℓ cx cy s₁ != inCellBool D ℓ cx cy s₂) = true →
      ∃ t : EndpointTag m, s₁.q = tagPt D ℓ cx cy m pStart pEnd t := by
    intro ℓ hℓ1 hℓD cx hcx cy hcy s₁ s₂ hmem hflip
    have hadj := hadj_all (s₁, s₂) hmem
    have hpow : 2 ^ ℓ * 2 ^ (D - ℓ) = 2 ^ D := by rw [← pow_add, Nat.add_sub_cancel' hℓD]
    have hw_pos : 0 < 2 ^ (D - ℓ) := Nat.two_pow_pos _
    rcases crossing_side_classify hℓD hcx hcy hadj hflip with
      ⟨hvc, hcx0, hlo, hhi⟩ | ⟨hvc, hcx1, hlo, hhi⟩ |
      ⟨hhc, hcy0, hlo, hhi⟩ | ⟨hhc, hcy1, hlo, hhi⟩
    · set u := cx * 2 ^ (D - ℓ)
      have hu1 : 1 ≤ u := by dsimp only [u]; nlinarith
      have huD : u < 2 ^ D := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcx hw_pos
      have hlu : lineLevel D u ≤ ℓ := (lineLevel_le_iff hD hℓ1 hℓD).mpr (dvd_mul_left _ _)
      have hmem_vcr : (u, s₁.cy.val, ptY s₁.q) ∈ vertCrossRowList W := by
        unfold vertCrossRowList
        refine List.mem_filterMap.mpr ⟨(s₁, s₂), hmem, ?_⟩
        rcases hvc.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · dsimp only at hl hr
          have h1 : s₁.cy = s₂.cy ∧ s₁.cx.val + 1 = s₂.cx.val := ⟨hvc.1, hl.trans hr.symm⟩
          simp [h1, hr]
        · dsimp only at hl hr
          have h2 : s₁.cy = s₂.cy ∧ s₂.cx.val + 1 = s₁.cx.val := ⟨hvc.1, hr.trans hl.symm⟩
          have h1 : ¬ (s₁.cy = s₂.cy ∧ s₁.cx.val + 1 = s₂.cx.val) := fun h ↦ by
            have := h.2; have := h2.2; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          simp [hl]
      obtain ⟨j, hj⟩ := (hV u hu1 huD ℓ hlu hℓD cy hcy).2 _ hmem_vcr rfl hlo hhi
      dsimp only at hj
      refine ⟨.west j, ?_⟩
      have hx_eq : ptX s₁.q = cellXMin D ℓ cx := by
        rw [isVertCross_ptX hadj.1 hvc]; rfl
      rw [← mkPt_eta s₁.q, hx_eq, hj]; rfl
    · set u := (cx + 1) * 2 ^ (D - ℓ)
      have hu1 : 1 ≤ u := by dsimp only [u]; nlinarith
      have huD : u < 2 ^ D := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcx1 hw_pos
      have hlu : lineLevel D u ≤ ℓ := (lineLevel_le_iff hD hℓ1 hℓD).mpr (dvd_mul_left _ _)
      have hmem_vcr : (u, s₁.cy.val, ptY s₁.q) ∈ vertCrossRowList W := by
        unfold vertCrossRowList
        refine List.mem_filterMap.mpr ⟨(s₁, s₂), hmem, ?_⟩
        rcases hvc.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · dsimp only at hl hr
          have h1 : s₁.cy = s₂.cy ∧ s₁.cx.val + 1 = s₂.cx.val := ⟨hvc.1, hl.trans hr.symm⟩
          simp [h1, hr]
        · dsimp only at hl hr
          have h2 : s₁.cy = s₂.cy ∧ s₂.cx.val + 1 = s₁.cx.val := ⟨hvc.1, hr.trans hl.symm⟩
          have h1 : ¬ (s₁.cy = s₂.cy ∧ s₁.cx.val + 1 = s₂.cx.val) := fun h ↦ by
            have := h.2; have := h2.2; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          simp [hl]
      obtain ⟨j, hj⟩ := (hV u hu1 huD ℓ hlu hℓD cy hcy).2 _ hmem_vcr rfl hlo hhi
      dsimp only at hj
      refine ⟨.east j, ?_⟩
      have hx_eq : ptX s₁.q = cellXMax D ℓ cx := by
        rw [isVertCross_ptX hadj.1 hvc]; rfl
      rw [← mkPt_eta s₁.q, hx_eq, hj]; rfl
    · set v := cy * 2 ^ (D - ℓ)
      have hv1 : 1 ≤ v := by dsimp only [v]; nlinarith
      have hvD : v < 2 ^ D := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcy hw_pos
      have hlv : lineLevel D v ≤ ℓ := (lineLevel_le_iff hD hℓ1 hℓD).mpr (dvd_mul_left _ _)
      have hmem_hcc : (v, s₁.cx.val, ptX s₁.q) ∈ horizCrossColList W := by
        unfold horizCrossColList
        refine List.mem_filterMap.mpr ⟨(s₁, s₂), hmem, ?_⟩
        rcases hhc.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · dsimp only at hl hr
          have h1 : s₁.cx = s₂.cx ∧ s₁.cy.val + 1 = s₂.cy.val := ⟨hhc.1, hl.trans hr.symm⟩
          simp [h1, hr]
        · dsimp only at hl hr
          have h2 : s₁.cx = s₂.cx ∧ s₂.cy.val + 1 = s₁.cy.val := ⟨hhc.1, hr.trans hl.symm⟩
          have h1 : ¬ (s₁.cx = s₂.cx ∧ s₁.cy.val + 1 = s₂.cy.val) := fun h ↦ by
            have := h.2; have := h2.2; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          simp [hl]
      obtain ⟨j, hj⟩ := (hH v hv1 hvD ℓ hlv hℓD cx hcx).2 _ hmem_hcc rfl hlo hhi
      dsimp only at hj
      refine ⟨.south j, ?_⟩
      have hy_eq : ptY s₁.q = cellYMin D ℓ cy := by
        rw [isHorizCross_ptY hadj.1 hhc]; rfl
      rw [← mkPt_eta s₁.q, hy_eq, hj]; rfl
    · set v := (cy + 1) * 2 ^ (D - ℓ)
      have hv1 : 1 ≤ v := by dsimp only [v]; nlinarith
      have hvD : v < 2 ^ D := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcy1 hw_pos
      have hlv : lineLevel D v ≤ ℓ := (lineLevel_le_iff hD hℓ1 hℓD).mpr (dvd_mul_left _ _)
      have hmem_hcc : (v, s₁.cx.val, ptX s₁.q) ∈ horizCrossColList W := by
        unfold horizCrossColList
        refine List.mem_filterMap.mpr ⟨(s₁, s₂), hmem, ?_⟩
        rcases hhc.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · dsimp only at hl hr
          have h1 : s₁.cx = s₂.cx ∧ s₁.cy.val + 1 = s₂.cy.val := ⟨hhc.1, hl.trans hr.symm⟩
          simp [h1, hr]
        · dsimp only at hl hr
          have h2 : s₁.cx = s₂.cx ∧ s₂.cy.val + 1 = s₁.cy.val := ⟨hhc.1, hr.trans hl.symm⟩
          have h1 : ¬ (s₁.cx = s₂.cx ∧ s₁.cy.val + 1 = s₂.cy.val) := fun h ↦ by
            have := h.2; have := h2.2; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          simp [hl]
      obtain ⟨j, hj⟩ := (hH v hv1 hvD ℓ hlv hℓD cx hcx).2 _ hmem_hcc rfl hlo hhi
      dsimp only at hj
      refine ⟨.north j, ?_⟩
      have hy_eq : ptY s₁.q = cellYMax D ℓ cy := by
        rw [isHorizCross_ptY hadj.1 hhc]; rfl
      rw [← mkPt_eta s₁.q, hy_eq, hj]; rfl
  -- Endpoint-tag existence for every maximal run in cell `(ℓ, cx, cy)`.
  have hrun_tags : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ D → ∀ cx < 2 ^ ℓ, ∀ cy < 2 ^ ℓ,
      ∀ r ∈ maximalRuns (inCellBool D ℓ cx cy) W, ∀ hr : r ≠ [],
        (∃ t₁ : EndpointTag m, (r.head hr).p = tagPt D ℓ cx cy m pStart pEnd t₁) ∧
        (∃ t₂ : EndpointTag m, (r.getLast hr).q = tagPt D ℓ cx cy m pStart pEnd t₂) := by
    intro ℓ hℓ1 hℓD cx hcx cy hcy r hr_mem hr
    obtain ⟨h1, h2⟩ := maximalRuns_endpoints (inCellBool D ℓ cx cy) hW.1 hr_mem hr
    have hPhd : inCellBool D ℓ cx cy (r.head hr) = true :=
      maximalRuns_all_P _ W r hr_mem _ (List.head_mem hr)
    have hPgl : inCellBool D ℓ cx cy (r.getLast hr) = true :=
      maximalRuns_all_P _ W r hr_mem _ (List.getLast_mem hr)
    constructor
    · rcases h1 with hhd | ⟨sP, hmemP, hPP⟩
      · exact ⟨.segStart, by rw [hhd]; rfl⟩
      · have hflip : (inCellBool D ℓ cx cy sP != inCellBool D ℓ cx cy (r.head hr)) = true := by
          simp [hPP, hPhd]
        obtain ⟨t, ht⟩ := hcross_tag ℓ hℓ1 hℓD cx hcx cy hcy sP (r.head hr) hmemP hflip
        exact ⟨t, (hadj_all _ hmemP).1.symm.trans ht⟩
    · rcases h2 with hgl | ⟨sN, hmemN, hPN⟩
      · exact ⟨.segEnd, by rw [hgl]; rfl⟩
      · have hflip : (inCellBool D ℓ cx cy (r.getLast hr) != inCellBool D ℓ cx cy sN) = true := by
          simp [hPgl, hPN]
        exact hcross_tag ℓ hℓ1 hℓD cx hcx cy hcy (r.getLast hr) sN hmemN hflip
  -- Crossing count bound `(maximalRuns (inCellBool D ℓ cx cy) W).length ≤ 12 * R + 49`.
  have hcard_runs : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ D → ∀ cx < 2 ^ ℓ, ∀ cy < 2 ^ ℓ,
      (maximalRuns (inCellBool D ℓ cx cy) W).length ≤ 12 * R + 49 := by
    intro ℓ hℓ1 hℓD cx hcx cy hcy
    set w := 2 ^ (D - ℓ)
    have hw_pos : 0 < w := Nat.two_pow_pos _
    have hpow : 2 ^ ℓ * w = 2 ^ D := by rw [← pow_add, Nat.add_sub_cancel' hℓD]
    let vcrFn : AtomicStep D × AtomicStep D → Option (ℕ × ℕ × ℝ) := fun e ↦
      if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, e.1.cy.val, ptY e.1.q)
      else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
        some (e.1.cx.val, e.1.cy.val, ptY e.1.q)
      else none
    let hccFn : AtomicStep D × AtomicStep D → Option (ℕ × ℕ × ℝ) := fun e ↦
      if e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val then some (e.2.cy.val, e.1.cx.val, ptX e.1.q)
      else if e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val then
        some (e.1.cy.val, e.1.cx.val, ptX e.1.q)
      else none
    let pW : ℕ × ℕ × ℝ → Bool := fun t ↦
      decide (0 < cx ∧ t.1 = cx * w ∧ cy * w ≤ t.2.1 ∧ t.2.1 < (cy + 1) * w)
    let pE : ℕ × ℕ × ℝ → Bool := fun t ↦
      decide (cx + 1 < 2 ^ ℓ ∧ t.1 = (cx + 1) * w ∧ cy * w ≤ t.2.1 ∧ t.2.1 < (cy + 1) * w)
    let pS : ℕ × ℕ × ℝ → Bool := fun t ↦
      decide (0 < cy ∧ t.1 = cy * w ∧ cx * w ≤ t.2.1 ∧ t.2.1 < (cx + 1) * w)
    let pN : ℕ × ℕ × ℝ → Bool := fun t ↦
      decide (cy + 1 < 2 ^ ℓ ∧ t.1 = (cy + 1) * w ∧ cx * w ≤ t.2.1 ∧ t.2.1 < (cx + 1) * w)
    have hsplit_len : ∀ L : List (AtomicStep D × AtomicStep D),
        (∀ e ∈ L, AdjSteps e.1 e.2) →
        (L.filter fun e ↦ inCellBool D ℓ cx cy e.1 != inCellBool D ℓ cx cy e.2).length ≤
          ((L.filterMap vcrFn).filter pW).length + ((L.filterMap vcrFn).filter pE).length +
          ((L.filterMap hccFn).filter pS).length + ((L.filterMap hccFn).filter pN).length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons e tl ih =>
        intro hall
        have hih := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
        have hcons_le : ∀ (f : AtomicStep D × AtomicStep D → Option (ℕ × ℕ × ℝ))
            (p : ℕ × ℕ × ℝ → Bool),
            ((tl.filterMap f).filter p).length ≤ (((e :: tl).filterMap f).filter p).length := by
          intro f p; rw [List.filterMap_cons]
          cases f e with
          | none => exact le_rfl
          | some t => rw [List.filter_cons]; split_ifs <;> simp
        rw [List.filter_cons]
        by_cases hfl : (inCellBool D ℓ cx cy e.1 != inCellBool D ℓ cx cy e.2) = true
        · simp only [hfl, ↓reduceIte, List.length_cons]
          have hW0 := hcons_le vcrFn pW; have hE0 := hcons_le vcrFn pE
          have hS0 := hcons_le hccFn pS; have hN0 := hcons_le hccFn pN
          rcases crossing_side_classify hℓD hcx hcy (hall e List.mem_cons_self) hfl with
            ⟨hvc, hcx0, hlo, hhi⟩ | ⟨hvc, hcx1, hlo, hhi⟩ |
            ⟨hhc, hcy0, hlo, hhi⟩ | ⟨hhc, hcy1, hlo, hhi⟩
          · have hv : vcrFn e = some (cx * w, e.1.cy.val, ptY e.1.q) := by
              dsimp only [vcrFn]
              rcases hvc.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · have h1 : e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val := ⟨hvc.1, hl.trans hr.symm⟩
                simp [h1, hr, w]
              · have h2 : e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val := ⟨hvc.1, hr.trans hl.symm⟩
                have h1 : ¬ (e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val) := fun h ↦ by
                  have := h.2; have := h2.2; omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                  ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; simp [hl, w]
            have hW1 : (((e :: tl).filterMap vcrFn).filter pW).length =
                ((tl.filterMap vcrFn).filter pW).length + 1 := by
              rw [List.filterMap_cons, hv, List.filter_cons]
              have hp : pW (cx * w, e.1.cy.val, ptY e.1.q) = true :=
                decide_eq_true ⟨hcx0, rfl, hlo, hhi⟩
              simp [hp]
            omega
          · have hv : vcrFn e = some ((cx + 1) * w, e.1.cy.val, ptY e.1.q) := by
              dsimp only [vcrFn]
              rcases hvc.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · have h1 : e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val := ⟨hvc.1, hl.trans hr.symm⟩
                simp [h1, hr, w]
              · have h2 : e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val := ⟨hvc.1, hr.trans hl.symm⟩
                have h1 : ¬ (e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val) := fun h ↦ by
                  have := h.2; have := h2.2; omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                  ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; simp [hl, w]
            have hE1 : (((e :: tl).filterMap vcrFn).filter pE).length =
                ((tl.filterMap vcrFn).filter pE).length + 1 := by
              rw [List.filterMap_cons, hv, List.filter_cons]
              have hp : pE ((cx + 1) * w, e.1.cy.val, ptY e.1.q) = true :=
                decide_eq_true ⟨hcx1, rfl, hlo, hhi⟩
              simp [hp]
            omega
          · have hh : hccFn e = some (cy * w, e.1.cx.val, ptX e.1.q) := by
              dsimp only [hccFn]
              rcases hhc.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · have h1 : e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val := ⟨hhc.1, hl.trans hr.symm⟩
                simp [h1, hr, w]
              · have h2 : e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val := ⟨hhc.1, hr.trans hl.symm⟩
                have h1 : ¬ (e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val) := fun h ↦ by
                  have := h.2; have := h2.2; omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                  ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; simp [hl, w]
            have hS1 : (((e :: tl).filterMap hccFn).filter pS).length =
                ((tl.filterMap hccFn).filter pS).length + 1 := by
              rw [List.filterMap_cons, hh, List.filter_cons]
              have hp : pS (cy * w, e.1.cx.val, ptX e.1.q) = true :=
                decide_eq_true ⟨hcy0, rfl, hlo, hhi⟩
              simp [hp]
            omega
          · have hh : hccFn e = some ((cy + 1) * w, e.1.cx.val, ptX e.1.q) := by
              dsimp only [hccFn]
              rcases hhc.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · have h1 : e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val := ⟨hhc.1, hl.trans hr.symm⟩
                simp [h1, hr, w]
              · have h2 : e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val := ⟨hhc.1, hr.trans hl.symm⟩
                have h1 : ¬ (e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val) := fun h ↦ by
                  have := h.2; have := h2.2; omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                  ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; simp [hl, w]
            have hN1 : (((e :: tl).filterMap hccFn).filter pN).length =
                ((tl.filterMap hccFn).filter pN).length + 1 := by
              rw [List.filterMap_cons, hh, List.filter_cons]
              have hp : pN ((cy + 1) * w, e.1.cx.val, ptX e.1.q) = true :=
                decide_eq_true ⟨hcy1, rfl, hlo, hhi⟩
              simp [hp]
            omega
        · simp only [hfl, Bool.false_eq_true, ↓reduceIte]
          have hW0 := hcons_le vcrFn pW; have hE0 := hcons_le vcrFn pE
          have hS0 := hcons_le hccFn pS; have hN0 := hcons_le hccFn pN
          omega
    have hW_bd : ((vertCrossRowList W).filter pW).length ≤ 3 * R + 12 := by
      by_cases hcx0 : 0 < cx
      · have hu1 : 1 ≤ cx * w := by nlinarith
        have huD : cx * w < 2 ^ D := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcx hw_pos
        have hlu : lineLevel D (cx * w) ≤ ℓ := (lineLevel_le_iff hD hℓ1 hℓD).mpr (dvd_mul_left _ _)
        have hb := (hV (cx * w) hu1 huD ℓ hlu hℓD cy hcy).1
        have heq : ((vertCrossRowList W).filter pW).length =
            ((vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦
              t.1 = cx * w ∧ cy * w ≤ t.2.1 ∧ t.2.1 < (cy + 1) * w).card := by
          rw [Multiset.filter_coe, Multiset.coe_card]
          congr 1; refine List.filter_congr fun t _ ↦ ?_; simp [pW, hcx0]
        rw [heq]; convert hb using 1
      · have h0 : (vertCrossRowList W).filter pW = [] := by
          rw [List.filter_eq_nil_iff]; intro t _; simp [pW, hcx0]
        simp [h0]
    have hE_bd : ((vertCrossRowList W).filter pE).length ≤ 3 * R + 12 := by
      by_cases hcx1 : cx + 1 < 2 ^ ℓ
      · have hu1 : 1 ≤ (cx + 1) * w := by nlinarith
        have huD : (cx + 1) * w < 2 ^ D := by
          rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcx1 hw_pos
        have hlu : lineLevel D ((cx + 1) * w) ≤ ℓ :=
          (lineLevel_le_iff hD hℓ1 hℓD).mpr (dvd_mul_left _ _)
        have hb := (hV ((cx + 1) * w) hu1 huD ℓ hlu hℓD cy hcy).1
        have heq : ((vertCrossRowList W).filter pE).length =
            ((vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦
              t.1 = (cx + 1) * w ∧ cy * w ≤ t.2.1 ∧ t.2.1 < (cy + 1) * w).card := by
          rw [Multiset.filter_coe, Multiset.coe_card]
          congr 1; refine List.filter_congr fun t _ ↦ ?_; simp [pE, hcx1]
        rw [heq]; convert hb using 1
      · have h0 : (vertCrossRowList W).filter pE = [] := by
          rw [List.filter_eq_nil_iff]; intro t _; simp [pE, hcx1]
        simp [h0]
    have hS_bd : ((horizCrossColList W).filter pS).length ≤ 3 * R + 12 := by
      by_cases hcy0 : 0 < cy
      · have hv1 : 1 ≤ cy * w := by nlinarith
        have hvD : cy * w < 2 ^ D := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcy hw_pos
        have hlv : lineLevel D (cy * w) ≤ ℓ := (lineLevel_le_iff hD hℓ1 hℓD).mpr (dvd_mul_left _ _)
        have hb := (hH (cy * w) hv1 hvD ℓ hlv hℓD cx hcx).1
        have heq : ((horizCrossColList W).filter pS).length =
            ((horizCrossColList W : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦
              t.1 = cy * w ∧ cx * w ≤ t.2.1 ∧ t.2.1 < (cx + 1) * w).card := by
          rw [Multiset.filter_coe, Multiset.coe_card]
          congr 1; refine List.filter_congr fun t _ ↦ ?_; simp [pS, hcy0]
        rw [heq]; convert hb using 1
      · have h0 : (horizCrossColList W).filter pS = [] := by
          rw [List.filter_eq_nil_iff]; intro t _; simp [pS, hcy0]
        simp [h0]
    have hN_bd : ((horizCrossColList W).filter pN).length ≤ 3 * R + 12 := by
      by_cases hcy1 : cy + 1 < 2 ^ ℓ
      · have hv1 : 1 ≤ (cy + 1) * w := by nlinarith
        have hvD : (cy + 1) * w < 2 ^ D := by
          rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcy1 hw_pos
        have hlv : lineLevel D ((cy + 1) * w) ≤ ℓ :=
          (lineLevel_le_iff hD hℓ1 hℓD).mpr (dvd_mul_left _ _)
        have hb := (hH ((cy + 1) * w) hv1 hvD ℓ hlv hℓD cx hcx).1
        have heq : ((horizCrossColList W).filter pN).length =
            ((horizCrossColList W : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦
              t.1 = (cy + 1) * w ∧ cx * w ≤ t.2.1 ∧ t.2.1 < (cx + 1) * w).card := by
          rw [Multiset.filter_coe, Multiset.coe_card]
          congr 1; refine List.filter_congr fun t _ ↦ ?_; simp [pN, hcy1]
        rw [heq]; convert hb using 1
      · have h0 : (horizCrossColList W).filter pN = [] := by
          rw [List.filter_eq_nil_iff]; intro t _; simp [pN, hcy1]
        simp [h0]
    have hlen1 := maximalRuns_length_le (inCellBool D ℓ cx cy) W
    have hlen2 := hsplit_len W.consecutivePairs hadj_all
    change (W.consecutivePairs.filter fun e ↦
        inCellBool D ℓ cx cy e.1 != inCellBool D ℓ cx cy e.2).length ≤
      ((vertCrossRowList W).filter pW).length + ((vertCrossRowList W).filter pE).length +
      ((horizCrossColList W).filter pS).length + ((horizCrossColList W).filter pN).length at hlen2
    omega
  -- Define `tags` via `Classical.choose` matching `runListPairs`.
  let chooseTags (ℓ cx cy : ℕ) : List (EndpointTag m × EndpointTag m) :=
    if h : 1 ≤ ℓ ∧ ℓ ≤ D ∧ cx < 2 ^ ℓ ∧ cy < 2 ^ ℓ then
      (maximalRuns (inCellBool D ℓ cx cy) W).attach.map fun ⟨r, hr_mem⟩ ↦
        have hr : r ≠ [] := maximalRuns_ne_nil _ W r hr_mem
        have ht := hrun_tags ℓ h.1 h.2.1 cx h.2.2.1 cy h.2.2.2 r hr_mem hr
        (Classical.choose ht.1, Classical.choose ht.2)
    else if ℓ = 0 then [(.segStart, .segEnd)] else []
  have htags_pts : ∀ ℓ, ℓ ≤ D → ∀ cx < 2 ^ ℓ, ∀ cy < 2 ^ ℓ,
      (chooseTags ℓ cx cy).map (fun e ↦
        (tagPt D ℓ cx cy m pStart pEnd e.1, tagPt D ℓ cx cy m pStart pEnd e.2)) =
        runListPairs (maximalRuns (inCellBool D ℓ cx cy) W) := by
    intro ℓ hℓD cx hcx cy hcy
    by_cases h0 : ℓ = 0
    · subst h0
      have hcx0 : cx = 0 := by simp at hcx; omega
      have hcy0 : cy = 0 := by simp at hcy; omega
      subst hcx0; subst hcy0
      have hall : ∀ s ∈ W, inCellBool D 0 0 0 s = true := fun s _ ↦ by
        rw [inCellBool_eq_decide]
        exact decide_eq_true ⟨Nat.div_eq_of_lt (by simp), Nat.div_eq_of_lt (by simp)⟩
      rw [maximalRuns_eq_singleton_of_all _ W hW.1 hall]
      simp [chooseTags, tagPt_segStart, tagPt_segEnd, runListPairs_cons, runListPairs_nil,
        runPair_of_ne_nil hW.1, pStart, pEnd]
    · have hcond : 1 ≤ ℓ ∧ ℓ ≤ D ∧ cx < 2 ^ ℓ ∧ cy < 2 ^ ℓ := ⟨by omega, hℓD, hcx, hcy⟩
      have hct : chooseTags ℓ cx cy =
          (maximalRuns (inCellBool D ℓ cx cy) W).attach.map fun ⟨r, hr_mem⟩ ↦
            have hr : r ≠ [] := maximalRuns_ne_nil _ W r hr_mem
            have ht := hrun_tags ℓ hcond.1 hcond.2.1 cx hcond.2.2.1 cy hcond.2.2.2 r hr_mem hr
            (Classical.choose ht.1, Classical.choose ht.2) := by
        dsimp only [chooseTags]
        split_ifs
        rfl
      rw [hct, List.map_map]
      have hgen : ∀ (L : List (List (AtomicStep D)))
          (hsub : ∀ r ∈ L, r ∈ maximalRuns (inCellBool D ℓ cx cy) W),
          (L.attach.map fun ⟨r, hrL⟩ ↦
            let hr_mem := hsub r hrL
            have hr : r ≠ [] := maximalRuns_ne_nil _ W r hr_mem
            have ht := hrun_tags ℓ hcond.1 hcond.2.1 cx hcond.2.2.1 cy hcond.2.2.2 r hr_mem hr
            (tagPt D ℓ cx cy m pStart pEnd (Classical.choose ht.1),
             tagPt D ℓ cx cy m pStart pEnd (Classical.choose ht.2))) = runListPairs L := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons r tl ih =>
          intro hsub
          have hr_mem := hsub r List.mem_cons_self
          have hr : r ≠ [] := maximalRuns_ne_nil _ W r hr_mem
          have ht := hrun_tags ℓ hcond.1 hcond.2.1 cx hcond.2.2.1 cy hcond.2.2.2 r hr_mem hr
          have h1 : tagPt D ℓ cx cy m pStart pEnd (Classical.choose ht.1) = (r.head hr).p :=
            (Classical.choose_spec ht.1).symm
          have h2 : tagPt D ℓ cx cy m pStart pEnd (Classical.choose ht.2) = (r.getLast hr).q :=
            (Classical.choose_spec ht.2).symm
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, h1, h2,
            runListPairs_cons, runPair_of_ne_nil hr]
          congr 1
          exact ih fun u hu ↦ hsub u (List.mem_cons_of_mem _ hu)
      exact hgen (maximalRuns (inCellBool D ℓ cx cy) W) fun _ h ↦ h
  -- Cell length = sum of `AtomicStep.len` over steps in cell `(ℓ, cx, cy)`.
  let cellLen (ℓ cx cy : ℕ) : ℝ :=
    ((W.filter (inCellBool D ℓ cx cy)).map AtomicStep.len).sum
  -- Construct `AroraCellDecomp`.
  let dec : AroraCellDecomp D m (12 * R + 49) pStart pEnd :=
    { tags := chooseTags
      len := cellLen
      visitsLeaf := fun lx ly ↦ decide (atomicWalkVisits W lx ly)
      len_nonneg := fun ℓ cx cy ↦ List.sum_nonneg fun x hx ↦ by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact s.len_nonneg
      root_tags := by simp [chooseTags]
      card_le := fun ℓ hℓ1 hℓD cx hcx cy hcy ↦ by
        have hcond : 1 ≤ ℓ ∧ ℓ ≤ D ∧ cx < 2 ^ ℓ ∧ cy < 2 ^ ℓ := ⟨hℓ1, hℓD, hcx, hcy⟩
        dsimp only [chooseTags]
        split_ifs
        rw [List.length_map, List.length_attach]
        exact hcard_runs ℓ hℓ1 hℓD cx hcx cy hcy
      internal_len := fun ℓ hℓ cx hcx cy hcy ↦ by
        have hpart : ∀ s : AtomicStep D,
            (if inCellBool D ℓ cx cy s then s.len else 0) =
            (if inCellBool D (ℓ + 1) (2 * cx) (2 * cy) s then s.len else 0) +
            (if inCellBool D (ℓ + 1) (2 * cx + 1) (2 * cy) s then s.len else 0) +
            (if inCellBool D (ℓ + 1) (2 * cx) (2 * cy + 1) s then s.len else 0) +
            (if inCellBool D (ℓ + 1) (2 * cx + 1) (2 * cy + 1) s then s.len else 0) := by
          intro s
          have hpow : 2 ^ (D - ℓ) = 2 * 2 ^ (D - (ℓ + 1)) := by
            rw [show D - ℓ = (D - (ℓ + 1)) + 1 by omega, pow_succ']
          have hxdiv : s.cx.val / 2 ^ (D - ℓ) = (s.cx.val / 2 ^ (D - (ℓ + 1))) / 2 := by
            rw [hpow, mul_comm, Nat.div_div_eq_div_mul]
          have hydiv : s.cy.val / 2 ^ (D - ℓ) = (s.cy.val / 2 ^ (D - (ℓ + 1))) / 2 := by
            rw [hpow, mul_comm, Nat.div_div_eq_div_mul]
          have hq : ∀ a b : ℕ, (a / 2 = b) ↔ (a = 2 * b ∨ a = 2 * b + 1) := by intro a b; omega
          simp only [inCellBool_eq_decide, decide_eq_true_eq, hxdiv, hydiv, hq]
          set qx := s.cx.val / 2 ^ (D - (ℓ + 1))
          set qy := s.cy.val / 2 ^ (D - (ℓ + 1))
          by_cases hx0 : qx = 2 * cx
          · by_cases hy0 : qy = 2 * cy
            · simp [hx0, hy0]
            · by_cases hy1 : qy = 2 * cy + 1
              · simp [hx0, hy1]
              · simp [hx0, hy0, hy1]
          · by_cases hx1 : qx = 2 * cx + 1
            · by_cases hy0 : qy = 2 * cy
              · simp [hx1, hy0]
              · by_cases hy1 : qy = 2 * cy + 1
                · simp [hx1, hy1]
                · simp [hx1, hy0, hy1]
            · simp [hx0, hx1]
        have hfilt_sum : ∀ (P : AtomicStep D → Bool) (L : List (AtomicStep D)),
            ((L.filter P).map AtomicStep.len).sum =
              (L.map fun s ↦ if P s then s.len else 0).sum := by
          intro P L; induction L with
          | nil => simp
          | cons s tl ih =>
            rw [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases hP : P s = true <;> simp [hP, ih]
        have hsum_gen : ∀ L : List (AtomicStep D),
            (L.map fun s ↦ if inCellBool D ℓ cx cy s then s.len else 0).sum =
            (L.map fun s ↦ if inCellBool D (ℓ + 1) (2 * cx) (2 * cy) s then s.len else 0).sum +
            (L.map fun s ↦ if inCellBool D (ℓ + 1) (2 * cx + 1) (2 * cy) s then s.len else 0).sum +
            (L.map fun s ↦ if inCellBool D (ℓ + 1) (2 * cx) (2 * cy + 1) s then s.len else 0).sum +
            (L.map fun s ↦
              if inCellBool D (ℓ + 1) (2 * cx + 1) (2 * cy + 1) s then s.len else 0).sum := by
          intro L; induction L with
          | nil => simp
          | cons s tl ih =>
            simp only [List.map_cons, List.sum_cons]
            linarith [hpart s, ih]
        dsimp only [cellLen]
        rw [hfilt_sum, hfilt_sum, hfilt_sum, hfilt_sum, hfilt_sum]
        exact hsum_gen W
      internal_glue := fun ℓ hℓ cx hcx cy hcy ↦ by
        dsimp only
        have hpow_succ : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
        rw [htags_pts ℓ hℓ.le cx hcx cy hcy,
          htags_pts (ℓ + 1) hℓ (2 * cx) (by omega) (2 * cy) (by omega),
          htags_pts (ℓ + 1) hℓ (2 * cx + 1) (by omega) (2 * cy) (by omega),
          htags_pts (ℓ + 1) hℓ (2 * cx) (by omega) (2 * cy + 1) (by omega),
          htags_pts (ℓ + 1) hℓ (2 * cx + 1) (by omega) (2 * cy + 1) (by omega)]
        set P := inCellBool D ℓ cx cy
        let childIdx : AtomicStep D → Fin 4 := fun s ↦
          let bx := (s.cx.val / 2 ^ (D - (ℓ + 1))) % 2
          let by_ := (s.cy.val / 2 ^ (D - (ℓ + 1))) % 2
          ⟨bx + 2 * by_, by omega⟩
        have hchild_eq : ∀ (c : Fin 4) (s : AtomicStep D),
            (P s && decide (childIdx s = c)) =
              match c.val with
              | 0 => inCellBool D (ℓ + 1) (2 * cx) (2 * cy) s
              | 1 => inCellBool D (ℓ + 1) (2 * cx + 1) (2 * cy) s
              | 2 => inCellBool D (ℓ + 1) (2 * cx) (2 * cy + 1) s
              | _ => inCellBool D (ℓ + 1) (2 * cx + 1) (2 * cy + 1) s := by
          intro c s
          have hpow : 2 ^ (D - ℓ) = 2 * 2 ^ (D - (ℓ + 1)) := by
            rw [show D - ℓ = (D - (ℓ + 1)) + 1 by omega, pow_succ']
          have hxdiv : s.cx.val / 2 ^ (D - ℓ) = (s.cx.val / 2 ^ (D - (ℓ + 1))) / 2 := by
            rw [hpow, mul_comm, Nat.div_div_eq_div_mul]
          have hydiv : s.cy.val / 2 ^ (D - ℓ) = (s.cy.val / 2 ^ (D - (ℓ + 1))) / 2 := by
            rw [hpow, mul_comm, Nat.div_div_eq_div_mul]
          set qx := s.cx.val / 2 ^ (D - (ℓ + 1))
          set qy := s.cy.val / 2 ^ (D - (ℓ + 1))
          fin_cases c <;> (
            dsimp only [P, childIdx]
            simp_rw [inCellBool_eq_decide]
            rw [hxdiv, hydiv]
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
            omega)
        have hmr_c : ∀ c : Fin 4,
            maximalRuns (fun s ↦ P s && decide (childIdx s = c)) W =
              (maximalRuns P W).flatMap fun r ↦
                ((splitByPartition childIdx r).filter fun p ↦ decide (p.1 = c)).map Prod.snd := by
          intro c
          rw [maximalRuns_sub P (fun s ↦ P s && decide (childIdx s = c))
            (fun s h ↦ (Bool.and_eq_true _ _ |>.mp h).1) W]
          refine List.flatMap_congr fun r hr ↦ ?_
          have hP_r : ∀ s ∈ r, P s = true := maximalRuns_all_P P W r hr
          have hfun_eq : maximalRuns (fun s ↦ P s && decide (childIdx s = c)) r =
              maximalRuns (fun s ↦ decide (childIdx s = c)) r :=
            maximalRuns_congr r fun s hs ↦ by simp [hP_r s hs]
          rw [hfun_eq, maximalRuns_eq_splitByPartition_filter]
        have h0 : inCellBool D (ℓ + 1) (2 * cx) (2 * cy) =
            fun s ↦ P s && decide (childIdx s = 0) := funext fun s ↦ (hchild_eq 0 s).symm
        have h1 : inCellBool D (ℓ + 1) (2 * cx + 1) (2 * cy) =
            fun s ↦ P s && decide (childIdx s = 1) := funext fun s ↦ (hchild_eq 1 s).symm
        have h2 : inCellBool D (ℓ + 1) (2 * cx) (2 * cy + 1) =
            fun s ↦ P s && decide (childIdx s = 2) := funext fun s ↦ (hchild_eq 2 s).symm
        have h3 : inCellBool D (ℓ + 1) (2 * cx + 1) (2 * cy + 1) =
            fun s ↦ P s && decide (childIdx s = 3) := funext fun s ↦ (hchild_eq 3 s).symm
        rw [h0, h1, h2, h3, hmr_c 0, hmr_c 1, hmr_c 2, hmr_c 3,
          ← runListPairs_append, ← runListPairs_append, ← runListPairs_append]
        have hperm_runs := perm_flatMap_fin4 (splitByPartition childIdx) (maximalRuns P W)
        refine GluesTo.trans (GluesTo.perm (runListPairs_perm hperm_runs)) ?_
        have hfl_pairs : runListPairs ((maximalRuns P W).flatMap fun r ↦
              (splitByPartition childIdx r).map Prod.snd) =
            (maximalRuns P W).flatMap fun r ↦
              runListPairs ((splitByPartition childIdx r).map Prod.snd) := by
          simp_rw [runListPairs_eq_filterMap]; exact List.filterMap_flatMap
        have hpar_pairs : runListPairs (maximalRuns P W) =
            (maximalRuns P W).flatMap fun r ↦ runListPairs [r] := by
          have hgen : ∀ L : List (List (AtomicStep D)),
              runListPairs L = L.flatMap fun r ↦ runListPairs [r] := by
            intro L; induction L with
            | nil => rfl
            | cons r tl ih =>
              simp only [runListPairs_cons, runListPairs_nil, List.flatMap_cons] at ih ⊢
              cases runPair r <;> simp [ih]
          exact hgen _
        rw [hfl_pairs, hpar_pairs]
        refine gluesTo_flatMap _ _ (maximalRuns P W) fun r hr_mem ↦ ?_
        have hr : r ≠ [] := maximalRuns_ne_nil P W r hr_mem
        have hchunks_ne : (splitByPartition childIdx r).map Prod.snd ≠ [] := by
          cases r with
          | nil => exact absurd rfl hr
          | cons a tl => obtain ⟨r₀, rs, h⟩ := splitByPartition_head_color childIdx a tl; simp [h]
        have hchunks_all : ∀ u ∈ (splitByPartition childIdx r).map Prod.snd, u ≠ [] := by
          intro u hu
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          exact splitByPartition_ne_nil childIdx r p hp
        have hch_r : ∀ e ∈ r.consecutivePairs, e.1.q = e.2.p := fun e he ↦
          hch_all e (maximalRuns_consecutivePairs_sub P W r hr_mem e he)
        have hgl := gluesTo_of_flatten ((splitByPartition childIdx r).map Prod.snd)
          hchunks_ne hchunks_all (by rwa [splitByPartition_flatten])
        have hpair_r : runListPairs [r] = [((r.head hr).p, (r.getLast hr).q)] := by
          simp [runListPairs_cons, runListPairs_nil, runPair_of_ne_nil hr]
        rw [hpair_r]
        simpa only [splitByPartition_flatten] using hgl
      leaf_lower_bound := fun lx ly ↦ by
        have hpts_eq : (chooseTags D lx.val ly.val).map (fun e ↦
              (tagPt D D lx.val ly.val m pStart pEnd e.1,
               tagPt D D lx.val ly.val m pStart pEnd e.2)) =
            runListPairs (maximalRuns (inCellBool D D lx.val ly.val) W) :=
          htags_pts D le_rfl lx.val lx.isLt ly.val ly.isLt
        set rs := maximalRuns (inCellBool D D lx.val ly.val) W
        have hrs_ne : ∀ r ∈ rs, r ≠ [] := maximalRuns_ne_nil _ W
        have hlen_rs : (runListPairs rs).length = rs.length := runListPairs_length_of_ne_nil hrs_ne
        have hwal_eq : ∀ L : List (AtomicStep D), (L.map AtomicStep.len).sum = walkAtomicLen L := by
          intro L; induction L with
          | nil => simp [walkAtomicLen_nil]
          | cons s tl ih => rw [List.map_cons, List.sum_cons, walkAtomicLen_cons, ih]
        have hsum_len : cellLen D lx.val ly.val =
            ∑ j : Fin rs.length, walkAtomicLen (rs[j.val]'j.isLt) := by
          have h1 : cellLen D lx.val ly.val = (rs.map walkAtomicLen).sum := by
            dsimp only [cellLen]
            rw [← maximalRuns_flatten_eq_filter]
            have hgen : ∀ L : List (List (AtomicStep D)),
                (L.flatten.map AtomicStep.len).sum = (L.map walkAtomicLen).sum := by
              intro L; induction L with
              | nil => simp
              | cons u tl ih =>
                simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons, ih, hwal_eq]
            exact hgen rs
          have hlist_fin : ∀ L : List (List (AtomicStep D)),
              (L.map walkAtomicLen).sum = ∑ j : Fin L.length, walkAtomicLen (L[j.val]'j.isLt) := by
            intro L; induction L with
            | nil => simp
            | cons u tl ih =>
              rw [List.map_cons, List.sum_cons]
              change walkAtomicLen u + (tl.map walkAtomicLen).sum =
                ∑ j : Fin (tl.length + 1), walkAtomicLen ((u :: tl)[j.val]'j.isLt)
              rw [Fin.sum_univ_succ]
              simpa only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
                List.getElem_cons_succ] using congrArg (walkAtomicLen u + ·) ih
          exact h1.trans (hlist_fin rs)
        have hget_pair : ∀ (j : ℕ) (hj : j < rs.length),
            (runListPairs rs)[j]'(by omega) =
              (((rs[j]'hj).head (hrs_ne _ (List.getElem_mem hj))).p,
               ((rs[j]'hj).getLast (hrs_ne _ (List.getElem_mem hj))).q) := by
          have hgen : ∀ (L : List (List (AtomicStep D))) (hne : ∀ r ∈ L, r ≠ [])
              (j : ℕ) (hj : j < L.length),
              (runListPairs L)[j]'(by rw [runListPairs_length_of_ne_nil hne]; exact hj) =
                (((L[j]'hj).head (hne _ (List.getElem_mem hj))).p,
                 ((L[j]'hj).getLast (hne _ (List.getElem_mem hj))).q) := by
            intro L; induction L with
            | nil => intro _ _ hj; simp at hj
            | cons u tl ih =>
              intro hne j hj
              have hu := hne u List.mem_cons_self
              cases j with
              | zero => simp [runListPairs_cons, runPair_of_ne_nil hu]
              | succ j' =>
                simp only [runListPairs_cons, runPair_of_ne_nil hu, List.getElem_cons_succ]
                exact ih (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) j' (by simpa using hj)
          exact hgen rs hrs_ne
        dsimp only
        rw [hpts_eq]
        by_cases hvis : atomicWalkVisits W lx ly
        · simp only [decide_eq_true hvis, ↓reduceIte]
          obtain ⟨s, hsW, hcx, hcy, hpq⟩ := hvis
          have hPs : inCellBool D D lx.val ly.val s = true := by
            rw [inCellBool_eq_decide]; simp [hcx, hcy]
          have hs_fl : s ∈ rs.flatten := by
            rw [maximalRuns_flatten_eq_filter]; exact List.mem_filter.mpr ⟨hsW, hPs⟩
          obtain ⟨r₀, hr₀_mem, hsr₀⟩ := List.mem_flatten.mp hs_fl
          obtain ⟨i0, hi0, hr₀_eq⟩ := List.mem_iff_getElem.mp hr₀_mem
          refine ⟨⟨i0, by omega⟩, ?_⟩
          rw [hsum_len]
          have hsum_cast :
              ∑ j : Fin (runListPairs rs).length,
                (if j = ⟨i0, by omega⟩ then
                  dist ((runListPairs rs)[j.val]'j.isLt).1 (leafCenter lx ly) +
                    dist (leafCenter lx ly) ((runListPairs rs)[j.val]'j.isLt).2
                else dist ((runListPairs rs)[j.val]'j.isLt).1
                  ((runListPairs rs)[j.val]'j.isLt).2) =
              ∑ j : Fin rs.length,
                (if j = ⟨i0, hi0⟩ then
                  dist ((runListPairs rs)[j.val]'(by omega)).1 (leafCenter lx ly) +
                    dist (leafCenter lx ly) ((runListPairs rs)[j.val]'(by omega)).2
                else dist ((runListPairs rs)[j.val]'(by omega)).1
                  ((runListPairs rs)[j.val]'(by omega)).2) := by
            refine Fintype.sum_equiv (Fin.castOrderIso hlen_rs).toEquiv _ _ fun j ↦ ?_
            simp [Fin.ext_iff]
          rw [hsum_cast]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hget_pair j.val j.isLt]
          have hch_j : ∀ e ∈ (rs[j.val]'j.isLt).consecutivePairs, e.1.q = e.2.p := fun e he ↦
            hch_all e (maximalRuns_consecutivePairs_sub _ W _ (List.getElem_mem j.isLt) e he)
          by_cases hji : j = ⟨i0, hi0⟩
          · subst hji
            simp only [↓reduceIte]
            exact dist_via_point_le_walkAtomicLen (leafCenter lx ly) (rs[i0]'hi0)
              (hrs_ne _ (List.getElem_mem hi0)) hch_j ⟨s, hr₀_eq ▸ hsr₀, hpq⟩
          · simp only [hji, ↓reduceIte]
            exact dist_endpoints_le_walkAtomicLen (rs[j.val]'j.isLt)
              (hrs_ne _ (List.getElem_mem j.isLt)) hch_j
        · simp only [decide_eq_false hvis, Bool.false_eq_true, ↓reduceIte]
          rw [hsum_len]
          have hsum_cast :
              ∑ j : Fin (runListPairs rs).length,
                dist ((runListPairs rs)[j.val]'j.isLt).1 ((runListPairs rs)[j.val]'j.isLt).2 =
              ∑ j : Fin rs.length,
                dist ((runListPairs rs)[j.val]'(by omega)).1
                  ((runListPairs rs)[j.val]'(by omega)).2 :=
            Fintype.sum_equiv (Fin.castOrderIso hlen_rs).toEquiv _ _ fun _ ↦ rfl
          rw [hsum_cast]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hget_pair j.val j.isLt]
          have hch_j : ∀ e ∈ (rs[j.val]'j.isLt).consecutivePairs, e.1.q = e.2.p := fun e he ↦
            hch_all e (maximalRuns_consecutivePairs_sub _ W _ (List.getElem_mem j.isLt) e he)
          exact dist_endpoints_le_walkAtomicLen (rs[j.val]'j.isLt)
            (hrs_ne _ (List.getElem_mem j.isLt)) hch_j }
  refine ⟨dec, ?_, fun lx ly hv ↦ by simp [dec, hv]⟩
  change ((W.filter (inCellBool D 0 0 0)).map AtomicStep.len).sum = walkAtomicLen W
  have hall : ∀ s ∈ W, inCellBool D 0 0 0 s = true := fun s _ ↦ by
    rw [inCellBool_eq_decide]
    exact decide_eq_true ⟨Nat.div_eq_of_lt (by simp), Nat.div_eq_of_lt (by simp)⟩
  rw [List.filter_eq_self.mpr hall]
  have hwal_eq : ∀ L : List (AtomicStep D), (L.map AtomicStep.len).sum = walkAtomicLen L := by
    intro L; induction L with
    | nil => simp [walkAtomicLen_nil]
    | cons s tl ih => rw [List.map_cons, List.sum_cons, walkAtomicLen_cons, ih]
  exact hwal_eq W

end CellDecomposition

/-! ### Simultaneous Multi-Segment Shift Averaging & `arora_structure_theorem` -/

section SimultaneousStructure

private theorem gridWalkEvents_mem_Ico {d : ℕ} (pts : List (ℕ × ℕ)) (hne : pts ≠ [])
    (hb : ∀ p ∈ pts, p.1 < 2 ^ d ∧ p.2 < 2 ^ d) :
    (∀ e ∈ gridWalkVertEvents pts, 1 ≤ e.1 ∧ e.1 < 2 ^ d) ∧
    (∀ e ∈ gridWalkHorizEvents pts, 1 ≤ e.1 ∧ e.1 < 2 ^ d) := by
  let pts' : List (Fin (2 ^ d) × Fin (2 ^ d)) :=
    pts.attach.map fun ⟨p, hp⟩ ↦ (⟨p.1, (hb p hp).1⟩, ⟨p.2, (hb p hp).2⟩)
  have hpts'_ne : pts' ≠ [] := by
    dsimp only [pts']; intro h; exact hne (by simpa using h)
  have hpts'_vals : pts'.map (fun p ↦ (p.1.val, p.2.val)) = pts :=
    List.ext_getElem (by simp [pts']) fun i hi _ ↦ by simp [pts']
  obtain ⟨_, _, _, _, _, hvc, hhc⟩ := subdivideGridWalk_spec pts' hpts'_ne
  rw [hpts'_vals] at hvc hhc
  constructor
  · intro e he
    rw [← hvc, vertCrossList_eq_map_rowList] at he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have hsp := vertCrossRowList_mem_spec ht
    exact ⟨hsp.1, hsp.2.1⟩
  · intro e he
    rw [← hhc, ← vertCrossList_swapXY, vertCrossList_eq_map_rowList] at he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have hsp := vertCrossRowList_mem_spec ht
    exact ⟨hsp.1, hsp.2.1⟩

private theorem sum_filter_length_events {N : ℕ} (ev : List (ℕ × ℝ))
    (hb : ∀ e ∈ ev, 1 ≤ e.1 ∧ e.1 < N) :
    ∑ k ∈ Finset.Ico 1 N, (ev.filter fun e ↦ decide (e.1 = k)).length = ev.length := by
  induction ev with
  | nil => simp
  | cons e tl ih =>
    have htl := ih fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)
    have he := hb e List.mem_cons_self
    have hstep : ∑ k ∈ Finset.Ico 1 N, ((e :: tl).filter fun x ↦ decide (x.1 = k)).length =
        ∑ k ∈ Finset.Ico 1 N,
          ((if e.1 = k then 1 else 0) + (tl.filter fun x ↦ decide (x.1 = k)).length) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [List.filter_cons]
      by_cases h : e.1 = k <;> simp [h, add_comm]
    rw [hstep, Finset.sum_add_distrib, htl, List.length_cons]
    have h1 : ∑ k ∈ Finset.Ico 1 N, (if e.1 = k then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq]; simp [Finset.mem_Ico.mpr he]
    omega

private theorem walkLen_shift_nat (a b : ℕ) :
    ∀ pts : List (ℕ × ℕ),
      walkLen (pts.map fun p ↦ mkPt ((p.1 + a : ℕ) : ℝ) ((p.2 + b : ℕ) : ℝ)) =
        walkLen (pts.map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ))
  | [] => rfl
  | [_] => by simp [walkLen_singleton]
  | p :: q :: tl => by
    simp only [List.map_cons, walkLen_cons_cons]
    have hih := walkLen_shift_nat a b (q :: tl)
    simp only [List.map_cons] at hih
    have hdist : dist (mkPt ((p.1 + a : ℕ) : ℝ) ((p.2 + b : ℕ) : ℝ))
          (mkPt ((q.1 + a : ℕ) : ℝ) ((q.2 + b : ℕ) : ℝ)) =
        dist (mkPt (p.1 : ℝ) (p.2 : ℝ)) (mkPt (q.1 : ℝ) (q.2 : ℝ)) := by
      rw [dist_eq_sqrt, dist_eq_sqrt]
      simp only [ptX_mkPt, ptY_mkPt, Nat.cast_add]; ring_nf
    rw [hdist, hih]

/-- Exact average overhead bound along one coordinate axis (independent of the other shift). -/
private theorem sum_shift_axis_overhead_le {D R m : ℕ} (hD : 1 ≤ D) (hR : 2 ≤ R) (hm : 1 ≤ m)
    (ev : List (ℕ × ℝ)) (hev : ∀ e ∈ ev, 1 ≤ e.1 ∧ e.1 < 2 ^ (D - 1)) (shiftOther : ℕ) :
    let lineMS (a : Fin (2 ^ (D - 1))) (u : ℕ) : Multiset ℝ :=
      (((ev.map fun e ↦ (e.1 + a.val, e.2 + (shiftOther : ℝ))).filter
        fun e ↦ decide (e.1 = u)).map Prod.snd : List ℝ)
    ∑ a : Fin (2 ^ (D - 1)), ∑ u ∈ Finset.Ico 1 (2 ^ D),
      ((∑ ℓ ∈ Finset.Icc (lineLevel D u) D,
          6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (lineMS a u)).2 ℓ : ℝ)) +
        ((lineMS a u).card : ℝ) * (cellWidth D (lineLevel D u) / (m : ℝ))) ≤
      (6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ)) * (ev.length : ℝ) *
        ((2 ^ (D - 1) : ℕ) : ℝ) := by
  intro lineMS
  have h2pow : 2 ^ (D - 1) + 2 ^ (D - 1) = 2 ^ D := by
    have : 2 ^ D = 2 * 2 ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hD]
    omega
  let baseMS (k : ℕ) : Multiset ℝ :=
    (((ev.filter fun e ↦ decide (e.1 = k)).map fun e ↦ e.2 + (shiftOther : ℝ)) : List ℝ)
  have hline_eq : ∀ (a : Fin (2 ^ (D - 1))) (k : ℕ), lineMS a (k + a.val) = baseMS k := by
    intro a k
    dsimp only [lineMS, baseMS]
    congr 1
    rw [List.filter_map, List.map_map]
    have h1 : ((fun e : ℕ × ℝ ↦ decide (e.1 = k + a.val)) ∘
        fun e : ℕ × ℝ ↦ (e.1 + a.val, e.2 + (shiftOther : ℝ))) =
        fun e : ℕ × ℝ ↦ decide (e.1 = k) := by
      funext e; simp
    rw [h1]; rfl
  have hline_zero : ∀ (a : Fin (2 ^ (D - 1))) (u : ℕ),
      (∀ k ∈ Finset.Ico 1 (2 ^ (D - 1)), u ≠ k + a.val) → lineMS a u = 0 := by
    intro a u hnot
    dsimp only [lineMS]
    have hemp : ((ev.map fun e ↦ (e.1 + a.val, e.2 + (shiftOther : ℝ))).filter
        fun e ↦ decide (e.1 = u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      simp [Ne.symm (hnot e.1 (Finset.mem_Ico.mpr (hev e he)))]
    simp [hemp]
  have hreidx : ∀ a : Fin (2 ^ (D - 1)),
      ∑ u ∈ Finset.Ico 1 (2 ^ D),
        ((∑ ℓ ∈ Finset.Icc (lineLevel D u) D,
            6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (lineMS a u)).2 ℓ : ℝ)) +
          ((lineMS a u).card : ℝ) * (cellWidth D (lineLevel D u) / (m : ℝ))) =
      ∑ k ∈ Finset.Ico 1 (2 ^ (D - 1)),
        ((∑ ℓ ∈ Finset.Icc (lineLevel D (k + a.val)) D,
            6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ)) +
          ((baseMS k).card : ℝ) * (cellWidth D (lineLevel D (k + a.val)) / (m : ℝ))) := by
    intro a
    set f : ℕ → ℝ := fun u ↦
      (∑ ℓ ∈ Finset.Icc (lineLevel D u) D,
          6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (lineMS a u)).2 ℓ : ℝ)) +
        ((lineMS a u).card : ℝ) * (cellWidth D (lineLevel D u) / (m : ℝ))
    have hsub : (Finset.Ico 1 (2 ^ (D - 1))).image (· + a.val) ⊆ Finset.Ico 1 (2 ^ D) := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      exact Finset.mem_Ico.mpr ⟨by omega, by have := a.isLt; omega⟩
    have hzero_out : ∀ u ∈ Finset.Ico 1 (2 ^ D),
        u ∉ (Finset.Ico 1 (2 ^ (D - 1))).image (· + a.val) → f u = 0 := by
      intro u _ hnot
      have hz : lineMS a u = 0 := hline_zero a u fun k hk heq ↦
        hnot (Finset.mem_image.mpr ⟨k, hk, heq.symm⟩)
      simp [f, hz, simPatchBottomUp_zero]
    rw [← Finset.sum_subset hsub hzero_out,
      Finset.sum_image (fun x _ y _ h ↦ Nat.add_right_cancel h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [f, hline_eq a k]
  simp_rw [hreidx]
  rw [Finset.sum_comm]
  have hterm_le : ∀ k ∈ Finset.Ico 1 (2 ^ (D - 1)),
      ∑ a : Fin (2 ^ (D - 1)),
        ((∑ ℓ ∈ Finset.Icc (lineLevel D (k + a.val)) D,
            6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ)) +
          ((baseMS k).card : ℝ) * (cellWidth D (lineLevel D (k + a.val)) / (m : ℝ))) ≤
      (6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ)) * ((baseMS k).card : ℝ) *
        ((2 ^ (D - 1) : ℕ) : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hka : ∀ a : Fin (2 ^ (D - 1)), k + a.val = (k - 1) + a.val + 1 := fun _ ↦ by omega
    rw [Finset.sum_add_distrib]
    -- Part 1: Patching cost summed over `a`.
    have hpatch_eq : ∑ a : Fin (2 ^ (D - 1)),
          ∑ ℓ ∈ Finset.Icc (lineLevel D (k + a.val)) D,
            6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ) =
        (6 * ∑ ℓ ∈ Finset.Icc 1 D, ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ)) *
          ((2 ^ (D - 1) : ℕ) : ℝ) := by
      have hconv : ∀ a : Fin (2 ^ (D - 1)),
          ∑ ℓ ∈ Finset.Icc (lineLevel D (k + a.val)) D,
            6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ) =
          ∑ ℓ ∈ Finset.Icc 1 D,
            6 * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ) *
              (if lineLevel D ((k - 1) + a.val + 1) ≤ ℓ then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0) := by
        intro a
        have hfilt : (Finset.Icc 1 D).filter (fun ℓ ↦ lineLevel D ((k - 1) + a.val + 1) ≤ ℓ) =
            Finset.Icc (lineLevel D (k + a.val)) D := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc, ← hka a]
          have hlb := lineLevel_bounds hD (k + a.val)
          omega
        have h1 : ∑ ℓ ∈ Finset.Icc 1 D,
            6 * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ) *
              (if lineLevel D ((k - 1) + a.val + 1) ≤ ℓ then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0) =
            ∑ ℓ ∈ (Finset.Icc 1 D).filter (fun ℓ ↦ lineLevel D ((k - 1) + a.val + 1) ≤ ℓ),
              6 * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ) * ((2 ^ (D - ℓ) : ℕ) : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> ring
        rw [h1, hfilt]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [cellWidth_eq]; ring
      simp_rw [hconv]
      rw [Finset.sum_comm]
      have hinner : ∀ ℓ ∈ Finset.Icc 1 D,
          ∑ a : Fin (2 ^ (D - 1)),
            6 * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ) *
              (if lineLevel D ((k - 1) + a.val + 1) ≤ ℓ then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0) =
          6 * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ) := by
        intro ℓ hℓ
        rw [← Finset.mul_sum,
          sum_shift_patching_weight hD (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2 (k - 1)]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    have hpatch_le :
        (6 * ∑ ℓ ∈ Finset.Icc 1 D, ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ)) *
          ((2 ^ (D - 1) : ℕ) : ℝ) ≤
        (6 / ((R - 1 : ℕ) : ℝ)) * ((baseMS k).card : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ) := by
      have htrig := simPatchBottomUp_triggers_le hD hR (baseMS k)
      have hR1 : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) := by
        have : 0 < R - 1 := by omega
        positivity
      have htrigR : ((R - 1 : ℕ) : ℝ) *
          (∑ ℓ ∈ Finset.Icc 1 D, ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ)) ≤
          ((baseMS k).card : ℝ) := by
        have h1 : (((R - 1) * ∑ ℓ ∈ Finset.Icc 1 D,
            (simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℕ) : ℝ) ≤ ((baseMS k).card : ℝ) := by
          exact_mod_cast htrig
        simpa [Nat.cast_mul, Nat.cast_sum] using h1
      have hdiv : ∑ ℓ ∈ Finset.Icc 1 D, ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ) ≤
          ((baseMS k).card : ℝ) / ((R - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hR1]; linarith
      have h2pos : (0 : ℝ) ≤ ((2 ^ (D - 1) : ℕ) : ℝ) := by positivity
      have hmul : 6 * ∑ ℓ ∈ Finset.Icc 1 D, ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ) ≤
          (6 / ((R - 1 : ℕ) : ℝ)) * ((baseMS k).card : ℝ) := by
        have : 6 * (((baseMS k).card : ℝ) / ((R - 1 : ℕ) : ℝ)) =
            (6 / ((R - 1 : ℕ) : ℝ)) * ((baseMS k).card : ℝ) := by ring
        linarith
      exact mul_le_mul_of_nonneg_right hmul h2pos
    -- Part 2: Snapping cost summed over `a`.
    have hsnap_le : ∑ a : Fin (2 ^ (D - 1)),
          ((baseMS k).card : ℝ) * (cellWidth D (lineLevel D (k + a.val)) / (m : ℝ)) ≤
        ((D : ℝ) / (m : ℝ)) * ((baseMS k).card : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ) := by
      have hmR : (0 : ℝ) < (m : ℝ) := by positivity
      have hpull : ∑ a : Fin (2 ^ (D - 1)),
            ((baseMS k).card : ℝ) * (cellWidth D (lineLevel D (k + a.val)) / (m : ℝ)) =
          (((baseMS k).card : ℝ) / (m : ℝ)) *
            ∑ a : Fin (2 ^ (D - 1)), ((2 ^ (D - lineLevel D ((k - 1) + a.val + 1)) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hka a, cellWidth_eq]; ring
      rw [hpull]
      have hsp := sum_shift_portal_spacing_le hD (k - 1)
      have hcoeff : 0 ≤ ((baseMS k).card : ℝ) / (m : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hsp hcoeff
      have h2 : (((baseMS k).card : ℝ) / (m : ℝ)) * ((D : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) =
          ((D : ℝ) / (m : ℝ)) * ((baseMS k).card : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ) := by ring
      linarith
    rw [hpatch_eq]
    linarith
  have hsum_card : ∑ k ∈ Finset.Ico 1 (2 ^ (D - 1)), ((baseMS k).card : ℝ) = (ev.length : ℝ) := by
    have hnat : ∑ k ∈ Finset.Ico 1 (2 ^ (D - 1)), (baseMS k).card = ev.length := by
      have h1 : ∀ k, (baseMS k).card = (ev.filter fun e ↦ decide (e.1 = k)).length := fun k ↦ by
        simp [baseMS]
      simp_rw [h1]
      exact sum_filter_length_events ev hev
    exact_mod_cast hnat
  calc ∑ k ∈ Finset.Ico 1 (2 ^ (D - 1)), ∑ a : Fin (2 ^ (D - 1)),
          ((∑ ℓ ∈ Finset.Icc (lineLevel D (k + a.val)) D,
              6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (baseMS k)).2 ℓ : ℝ)) +
            ((baseMS k).card : ℝ) * (cellWidth D (lineLevel D (k + a.val)) / (m : ℝ)))
      ≤ ∑ k ∈ Finset.Ico 1 (2 ^ (D - 1)),
          (6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ)) * ((baseMS k).card : ℝ) *
            ((2 ^ (D - 1) : ℕ) : ℝ) := Finset.sum_le_sum hterm_le
    _ = (6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ)) *
          (∑ k ∈ Finset.Ico 1 (2 ^ (D - 1)), ((baseMS k).card : ℝ)) *
          ((2 ^ (D - 1) : ℕ) : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = (6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ)) * (ev.length : ℝ) *
          ((2 ^ (D - 1) : ℕ) : ℝ) := by rw [hsum_card]

/-- **Multi-Segment Simultaneous Arora Structure Theorem (`main.tex:507-510`)**:
For any `k` nonempty grid walks inside `[0, 2^(D - 1))²`, there exists a SINGLE quadtree shift
`(a, b) ∈ Fin (2^(D - 1)) × Fin (2^(D - 1))` such that SIMULTANEOUSLY for every `q : Fin k`,
the shifted walk admits a `(m, 12 * R + 49)`-portal-respecting quadtree cell decomposition
visiting every point of `gridWalks q` with total length
`≤ (1 + 2 * k * (6 / (R - 1) + D / m)) * walkLen (gridWalks q)`. -/
theorem arora_structure_theorem {D k R m : ℕ} (hD : 1 ≤ D) (hR : 2 ≤ R) (hm : 1 ≤ m)
    (gridWalks : Fin k → List (ℕ × ℕ))
    (hne : ∀ q : Fin k, gridWalks q ≠ [])
    (hbds : ∀ q : Fin k, ∀ p ∈ gridWalks q, p.1 < 2 ^ (D - 1) ∧ p.2 < 2 ^ (D - 1)) :
    have h2pow : 2 ^ (D - 1) + 2 ^ (D - 1) = 2 ^ D := by
      have : 2 ^ D = 2 * 2 ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hD]
      omega
    ∃ (a b : Fin (2 ^ (D - 1)))
      (decomp : ∀ q : Fin k,
        let pS := leafCenter (D := D)
          ⟨((gridWalks q).head (hne q)).1 + a.val,
            by have := (hbds q _ (List.head_mem (hne q))).1; have := a.isLt; omega⟩
          ⟨((gridWalks q).head (hne q)).2 + b.val,
            by have := (hbds q _ (List.head_mem (hne q))).2; have := b.isLt; omega⟩
        let pE := leafCenter (D := D)
          ⟨((gridWalks q).getLast (hne q)).1 + a.val,
            by have := (hbds q _ (List.getLast_mem (hne q))).1; have := a.isLt; omega⟩
          ⟨((gridWalks q).getLast (hne q)).2 + b.val,
            by have := (hbds q _ (List.getLast_mem (hne q))).2; have := b.isLt; omega⟩
        AroraCellDecomp D m (12 * R + 49) pS pE),
      ∀ q : Fin k,
        (decomp q).len 0 0 0 ≤
          (1 + 2 * (k : ℝ) * (6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ))) *
            walkLen ((gridWalks q).map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ)) ∧
        ∀ p (hp : p ∈ gridWalks q),
          (decomp q).visitsLeaf
            ⟨p.1 + a.val, by have := (hbds q p hp).1; have := a.isLt; omega⟩
            ⟨p.2 + b.val, by have := (hbds q p hp).2; have := b.isLt; omega⟩ = true := by
  have h2pow : 2 ^ (D - 1) + 2 ^ (D - 1) = 2 ^ D := by
    have : 2 ^ D = 2 * 2 ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hD]
    omega
  have hN_pos : 0 < 2 ^ (D - 1) := Nat.two_pow_pos _
  let L : Fin k → ℝ := fun q ↦ walkLen ((gridWalks q).map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ))
  let evV : Fin k → List (ℕ × ℝ) := fun q ↦ gridWalkVertEvents (gridWalks q)
  let evH : Fin k → List (ℕ × ℝ) := fun q ↦ gridWalkHorizEvents (gridWalks q)
  let lineMSV (q : Fin k) (a b : Fin (2 ^ (D - 1))) (u : ℕ) : Multiset ℝ :=
    ((((evV q).map fun e ↦ (e.1 + a.val, e.2 + (b.val : ℝ))).filter
      fun e ↦ decide (e.1 = u)).map Prod.snd : List ℝ)
  let lineMSH (q : Fin k) (a b : Fin (2 ^ (D - 1))) (v : ℕ) : Multiset ℝ :=
    ((((evH q).map fun e ↦ (e.1 + b.val, e.2 + (a.val : ℝ))).filter
      fun e ↦ decide (e.1 = v)).map Prod.snd : List ℝ)
  let overV (q : Fin k) (a b : Fin (2 ^ (D - 1))) : ℝ :=
    ∑ u ∈ Finset.Ico 1 (2 ^ D),
      ((∑ ℓ ∈ Finset.Icc (lineLevel D u) D,
          6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (lineMSV q a b u)).2 ℓ : ℝ)) +
        ((lineMSV q a b u).card : ℝ) * (cellWidth D (lineLevel D u) / (m : ℝ)))
  let overH (q : Fin k) (a b : Fin (2 ^ (D - 1))) : ℝ :=
    ∑ v ∈ Finset.Ico 1 (2 ^ D),
      ((∑ ℓ ∈ Finset.Icc (lineLevel D v) D,
          6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (lineMSH q a b v)).2 ℓ : ℝ)) +
        ((lineMSH q a b v).card : ℝ) * (cellWidth D (lineLevel D v) / (m : ℝ)))
  have hoverV_nn : ∀ q a b, 0 ≤ overV q a b := fun q a b ↦
    Finset.sum_nonneg fun u _ ↦ add_nonneg
      (Finset.sum_nonneg fun ℓ _ ↦ by have := cellWidth_pos D ℓ; positivity)
      (by have := cellWidth_pos D (lineLevel D u); positivity)
  have hoverH_nn : ∀ q a b, 0 ≤ overH q a b := fun q a b ↦
    Finset.sum_nonneg fun v _ ↦ add_nonneg
      (Finset.sum_nonneg fun ℓ _ ↦ by have := cellWidth_pos D ℓ; positivity)
      (by have := cellWidth_pos D (lineLevel D v); positivity)
  let relOver (q : Fin k) (a b : Fin (2 ^ (D - 1))) : ℝ :=
    if 0 < L q then (overV q a b + overH q a b) / L q else 0
  have hrel_nn : ∀ q a b, 0 ≤ relOver q a b := fun q a b ↦ by
    dsimp only [relOver]; split_ifs with h
    · exact div_nonneg (add_nonneg (hoverV_nn q a b) (hoverH_nn q a b)) h.le
    · exact le_rfl
  set cFactor : ℝ := 6 / ((R - 1 : ℕ) : ℝ) + (D : ℝ) / (m : ℝ)
  have hcFactor_nn : 0 ≤ cFactor := by
    have : 0 < R - 1 := by omega
    dsimp only [cFactor]; positivity
  -- Average relative overhead bound per segment `q`.
  have hq_avg : ∀ q : Fin k,
      ∑ ab : Fin (2 ^ (D - 1)) × Fin (2 ^ (D - 1)), relOver q ab.1 ab.2 ≤
        2 * cFactor * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) := by
    intro q
    by_cases hLq : 0 < L q
    · have hV_sum : ∑ ab : Fin (2 ^ (D - 1)) × Fin (2 ^ (D - 1)), overV q ab.1 ab.2 ≤
          cFactor * L q * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) := by
        rw [Fintype.sum_prod_type_right]
        have hevV := (gridWalkEvents_mem_Ico (gridWalks q) (hne q) (hbds q)).1
        have hlenV : ((evV q).length : ℝ) ≤ L q :=
          length_gridWalkVertEvents_le_walkLen (gridWalks q)
        calc ∑ b : Fin (2 ^ (D - 1)), ∑ a : Fin (2 ^ (D - 1)), overV q a b
            ≤ ∑ _b : Fin (2 ^ (D - 1)), cFactor * ((evV q).length : ℝ) *
                ((2 ^ (D - 1) : ℕ) : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ sum_shift_axis_overhead_le hD hR hm (evV q) hevV b.val
          _ ≤ ∑ _b : Fin (2 ^ (D - 1)), cFactor * L q * ((2 ^ (D - 1) : ℕ) : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlenV hcFactor_nn) (by positivity)
          _ = cFactor * L q * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hH_sum : ∑ ab : Fin (2 ^ (D - 1)) × Fin (2 ^ (D - 1)), overH q ab.1 ab.2 ≤
          cFactor * L q * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) := by
        rw [Fintype.sum_prod_type]
        have hevH := (gridWalkEvents_mem_Ico (gridWalks q) (hne q) (hbds q)).2
        have hlenH : ((evH q).length : ℝ) ≤ L q :=
          length_gridWalkHorizEvents_le_walkLen (gridWalks q)
        calc ∑ a : Fin (2 ^ (D - 1)), ∑ b : Fin (2 ^ (D - 1)), overH q a b
            ≤ ∑ _a : Fin (2 ^ (D - 1)), cFactor * ((evH q).length : ℝ) *
                ((2 ^ (D - 1) : ℕ) : ℝ) :=
              Finset.sum_le_sum fun a _ ↦ sum_shift_axis_overhead_le hD hR hm (evH q) hevH a.val
          _ ≤ ∑ _a : Fin (2 ^ (D - 1)), cFactor * L q * ((2 ^ (D - 1) : ℕ) : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlenH hcFactor_nn) (by positivity)
          _ = cFactor * L q * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hrel_eq : ∀ ab : Fin (2 ^ (D - 1)) × Fin (2 ^ (D - 1)),
          relOver q ab.1 ab.2 = (overV q ab.1 ab.2 + overH q ab.1 ab.2) / L q := fun _ ↦ by
        simp [relOver, hLq]
      simp_rw [hrel_eq, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [div_le_iff₀ hLq]
      nlinarith
    · simp only [relOver, hLq, ↓reduceIte, Finset.sum_const_zero]
      positivity
  -- Sum over `q : Fin k` and apply pigeonhole over `(a, b) : Fin (2^(D - 1)) × Fin (2^(D - 1))`.
  have htot_sum : ∑ ab : Fin (2 ^ (D - 1)) × Fin (2 ^ (D - 1)),
        (∑ q : Fin k, relOver q ab.1 ab.2) ≤
      (2 * (k : ℝ) * cFactor) * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) := by
    rw [Finset.sum_comm]
    calc ∑ q : Fin k, ∑ ab : Fin (2 ^ (D - 1)) × Fin (2 ^ (D - 1)), relOver q ab.1 ab.2
        ≤ ∑ _q : Fin k, 2 * cFactor * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun q _ ↦ hq_avg q
      _ = (2 * (k : ℝ) * cFactor) * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hex_ab : ∃ ab : Fin (2 ^ (D - 1)) × Fin (2 ^ (D - 1)),
      ∑ q : Fin k, relOver q ab.1 ab.2 ≤ 2 * (k : ℝ) * cFactor := by
    by_contra hall
    push Not at hall
    have hgt : (2 * (k : ℝ) * cFactor) * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) <
        ∑ ab : Fin (2 ^ (D - 1)) × Fin (2 ^ (D - 1)), ∑ q : Fin k, relOver q ab.1 ab.2 := by
      have hne_u : (Finset.univ : Finset (Fin (2 ^ (D - 1)) × Fin (2 ^ (D - 1)))).Nonempty :=
        ⟨(⟨0, hN_pos⟩, ⟨0, hN_pos⟩), Finset.mem_univ _⟩
      have h1 := Finset.sum_lt_sum_of_nonempty hne_u fun ab _ ↦ hall ab
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul] at h1
      have h2 : (((2 ^ (D - 1) * 2 ^ (D - 1) : ℕ) : ℝ)) * (2 * (k : ℝ) * cFactor) =
          (2 * (k : ℝ) * cFactor) * (((2 ^ (D - 1) : ℕ) : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ)) := by
        push_cast; ring
      linarith
    linarith
  obtain ⟨⟨a, b⟩, hab_bound⟩ := hex_ab
  -- For this fixed `(a, b)`, patch and decompose EVERY segment `q : Fin k`.
  have hseg : ∀ q : Fin k,
      let pS := leafCenter (D := D)
        ⟨((gridWalks q).head (hne q)).1 + a.val,
          by have := (hbds q _ (List.head_mem (hne q))).1; have := a.isLt; omega⟩
        ⟨((gridWalks q).head (hne q)).2 + b.val,
          by have := (hbds q _ (List.head_mem (hne q))).2; have := b.isLt; omega⟩
      let pE := leafCenter (D := D)
        ⟨((gridWalks q).getLast (hne q)).1 + a.val,
          by have := (hbds q _ (List.getLast_mem (hne q))).1; have := a.isLt; omega⟩
        ⟨((gridWalks q).getLast (hne q)).2 + b.val,
          by have := (hbds q _ (List.getLast_mem (hne q))).2; have := b.isLt; omega⟩
      ∃ dec : AroraCellDecomp D m (12 * R + 49) pS pE,
        dec.len 0 0 0 ≤ (1 + 2 * (k : ℝ) * cFactor) * L q ∧
        ∀ p (hp : p ∈ gridWalks q),
          dec.visitsLeaf
            ⟨p.1 + a.val, by have := (hbds q p hp).1; have := a.isLt; omega⟩
            ⟨p.2 + b.val, by have := (hbds q p hp).2; have := b.isLt; omega⟩ = true := by
    intro q
    let pts : List (Fin (2 ^ D) × Fin (2 ^ D)) :=
      (gridWalks q).attach.map fun ⟨p, hp⟩ ↦
        (⟨p.1 + a.val, by have := (hbds q p hp).1; have := a.isLt; omega⟩,
         ⟨p.2 + b.val, by have := (hbds q p hp).2; have := b.isLt; omega⟩)
    have hpts_ne : pts ≠ [] := by
      dsimp only [pts]; intro h; exact hne q (by simpa using h)
    have hpts_vals : pts.map (fun p ↦ (p.1.val, p.2.val)) =
        (gridWalks q).map fun p ↦ (p.1 + a.val, p.2 + b.val) :=
      List.ext_getElem (by simp [pts]) fun i hi _ ↦ by simp [pts]
    set W₀ := subdivideGridWalk pts
    obtain ⟨h0_val, h0_hd, h0_gl, h0_len, h0_vis, h0_vc, h0_hc⟩ :=
      subdivideGridWalk_spec pts hpts_ne
    have h0_len_eq : walkAtomicLen W₀ = L q := by
      rw [h0_len]
      have hmap_eq : pts.map (fun p ↦ leafCenter p.1 p.2) =
          (gridWalks q).map fun p ↦ mkPt ((p.1 + a.val : ℕ) : ℝ) ((p.2 + b.val : ℕ) : ℝ) :=
        List.ext_getElem (by simp [pts]) fun i hi _ ↦ by simp [pts, leafCenter_eq]
      rw [hmap_eq, walkLen_shift_nat]
    have h0_ys : ∀ u, lineYs W₀ u = lineMSV q a b u := fun u ↦ by
      rw [lineYs_eq, h0_vc, hpts_vals, gridWalkVertEvents_shift]
    have h0_xs : ∀ v, lineXs W₀ v = lineMSH q a b v := fun v ↦ by
      rw [lineXs_eq, h0_hc, hpts_vals, gridWalkHorizEvents_shift]
    obtain ⟨W', h'_val, h'_hd, h'_gl, h'_vis, h'_len, h'_V, h'_H⟩ :=
      fullAroraPatch hD hR hm W₀ h0_val
    obtain ⟨dec0, hdec_len, hdec_vis⟩ := extractCellDecomp hD W' h'_val h'_V h'_H
    have hpS_eq : (W'.head h'_val.1).p =
        leafCenter (D := D)
          ⟨((gridWalks q).head (hne q)).1 + a.val,
            by have := (hbds q _ (List.head_mem (hne q))).1; have := a.isLt; omega⟩
          ⟨((gridWalks q).head (hne q)).2 + b.val,
            by have := (hbds q _ (List.head_mem (hne q))).2; have := b.isLt; omega⟩ := by
      rw [(h'_hd h'_val.1).2.2, (h0_hd h0_val.1).2.2]
      have hhd_pts : pts.head hpts_ne =
          (⟨((gridWalks q).head (hne q)).1 + a.val,
              by have := (hbds q _ (List.head_mem (hne q))).1; have := a.isLt; omega⟩,
           ⟨((gridWalks q).head (hne q)).2 + b.val,
              by have := (hbds q _ (List.head_mem (hne q))).2; have := b.isLt; omega⟩) := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only; rw [List.head_eq_getElem, List.head_eq_getElem]; simp [pts]
        · dsimp only; rw [List.head_eq_getElem, List.head_eq_getElem]; simp [pts]
      rw [hhd_pts]
    have hpE_eq : (W'.getLast h'_val.1).q =
        leafCenter (D := D)
          ⟨((gridWalks q).getLast (hne q)).1 + a.val,
            by have := (hbds q _ (List.getLast_mem (hne q))).1; have := a.isLt; omega⟩
          ⟨((gridWalks q).getLast (hne q)).2 + b.val,
            by have := (hbds q _ (List.getLast_mem (hne q))).2; have := b.isLt; omega⟩ := by
      rw [(h'_gl h'_val.1).2.2, (h0_gl h0_val.1).2.2]
      have hgl_pts : pts.getLast hpts_ne =
          (⟨((gridWalks q).getLast (hne q)).1 + a.val,
              by have := (hbds q _ (List.getLast_mem (hne q))).1; have := a.isLt; omega⟩,
           ⟨((gridWalks q).getLast (hne q)).2 + b.val,
              by have := (hbds q _ (List.getLast_mem (hne q))).2; have := b.isLt; omega⟩) := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only; rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp [pts]
        · dsimp only; rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp [pts]
      rw [hgl_pts]
    have hcast : ∀ {pS pS' pE pE' : EuclideanSpace ℝ (Fin 2)}
        (hS : pS = pS') (hE : pE = pE') (d : AroraCellDecomp D m (12 * R + 49) pS pE),
        ∃ d' : AroraCellDecomp D m (12 * R + 49) pS' pE',
          d'.len = d.len ∧ d'.visitsLeaf = d.visitsLeaf := by
      intro pS pS' pE pE' hS hE d; subst hS; subst hE; exact ⟨d, rfl, rfl⟩
    obtain ⟨dec, hdec_len_eq, hdec_vis_eq⟩ := hcast hpS_eq hpE_eq dec0
    have hdec_len' : dec.len 0 0 0 = walkAtomicLen W' := by rw [hdec_len_eq]; exact hdec_len
    have hdec_vis' : ∀ lx ly, atomicWalkVisits W' lx ly → dec.visitsLeaf lx ly = true := by
      rw [hdec_vis_eq]; exact hdec_vis
    refine ⟨dec, ?_, ?_⟩
    · rw [hdec_len']
      have hlen_ov : walkAtomicLen W' ≤ L q + overV q a b + overH q a b := by
        simpa only [h0_len_eq, h0_ys, h0_xs] using h'_len
      by_cases hLq : 0 < L q
      · have hq_le : relOver q a b ≤ 2 * (k : ℝ) * cFactor :=
          (Finset.single_le_sum (fun j _ ↦ hrel_nn j a b) (Finset.mem_univ q)).trans hab_bound
        dsimp only [relOver] at hq_le
        simp only [hLq, ↓reduceIte] at hq_le
        rw [div_le_iff₀ hLq] at hq_le
        linarith
      · have hLq0 : L q = 0 := le_antisymm (le_of_not_gt hLq) (walkLen_nonneg _)
        have hevV0 : evV q = [] := by
          have h1 := length_gridWalkVertEvents_le_walkLen (gridWalks q)
          change ((evV q).length : ℝ) ≤ L q at h1
          rw [hLq0] at h1
          have : (evV q).length = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
          exact List.eq_nil_of_length_eq_zero this
        have hevH0 : evH q = [] := by
          have h1 := length_gridWalkHorizEvents_le_walkLen (gridWalks q)
          change ((evH q).length : ℝ) ≤ L q at h1
          rw [hLq0] at h1
          have : (evH q).length = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
          exact List.eq_nil_of_length_eq_zero this
        have hovV0 : overV q a b = 0 := by
          dsimp only [overV, lineMSV]; simp [hevV0, simPatchBottomUp_zero]
        have hovH0 : overH q a b = 0 := by
          dsimp only [overH, lineMSH]; simp [hevH0, simPatchBottomUp_zero]
        rw [hLq0, hovV0, hovH0] at hlen_ov
        rw [hLq0]
        linarith
    · intro p hp
      have hmem_pts : (⟨p.1 + a.val, by have := (hbds q p hp).1; have := a.isLt; omega⟩,
          ⟨p.2 + b.val, by have := (hbds q p hp).2; have := b.isLt; omega⟩) ∈ pts :=
        List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
      exact hdec_vis' _ _ (h'_vis _ _ (h0_vis _ hmem_pts))
  exact ⟨a, b, fun q ↦ Classical.choose (hseg q), fun q ↦ Classical.choose_spec (hseg q)⟩

end SimultaneousStructure

end Papers.arxiv_2107_10454

end

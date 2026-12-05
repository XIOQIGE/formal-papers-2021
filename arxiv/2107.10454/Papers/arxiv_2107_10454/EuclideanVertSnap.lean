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

public import Papers.arxiv_2107_10454.EuclideanVertPatch

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical Portal Snapping & 3-Phase Arora Patching (`main.tex:507-510`)

This module implements vertical portal snapping (`snapVertLine`) and the three-phase Arora
patching pipeline (vertical open-interior patching + snapping + 0-cost portal patching, symmetric
horizontal phase via `swapXY`, and 0-cost corner patching).
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

/-! ### Portal Snapping Along a Vertical Line (`snapVertLine`) -/

section VertSnap

/-- Level-`ℓ` interval bottom index `v₀ = (cy / 2^(D - ℓ)) * 2^(D - ℓ)` containing row `cy`. -/
@[expose] def intervalBase (D ℓ cy : ℕ) : ℕ :=
  (cy / 2 ^ (D - ℓ)) * 2 ^ (D - ℓ)

theorem intervalBase_eq (D ℓ cy : ℕ) :
    intervalBase D ℓ cy = (cy / 2 ^ (D - ℓ)) * 2 ^ (D - ℓ) := rfl

theorem intervalBase_dvd (D ℓ cy : ℕ) : 2 ^ (D - ℓ) ∣ intervalBase D ℓ cy :=
  dvd_mul_left _ _

theorem intervalBase_bounds {D ℓ : ℕ} (hℓ : ℓ ≤ D) (cy : Fin (2 ^ D)) :
    intervalBase D ℓ cy.val ≤ cy.val ∧
    cy.val < intervalBase D ℓ cy.val + 2 ^ (D - ℓ) ∧
    intervalBase D ℓ cy.val + 2 ^ (D - ℓ) ≤ 2 ^ D := by
  unfold intervalBase
  have hw_pos : 0 < 2 ^ (D - ℓ) := Nat.two_pow_pos _
  have h1 : cy.val / 2 ^ (D - ℓ) * 2 ^ (D - ℓ) ≤ cy.val := Nat.div_mul_le_self _ _
  have h2 : cy.val < cy.val / 2 ^ (D - ℓ) * 2 ^ (D - ℓ) + 2 ^ (D - ℓ) := by
    have := Nat.lt_mul_div_succ cy.val hw_pos; rw [mul_comm] at this; linarith
  have hpow : 2 ^ ℓ * 2 ^ (D - ℓ) = 2 ^ D := by rw [← pow_add, Nat.add_sub_cancel' hℓ]
  have hq_lt : cy.val / 2 ^ (D - ℓ) < 2 ^ ℓ := by
    rw [Nat.div_lt_iff_lt_mul hw_pos, hpow]; exact cy.isLt
  have h3 : (cy.val / 2 ^ (D - ℓ) + 1) * 2 ^ (D - ℓ) ≤ 2 ^ D :=
    (Nat.mul_le_mul_right _ hq_lt).trans_eq hpow
  exact ⟨h1, h2, by linarith⟩

/-- Choose a leaf row `cy_p ∈ [v₀, v₁)` containing `y_p ∈ [v₀ - 1/2, v₁ - 1/2]`. -/
private noncomputable def portalLeafRow {D : ℕ} (v₀ v₁ : ℕ) (hv : v₀ < v₁) (hvD : v₁ ≤ 2 ^ D)
    (y_p : ℝ) : Fin (2 ^ D) :=
  ⟨min (max ⌊y_p + 1 / 2⌋₊ v₀) (v₁ - 1), by omega⟩

private theorem portalLeafRow_spec {D : ℕ} (v₀ v₁ : ℕ) (hv : v₀ < v₁) (hvD : v₁ ≤ 2 ^ D)
    {y_p : ℝ} (hlo : (v₀ : ℝ) - 1 / 2 ≤ y_p) (hhi : y_p ≤ (v₁ : ℝ) - 1 / 2) :
    let cy_p := portalLeafRow v₀ v₁ hv hvD y_p
    v₀ ≤ cy_p.val ∧ cy_p.val < v₁ ∧
    (cy_p.val : ℝ) - 1 / 2 ≤ y_p ∧ y_p ≤ (cy_p.val : ℝ) + 1 / 2 := by
  dsimp only [portalLeafRow]
  have hfl_ge : v₀ ≤ ⌊y_p + 1 / 2⌋₊ := Nat.le_floor (by linarith)
  have hmax : max ⌊y_p + 1 / 2⌋₊ v₀ = ⌊y_p + 1 / 2⌋₊ := max_eq_left hfl_ge
  rw [hmax]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · by_cases hlt : ⌊y_p + 1 / 2⌋₊ ≤ v₁ - 1
    · rw [Nat.min_eq_left hlt]
      have := Nat.floor_le (show 0 ≤ y_p + 1 / 2 by linarith)
      linarith
    · rw [Nat.min_eq_right (by omega)]
      have hge_v1 : (v₁ : ℝ) ≤ (⌊y_p + 1 / 2⌋₊ : ℝ) := by
        exact_mod_cast (show v₁ ≤ ⌊y_p + 1 / 2⌋₊ by omega)
      have hfl_le : (⌊y_p + 1 / 2⌋₊ : ℝ) ≤ y_p + 1 / 2 := Nat.floor_le (by linarith)
      have hv1_sub : ((v₁ - 1 : ℕ) : ℝ) = (v₁ : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      rw [hv1_sub]; linarith
  · by_cases hlt : ⌊y_p + 1 / 2⌋₊ ≤ v₁ - 1
    · rw [Nat.min_eq_left hlt]
      have := Nat.lt_floor_add_one (y_p + 1 / 2)
      linarith
    · rw [Nat.min_eq_right (by omega)]
      have hv1_sub : ((v₁ - 1 : ℕ) : ℝ) = (v₁ : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      rw [hv1_sub]; linarith

/-- Predicate: `(s₁, s₂)` is a strict-interior vertical crossing of line `u` inside its
level-`lineLevel D u` interval. -/
@[expose]
noncomputable def isStrictVertCrossAtLevel {D : ℕ} (u : ℕ) (s₁ s₂ : AtomicStep D) : Prop :=
  let ℓ := lineLevel D u
  let v₀ := intervalBase D ℓ s₁.cy.val
  let v₁ := v₀ + 2 ^ (D - ℓ)
  isVertCross u s₁ s₂ ∧ ((v₀ : ℝ) - 1 / 2) < ptY s₁.q ∧ ptY s₁.q < ((v₁ : ℝ) - 1 / 2)

/-- Snap a single `y`-coordinate inside its level-`lineLevel D u` interval `[v₀, v₁)` to the
nearest level-`lineLevel D u` portal (leaving corners unchanged). -/
@[expose] noncomputable def snapYAtLevel (D u m : ℕ) (cy : ℕ) (y : ℝ) : ℝ :=
  let ℓ := lineLevel D u
  let v₀ := intervalBase D ℓ cy
  let v₁ := v₀ + 2 ^ (D - ℓ)
  if ((v₀ : ℝ) - 1 / 2) < y ∧ y < ((v₁ : ℝ) - 1 / 2) then
    portalCoord ((v₀ : ℝ) - 1 / 2) (cellWidth D ℓ) m
      (nearestPortalIdx ((v₀ : ℝ) - 1 / 2) (cellWidth D ℓ) m y)
  else y

theorem snapYAtLevel_eq (D u m : ℕ) (cy : ℕ) (y : ℝ) :
    snapYAtLevel D u m cy y =
      let ℓ := lineLevel D u
      let v₀ := intervalBase D ℓ cy
      let v₁ := v₀ + 2 ^ (D - ℓ)
      if ((v₀ : ℝ) - 1 / 2) < y ∧ y < ((v₁ : ℝ) - 1 / 2) then
        portalCoord ((v₀ : ℝ) - 1 / 2) (cellWidth D ℓ) m
          (nearestPortalIdx ((v₀ : ℝ) - 1 / 2) (cellWidth D ℓ) m y)
      else y := rfl

/-- Snap every strict-interior vertical crossing of vertical line `u` (`1 ≤ u < 2^D`) to its
nearest level-`lineLevel D u` portal, inserting exact two-sided vertical detours along
`x = u - 1/2`. -/
theorem snapVertLine {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) (u : ℕ) :
    ∀ (W : List (AtomicStep D)) (hW : ValidAtomicWalk W),
      ∃ W' : List (AtomicStep D),
        ValidAtomicWalk W' ∧
        (∀ hW' : W' ≠ [], W'.head hW' = W.head hW.1) ∧
        (∀ hW' : W' ≠ [], W'.getLast hW' = W.getLast hW.1) ∧
        (∀ s ∈ W, s ∈ W') ∧
        walkAtomicLen W' ≤ walkAtomicLen W +
          ((W.consecutivePairs.filter fun e ↦
            @decide (isStrictVertCrossAtLevel u e.1 e.2) (Classical.propDecidable _)).length : ℝ) *
            (cellWidth D (lineLevel D u) / (m : ℝ)) ∧
        (vertCrossList W' = W.consecutivePairs.filterMap fun e ↦
          if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then
            some (e.2.cx.val,
              if e.2.cx.val = u then snapYAtLevel D u m e.1.cy.val (ptY e.1.q) else ptY e.1.q)
          else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
            some (e.1.cx.val,
              if e.1.cx.val = u then snapYAtLevel D u m e.1.cy.val (ptY e.1.q) else ptY e.1.q)
          else none) ∧
        (∃ extraH : List (ℕ × ℝ),
          (horizCrossList W').Perm (horizCrossList W ++ extraH) ∧
          ∀ e ∈ extraH, e.2 = (u : ℝ) - 1 / 2 ∧ lineLevel D u < lineLevel D e.1) := by
  classical
  set ℓ := lineLevel D u
  have hℓ_bds := lineLevel_bounds hD u
  intro W
  induction W with
  | nil => intro hW; exact absurd rfl hW.1
  | cons s₁ tl ih =>
    intro hW
    cases tl with
    | nil =>
      refine ⟨[s₁], hW, fun _ ↦ rfl, fun _ ↦ rfl, fun _ h ↦ h,
        by simp [List.consecutivePairs],
        by simp [vertCrossList_singleton],
        ⟨[], by simp, fun _ h ↦ by cases h⟩⟩
    | cons s₂ tl' =>
      have hW_tl : ValidAtomicWalk (s₂ :: tl') :=
        ⟨List.cons_ne_nil _ _, fun i hi ↦ hW.2 (i + 1) (by simpa using hi)⟩
      obtain ⟨T', hT'_val, hT'_hd, hT'_gl, hT'_sub, hT'_len, hT'_vc, extraT, hT'_hc, hT'_ex⟩ :=
        ih hW_tl
      have hadj12 : AdjSteps s₁ s₂ := hW.2 0 (by simp)
      by_cases hstrict : isStrictVertCrossAtLevel u s₁ s₂
      · have ⟨hvc12, hlo_y, hhi_y⟩ := hstrict
        set v₀ := intervalBase D ℓ s₁.cy.val
        set v₁ := v₀ + 2 ^ (D - ℓ)
        have hvb := intervalBase_bounds hℓ_bds.2 s₁.cy
        have hwd_pos : 0 < cellWidth D ℓ := cellWidth_pos D ℓ
        have hhi_eq : ((v₀ : ℝ) - 1 / 2) + cellWidth D ℓ = (v₁ : ℝ) - 1 / 2 := by
          rw [cellWidth_eq]; dsimp only [v₁]; push_cast; ring
        set y := ptY s₁.q
        set j := nearestPortalIdx ((v₀ : ℝ) - 1 / 2) (cellWidth D ℓ) m y
        set y_p := portalCoord ((v₀ : ℝ) - 1 / 2) (cellWidth D ℓ) m j
        have hyp_mem := portalCoord_mem_Icc (lo := (v₀ : ℝ) - 1 / 2) hwd_pos.le hm j
        have hyp_dist : |y - y_p| ≤ cellWidth D ℓ / (2 * (m : ℝ)) :=
          abs_sub_nearestPortal_le hwd_pos hm hlo_y.le (hhi_eq ▸ hhi_y.le)
        have hv_lt : v₀ < v₁ := by dsimp only [v₁]; have := Nat.two_pow_pos (D - ℓ); omega
        set cy_p := portalLeafRow v₀ v₁ hv_lt hvb.2.2 y_p
        obtain ⟨hcy_lo, hcy_hi, hcy_ylo, hcy_yhi⟩ :=
          portalLeafRow_spec v₀ v₁ hv_lt hvb.2.2 hyp_mem.1 (hhi_eq ▸ hyp_mem.2)
        have hptX : ptX s₁.q = (u : ℝ) - 1 / 2 := isVertCross_ptX hadj12.1 hvc12
        have hx1 : (s₁.cx.val : ℝ) - 1 / 2 ≤ (u : ℝ) - 1 / 2 ∧
            (u : ℝ) - 1 / 2 ≤ (s₁.cx.val : ℝ) + 1 / 2 := by
          have h := (inLeafCell_iff D s₁.cx s₁.cy s₁.q).mp s₁.hq; rw [hptX] at h; exact ⟨h.1, h.2.1⟩
        have hx2 : (s₂.cx.val : ℝ) - 1 / 2 ≤ (u : ℝ) - 1 / 2 ∧
            (u : ℝ) - 1 / 2 ≤ (s₂.cx.val : ℝ) + 1 / 2 := by
          have h := (inLeafCell_iff D s₂.cx s₂.cy s₂.p).mp s₂.hp
          rw [← hadj12.1, hptX] at h; exact ⟨h.1, h.2.1⟩
        have hy1 : (s₁.cy.val : ℝ) - 1 / 2 ≤ y ∧ y ≤ (s₁.cy.val : ℝ) + 1 / 2 := by
          have h := (inLeafCell_iff D s₁.cx s₁.cy s₁.q).mp s₁.hq; exact ⟨h.2.2.1, h.2.2.2⟩
        have hy2 : (s₂.cy.val : ℝ) - 1 / 2 ≤ y ∧ y ≤ (s₂.cy.val : ℝ) + 1 / 2 := by
          rw [← hvc12.1]; exact hy1
        set B₁ := vertBridge u s₁.cx hx1 s₁.cy cy_p y y_p hy1 ⟨hcy_ylo, hcy_yhi⟩
        set B₂ := vertBridge u s₂.cx hx2 cy_p s₂.cy y_p y ⟨hcy_ylo, hcy_yhi⟩ hy2
        obtain ⟨hB1_val, hB1_hd, hB1_gl, hB1_len, _, hB1_vc, hB1_hc⟩ :=
          vertBridge_spec u s₁.cx hx1 s₁.cy cy_p y y_p hy1 ⟨hcy_ylo, hcy_yhi⟩
        obtain ⟨hB2_val, hB2_hd, hB2_gl, hB2_len, _, hB2_vc, hB2_hc⟩ :=
          vertBridge_spec u s₂.cx hx2 cy_p s₂.cy y_p y ⟨hcy_ylo, hcy_yhi⟩ hy2
        have hs1_q : s₁.q = mkPt ((u : ℝ) - 1 / 2) y := by
          rw [← mkPt_eta s₁.q, hptX]
        have hjoin1 : AdjSteps s₁ (B₁.head hB1_val.1) := by
          obtain ⟨hx, hy, hp⟩ := hB1_hd hB1_val.1
          exact ⟨hs1_q.trans hp.symm, Or.inl ⟨hx.symm, hy.symm⟩⟩
        have hjoin12 : AdjSteps (B₁.getLast hB1_val.1) (B₂.head hB2_val.1) := by
          obtain ⟨hx1', hy1', hq1'⟩ := hB1_gl hB1_val.1
          obtain ⟨hx2', hy2', hp2'⟩ := hB2_hd hB2_val.1
          refine ⟨hq1'.trans hp2'.symm, Or.inr (Or.inl ⟨hy1'.trans hy2'.symm, ?_⟩)⟩
          rw [hx1', hx2']; rcases hvc12.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
        have hjoin2 : AdjSteps (B₂.getLast hB2_val.1) (T'.head hT'_val.1) := by
          obtain ⟨hx, hy, hq⟩ := hB2_gl hB2_val.1
          rw [hT'_hd hT'_val.1]
          exact ⟨hq.trans (hs1_q.symm.trans hadj12.1), Or.inl ⟨hx, hy⟩⟩
        let W' := [s₁] ++ (B₁ ++ (B₂ ++ T'))
        have hBT : ValidAtomicWalk (B₂ ++ T') := ValidAtomicWalk.append hB2_val hT'_val hjoin2
        have hB12T : ValidAtomicWalk (B₁ ++ (B₂ ++ T')) :=
          ValidAtomicWalk.append hB1_val hBT (by
            rwa [List.head_append_of_ne_nil hB2_val.1])
        have hW'_val : ValidAtomicWalk W' :=
          ValidAtomicWalk.append (W₁ := [s₁]) ⟨List.cons_ne_nil _ _, fun _ hi ↦ by simp at hi⟩
            hB12T (by rwa [List.head_append_of_ne_nil hB1_val.1])
        have hcp_W' : W'.consecutivePairs =
            (s₁, B₁.head hB1_val.1) :: B₁.consecutivePairs ++
            (B₁.getLast hB1_val.1, B₂.head hB2_val.1) :: B₂.consecutivePairs ++
            (B₂.getLast hB2_val.1, T'.head hT'_val.1) :: T'.consecutivePairs := by
          dsimp only [W']
          rw [consecutivePairs_append [s₁] _ (List.cons_ne_nil _ _) hB12T.1,
            consecutivePairs_append B₁ _ hB1_val.1 hBT.1,
            consecutivePairs_append B₂ T' hB2_val.1 hT'_val.1,
            List.head_append_of_ne_nil hB1_val.1, List.head_append_of_ne_nil hB2_val.1]
          simp only [List.consecutivePairs_singleton, List.getLast_singleton, List.nil_append,
            List.cons_append, List.append_assoc, List.cons.injEq, Prod.mk.injEq, true_and,
            List.append_cancel_left_eq, and_true]
          exact ⟨rfl, rfl⟩
        refine ⟨W', hW'_val, fun _ ↦ rfl, fun _ ↦ ?_, fun s hs ↦ ?_, ?_, ?_, ?_⟩
        · dsimp only [W']
          rw [List.getLast_append_of_ne_nil _ hB12T.1, List.getLast_append_of_ne_nil _ hBT.1,
            List.getLast_append_of_ne_nil _ hT'_val.1, hT'_gl hT'_val.1]
          simp
        · dsimp only [W', List.singleton_append]
          rcases List.mem_cons.mp hs with rfl | htl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_append_right _ (hT'_sub s htl)))
        · have hvc_hd : ((s₁ :: s₂ :: tl').consecutivePairs.filter fun e ↦
              @decide (isStrictVertCrossAtLevel u e.1 e.2) (Classical.propDecidable _)) =
              (s₁, s₂) :: ((s₂ :: tl').consecutivePairs.filter fun e ↦
                @decide (isStrictVertCrossAtLevel u e.1 e.2) (Classical.propDecidable _)) := by
            rw [List.consecutivePairs_cons_cons, List.filter_cons,
              decide_eq_true hstrict]; rfl
          have hlen_W' : walkAtomicLen W' = s₁.len + |y - y_p| + |y_p - y| + walkAtomicLen T' := by
            have h1 : walkAtomicLen B₁ = |y - y_p| := hB1_len
            have h2 : walkAtomicLen B₂ = |y_p - y| := hB2_len
            simp only [W', walkAtomicLen_append, walkAtomicLen_cons, walkAtomicLen_nil, add_zero]
            rw [h1, h2]; ring
          rw [hlen_W', walkAtomicLen_cons, hvc_hd, List.length_cons, Nat.cast_add, Nat.cast_one,
            add_mul, one_mul, abs_sub_comm y_p y]
          have h2d : |y - y_p| + |y - y_p| ≤ cellWidth D ℓ / (m : ℝ) := by
            have h1 : cellWidth D ℓ / (2 * (m : ℝ)) + cellWidth D ℓ / (2 * (m : ℝ)) =
                cellWidth D ℓ / (m : ℝ) := by ring
            linarith
          linarith
        · rw [vertCrossList_eq_filterMap]
          rw [hcp_W', List.filterMap_append, List.filterMap_append, List.filterMap_cons,
            List.filterMap_cons, List.filterMap_cons]
          have hjoin1_none : (if s₁.cy = (B₁.head hB1_val.1).cy ∧
              s₁.cx.val + 1 =
                (B₁.head hB1_val.1).cx.val then some ((B₁.head hB1_val.1).cx.val, ptY s₁.q)
            else if s₁.cy = (B₁.head hB1_val.1).cy ∧
              (B₁.head hB1_val.1).cx.val + 1 = s₁.cx.val then some (s₁.cx.val, ptY s₁.q)
            else none) = none := by
            obtain ⟨hx, _, _⟩ := hB1_hd hB1_val.1; rw [hx]; simp
          have hjoin2_none : (if (B₂.getLast hB2_val.1).cy = (T'.head hT'_val.1).cy ∧
              (B₂.getLast hB2_val.1).cx.val + 1 = (T'.head hT'_val.1).cx.val then
                some ((T'.head hT'_val.1).cx.val, ptY (B₂.getLast hB2_val.1).q)
            else if (B₂.getLast hB2_val.1).cy = (T'.head hT'_val.1).cy ∧
              (T'.head hT'_val.1).cx.val + 1 = (B₂.getLast hB2_val.1).cx.val then
                some ((B₂.getLast hB2_val.1).cx.val, ptY (B₂.getLast hB2_val.1).q)
            else none) = none := by
            obtain ⟨hx, _, _⟩ := hB2_gl hB2_val.1
            rw [hT'_hd hT'_val.1]; simp only [List.head_cons]; rw [hx]; simp
          have hmid_some : (if (B₁.getLast hB1_val.1).cy = (B₂.head hB2_val.1).cy ∧
              (B₁.getLast hB1_val.1).cx.val + 1 = (B₂.head hB2_val.1).cx.val then
                some ((B₂.head hB2_val.1).cx.val, ptY (B₁.getLast hB1_val.1).q)
            else if (B₁.getLast hB1_val.1).cy = (B₂.head hB2_val.1).cy ∧
              (B₂.head hB2_val.1).cx.val + 1 = (B₁.getLast hB1_val.1).cx.val then
                some ((B₁.getLast hB1_val.1).cx.val, ptY (B₁.getLast hB1_val.1).q)
            else none) = some (u, y_p) := by
            obtain ⟨hx1', hy1', hq1'⟩ := hB1_gl hB1_val.1
            obtain ⟨hx2', hy2', _⟩ := hB2_hd hB2_val.1
            rw [hx1', hy1', hq1', hx2', hy2', ptY_mkPt]
            rcases hvc12.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by omega⟩ h]; simp [hr]
            · have hnot : ¬ (cy_p = cy_p ∧ s₁.cx.val + 1 = s₂.cx.val) := fun h ↦ by omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by omega⟩ h]; simp [hl]
          rw [hjoin1_none, hjoin2_none, hmid_some]
          have hB1_nil : B₁.consecutivePairs.filterMap (fun e ↦
              if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, ptY e.1.q)
              else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
                some (e.1.cx.val, ptY e.1.q)
              else none) = [] := hB1_vc
          have hB2_nil : B₂.consecutivePairs.filterMap (fun e ↦
              if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, ptY e.1.q)
              else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
                some (e.1.cx.val, ptY e.1.q)
              else none) = [] := hB2_vc
          rw [hB1_nil, hB2_nil]
          simp only [List.nil_append, List.cons_append]
          rw [show T'.consecutivePairs.filterMap _ = vertCrossList T' from rfl, hT'_vc,
            List.consecutivePairs_cons_cons, List.filterMap_cons]
          have hsnap_eq : snapYAtLevel D u m s₁.cy.val y = y_p := by
            unfold snapYAtLevel
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlo_y, hhi_y⟩ h]
          dsimp only
          rcases hvc12.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hvc12.1, by omega⟩ h]
            simp [hr, y, hsnap_eq]
          · have hnot : ¬ (s₁.cy = s₂.cy ∧ s₁.cx.val + 1 = s₂.cx.val) := fun h ↦ by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨hvc12.1, by omega⟩ h]
            simp [hl, y, hsnap_eq]
        · refine ⟨horizCrossList B₁ ++ horizCrossList B₂ ++ extraT, ?_, ?_⟩
          · let hcFn : AtomicStep D × AtomicStep D → Option (ℕ × ℝ) := fun e ↦
              if e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val then some (e.2.cy.val, ptX e.1.q)
              else if e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val then
                some (e.1.cy.val, ptX e.1.q)
              else none
            have h1_none : hcFn (s₁, B₁.head hB1_val.1) = none := by
              have hy : (B₁.head hB1_val.1).cy = s₁.cy := (hB1_hd hB1_val.1).2.1
              simp [hcFn, hy]
            have h2_none : hcFn (B₁.getLast hB1_val.1, B₂.head hB2_val.1) = none := by
              have hy1' : (B₁.getLast hB1_val.1).cy = cy_p := (hB1_gl hB1_val.1).2.1
              have hy2' : (B₂.head hB2_val.1).cy = cy_p := (hB2_hd hB2_val.1).2.1
              simp [hcFn, hy1', hy2']
            have h3_none : hcFn (B₂.getLast hB2_val.1, T'.head hT'_val.1) = none := by
              have hy : (B₂.getLast hB2_val.1).cy = s₂.cy := (hB2_gl hB2_val.1).2.1
              simp [hcFn, hT'_hd hT'_val.1, hy]
            have h12_none : hcFn (s₁, s₂) = none := by simp [hcFn, hvc12.1]
            change (W'.consecutivePairs.filterMap hcFn).Perm
              (((s₁ :: s₂ :: tl').consecutivePairs.filterMap hcFn) ++
                (horizCrossList B₁ ++ horizCrossList B₂ ++ extraT))
            rw [hcp_W', List.filterMap_append, List.filterMap_append, List.filterMap_cons,
              List.filterMap_cons, List.filterMap_cons, h1_none, h2_none, h3_none,
              List.consecutivePairs_cons_cons, List.filterMap_cons, h12_none]
            change (horizCrossList B₁ ++ horizCrossList B₂ ++ horizCrossList T').Perm
              (horizCrossList (s₂ :: tl') ++ (horizCrossList B₁ ++ horizCrossList B₂ ++ extraT))
            refine (List.Perm.append_left _ hT'_hc).trans ?_
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          · intro e he
            simp only [List.mem_append] at he
            rcases he with (hB1 | hB2) | hT
            · obtain ⟨hx, hlo, hhi⟩ := hB1_hc e hB1
              have hlo' : v₀ < e.1 := by
                dsimp only [v₀, ℓ, cy_p, y_p] at hvb hcy_lo hlo ⊢; omega
              have hhi' : e.1 < v₁ := by
                dsimp only [v₀, v₁, ℓ, cy_p, y_p] at hvb hcy_hi hhi ⊢; omega
              exact ⟨hx, lineLevel_strict_between hD hℓ_bds.1 hℓ_bds.2 le_rfl
                (intervalBase_dvd D ℓ s₁.cy.val) hlo' hhi'⟩
            · obtain ⟨hx, hlo, hhi⟩ := hB2_hc e hB2
              have hcy12 := congrArg Fin.val hvc12.1
              have hlo' : v₀ < e.1 := by
                dsimp only [v₀, ℓ, cy_p, y_p] at hvb hcy_lo hlo ⊢; omega
              have hhi' : e.1 < v₁ := by
                dsimp only [v₀, v₁, ℓ, cy_p, y_p] at hvb hcy_hi hhi ⊢; omega
              exact ⟨hx, lineLevel_strict_between hD hℓ_bds.1 hℓ_bds.2 le_rfl
                (intervalBase_dvd D ℓ s₁.cy.val) hlo' hhi'⟩
            · exact hT'_ex e hT
      · -- Not a strict-interior crossing of `u`: keep `s₁ :: T'` unchanged!
        have hjoin : AdjSteps s₁ (T'.head hT'_val.1) := by rwa [hT'_hd hT'_val.1]
        have hW'_val : ValidAtomicWalk (s₁ :: T') :=
          ValidAtomicWalk.append (W₁ := [s₁]) ⟨List.cons_ne_nil _ _, fun _ hi ↦ by simp at hi⟩
            hT'_val hjoin
        refine ⟨s₁ :: T', hW'_val, fun _ ↦ rfl, fun _ ↦ by
            rw [List.getLast_cons hT'_val.1, hT'_gl hT'_val.1]; simp,
          fun s hs ↦ by
            rcases List.mem_cons.mp hs with rfl | htl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hT'_sub s htl), ?_, ?_, ?_⟩
        · rw [walkAtomicLen_cons, walkAtomicLen_cons, List.consecutivePairs_cons_cons,
            List.filter_cons, decide_eq_false hstrict]
          simp only [Bool.false_eq_true, ↓reduceIte]
          linarith
        · have hT'_cons : ∃ ttl, T' = s₂ :: ttl := by
            cases hTeq : T' with
            | nil => exact absurd hTeq hT'_val.1
            | cons t0 ttl =>
              have ht0 : t0 = s₂ := by simpa [hTeq] using hT'_hd hT'_val.1
              exact ⟨ttl, by rw [ht0]⟩
          obtain ⟨ttl, hTeq⟩ := hT'_cons
          rw [vertCrossList_eq_filterMap]
          rw [hTeq, List.consecutivePairs_cons_cons, List.filterMap_cons,
            List.consecutivePairs_cons_cons, List.filterMap_cons,
            show (s₂ :: ttl).consecutivePairs.filterMap _ = vertCrossList (s₂ :: ttl) from rfl,
            ← hTeq, hT'_vc]
          congr 1
          by_cases h1 : s₁.cy = s₂.cy ∧ s₁.cx.val + 1 = s₂.cx.val
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
            refine congrArg some (Prod.ext rfl ?_)
            by_cases hu : s₂.cx.val = u
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
              unfold snapYAtLevel
              have hnot : ¬ (((intervalBase D ℓ s₁.cy.val : ℝ) - 1 / 2) < ptY s₁.q ∧
                  ptY s₁.q < ((intervalBase D ℓ s₁.cy.val + 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2) := by
                intro h; apply hstrict; exact ⟨⟨h1.1, Or.inl ⟨by omega, hu⟩⟩, h.1, by
                  have : ((intervalBase D ℓ s₁.cy.val + 2 ^ (D - ℓ) : ℕ) : ℝ) =
                      (intervalBase D ℓ s₁.cy.val : ℝ) + (2 ^ (D - ℓ) : ℝ) := by push_cast; ring
                  exact h.2⟩
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
          · by_cases h2 : s₁.cy = s₂.cy ∧ s₂.cx.val + 1 = s₁.cx.val
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
                ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
              refine congrArg some (Prod.ext rfl ?_)
              by_cases hu : s₁.cx.val = u
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
                unfold snapYAtLevel
                have hnot : ¬ (((intervalBase D ℓ s₁.cy.val : ℝ) - 1 / 2) < ptY s₁.q ∧
                    ptY s₁.q < ((intervalBase D ℓ s₁.cy.val + 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2) := by
                  intro h; apply hstrict; exact ⟨⟨h2.1, Or.inr ⟨hu, by omega⟩⟩, h.1, h.2⟩
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                ite_eq_right_iff.mpr fun h ↦ absurd h h2,
                ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        · refine ⟨extraT, ?_, hT'_ex⟩
          have hT'_cons : ∃ ttl, T' = s₂ :: ttl := by
            cases hTeq : T' with
            | nil => exact absurd hTeq hT'_val.1
            | cons t0 ttl =>
              have ht0 : t0 = s₂ := by simpa [hTeq] using hT'_hd hT'_val.1
              exact ⟨ttl, by rw [ht0]⟩
          obtain ⟨ttl, hTeq⟩ := hT'_cons
          rw [horizCrossList_eq_filterMap, horizCrossList_eq_filterMap]
          rw [hTeq, List.consecutivePairs_cons_cons, List.filterMap_cons,
            List.consecutivePairs_cons_cons, List.filterMap_cons]
          cases (if s₁.cx = s₂.cx ∧ s₁.cy.val + 1 = s₂.cy.val then some (s₂.cy.val, ptX s₁.q)
            else if s₁.cx = s₂.cx ∧ s₂.cy.val + 1 = s₁.cy.val then some (s₁.cy.val, ptX s₁.q)
            else none) with
          | none => simpa [horizCrossList_eq_filterMap, hTeq] using hT'_hc
          | some v =>
            rw [List.cons_append]
            exact List.Perm.cons v (by simpa [horizCrossList_eq_filterMap, hTeq] using hT'_hc)

end VertSnap

end Papers.arxiv_2107_10454

end

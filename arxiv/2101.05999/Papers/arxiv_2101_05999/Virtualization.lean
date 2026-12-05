module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minori Okamura, Keiichi Sakai, "Span of the
   Jones polynomials of certain v-adequate virtual links", arXiv:2101.05999,
   https://arxiv.org/abs/2101.05999, DOI: https://doi.org/10.1142/S0218216521500012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05999.AdmissibleArc
public import Papers.arxiv_2101_05999.TuraevSurface

import Mathlib.Tactic.FinCases
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# Virtualization of a Real Crossing

Formalization of virtualization of a real crossing (`3_VAdequate.tex`) and the circle-merging,
Turaev Euler characteristic, and non-virtual-circle admissibility locality lemmas
(`4-2_spanVadequate.tex`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.05999».virtualizeCrossing`: replaces a real crossing `p` of
  `D' : PDCode (n + 1)` with a virtual crossing by reconnecting opposite slots at `p` and
  recording any detached crossing-free circles.
* `Papers.«arxiv-2101.05999».componentCount_virtualizeCrossing`: virtualization preserves total link
  component count.
* `Papers.«arxiv-2101.05999».stateLoopCount_virtualizeCrossing_add_one_of_card_circlesAt_eq_two`,
  `Papers.«arxiv-2101.05999».turaevEulerChar_virtualizeCrossing_add_one`,
  `Papers.«arxiv-2101.05999».IsAdequate.turaevEulerChar_virtualizeCrossing_add_one`: when two
  distinct smoothed circles meet at `p`, virtualization merges them and decreases the Turaev Euler
  characteristic by `1`.
* `Papers.«arxiv-2101.05999».virtualCrossingCircles`,
  `Papers.«arxiv-2101.05999».card_virtualCrossingCircles_le_two`,
  `Papers.«arxiv-2101.05999».isAdmissibleArc_virtualizeCrossing_of_not_mem_virtualCrossingCircles`:
  at most two smoothed circles pass through the virtualized crossing `p`, and connecting arcs with
  an endpoint outside those circles remain admissible when inherited from `D'`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_05999

open Equiv Equiv.Perm Finset TauCeti TauCeti.PDCode

section VirtualizeDef

variable {n : ℕ} (D' : PDCode (n + 1)) (p : Fin (n + 1))

private def virtSlotEquiv : Fin (4 * n) ⊕ Fin 4 ≃ Fin (4 * (n + 1)) :=
  ((Equiv.sumCongr (crossingSlotEquiv n).symm (Equiv.punitProd (Fin 4)).symm).trans
    ((Equiv.sumProdDistrib (Fin n) PUnit.{1} (Fin 4)).symm.trans
      (Equiv.prodCongr ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv' p).symm)
        (Equiv.refl _)))).trans
    ((crossingSlotEquiv (n + 1)).trans D'.halfEdge)

private theorem virtSlotEquiv_inl (i : Fin n) (k : Fin 4) :
    virtSlotEquiv D' p (.inl (crossingSlotEquiv n (i, k))) = D'.crossing (p.succAbove i) k := by
  simp [virtSlotEquiv]

private theorem virtSlotEquiv_inr (k : Fin 4) :
    virtSlotEquiv D' p (.inr k) = D'.crossing p k := by
  simp [virtSlotEquiv]

private def virtSlotMatching : PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  PerfectMatching.congr (virtSlotEquiv D' p).symm D'.edgePair

private theorem virtSlotMatching_val :
    (virtSlotMatching D' p).val = (virtSlotEquiv D' p).symm.permCongr D'.edgePair.val :=
  PerfectMatching.congr_val _ _

private def virtPinchedOnce : PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  (virtSlotMatching D' p).reconnect (.inr 0) (.inr 2)

private def virtPinchedTwice : PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  (virtPinchedOnce D' p).reconnect (.inr 1) (.inr 3)

private theorem virtPinchedTwice_inr (k : Fin 4) :
    (virtPinchedTwice D' p).val (.inr k) = .inr (oppositeCrossingSlot k) := by
  set M₁ := virtPinchedOnce D' p
  have h02 : (Sum.inr (2 : Fin 4) : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 :=
    fun h ↦ absurd (Sum.inr_injective h) (by decide)
  have h13 : (Sum.inr (3 : Fin 4) : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 :=
    fun h ↦ absurd (Sum.inr_injective h) (by decide)
  have h₀ : M₁.val (.inr 0) = .inr 2 := PerfectMatching.reconnect_val_self h02
  have h₀' : M₁.val (.inr 2) = .inr 0 := PerfectMatching.reconnect_val_right h02
  have hopp : ∀ j : Fin 4, oppositeCrossingSlot j = j + 2 := oppositeCrossingSlot_apply
  fin_cases k
  · rw [hopp]
    exact PerfectMatching.reconnect_val_of_val_eq h₀
      (fun h ↦ absurd (Sum.inr_injective h) (by decide))
      (fun h ↦ absurd (Sum.inr_injective h) (by decide))
      (fun h ↦ absurd (Sum.inr_injective h) (by decide))
      (fun h ↦ absurd (Sum.inr_injective h) (by decide))
  · rw [hopp]
    exact PerfectMatching.reconnect_val_self h13
  · rw [hopp]
    exact PerfectMatching.reconnect_val_of_val_eq h₀'
      (fun h ↦ absurd (Sum.inr_injective h) (by decide))
      (fun h ↦ absurd (Sum.inr_injective h) (by decide))
      (fun h ↦ absurd (Sum.inr_injective h) (by decide))
      (fun h ↦ absurd (Sum.inr_injective h) (by decide))
  · rw [hopp]
    exact PerfectMatching.reconnect_val_right h13

private theorem isRight_virtPinchedTwice (k : Fin 4) :
    ((virtPinchedTwice D' p).val (.inr k)).isRight := by
  simp [virtPinchedTwice_inr]

/-- Number of newly detached crossing-free circles created when replacing real crossing `p` with a
virtual crossing (matching opposite slots `0 ↔ 2` and `1 ↔ 3`). -/
def virtualDetachedCount : ℕ :=
  (if (virtSlotMatching D' p).val (.inr 0) = .inr 2 then 1 else 0) +
    if (virtPinchedOnce D' p).val (.inr 1) = .inr 3 then 1 else 0

private theorem virtualDetachedCount_def :
    virtualDetachedCount D' p =
      (if (virtSlotMatching D' p).val (.inr 0) = .inr 2 then 1 else 0) +
        if (virtPinchedOnce D' p).val (.inr 1) = .inr 3 then 1 else 0 :=
  (rfl)

/-- **Virtualization of a real crossing**: replaces real crossing `p` of `D'` by a virtual crossing,
suppressing `p` from the real crossing list, reconnecting its arcs via opposite slots `0 ↔ 2` and
`1 ↔ 3`, and adding any resulting crossing-free circles to `crossinglessComponentCount`. -/
def virtualizeCrossing : PDCode n where
  halfEdge := 1
  edgePair := PerfectMatching.restrictInl (virtPinchedTwice D' p) (isRight_virtPinchedTwice D' p)
  crossinglessComponentCount := D'.crossinglessComponentCount + virtualDetachedCount D' p
  overPair := D'.overPair ∘ p.succAbove

@[simp]
theorem virtualizeCrossing_halfEdge : (virtualizeCrossing D' p).halfEdge = 1 :=
  (rfl)

theorem crossing_virtualizeCrossing (i : Fin n) (k : Fin 4) :
    (virtualizeCrossing D' p).crossing i k = crossingSlotEquiv n (i, k) := by
  rw [crossing_apply, virtualizeCrossing_halfEdge, Perm.one_apply]

@[simp]
theorem virtualizeCrossing_overPair (i : Fin n) :
    (virtualizeCrossing D' p).overPair i = D'.overPair (p.succAbove i) :=
  (rfl)

@[simp]
theorem virtualizeCrossing_crossinglessComponentCount :
    (virtualizeCrossing D' p).crossinglessComponentCount =
      D'.crossinglessComponentCount + virtualDetachedCount D' p :=
  (rfl)

private theorem virtualizeCrossing_edgePair_val :
    (virtualizeCrossing D' p).edgePair.val =
      (PerfectMatching.restrictInl (virtPinchedTwice D' p) (isRight_virtPinchedTwice D' p)).val :=
  (rfl)

private theorem virtPinchedTwice_val :
    (virtPinchedTwice D' p).val =
      Perm.sumCongr (virtualizeCrossing D' p).edgePair.val oppositeCrossingSlot := by
  ext x : 1
  rcases x with y | k
  · rw [Perm.sumCongr_apply, Sum.map_inl, virtualizeCrossing_edgePair_val,
      PerfectMatching.inl_restrictInl_val]
  · rw [Perm.sumCongr_apply, Sum.map_inr, virtPinchedTwice_inr]

private theorem virtSlotMatching_val_inl_eq_iff (i : Fin n) (k : Fin 4)
    {y : Fin (4 * n) ⊕ Fin 4} :
    (virtSlotMatching D' p).val (.inl (crossingSlotEquiv n (i, k))) = y ↔
      D'.edgePair.val (D'.crossing (p.succAbove i) k) = virtSlotEquiv D' p y := by
  rw [virtSlotMatching_val, permCongr_apply, symm_symm, virtSlotEquiv_inl, Equiv.symm_apply_eq]

private theorem virtSlotMatching_val_inr_eq_iff (k : Fin 4) {y : Fin (4 * n) ⊕ Fin 4} :
    (virtSlotMatching D' p).val (.inr k) = y ↔
      D'.edgePair.val (D'.crossing p k) = virtSlotEquiv D' p y := by
  rw [virtSlotMatching_val, permCongr_apply, symm_symm, virtSlotEquiv_inr, Equiv.symm_apply_eq]

/-- When no arc of `D'` connects two slots of the same crossing `p`, virtualizing `p` produces
zero newly detached crossing-free circles. -/
theorem virtualDetachedCount_eq_zero_of_edgePair_crossing_ne
    (h : ∀ k l : Fin 4, D'.edgePair.val (D'.crossing p k) ≠ D'.crossing p l) :
    virtualDetachedCount D' p = 0 := by
  have hm (k l : Fin 4) : (virtSlotMatching D' p).val (.inr k) ≠ .inr l := by
    intro hEq
    rw [virtSlotMatching_val_inr_eq_iff, virtSlotEquiv_inr] at hEq
    exact h k l hEq
  have h02 : (virtSlotMatching D' p).val (.inr 0) ≠ .inr 2 := hm 0 2
  have h13 : (virtPinchedOnce D' p).val (.inr 1) ≠ .inr 3 := by
    have h10 : (Sum.inr (1 : Fin 4) : Fin (4 * n) ⊕ Fin 4) ≠
        (virtSlotMatching D' p).val (.inr 0) :=
      fun hEq ↦ hm 1 0 ((virtSlotMatching D' p).apply_eq_of_apply_eq hEq.symm)
    have h12 : (Sum.inr (1 : Fin 4) : Fin (4 * n) ⊕ Fin 4) ≠
        (virtSlotMatching D' p).val (.inr 2) :=
      fun hEq ↦ hm 1 2 ((virtSlotMatching D' p).apply_eq_of_apply_eq hEq.symm)
    rw [virtPinchedOnce, PerfectMatching.reconnect_val_of_ne
      (fun hEq ↦ absurd (Sum.inr_injective hEq) (by decide))
      (fun hEq ↦ absurd (Sum.inr_injective hEq) (by decide)) h10 h12]
    exact hm 1 3
  simp [virtualDetachedCount_def, h02, h13]

/-- Edge-pair transition for `virtualizeCrossing D' p` when an arc connects two crossings distinct
from `p`. -/
theorem virtualizeCrossing_edgePair_val_of_edgePair_val_eq {i j : Fin n} {k l : Fin 4}
    (hep : D'.edgePair.val (D'.crossing (p.succAbove i) k) = D'.crossing (p.succAbove j) l) :
    (virtualizeCrossing D' p).edgePair.val (crossingSlotEquiv n (i, k)) =
      crossingSlotEquiv n (j, l) := by
  have hM : (virtSlotMatching D' p).val (.inl (crossingSlotEquiv n (i, k))) =
      .inl (crossingSlotEquiv n (j, l)) := by
    rw [virtSlotMatching_val_inl_eq_iff, virtSlotEquiv_inl]
    exact hep
  have h1 : (virtPinchedOnce D' p).val (.inl (crossingSlotEquiv n (i, k))) =
      .inl (crossingSlotEquiv n (j, l)) :=
    PerfectMatching.reconnect_val_of_val_eq hM Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
      Sum.inl_ne_inr
  have h2 : (virtPinchedTwice D' p).val (.inl (crossingSlotEquiv n (i, k))) =
      .inl (crossingSlotEquiv n (j, l)) :=
    PerfectMatching.reconnect_val_of_val_eq h1 Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
      Sum.inl_ne_inr
  have h3 : (virtPinchedTwice D' p).val (.inl (crossingSlotEquiv n (i, k))) =
      .inl ((virtualizeCrossing D' p).edgePair.val (crossingSlotEquiv n (i, k))) := by
    rw [virtualizeCrossing_edgePair_val, PerfectMatching.inl_restrictInl_val]
  exact Sum.inl_injective (h3.symm.trans h2)

/-- Edge-pair transition for `virtualizeCrossing D' p` when an arc passes once through the
virtualized crossing `p` via opposite slots `m` and `oppositeCrossingSlot m`. -/
theorem virtualizeCrossing_edgePair_val_of_edgePair_val_eq_crossing
    {i j : Fin n} {k l m : Fin 4}
    (hep1 : D'.edgePair.val (D'.crossing (p.succAbove i) k) = D'.crossing p m)
    (hep2 : D'.edgePair.val (D'.crossing p (oppositeCrossingSlot m)) =
      D'.crossing (p.succAbove j) l) :
    (virtualizeCrossing D' p).edgePair.val (crossingSlotEquiv n (i, k)) =
      crossingSlotEquiv n (j, l) := by
  set y := crossingSlotEquiv n (i, k)
  set y' := crossingSlotEquiv n (j, l)
  set M := virtSlotMatching D' p
  have h1 : M.val (.inl y) = .inr m := by
    rw [virtSlotMatching_val_inl_eq_iff, virtSlotEquiv_inr]
    exact hep1
  have h2 : M.val (.inr (oppositeCrossingSlot m)) = .inl y' := by
    rw [virtSlotMatching_val_inr_eq_iff, virtSlotEquiv_inl]
    exact hep2
  have h02 : (Sum.inr (2 : Fin 4) : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 :=
    fun h ↦ absurd (Sum.inr_injective h) (by decide)
  have h13 : (Sum.inr (3 : Fin 4) : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 :=
    fun h ↦ absurd (Sum.inr_injective h) (by decide)
  have hop : ∀ s : Fin 4, oppositeCrossingSlot s = s + 2 := oppositeCrossingSlot_apply
  have hT : (virtPinchedTwice D' p).val (.inl y) = .inl y' := by
    fin_cases m
    · have h1' : M.val (.inr 0) = .inl y := M.apply_eq_of_apply_eq h1
      have h2' : M.val (.inr 2) = .inl y' := by
        simpa [show oppositeCrossingSlot (0 : Fin 4) = 2 by rw [hop]; decide] using h2
      have ho : (virtPinchedOnce D' p).val (.inl y) = .inl y' := by
        rw [← h1', virtPinchedOnce, PerfectMatching.reconnect_val_val_self h02, h2']
      exact PerfectMatching.reconnect_val_of_val_eq ho Sum.inl_ne_inr Sum.inl_ne_inr
        Sum.inl_ne_inr Sum.inl_ne_inr
    · have h3' : M.val (.inr 3) = .inl y' := by
        simpa [show oppositeCrossingSlot (1 : Fin 4) = 3 by rw [hop]; decide] using h2
      have ho1 : (virtPinchedOnce D' p).val (.inl y) = .inr 1 :=
        PerfectMatching.reconnect_val_of_val_eq h1 Sum.inl_ne_inr Sum.inl_ne_inr
          (fun h ↦ absurd (Sum.inr_injective h) (by decide))
          (fun h ↦ absurd (Sum.inr_injective h) (by decide))
      have ho3 : (virtPinchedOnce D' p).val (.inr 3) = .inl y' :=
        PerfectMatching.reconnect_val_of_val_eq h3'
          (fun h ↦ absurd (Sum.inr_injective h) (by decide))
          (fun h ↦ absurd (Sum.inr_injective h) (by decide))
          Sum.inl_ne_inr Sum.inl_ne_inr
      have ho1' : (virtPinchedOnce D' p).val (.inr 1) = .inl y :=
        (virtPinchedOnce D' p).apply_eq_of_apply_eq ho1
      rw [← ho1', virtPinchedTwice, PerfectMatching.reconnect_val_val_self h13, ho3]
    · have h1' : M.val (.inr 2) = .inl y := M.apply_eq_of_apply_eq h1
      have h0' : M.val (.inr 0) = .inl y' := by
        simpa [show oppositeCrossingSlot (2 : Fin 4) = 0 by rw [hop]; decide] using h2
      have ho : (virtPinchedOnce D' p).val (.inl y) = .inl y' := by
        rw [← h1', virtPinchedOnce, PerfectMatching.reconnect_val_val_right h02, h0']
      exact PerfectMatching.reconnect_val_of_val_eq ho Sum.inl_ne_inr Sum.inl_ne_inr
        Sum.inl_ne_inr Sum.inl_ne_inr
    · have h1'' : M.val (.inr 1) = .inl y' := by
        simpa [show oppositeCrossingSlot (3 : Fin 4) = 1 by rw [hop]; decide] using h2
      have ho3 : (virtPinchedOnce D' p).val (.inl y) = .inr 3 :=
        PerfectMatching.reconnect_val_of_val_eq h1 Sum.inl_ne_inr Sum.inl_ne_inr
          (fun h ↦ absurd (Sum.inr_injective h) (by decide))
          (fun h ↦ absurd (Sum.inr_injective h) (by decide))
      have ho1 : (virtPinchedOnce D' p).val (.inr 1) = .inl y' :=
        PerfectMatching.reconnect_val_of_val_eq h1''
          (fun h ↦ absurd (Sum.inr_injective h) (by decide))
          (fun h ↦ absurd (Sum.inr_injective h) (by decide))
          Sum.inl_ne_inr Sum.inl_ne_inr
      have ho3' : (virtPinchedOnce D' p).val (.inr 3) = .inl y :=
        (virtPinchedOnce D' p).apply_eq_of_apply_eq ho3
      rw [← ho3', virtPinchedTwice, PerfectMatching.reconnect_val_val_right h13, ho1]
  have h3 : (virtPinchedTwice D' p).val (.inl y) =
      .inl ((virtualizeCrossing D' p).edgePair.val y) := by
    rw [virtualizeCrossing_edgePair_val, PerfectMatching.inl_restrictInl_val]
  exact Sum.inl_injective (h3.symm.trans hT)

@[simp]
theorem mirror_virtualizeCrossing :
    (virtualizeCrossing D' p).mirror = virtualizeCrossing D'.mirror p := by
  have hM : virtSlotMatching D'.mirror p = virtSlotMatching D' p := by
    simp only [virtSlotMatching, virtSlotEquiv, mirror_halfEdge, mirror_edgePair]
  have hO : virtPinchedOnce D'.mirror p = virtPinchedOnce D' p := by
    rw [virtPinchedOnce, virtPinchedOnce, hM]
  have hT : virtPinchedTwice D'.mirror p = virtPinchedTwice D' p := by
    rw [virtPinchedTwice, virtPinchedTwice, hO]
  apply PDCode.ext
  · simp
  · refine Subtype.ext (Equiv.ext fun y ↦ Sum.inl_injective (β := Fin 4) ?_)
    rw [mirror_edgePair, virtualizeCrossing_edgePair_val, virtualizeCrossing_edgePair_val,
      PerfectMatching.inl_restrictInl_val, PerfectMatching.inl_restrictInl_val, hT]
  · simp [virtualDetachedCount, hM, hO]
  · funext i
    simp

end VirtualizeDef

section VirtStatePerm

variable {n : ℕ} (D' : PDCode (n + 1)) (p : Fin (n + 1))

private theorem permCongr_crossingTurn :
    (virtSlotEquiv D' p).symm.permCongr D'.crossingTurn =
      Perm.sumCongr (virtualizeCrossing D' p).crossingTurn oppositeCrossingSlot := by
  ext x : 1
  rcases x with y | k
  · obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
    have hL : (virtualizeCrossing D' p).crossingTurn (crossingSlotEquiv n (i, k)) =
        crossingSlotEquiv n (i, oppositeCrossingSlot k) := by
      have hc : (virtualizeCrossing D' p).crossing i k = crossingSlotEquiv n (i, k) :=
        crossing_virtualizeCrossing D' p i k
      rw [← hc, crossing_apply, crossingTurn_crossing, crossing_virtualizeCrossing]
    rw [permCongr_apply, symm_symm, Equiv.symm_apply_eq, Perm.sumCongr_apply, Sum.map_inl, hL,
      virtSlotEquiv_inl, virtSlotEquiv_inl]
    simp only [crossingTurn_crossing, crossing_apply]
  · rw [permCongr_apply, symm_symm, Equiv.symm_apply_eq, Perm.sumCongr_apply, Sum.map_inr]
    simp only [virtSlotEquiv_inr, crossingTurn_crossing, crossing_apply]

private theorem oppositeCrossingSlot_mul_self :
    oppositeCrossingSlot * oppositeCrossingSlot = (1 : Perm (Fin 4)) := by
  ext k : 1
  rw [Perm.mul_apply, Perm.one_apply, oppositeCrossingSlot_apply_oppositeCrossingSlot]

private theorem orbitCount_mul_reconnect_opp (T : Perm (Fin (4 * n) ⊕ Fin 4))
    (hT : ∀ k : Fin 4, T (.inr k) = .inr (oppositeCrossingSlot k))
    (M : PerfectMatching (Fin (4 * n) ⊕ Fin 4)) (k : Fin 4) :
    orbitCount (T * (M.reconnect (.inr k) (.inr (oppositeCrossingSlot k))).val) =
      orbitCount (T * M.val) +
        if M.val (.inr k) = .inr (oppositeCrossingSlot k) then 0 else 2 := by
  split_ifs with h
  · rw [← h, PerfectMatching.reconnect_partner, add_zero]
  · have hTT : T (T (.inr k)) = .inr k := by
      rw [hT, hT, oppositeCrossingSlot_apply_oppositeCrossingSlot]
    have hne : T (.inr k) ≠ .inr k := by
      rw [hT]
      intro hEq
      exact Fin.oppositeCrossingSlot_ne k (Sum.inr_injective hEq)
    have hD : M.val (.inr k) ≠ T (.inr k) := by
      rwa [hT]
    have hrec := M.orbitCount_mul_reconnect (T := T) (a := .inr k) hTT hne hD
    rwa [hT k] at hrec

/-- Virtualizing a real crossing preserves the total number of link components. -/
theorem componentCount_virtualizeCrossing :
    (virtualizeCrossing D' p).componentCount = D'.componentCount := by
  set D := virtualizeCrossing D' p
  set T := Perm.sumCongr D.crossingTurn oppositeCrossingSlot
  have hT (k : Fin 4) : T (.inr k) = .inr (oppositeCrossingSlot k) := by
    simp [T]
  have horb : orbitCount D'.componentPerm = orbitCount (T * (virtSlotMatching D' p).val) := by
    rw [componentPerm_def, ← Equiv.orbitCount_permCongr (virtSlotEquiv D' p).symm,
      Equiv.permCongr_mul, permCongr_crossingTurn, virtSlotMatching_val]
  have h₁ : orbitCount (T * (virtPinchedOnce D' p).val) =
      orbitCount (T * (virtSlotMatching D' p).val) +
        if (virtSlotMatching D' p).val (.inr 0) = .inr 2 then 0 else 2 := by
    have hop0 : oppositeCrossingSlot (0 : Fin 4) = 2 := by
      rw [oppositeCrossingSlot_apply]; decide
    simpa [hop0, virtPinchedOnce] using
      orbitCount_mul_reconnect_opp T hT (virtSlotMatching D' p) 0
  have h₂ : orbitCount (T * (virtPinchedTwice D' p).val) =
      orbitCount (T * (virtPinchedOnce D' p).val) +
        if (virtPinchedOnce D' p).val (.inr 1) = .inr 3 then 0 else 2 := by
    have hop1 : oppositeCrossingSlot (1 : Fin 4) = 3 := by
      rw [oppositeCrossingSlot_apply]; decide
    simpa [hop1, virtPinchedTwice] using
      orbitCount_mul_reconnect_opp T hT (virtPinchedOnce D' p) 1
  have h₃ : orbitCount (T * (virtPinchedTwice D' p).val) = orbitCount D.componentPerm + 4 := by
    rw [virtPinchedTwice_val, Perm.sumCongr_mul, oppositeCrossingSlot_mul_self,
      Perm.orbitCount_sumCongr, componentPerm_def, orbitCount_one, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [h₃] at h₂
  rw [componentCount_eq, componentCount_eq, crossingComponentCount_def, crossingComponentCount_def,
    horb, virtualizeCrossing_crossinglessComponentCount, virtualDetachedCount]
  obtain ⟨r, hr⟩ := D.even_orbitCount_componentPerm
  split_ifs at h₁ h₂ ⊢ <;> omega

/-- Every virtualized PD-code obtained from `D' : PDCode (n + 1)` has positive component count. -/
theorem componentCount_pos_virtualizeCrossing :
    0 < (virtualizeCrossing D' p).componentCount := by
  rw [componentCount_virtualizeCrossing]
  exact D'.componentCount_pos (Nat.succ_ne_zero n)

/-- Local smoothing turns on `D'` when crossing `p` is virtualized (`oppositeCrossingSlot`) and
all other crossings follow `s'`. -/
def virtSmoothingTurn (s' : Fin (n + 1) → Bool) : Perm (Fin (4 * (n + 1))) :=
  D'.halfEdge.permCongr
    ((crossingSlotEquiv (n + 1)).permCongr
      (Equiv.prodCongrRight fun i ↦
        if i = p then oppositeCrossingSlot else slotSmoothing (D'.smoothingChoice s' i)))

/-- `virtSmoothingTurn` at the virtualized crossing `p` maps each slot to its opposite slot. -/
theorem virtSmoothingTurn_crossing_self (s' : Fin (n + 1) → Bool) (k : Fin 4) :
    virtSmoothingTurn D' p s' (D'.crossing p k) =
      D'.crossing p (oppositeCrossingSlot k) := by
  simp [virtSmoothingTurn, crossing_apply]

/-- `virtSmoothingTurn` at any crossing `i ≠ p` agrees with the local smoothing of `D'` in `s'`. -/
theorem virtSmoothingTurn_crossing_ne (s' : Fin (n + 1) → Bool) {i : Fin (n + 1)}
    (hi : i ≠ p) (k : Fin 4) :
    virtSmoothingTurn D' p s' (D'.crossing i k) =
      D'.crossing i (slotSmoothing (D'.smoothingChoice s' i) k) := by
  simp [virtSmoothingTurn, crossing_apply, hi]

/-- `virtSmoothingTurn` is an involution on half-edges. -/
@[simp]
theorem virtSmoothingTurn_apply_apply (s' : Fin (n + 1) → Bool) (h : Fin (4 * (n + 1))) :
    virtSmoothingTurn D' p s' (virtSmoothingTurn D' p s' h) = h := by
  obtain ⟨z, rfl⟩ := D'.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (n + 1)).surjective z
  rw [← D'.crossing_apply]
  by_cases hi : i = p
  · subst hi
    rw [virtSmoothingTurn_crossing_self, virtSmoothingTurn_crossing_self,
      oppositeCrossingSlot_apply_oppositeCrossingSlot]
  · rw [virtSmoothingTurn_crossing_ne D' p s' hi, virtSmoothingTurn_crossing_ne D' p s' hi,
      slotSmoothing_apply_apply]

/-- Traversal permutation on `D'` after replacing real crossing `p` with a virtual crossing in
state `s'`. -/
def virtStatePerm (s' : Fin (n + 1) → Bool) : Perm (Fin (4 * (n + 1))) :=
  virtSmoothingTurn D' p s' * D'.edgePair.val

/-- Definitional equality for `virtStatePerm`. -/
theorem virtStatePerm_def (s' : Fin (n + 1) → Bool) :
    virtStatePerm D' p s' = virtSmoothingTurn D' p s' * D'.edgePair.val :=
  (rfl)

/-- Every virtualization state permutation has an even number of directed traversal orbits. -/
theorem even_orbitCount_virtStatePerm (s' : Fin (n + 1) → Bool) :
    Even (orbitCount (virtStatePerm D' p s')) := by
  have hpm : IsPerfectMatching (virtSmoothingTurn D' p s') := by
    refine isPerfectMatching_iff.mpr ⟨virtSmoothingTurn_apply_apply D' p s', fun h hh ↦ ?_⟩
    obtain ⟨z, rfl⟩ := D'.halfEdge.surjective h
    obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (n + 1)).surjective z
    rw [← D'.crossing_apply] at hh
    by_cases hi : i = p
    · subst hi
      rw [virtSmoothingTurn_crossing_self] at hh
      exact Fin.oppositeCrossingSlot_ne k (D'.crossing_eq_crossing_iff.mp hh).2
    · rw [virtSmoothingTurn_crossing_ne D' p s' hi] at hh
      exact slotSmoothing_ne _ k (D'.crossing_eq_crossing_iff.mp hh).2
  exact hpm.even_orbitCount_mul D'.edgePair.prop

/-- Total number of smoothed circles after virtualizing crossing `p` of `D'` in state `s'`. -/
noncomputable def virtLoopCount (s' : Fin (n + 1) → Bool) : ℕ :=
  orbitCount (virtStatePerm D' p s') / 2 + D'.crossinglessComponentCount

/-- Definitional equality for `virtLoopCount`. -/
theorem virtLoopCount_def (s' : Fin (n + 1) → Bool) :
    virtLoopCount D' p s' =
      orbitCount (virtStatePerm D' p s') / 2 + D'.crossinglessComponentCount :=
  (rfl)

private theorem permCongr_virtSmoothingTurn (b : Bool) (s : Fin n → Bool) :
    (virtSlotEquiv D' p).symm.permCongr
        (virtSmoothingTurn D' p (p.insertNth (α := fun _ ↦ Bool) b s)) =
      Perm.sumCongr
        ((virtualizeCrossing D' p).smoothingTurn
          ((virtualizeCrossing D' p).smoothingChoice s))
        oppositeCrossingSlot := by
  ext x : 1
  rcases x with y | k
  · obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
    have hch : D'.smoothingChoice (p.insertNth (α := fun _ ↦ Bool) b s) (p.succAbove i) =
        (virtualizeCrossing D' p).smoothingChoice s i := by
      cases hs : s i <;> simp [hs]
    have hL : ((virtualizeCrossing D' p).smoothingTurn
          ((virtualizeCrossing D' p).smoothingChoice s)) (crossingSlotEquiv n (i, k)) =
        crossingSlotEquiv n
          (i, slotSmoothing ((virtualizeCrossing D' p).smoothingChoice s i) k) := by
      have hc : (virtualizeCrossing D' p).crossing i k = crossingSlotEquiv n (i, k) :=
        crossing_virtualizeCrossing D' p i k
      rw [← hc, crossing_apply, smoothingTurn_crossing, crossing_virtualizeCrossing]
    rw [permCongr_apply, symm_symm, Equiv.symm_apply_eq, Perm.sumCongr_apply, Sum.map_inl, hL,
      virtSlotEquiv_inl, virtSlotEquiv_inl,
      virtSmoothingTurn_crossing_ne D' p _ (Fin.succAbove_ne p i), hch]
  · rw [permCongr_apply, symm_symm, Equiv.symm_apply_eq, virtSlotEquiv_inr,
      virtSmoothingTurn_crossing_self, Perm.sumCongr_apply, Sum.map_inr, virtSlotEquiv_inr]

/-- State circle count of `virtualizeCrossing D' p` in state `s` agrees with `virtLoopCount`. -/
theorem stateLoopCount_virtualizeCrossing_eq (b : Bool) (s : Fin n → Bool) :
    (virtualizeCrossing D' p).stateLoopCount s =
      virtLoopCount D' p (p.insertNth (α := fun _ ↦ Bool) b s) := by
  set D := virtualizeCrossing D' p
  set T := Perm.sumCongr (D.smoothingTurn (D.smoothingChoice s)) oppositeCrossingSlot
  have hT (k : Fin 4) : T (.inr k) = .inr (oppositeCrossingSlot k) := by
    simp [T]
  have horb : orbitCount (virtStatePerm D' p (p.insertNth (α := fun _ ↦ Bool) b s)) =
      orbitCount (T * (virtSlotMatching D' p).val) := by
    rw [virtStatePerm, ← Equiv.orbitCount_permCongr (virtSlotEquiv D' p).symm,
      Equiv.permCongr_mul, permCongr_virtSmoothingTurn, virtSlotMatching_val]
  have h₁ : orbitCount (T * (virtPinchedOnce D' p).val) =
      orbitCount (T * (virtSlotMatching D' p).val) +
        if (virtSlotMatching D' p).val (.inr 0) = .inr 2 then 0 else 2 := by
    have hop0 : oppositeCrossingSlot (0 : Fin 4) = 2 := by
      rw [oppositeCrossingSlot_apply]; decide
    simpa [hop0, virtPinchedOnce] using
      orbitCount_mul_reconnect_opp T hT (virtSlotMatching D' p) 0
  have h₂ : orbitCount (T * (virtPinchedTwice D' p).val) =
      orbitCount (T * (virtPinchedOnce D' p).val) +
        if (virtPinchedOnce D' p).val (.inr 1) = .inr 3 then 0 else 2 := by
    have hop1 : oppositeCrossingSlot (1 : Fin 4) = 3 := by
      rw [oppositeCrossingSlot_apply]; decide
    simpa [hop1, virtPinchedTwice] using
      orbitCount_mul_reconnect_opp T hT (virtPinchedOnce D' p) 1
  have h₃ : orbitCount (T * (virtPinchedTwice D' p).val) = orbitCount (D.statePerm s) + 4 := by
    rw [virtPinchedTwice_val, Perm.sumCongr_mul, oppositeCrossingSlot_mul_self,
      Perm.orbitCount_sumCongr, statePerm_def, orbitCount_one, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [h₃] at h₂
  rw [stateLoopCount_def, virtLoopCount, horb, virtualizeCrossing_crossinglessComponentCount,
    virtualDetachedCount]
  obtain ⟨r, hr⟩ := D.even_orbitCount_statePerm s
  split_ifs at h₁ h₂ ⊢ <;> omega

theorem allALoopCount_virtualizeCrossing :
    (virtualizeCrossing D' p).allALoopCount = virtLoopCount D' p (fun _ ↦ true) := by
  have hins : p.insertNth true (fun _ : Fin n ↦ true) = fun _ ↦ true := by
    funext i
    refine Fin.succAboveCases p ?_ ?_ i <;> simp
  rw [allALoopCount_def, stateLoopCount_virtualizeCrossing_eq D' p true, hins]

theorem allBLoopCount_virtualizeCrossing :
    (virtualizeCrossing D' p).allBLoopCount = virtLoopCount D' p (fun _ ↦ false) := by
  have hins : p.insertNth false (fun _ : Fin n ↦ false) = fun _ ↦ false := by
    funext i
    refine Fin.succAboveCases p ?_ ?_ i <;> simp
  rw [allBLoopCount_def, stateLoopCount_virtualizeCrossing_eq D' p false, hins]

end VirtStatePerm

section MergeAndLocality

variable {n : ℕ} (D' : PDCode (n + 1)) (p : Fin (n + 1))

private theorem virtSmoothingTurn_eq_swap_mul_smoothingTurn (s' : Fin (n + 1) → Bool) :
    virtSmoothingTurn D' p s' =
      (if D'.smoothingChoice s' p then
        swap (D'.crossing p 0) (D'.crossing p 3) * swap (D'.crossing p 1) (D'.crossing p 2)
      else
        swap (D'.crossing p 0) (D'.crossing p 1) * swap (D'.crossing p 2) (D'.crossing p 3)) *
        D'.smoothingTurn (D'.smoothingChoice s') := by
  ext h : 1
  obtain ⟨z, rfl⟩ := D'.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (n + 1)).surjective z
  rw [← D'.crossing_apply]
  have hinj : Function.Injective (D'.crossing p) :=
    fun a b hEq ↦ (D'.crossing_eq_crossing_iff.mp hEq).2
  have hst : D'.smoothingTurn (D'.smoothingChoice s') (D'.crossing i k) =
      D'.crossing i (slotSmoothing (D'.smoothingChoice s' i) k) := by
    rw [D'.crossing_apply, D'.smoothingTurn_crossing]
  by_cases hi : i = p
  · subst hi
    rw [virtSmoothingTurn_crossing_self, Perm.mul_apply, hst]
    cases hb : D'.smoothingChoice s' i
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true, Perm.mul_apply,
        hinj.swap_apply, hinj.swap_apply, oppositeCrossingSlot_apply, slotSmoothing_false,
        Perm.mul_apply]
      have hfin : ∀ j : Fin 4, j + 2 = swap 0 1 (swap 2 3 (swap 0 3 (swap 1 2 j))) := by
        decide
      exact congrArg (D'.crossing i) (hfin k)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Perm.mul_apply,
        hinj.swap_apply, hinj.swap_apply, oppositeCrossingSlot_apply, slotSmoothing_true,
        Perm.mul_apply]
      have hfin : ∀ j : Fin 4, j + 2 = swap 0 3 (swap 1 2 (swap 0 1 (swap 2 3 j))) := by
        decide
      exact congrArg (D'.crossing i) (hfin k)
  · have hne (a b : Fin 4) : D'.crossing i a ≠ D'.crossing p b :=
      fun hEq ↦ hi (D'.crossing_eq_crossing_iff.mp hEq).1
    rw [virtSmoothingTurn_crossing_ne D' p s' hi, Perm.mul_apply, hst]
    cases D'.smoothingChoice s' p <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, Perm.mul_apply,
        swap_apply_of_ne_of_ne (hne _ _) (hne _ _)]

/-- When two distinct circles of `D'(p.insertNth b s)` pass through crossing `p`, virtualizing
`p` merges those two circles (`D.stateLoopCount s + 1 = D'.stateLoopCount (p.insertNth b s)`). -/
theorem stateLoopCount_virtualizeCrossing_add_one_of_card_circlesAt_eq_two
    (b : Bool) (s : Fin n → Bool)
    (h2 : #(D'.circlesAt (p.insertNth (α := fun _ ↦ Bool) b s) p) = 2) :
    (virtualizeCrossing D' p).stateLoopCount s + 1 =
      D'.stateLoopCount (p.insertNth (α := fun _ ↦ Bool) b s) := by
  set s' : Fin (n + 1) → Bool := p.insertNth (α := fun _ ↦ Bool) b s
  set π' := D'.statePerm s'
  have hrev (x : Fin (4 * (n + 1))) :
      ¬ π'.SameCycle x (D'.smoothingTurn (D'.smoothingChoice s') x) := by
    intro hcyc
    have h1 := (isPerfectMatching_iff.mp (D'.isPerfectMatching_stateCycleReversal s')).2 ⟦x⟧
    rw [stateCycleReversal_mk] at h1
    refine h1 (Quotient.sound ?_)
    have hstep : π' (D'.edgePair.val x) = D'.smoothingTurn (D'.smoothingChoice s') x := by
      rw [statePerm_apply, D'.edgePair.apply_apply]
    rw [← hstep, sameCycle_apply_right] at hcyc
    exact hcyc.symm
  have hnot_circ {a c : Fin 4}
      (hne_c : (⟦D'.crossing p a⟧ : D'.CrossingCircle s') ≠ ⟦D'.crossing p c⟧) :
      ¬ π'.SameCycle (D'.crossing p a) (D'.crossing p c) :=
    fun hcyc ↦ hne_c (CrossingCircle.mk_eq_mk_iff.mpr (.inl hcyc))
  have hm02 : (⟦D'.crossing p 0⟧ : D'.CrossingCircle s') ≠ ⟦D'.crossing p 2⟧ := by
    intro hEq
    have h1 : #(D'.circlesAt s' p) = 1 := (D'.card_circlesAt_eq_one_iff s' p).2 hEq
    omega
  have hmerge_pair {u v u' v' : Fin 4} (huv : u ≠ v)
      (hm : (⟦D'.crossing p u⟧ : D'.CrossingCircle s') ≠ ⟦D'.crossing p v⟧)
      (hσu : D'.smoothingTurn (D'.smoothingChoice s') (D'.crossing p u) = D'.crossing p u')
      (hσv : D'.smoothingTurn (D'.smoothingChoice s') (D'.crossing p v) = D'.crossing p v')
      (huv' : u' ≠ v') :
      orbitCount (swap (D'.crossing p u') (D'.crossing p v') *
          (swap (D'.crossing p u) (D'.crossing p v) * π')) + 2 =
        orbitCount π' := by
    set x := D'.crossing p u
    set y := D'.crossing p v
    set x' := D'.crossing p u'
    set y' := D'.crossing p v'
    have hxy_ne : x ≠ y := fun hEq ↦ huv (D'.crossing_eq_crossing_iff.mp hEq).2
    have hxy'_ne : x' ≠ y' := fun hEq ↦ huv' (D'.crossing_eq_crossing_iff.mp hEq).2
    have hnot1 : ¬ π'.SameCycle x y := hnot_circ hm
    have horb1 : orbitCount (swap x y * π') + 1 = orbitCount π' :=
      orbitCount_swap_mul_add_one_of_not_sameCycle hnot1
    have hnot_xx' : ¬ π'.SameCycle x x' := by
      rw [← hσu]
      exact hrev x
    have hnot_yy' : ¬ π'.SameCycle y y' := by
      rw [← hσv]
      exact hrev y
    have hnot_xy' : ¬ π'.SameCycle x y' := by
      intro hcyc
      refine hm ((CrossingCircle.mk_eq_mk_iff.mpr (.inl hcyc)).trans ?_)
      rw [show y' = D'.smoothingTurn (D'.smoothingChoice s') y from hσv.symm]
      exact CrossingCircle.mk_smoothingTurn (D := D') (s := s') y
    have hnot_yx' : ¬ π'.SameCycle y x' := by
      intro hcyc
      refine hm.symm ((CrossingCircle.mk_eq_mk_iff.mpr (.inl hcyc)).trans ?_)
      rw [show x' = D'.smoothingTurn (D'.smoothingChoice s') x from hσu.symm]
      exact CrossingCircle.mk_smoothingTurn (D := D') (s := s') x
    have hnot_x'y' : ¬ π'.SameCycle x' y' := by
      intro hcyc
      have hx_x' : (⟦x⟧ : D'.CrossingCircle s') = ⟦x'⟧ := by
        rw [← hσu]
        exact (CrossingCircle.mk_smoothingTurn (D := D') (s := s') x).symm
      have hy_y' : (⟦y⟧ : D'.CrossingCircle s') = ⟦y'⟧ := by
        rw [← hσv]
        exact (CrossingCircle.mk_smoothingTurn (D := D') (s := s') y).symm
      exact hm ((hx_x'.trans (CrossingCircle.mk_eq_mk_iff.mpr (.inl hcyc))).trans hy_y'.symm)
    have hnot2 : ¬ (swap x y * π').SameCycle x' y' := by
      intro hcyc
      rcases hcyc.sameCycle_or_of_swap_mul with h | ⟨h1 | h1, h2 | h2⟩
      · exact hnot_x'y' h
      · exact hnot_xx' h1.symm
      · exact hnot_xx' h1.symm
      · exact hnot_yx' h1.symm
      · exact hnot_yy' h2.symm
    have horb2 : orbitCount (swap x' y' * (swap x y * π')) + 1 = orbitCount (swap x y * π') :=
      orbitCount_swap_mul_add_one_of_not_sameCycle hnot2
    omega
  have horb_eq : orbitCount (virtStatePerm D' p s') + 2 = orbitCount π' := by
    rw [virtStatePerm, virtSmoothingTurn_eq_swap_mul_smoothingTurn, mul_assoc, ← statePerm_def]
    cases hb : D'.smoothingChoice s' p
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true, mul_assoc]
      have h30 : (⟦D'.crossing p 3⟧ : D'.CrossingCircle s') = ⟦D'.crossing p 0⟧ := by
        have hs := CrossingCircle.mk_crossing_slotSmoothing (D := D') (s := s') p 0
        rwa [hb, show slotSmoothing false 0 = 3 by rw [slotSmoothing_false]; decide] at hs
      have hm32 : (⟦D'.crossing p 3⟧ : D'.CrossingCircle s') ≠ ⟦D'.crossing p 2⟧ := by
        intro hEq
        exact hm02 (h30.symm.trans hEq)
      have hσ3 : D'.smoothingTurn (D'.smoothingChoice s') (D'.crossing p 3) = D'.crossing p 0 := by
        rw [D'.crossing_apply, D'.smoothingTurn_crossing, hb]
        congr 1; rw [slotSmoothing_false]; decide
      have hσ2 : D'.smoothingTurn (D'.smoothingChoice s') (D'.crossing p 2) = D'.crossing p 1 := by
        rw [D'.crossing_apply, D'.smoothingTurn_crossing, hb]
        congr 1; rw [slotSmoothing_false]; decide
      have hres := hmerge_pair (u := 3) (v := 2) (by decide) hm32 hσ3 hσ2 (by decide)
      rwa [swap_comm (D'.crossing p 3) (D'.crossing p 2)] at hres
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_assoc]
      have h10 : (⟦D'.crossing p 1⟧ : D'.CrossingCircle s') = ⟦D'.crossing p 0⟧ := by
        have hs := CrossingCircle.mk_crossing_slotSmoothing (D := D') (s := s') p 0
        rwa [hb, show slotSmoothing true 0 = 1 by rw [slotSmoothing_true]; decide] at hs
      have hm12 : (⟦D'.crossing p 1⟧ : D'.CrossingCircle s') ≠ ⟦D'.crossing p 2⟧ := by
        intro hEq
        exact hm02 (h10.symm.trans hEq)
      have hσ1 : D'.smoothingTurn (D'.smoothingChoice s') (D'.crossing p 1) = D'.crossing p 0 := by
        rw [D'.crossing_apply, D'.smoothingTurn_crossing, hb]
        congr 1; rw [slotSmoothing_true]; decide
      have hσ2 : D'.smoothingTurn (D'.smoothingChoice s') (D'.crossing p 2) = D'.crossing p 3 := by
        rw [D'.crossing_apply, D'.smoothingTurn_crossing, hb]
        congr 1; rw [slotSmoothing_true]; decide
      exact hmerge_pair (u := 1) (v := 2) (by decide) hm12 hσ1 hσ2 (by decide)
  have hdiv : ∀ k : ℕ, Even k → 2 * (k / 2) = k := fun k hk ↦ by
    rcases hk with ⟨r, rfl⟩
    omega
  have h1 := hdiv _ (D'.even_orbitCount_statePerm s')
  have h2 := hdiv _ (even_orbitCount_virtStatePerm D' p s')
  dsimp only [π'] at horb_eq
  rw [stateLoopCount_virtualizeCrossing_eq D' p b s, virtLoopCount, stateLoopCount_def]
  change orbitCount (virtStatePerm D' p s') / 2 + D'.crossinglessComponentCount + 1 =
    orbitCount (D'.statePerm s') / 2 + D'.crossinglessComponentCount
  omega

theorem IsPlusAdequate.allALoopCount_virtualizeCrossing_add_one
    {D' : PDCode (n + 1)} (hD' : D'.IsPlusAdequate) (p : Fin (n + 1)) :
    (virtualizeCrossing D' p).allALoopCount + 1 = D'.allALoopCount := by
  have hins : p.insertNth true (fun _ : Fin n ↦ true) = fun _ ↦ true := by
    funext i
    refine Fin.succAboveCases p ?_ ?_ i <;> simp
  rw [allALoopCount_def, allALoopCount_def, ← hins]
  exact stateLoopCount_virtualizeCrossing_add_one_of_card_circlesAt_eq_two D' p true
    (fun _ ↦ true) (by rw [hins]; exact isPlusAdequate_iff.mp hD' p)

theorem IsMinusAdequate.allBLoopCount_virtualizeCrossing_add_one
    {D' : PDCode (n + 1)} (hD' : D'.IsMinusAdequate) (p : Fin (n + 1)) :
    (virtualizeCrossing D' p).allBLoopCount + 1 = D'.allBLoopCount := by
  have hins : p.insertNth false (fun _ : Fin n ↦ false) = fun _ ↦ false := by
    funext i
    refine Fin.succAboveCases p ?_ ?_ i <;> simp
  rw [allBLoopCount_def, allBLoopCount_def, ← hins]
  exact stateLoopCount_virtualizeCrossing_add_one_of_card_circlesAt_eq_two D' p false
    (fun _ ↦ false) (by rw [hins]; exact isMinusAdequate_iff.mp hD' p)

private theorem insertNth_const (p : Fin (n + 1)) (b : Bool) :
    p.insertNth b (fun _ : Fin n ↦ b) = fun _ ↦ b := by
  funext i
  refine Fin.succAboveCases p ?_ ?_ i <;> simp

/-- When both the all-`A` and all-`B` smoothings of `D'` place two distinct circles at `p`,
virtualizing `p` decreases the Turaev Euler characteristic by `1`. -/
theorem turaevEulerChar_virtualizeCrossing_add_one {D' : PDCode (n + 1)} (p : Fin (n + 1))
    (hA : #(D'.circlesAt (fun _ ↦ true) p) = 2)
    (hB : #(D'.circlesAt (fun _ ↦ false) p) = 2) :
    turaevEulerChar (virtualizeCrossing D' p) + 1 = turaevEulerChar D' := by
  have hloopA : (virtualizeCrossing D' p).allALoopCount + 1 = D'.allALoopCount := by
    rw [allALoopCount_def, allALoopCount_def, ← insertNth_const p true]
    exact stateLoopCount_virtualizeCrossing_add_one_of_card_circlesAt_eq_two D' p true
      (fun _ ↦ true) (by rw [insertNth_const]; exact hA)
  have hloopB : (virtualizeCrossing D' p).allBLoopCount + 1 = D'.allBLoopCount := by
    rw [allBLoopCount_def, allBLoopCount_def, ← insertNth_const p false]
    exact stateLoopCount_virtualizeCrossing_add_one_of_card_circlesAt_eq_two D' p false
      (fun _ ↦ false) (by rw [insertNth_const]; exact hB)
  rw [turaevEulerChar_eq, turaevEulerChar_eq]
  omega

/-- Virtualizing one crossing of an adequate PD-code decreases its Turaev Euler characteristic
by `1`. -/
theorem IsAdequate.turaevEulerChar_virtualizeCrossing_add_one {D' : PDCode (n + 1)}
    (hD' : D'.IsAdequate) (p : Fin (n + 1)) :
    turaevEulerChar (virtualizeCrossing D' p) + 1 = turaevEulerChar D' := by
  have h := isAdequate_iff.mp hD'
  exact Papers.arxiv_2101_05999.turaevEulerChar_virtualizeCrossing_add_one p
    (isPlusAdequate_iff.mp h.1 p) (isMinusAdequate_iff.mp h.2 p)

/-- The smoothed circles of `(virtualizeCrossing D' p)(s)` passing through the virtualized
crossing `p` (each corresponding to an arc attached to one of the four slots of `p`). -/
def virtualCrossingCircles (s : Fin n → Bool) :
    Finset ((virtualizeCrossing D' p).CrossingCircle s) :=
  Finset.univ.biUnion fun k : Fin 4 ↦
    match (virtSlotMatching D' p).val (.inr k) with
    | .inl y => {(⟦y⟧ : (virtualizeCrossing D' p).CrossingCircle s)}
    | .inr _ => ∅

private theorem mem_virtualCrossingCircles_virtSlotMatching_iff (s : Fin n → Bool)
    (C : (virtualizeCrossing D' p).CrossingCircle s) :
    C ∈ virtualCrossingCircles D' p s ↔
      ∃ (k : Fin 4) (y : Fin (4 * n)),
        (virtSlotMatching D' p).val (.inr k) = .inl y ∧ ⟦y⟧ = C := by
  simp only [virtualCrossingCircles, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    cases hm : (virtSlotMatching D' p).val (.inr k) with
    | inl y =>
        rw [hm] at hk
        exact ⟨k, y, hm, (Finset.mem_singleton.mp hk).symm⟩
    | inr _ =>
        rw [hm] at hk
        simp at hk
  · rintro ⟨k, y, hm, rfl⟩
    exact ⟨k, by rw [hm]; exact Finset.mem_singleton_self _⟩

/-- Membership criterion for `virtualCrossingCircles`: a smoothed circle `C` meets the
virtualized crossing `p` if and only if some slot `k` of `p` in `D'` is joined by an arc to
a slot `(p.succAbove i, l)` of another crossing whose half-edge lies on `C`. -/
theorem mem_virtualCrossingCircles_iff (s : Fin n → Bool)
    (C : (virtualizeCrossing D' p).CrossingCircle s) :
    C ∈ virtualCrossingCircles D' p s ↔
      ∃ (k : Fin 4) (i : Fin n) (l : Fin 4),
        D'.edgePair.val (D'.crossing p k) = D'.crossing (p.succAbove i) l ∧
          ⟦(virtualizeCrossing D' p).crossing i l⟧ = C := by
  rw [mem_virtualCrossingCircles_virtSlotMatching_iff]
  constructor
  · rintro ⟨k, y, hm, hC⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
    refine ⟨k, i, l, ?_, ?_⟩
    · rw [virtSlotMatching_val, permCongr_apply, symm_symm, Equiv.symm_apply_eq,
        virtSlotEquiv_inr, virtSlotEquiv_inl] at hm
      exact hm
    · simpa [crossing_virtualizeCrossing] using hC
  · rintro ⟨k, i, l, hep, hC⟩
    refine ⟨k, crossingSlotEquiv n (i, l), ?_, ?_⟩
    · rw [virtSlotMatching_val, permCongr_apply, symm_symm, Equiv.symm_apply_eq,
        virtSlotEquiv_inr, virtSlotEquiv_inl]
      exact hep
    · simpa [crossing_virtualizeCrossing] using hC

private theorem virtSlotEquiv_inl_edgePair_eq_of_isLeft {y y' : Fin (4 * n)}
    (h : (virtSlotMatching D' p).val (.inl y) = .inl y') :
    virtSlotEquiv D' p (.inl ((virtualizeCrossing D' p).edgePair.val y)) =
      D'.edgePair.val (virtSlotEquiv D' p (.inl y)) := by
  have h1 : (virtPinchedOnce D' p).val (.inl y) = .inl y' :=
    PerfectMatching.reconnect_val_of_val_eq h (by simp) (by simp) (by simp) (by simp)
  have h2 : (virtPinchedTwice D' p).val (.inl y) = .inl y' :=
    PerfectMatching.reconnect_val_of_val_eq h1 (by simp) (by simp) (by simp) (by simp)
  have h3 :
      (virtPinchedTwice D' p).val (.inl y) = .inl ((virtualizeCrossing D' p).edgePair.val y) := by
    rw [virtualizeCrossing_edgePair_val, PerfectMatching.inl_restrictInl_val]
  have hy' : (virtualizeCrossing D' p).edgePair.val y = y' := Sum.inl_injective (h3.symm.trans h2)
  rw [hy']
  have hM : (virtSlotEquiv D' p).symm (D'.edgePair.val (virtSlotEquiv D' p (.inl y))) =
      .inl y' := by
    simpa [virtSlotMatching_val, permCongr_apply] using h
  exact ((Equiv.symm_apply_eq (virtSlotEquiv D' p)).mp hM).symm

private theorem isLeft_virtSlotMatching_of_not_mem (s : Fin n → Bool) {y : Fin (4 * n)}
    (hy : (⟦y⟧ : (virtualizeCrossing D' p).CrossingCircle s) ∉ virtualCrossingCircles D' p s) :
    ∃ y' : Fin (4 * n), (virtSlotMatching D' p).val (.inl y) = .inl y' := by
  cases hm : (virtSlotMatching D' p).val (.inl y) with
  | inl y' => exact ⟨y', rfl⟩
  | inr k =>
      exfalso
      apply hy
      rw [mem_virtualCrossingCircles_virtSlotMatching_iff]
      refine ⟨k, y, ?_, rfl⟩
      rw [← hm, (virtSlotMatching D' p).apply_apply]

/-- At most two smoothed circles of `(virtualizeCrossing D' p)(s)` pass through the virtualized
crossing `p`. -/
theorem card_virtualCrossingCircles_le_two (s : Fin n → Bool) :
    #(virtualCrossingCircles D' p s) ≤ 2 := by
  set D := virtualizeCrossing D' p
  set M := virtSlotMatching D' p
  set S : Finset (Fin (4 * n)) := Finset.univ.filter fun y ↦ (M.val (.inl y)).isRight
  have hmem_S {y : Fin (4 * n)} :
      y ∈ S ↔ ∃ k : Fin 4, M.val (.inr k) = .inl y := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isRight_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← hk, M.apply_apply]⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← hk, M.apply_apply]⟩
  have hV_eq : virtualCrossingCircles D' p s = S.image (fun y ↦ (⟦y⟧ : D.CrossingCircle s)) := by
    ext C
    simp only [mem_virtualCrossingCircles_virtSlotMatching_iff, Finset.mem_image, hmem_S]
    exact ⟨fun ⟨k, y, hk, hy⟩ ↦ ⟨y, ⟨k, hk⟩, hy⟩, fun ⟨y, ⟨k, hk⟩, hy⟩ ↦ ⟨k, y, hk, hy⟩⟩
  have hS_le : #S ≤ 4 := by
    have hinj : ∀ y₁ ∈ S, ∀ y₂ ∈ S,
        M.val (.inl y₁) = M.val (.inl y₂) → y₁ = y₂ :=
      fun _ _ _ _ h ↦ Sum.inl_injective (M.val.injective h)
    have hcard := Finset.card_le_card_of_injOn (fun y ↦ M.val (.inl y))
      (fun y hy ↦ by
        obtain ⟨k, hk⟩ := hmem_S.mp hy
        have hmk : M.val (.inl y) = .inr k := by rw [← hk, M.apply_apply]
        change M.val (.inl y) ∈ _
        rw [hmk]
        exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ k))
      hinj
    have h4 : #(Finset.univ.image (Sum.inr : Fin 4 → Fin (4 * n) ⊕ Fin 4)) = 4 := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    omega
  have hep_S {y : Fin (4 * n)} (hy : y ∈ S) : D.edgePair.val y ∈ S := by
    by_contra hnot
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isRight_iff,
      not_exists] at hnot
    cases hm : M.val (.inl (D.edgePair.val y)) with
    | inr k => exact hnot k hm
    | inl w =>
        have h1 : (virtPinchedOnce D' p).val (.inl (D.edgePair.val y)) = .inl w :=
          PerfectMatching.reconnect_val_of_val_eq hm (by simp) (by simp) (by simp) (by simp)
        have h2 : (virtPinchedTwice D' p).val (.inl (D.edgePair.val y)) = .inl w :=
          PerfectMatching.reconnect_val_of_val_eq h1 (by simp) (by simp) (by simp) (by simp)
        have hy_ep : (virtPinchedTwice D' p).val (.inl y) = .inl (D.edgePair.val y) := by
          rw [virtualizeCrossing_edgePair_val, PerfectMatching.inl_restrictInl_val]
        have hwy : w = y := Sum.inl_injective (by
          rw [← h2, ← hy_ep, (virtPinchedTwice D' p).apply_apply])
        rw [hwy] at hm
        have hM_y : M.val (.inl y) = .inl (D.edgePair.val y) := by
          rw [← hm, M.apply_apply]
        obtain ⟨k, hk⟩ := hmem_S.mp hy
        have hk' : M.val (.inl y) = .inr k := by rw [← hk, M.apply_apply]
        rw [hk'] at hM_y
        simp at hM_y
  have hdouble : 2 * #(virtualCrossingCircles D' p s) ≤ #S := by
    classical
    rw [hV_eq]
    have hfib : ∀ C ∈ S.image (fun y ↦ (⟦y⟧ : D.CrossingCircle s)),
        2 ≤ #(S.filter fun z ↦ (⟦z⟧ : D.CrossingCircle s) = C) := by
      intro C hC
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hC
      have hpair : ({y, D.edgePair.val y} : Finset (Fin (4 * n))) ⊆
          S.filter fun z ↦ (⟦z⟧ : D.CrossingCircle s) = ⟦y⟧ := by
        intro z hz
        rw [Finset.mem_filter]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ⟨hyS, rfl⟩
        · rw [Finset.mem_singleton.mp hz']
          exact ⟨hep_S hyS, CrossingCircle.mk_edgePair (D := D) (s := s) y⟩
      have hcard2 : #({y, D.edgePair.val y} : Finset (Fin (4 * n))) = 2 :=
        Finset.card_pair (D.edgePair.apply_ne y).symm
      have hle := Finset.card_le_card hpair
      omega
    have hsum_le : ∑ C ∈ S.image (fun y ↦ (⟦y⟧ : D.CrossingCircle s)), 2 ≤
        ∑ C ∈ S.image (fun y ↦ (⟦y⟧ : D.CrossingCircle s)),
          #(S.filter fun z ↦ (⟦z⟧ : D.CrossingCircle s) = C) :=
      Finset.sum_le_sum hfib
    rw [Finset.sum_const, smul_eq_mul, mul_comm,
      ← Finset.card_eq_sum_card_fiberwise (fun _ h ↦ Finset.mem_image_of_mem _ h)] at hsum_le
    exact hsum_le
  omega

private theorem virtSlotEquiv_inl_smoothingTurn_eq (b : Bool) (s : Fin n → Bool)
    (y : Fin (4 * n)) :
    virtSlotEquiv D' p
        (.inl ((virtualizeCrossing D' p).smoothingTurn
          ((virtualizeCrossing D' p).smoothingChoice s) y)) =
      D'.smoothingTurn (D'.smoothingChoice (p.insertNth (α := fun _ ↦ Bool) b s))
        (virtSlotEquiv D' p (.inl y)) := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  have hperm := congrFun (congrArg DFunLike.coe
    (permCongr_virtSmoothingTurn D' p b s)) (.inl (crossingSlotEquiv n (i, k)))
  rw [permCongr_apply, symm_symm, Equiv.symm_apply_eq, Perm.sumCongr_apply, Sum.map_inl] at hperm
  rw [← hperm, virtSlotEquiv_inl, virtSmoothingTurn_crossing_ne D' p _ (Fin.succAbove_ne p i),
    D'.crossing_apply, D'.crossing_apply, D'.smoothingTurn_crossing, ← D'.crossing_apply]

private theorem virtSlotEquiv_inl_statePerm_zpow_eq (b : Bool) (s : Fin n → Bool)
    {y₀ : Fin (4 * n)}
    (hy₀ : (⟦y₀⟧ : (virtualizeCrossing D' p).CrossingCircle s) ∉
      virtualCrossingCircles D' p s)
    (m : ℤ) :
    (⟦((virtualizeCrossing D' p).statePerm s ^ m) y₀⟧ :
        (virtualizeCrossing D' p).CrossingCircle s) = ⟦y₀⟧ ∧
      virtSlotEquiv D' p (.inl (((virtualizeCrossing D' p).statePerm s ^ m) y₀)) =
        (D'.statePerm (p.insertNth (α := fun _ ↦ Bool) b s) ^ m)
          (virtSlotEquiv D' p (.inl y₀)) := by
  set D := virtualizeCrossing D' p
  set s' : Fin (n + 1) → Bool := p.insertNth (α := fun _ ↦ Bool) b s
  have hstep (y : Fin (4 * n)) (hy : (⟦y⟧ : D.CrossingCircle s) = ⟦y₀⟧) :
      virtSlotEquiv D' p (.inl (D.statePerm s y)) =
        D'.statePerm s' (virtSlotEquiv D' p (.inl y)) := by
    obtain ⟨y', hy'⟩ := isLeft_virtSlotMatching_of_not_mem D' p s (hy ▸ hy₀)
    rw [statePerm_apply, virtSlotEquiv_inl_smoothingTurn_eq,
      virtSlotEquiv_inl_edgePair_eq_of_isLeft D' p hy', ← statePerm_apply]
  have hinv_step (y : Fin (4 * n)) (hy : (⟦y⟧ : D.CrossingCircle s) = ⟦y₀⟧) :
      virtSlotEquiv D' p (.inl ((D.statePerm s)⁻¹ y)) =
        (D'.statePerm s')⁻¹ (virtSlotEquiv D' p (.inl y)) := by
    have hσσ : D.smoothingTurn (D.smoothingChoice s) *
        D.smoothingTurn (D.smoothingChoice s) = 1 :=
      Equiv.ext (D.smoothingTurn_apply_apply _)
    have hαα : D.edgePair.val * D.edgePair.val = 1 := Equiv.ext D.edgePair.apply_apply
    have hσσ' : D'.smoothingTurn (D'.smoothingChoice s') *
        D'.smoothingTurn (D'.smoothingChoice s') = 1 :=
      Equiv.ext (D'.smoothingTurn_apply_apply _)
    have hαα' : D'.edgePair.val * D'.edgePair.val = 1 := Equiv.ext D'.edgePair.apply_apply
    have hinvD : (D.statePerm s)⁻¹ =
        D.edgePair.val * D.smoothingTurn (D.smoothingChoice s) := by
      rw [statePerm_def, mul_inv_rev, inv_eq_of_mul_eq_one_right hσσ,
        inv_eq_of_mul_eq_one_right hαα]
    have hinvD' : (D'.statePerm s')⁻¹ =
        D'.edgePair.val * D'.smoothingTurn (D'.smoothingChoice s') := by
      rw [statePerm_def, mul_inv_rev, inv_eq_of_mul_eq_one_right hσσ',
        inv_eq_of_mul_eq_one_right hαα']
    rw [hinvD, hinvD', Perm.mul_apply, Perm.mul_apply]
    have hσ_circ : (⟦D.smoothingTurn (D.smoothingChoice s) y⟧ : D.CrossingCircle s) = ⟦y₀⟧ :=
      (CrossingCircle.mk_smoothingTurn (D := D) (s := s) y).trans hy
    obtain ⟨y', hy'⟩ := isLeft_virtSlotMatching_of_not_mem D' p s (hσ_circ ▸ hy₀)
    rw [virtSlotEquiv_inl_edgePair_eq_of_isLeft D' p hy',
      virtSlotEquiv_inl_smoothingTurn_eq]
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Perm.mul_apply,
        Perm.mul_apply]
      have hc : (⟦D.statePerm s ((D.statePerm s ^ (k : ℤ)) y₀)⟧ : D.CrossingCircle s) = ⟦y₀⟧ :=
        (CrossingCircle.mk_statePerm (D := D) (s := s) _).trans ih.1
      exact ⟨hc, (hstep _ ih.1).trans (congrArg (D'.statePerm s') ih.2)⟩
  | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_add, zpow_neg_one,
        zpow_neg_one, Perm.mul_apply, Perm.mul_apply]
      have hcinv : (⟦(D.statePerm s)⁻¹ ((D.statePerm s ^ (-(k : ℤ))) y₀)⟧ :
          D.CrossingCircle s) = ⟦y₀⟧ := by
        have h := CrossingCircle.mk_statePerm (D := D) (s := s)
          ((D.statePerm s)⁻¹ ((D.statePerm s ^ (-(k : ℤ))) y₀))
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h
        exact h.symm.trans ih.1
      exact ⟨hcinv, (hinv_step _ ih.1).trans
        (congrArg (fun x ↦ (D'.statePerm s')⁻¹ x) ih.2)⟩

private theorem sameCycle_virtSlotEquiv_inl_iff (b : Bool) (s : Fin n → Bool)
    {y₁ : Fin (4 * n)} (y₂ : Fin (4 * n))
    (hy₁ : (⟦y₁⟧ : (virtualizeCrossing D' p).CrossingCircle s) ∉
      virtualCrossingCircles D' p s) :
    (D'.statePerm (p.insertNth (α := fun _ ↦ Bool) b s)).SameCycle
        (virtSlotEquiv D' p (.inl y₁)) (virtSlotEquiv D' p (.inl y₂)) ↔
      ((virtualizeCrossing D' p).statePerm s).SameCycle y₁ y₂ := by
  have hinj : Function.Injective (fun y : Fin (4 * n) ↦ virtSlotEquiv D' p (.inl y)) :=
    (virtSlotEquiv D' p).injective.comp Sum.inl_injective
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, hinj ?_⟩
    dsimp only
    rw [(virtSlotEquiv_inl_statePerm_zpow_eq D' p b s hy₁ m).2]
    exact hm
  · rintro ⟨m, rfl⟩
    exact ⟨m, (virtSlotEquiv_inl_statePerm_zpow_eq D' p b s hy₁ m).2.symm⟩

private theorem mk_virtSlotEquiv_inl_eq_iff (b : Bool) (s : Fin n → Bool)
    {y₁ : Fin (4 * n)} (y₂ : Fin (4 * n))
    (hy₁ : (⟦y₁⟧ : (virtualizeCrossing D' p).CrossingCircle s) ∉
      virtualCrossingCircles D' p s) :
    (⟦virtSlotEquiv D' p (.inl y₁)⟧ :
        D'.CrossingCircle (p.insertNth (α := fun _ ↦ Bool) b s)) =
        ⟦virtSlotEquiv D' p (.inl y₂)⟧ ↔
      (⟦y₁⟧ : (virtualizeCrossing D' p).CrossingCircle s) = ⟦y₂⟧ := by
  set D := virtualizeCrossing D' p
  obtain ⟨y₁', hy₁'⟩ := isLeft_virtSlotMatching_of_not_mem D' p s hy₁
  have hep_y₁ : (⟦D.edgePair.val y₁⟧ : D.CrossingCircle s) ∉
      virtualCrossingCircles D' p s := by
    rw [← CrossingCircle.mk_edgePair (D := D) (s := s) y₁] at hy₁
    exact hy₁
  rw [CrossingCircle.mk_eq_mk_iff, CrossingCircle.mk_eq_mk_iff]
  constructor
  · rintro (hcyc | hcyc)
    · exact Or.inl ((sameCycle_virtSlotEquiv_inl_iff D' p b s y₂ hy₁).mp hcyc)
    · rw [← virtSlotEquiv_inl_edgePair_eq_of_isLeft D' p hy₁'] at hcyc
      exact Or.inr ((sameCycle_virtSlotEquiv_inl_iff D' p b s y₂ hep_y₁).mp hcyc)
  · rintro (hcyc | hcyc)
    · exact Or.inl ((sameCycle_virtSlotEquiv_inl_iff D' p b s y₂ hy₁).mpr hcyc)
    · rw [← virtSlotEquiv_inl_edgePair_eq_of_isLeft D' p hy₁']
      exact Or.inr ((sameCycle_virtSlotEquiv_inl_iff D' p b s y₂ hep_y₁).mpr hcyc)

/-- **Locality criterion for admissible connecting arcs under virtualization**: if a connecting
arc at `c` of `(virtualizeCrossing D' p)(s)` meets a smoothed circle not passing through the
virtualized crossing `p`, and the corresponding arc at `p.succAbove c` is admissible in
`D'(p.insertNth b s)`, then the connecting arc at `c` is admissible in
`(virtualizeCrossing D' p)(s)`. -/
theorem isAdmissibleArc_virtualizeCrossing_of_not_mem_virtualCrossingCircles
    (b : Bool) (s : Fin n → Bool) (c : Fin n)
    (hnot : ∃ C ∈ (virtualizeCrossing D' p).circlesAt s c,
      C ∉ virtualCrossingCircles D' p s)
    (hadm' : IsAdmissibleArc D' (p.insertNth (α := fun _ ↦ Bool) b s) (p.succAbove c)) :
    IsAdmissibleArc (virtualizeCrossing D' p) s c := by
  set D := virtualizeCrossing D' p
  set s' : Fin (n + 1) → Bool := p.insertNth (α := fun _ ↦ Bool) b s
  have hc_pos : 0 < #(D.circlesAt s c) := (D.circlesAt_nonempty s c).card_pos
  have hc_le : #(D.circlesAt s c) ≤ 2 := D.card_circlesAt_le_two s c
  by_cases hc2 : #(D.circlesAt s c) = 2
  · exact IsAdmissibleArc.of_card_circlesAt_eq_two hc2
  · have hc1 : #(D.circlesAt s c) = 1 := by omega
    obtain ⟨C, hCm, hCnot⟩ := hnot
    have hk_eq (k : Fin 4) : (⟦D.crossing c k⟧ : D.CrossingCircle s) = C := by
      obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp hc1
      have h0 : C ∈ ({C₀} : Finset (D.CrossingCircle s)) := hC₀ ▸ hCm
      have hk : (⟦D.crossing c k⟧ : D.CrossingCircle s) ∈
          ({C₀} : Finset (D.CrossingCircle s)) := hC₀ ▸ D.mk_crossing_mem_circlesAt s c k
      rw [Finset.mem_singleton] at h0 hk
      exact hk.trans h0.symm
    have hphi (k : Fin 4) :
        virtSlotEquiv D' p (.inl (D.crossing c k)) = D'.crossing (p.succAbove c) k := by
      rw [crossing_virtualizeCrossing, virtSlotEquiv_inl]
    have hy0_not : (⟦D.crossing c 0⟧ : D.CrossingCircle s) ∉ virtualCrossingCircles D' p s :=
      (hk_eq 0).symm ▸ hCnot
    have hc1' : #(D'.circlesAt s' (p.succAbove c)) = 1 := by
      rw [D'.card_circlesAt_eq_one_iff, ← hphi 0, ← hphi 2,
        mk_virtSlotEquiv_inl_eq_iff D' p b s _ hy0_not]
      exact (hk_eq 0).trans (hk_eq 2).symm
    have hadm_slot : admissibleSlot D' s' (p.succAbove c) = admissibleSlot D s c := by
      have hs_eq : s' (p.succAbove c) = s c := by simp [s']
      have ho_eq : D'.overPair (p.succAbove c) = D.overPair c := rfl
      have hch : D'.smoothingChoice s' (p.succAbove c) = D.smoothingChoice s c := by
        cases hs : s c <;> simp [hs_eq, ho_eq, hs]
      simp [admissibleSlot_def, hch]
    rcases isAdmissibleArc_iff.mp hadm' with hc2' | ⟨_, hnot_cyc'⟩
    · omega
    · refine isAdmissibleArc_iff.mpr (.inr ⟨hc1, ?_⟩)
      have hyu_not : (⟦D.crossing c (admissibleSlot D s c)⟧ : D.CrossingCircle s) ∉
          virtualCrossingCircles D' p s :=
        (hk_eq (admissibleSlot D s c)).symm ▸ hCnot
      rw [← sameCycle_virtSlotEquiv_inl_iff D' p b s _ hyu_not, hphi, hphi, ← hadm_slot]
      exact hnot_cyc'

end MergeAndLocality

end Papers.arxiv_2101_05999

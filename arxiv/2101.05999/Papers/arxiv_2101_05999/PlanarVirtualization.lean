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

public import Papers.arxiv_2101_05999.Virtualization

import Mathlib.Tactic.FinCases
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# Automatic Admissibility for Virtualizations of Planar Adequate Diagrams

This module proves that virtualizing a real crossing `p` of a planar diagram `D'` satisfies
`virtLoopCount D' p s' ≤ D'.stateLoopCount s'` for every state `s'`, by resolving all crossings
other than `p` down to the 1-crossing planar base case (`4-1_spanAdequate.tex`, Corollary
`\ref{CorClassicalVAdequate}`). Consequently, if `D'` is planar and plus- and minus-adequate (or
satisfies the two-circle condition at `p` and `p.succAbove c`), every connecting arc of
`(virtualizeCrossing D' p)(s_A)` and `(virtualizeCrossing D' p)(s_B)` is admissible.
-/

public section

namespace Papers.arxiv_2101_05999

open Equiv Equiv.Perm Finset TauCeti TauCeti.PDCode

section PlanarBaseCase

private theorem exists_crossing_of_halfEdge_one {D' : PDCode 1} (h : Fin (4 * 1)) :
    ∃ k : Fin 4, D'.crossing 0 k = h := by
  obtain ⟨z, rfl⟩ := D'.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv 1).surjective z
  rw [Fin.fin_one_eq_zero i, ← D'.crossing_apply]
  exact ⟨k, rfl⟩

private theorem edgePair_zero_ne_two_of_isPlanar_one {D' : PDCode 1} (hD' : D'.IsPlanar) :
    D'.edgePair.val (D'.crossing 0 0) ≠ D'.crossing 0 2 := by
  intro h02
  have h20 : D'.edgePair.val (D'.crossing 0 2) = D'.crossing 0 0 :=
    D'.edgePair.apply_eq_of_apply_eq h02
  have h13 : D'.edgePair.val (D'.crossing 0 1) = D'.crossing 0 3 := by
    obtain ⟨m, hm⟩ := exists_crossing_of_halfEdge_one (D' := D') (D'.edgePair.val (D'.crossing 0 1))
    fin_cases m
    · exfalso
      have hEq := hm.symm.trans h20.symm
      exact absurd (D'.crossing_eq_crossing_iff.mp (D'.edgePair.val.injective hEq)).2 (by decide)
    · exact absurd hm.symm (D'.edgePair.apply_ne _)
    · exfalso
      have hEq := hm.symm.trans h02.symm
      exact absurd (D'.crossing_eq_crossing_iff.mp (D'.edgePair.val.injective hEq)).2 (by decide)
    · exact hm.symm
  have h31 : D'.edgePair.val (D'.crossing 0 3) = D'.crossing 0 1 :=
    D'.edgePair.apply_eq_of_apply_eq h13
  have hrot (k : Fin 4) : D'.crossingRotation (D'.crossing 0 k) = D'.crossing 0 (k + 1) := by
    rw [D'.crossing_apply, D'.crossingRotation_crossing]
  have hf (k : Fin 4) :
      D'.facePerm (D'.crossing 0 k) = D'.edgePair.val (D'.crossing 0 (k + 1)) := by
    rw [D'.facePerm_def, Perm.mul_apply, hrot k]
  have hcyc : ∀ k : Fin 4,
      (⟦D'.crossing 0 k⟧ : Quotient (SameCycle.setoid D'.facePerm)) = ⟦D'.crossing 0 0⟧ := by
    have h03 : D'.facePerm (D'.crossing 0 0) = D'.crossing 0 3 := by
      rw [hf 0]; simpa using h13
    have h32 : D'.facePerm (D'.crossing 0 3) = D'.crossing 0 2 := by
      rw [hf 3]; simpa using h02
    have h21 : D'.facePerm (D'.crossing 0 2) = D'.crossing 0 1 := by
      rw [hf 2]; simpa using h31
    have hc3 : (⟦D'.crossing 0 3⟧ : Quotient (SameCycle.setoid D'.facePerm)) =
        ⟦D'.crossing 0 0⟧ :=
      (congrArg _ h03.symm).trans (Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _)))
    have hc2 : (⟦D'.crossing 0 2⟧ : Quotient (SameCycle.setoid D'.facePerm)) =
        ⟦D'.crossing 0 3⟧ :=
      (congrArg _ h32.symm).trans (Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _)))
    have hc1 : (⟦D'.crossing 0 1⟧ : Quotient (SameCycle.setoid D'.facePerm)) =
        ⟦D'.crossing 0 2⟧ :=
      (congrArg _ h21.symm).trans (Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _)))
    intro k
    fin_cases k
    · rfl
    · exact hc1.trans (hc2.trans hc3)
    · exact hc2.trans hc3
    · exact hc3
  have hsub : Subsingleton (Quotient (SameCycle.setoid D'.facePerm)) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using Quotient.ind with | _ x
    induction b using Quotient.ind with | _ y
    obtain ⟨k, rfl⟩ := exists_crossing_of_halfEdge_one (D' := D') x
    obtain ⟨l, rfl⟩ := exists_crossing_of_halfEdge_one (D' := D') y
    exact (hcyc k).trans (hcyc l).symm
  have hfc_le : D'.faceCount ≤ 1 := by
    rw [D'.faceCount_def, orbitCount_def]
    have hle := Finite.card_le_of_injective'
      (f := fun _ : Quotient (SameCycle.setoid D'.facePerm) ↦ ())
      (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun h ↦ by simp at h)
    simp at hle ⊢
  have hfc_eq := (D'.isPlanar_iff_faceCount_eq).mp hD'
  have hnonempty : Nonempty D'.toPermutationTriple.MonodromyOrbit := ⟨Quotient.mk'' 0⟩
  have hpos : 0 < Nat.card D'.toPermutationTriple.MonodromyOrbit := Nat.card_pos
  omega

private theorem orbitCount_le_two_of_two_reps {α : Type*} (π : Perm α) (a b : α)
    (h : ∀ x : α,
      (⟦x⟧ : Quotient (SameCycle.setoid π)) = ⟦a⟧ ∨
        (⟦x⟧ : Quotient (SameCycle.setoid π)) = ⟦b⟧) :
    orbitCount π ≤ 2 := by
  let f : Bool → Quotient (SameCycle.setoid π) := fun t ↦ if t then ⟦a⟧ else ⟦b⟧
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Quotient.ind with | _ x
    rcases h x with hx | hx
    · exact ⟨true, hx.symm⟩
    · exact ⟨false, hx.symm⟩
  have hle := Finite.card_le_of_surjective' hsurj (fun h0 ↦ by simp at h0)
  rw [orbitCount_def]
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

private theorem virtLoopCount_le_stateLoopCount_of_isPlanar_one {D' : PDCode 1}
    (hD' : D'.IsPlanar) (p : Fin 1) (s' : Fin 1 → Bool) :
    virtLoopCount D' p s' ≤ D'.stateLoopCount s' := by
  rw [Fin.fin_one_eq_zero p]
  have h02 := edgePair_zero_ne_two_of_isPlanar_one hD'
  set x : Fin 4 → Fin 4 := D'.crossing 0
  have hturn (k : Fin 4) : virtSmoothingTurn D' 0 s' (x k) = x (k + 2) := by
    change virtSmoothingTurn D' 0 s' (D'.crossing 0 k) = D'.crossing 0 (k + 2)
    rw [virtSmoothingTurn_crossing_self, oppositeCrossingSlot_apply]
  have step_mk (a b : Fin 4) (h : virtStatePerm D' 0 s' a = b) :
      (⟦b⟧ : Quotient (SameCycle.setoid (virtStatePerm D' 0 s'))) = ⟦a⟧ :=
    (congrArg (Quotient.mk (SameCycle.setoid (virtStatePerm D' 0 s'))) h.symm).trans
      (Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _)))
  have horb_virt : orbitCount (virtStatePerm D' 0 s') ≤ 2 := by
    obtain ⟨m, hm⟩ := exists_crossing_of_halfEdge_one (D' := D') (D'.edgePair.val (x 0))
    have hm' : D'.edgePair.val (x 0) = x m := hm.symm
    fin_cases m
    · exact absurd hm' (D'.edgePair.apply_ne _)
    · have h10 : D'.edgePair.val (x 1) = x 0 := D'.edgePair.apply_eq_of_apply_eq hm'
      refine orbitCount_le_two_of_two_reps (virtStatePerm D' 0 s') (x 0) (x 1) fun z ↦ ?_
      obtain ⟨l, rfl⟩ := exists_crossing_of_halfEdge_one (D' := D') z
      fin_cases l
      · exact .inl rfl
      · exact .inr rfl
      · refine .inr (step_mk (x 1) (x 2) ?_)
        rw [virtStatePerm_def, Perm.mul_apply, h10, hturn 0]
        rfl
      · refine .inl (step_mk (x 0) (x 3) ?_)
        rw [virtStatePerm_def, Perm.mul_apply, hm', hturn _]
        rfl
    · exact absurd hm' h02
    · have h30 : D'.edgePair.val (x 3) = x 0 := D'.edgePair.apply_eq_of_apply_eq hm'
      have h12 : D'.edgePair.val (x 1) = x 2 := by
        obtain ⟨k1, hk1⟩ := exists_crossing_of_halfEdge_one (D' := D') (D'.edgePair.val (x 1))
        have hk1' : D'.edgePair.val (x 1) = x k1 := hk1.symm
        fin_cases k1
        · exfalso
          exact absurd (D'.crossing_eq_crossing_iff.mp
            (D'.edgePair.val.injective (hk1'.trans h30.symm))).2 (by decide)
        · exact absurd hk1' (D'.edgePair.apply_ne _)
        · exact hk1'
        · exfalso
          exact absurd (D'.crossing_eq_crossing_iff.mp
            (D'.edgePair.val.injective (hk1'.trans hm'.symm))).2 (by decide)
      refine orbitCount_le_two_of_two_reps (virtStatePerm D' 0 s') (x 0) (x 2) fun z ↦ ?_
      obtain ⟨l, rfl⟩ := exists_crossing_of_halfEdge_one (D' := D') z
      fin_cases l
      · exact .inl rfl
      · refine .inl (step_mk (x 0) (x 1) ?_)
        rw [virtStatePerm_def, Perm.mul_apply, hm', hturn _]
        rfl
      · exact .inr rfl
      · refine .inr (step_mk (x 2) (x 3) ?_)
        have h21 : D'.edgePair.val (x 2) = x 1 := D'.edgePair.apply_eq_of_apply_eq h12
        rw [virtStatePerm_def, Perm.mul_apply, h21, hturn 1]
        rfl
  have hnonempty : Nonempty (Quotient (SameCycle.setoid (D'.statePerm s'))) := ⟨⟦0⟧⟩
  have horb_pos : 0 < orbitCount (D'.statePerm s') := by
    rw [orbitCount_def]
    exact Nat.card_pos
  have heven := D'.even_orbitCount_statePerm s'
  have hdiv : ∀ k : ℕ, Even k → 2 * (k / 2) = k := fun k hk ↦ by
    rcases hk with ⟨r, rfl⟩
    omega
  have hst := hdiv _ heven
  rw [virtLoopCount_def, stateLoopCount_def]
  omega

end PlanarBaseCase

section VirtResolveInvariance

private def resSlotEquiv {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) :
    Fin (4 * n) ⊕ Fin 4 ≃ Fin (4 * (n + 1)) :=
  ((Equiv.sumCongr (crossingSlotEquiv n).symm (Equiv.punitProd (Fin 4)).symm).trans
    ((Equiv.sumProdDistrib (Fin n) PUnit.{1} (Fin 4)).symm.trans
      (Equiv.prodCongr ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv' q).symm)
        (Equiv.refl _)))).trans
    ((crossingSlotEquiv (n + 1)).trans D.halfEdge)

private theorem resSlotEquiv_inl {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1))
    (i : Fin n) (k : Fin 4) :
    resSlotEquiv D q (.inl (crossingSlotEquiv n (i, k))) = D.crossing (q.succAbove i) k := by
  simp [resSlotEquiv]

private theorem resSlotEquiv_inr {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) (k : Fin 4) :
    resSlotEquiv D q (.inr k) = D.crossing q k := by
  simp [resSlotEquiv]

private def resSlotMatching {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) :
    PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  PerfectMatching.congr (resSlotEquiv D q).symm D.edgePair

private theorem resSlotMatching_val {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) :
    (resSlotMatching D q).val = (resSlotEquiv D q).symm.permCongr D.edgePair.val :=
  PerfectMatching.congr_val _ _

private theorem resSlotMatching_val_inl_eq_iff {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1))
    (i : Fin n) (k : Fin 4) {y : Fin (4 * n) ⊕ Fin 4} :
    (resSlotMatching D q).val (.inl (crossingSlotEquiv n (i, k))) = y ↔
      D.edgePair.val (D.crossing (q.succAbove i) k) = resSlotEquiv D q y := by
  rw [resSlotMatching_val, permCongr_apply, symm_symm, resSlotEquiv_inl, Equiv.symm_apply_eq]

private theorem resSlotMatching_val_inr_eq_iff {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1))
    (k : Fin 4) {y : Fin (4 * n) ⊕ Fin 4} :
    (resSlotMatching D q).val (.inr k) = y ↔
      D.edgePair.val (D.crossing q k) = resSlotEquiv D q y := by
  rw [resSlotMatching_val, permCongr_apply, symm_symm, resSlotEquiv_inr, Equiv.symm_apply_eq]

private def resLocalSmoothing {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) (t : Bool) :
    Perm (Fin 4) :=
  slotSmoothing (bif t then D.overPair q else !D.overPair q)

private theorem resLocalSmoothing_apply_apply {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1))
    (t : Bool) (k : Fin 4) :
    resLocalSmoothing D q t (resLocalSmoothing D q t k) = k :=
  slotSmoothing_apply_apply _ k

private theorem resLocalSmoothing_mul_self {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1))
    (t : Bool) :
    resLocalSmoothing D q t * resLocalSmoothing D q t = 1 := by
  ext k : 1
  rw [Perm.mul_apply, Perm.one_apply, resLocalSmoothing_apply_apply]

private theorem resLocalSmoothing_facts {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) (t : Bool) :
    resLocalSmoothing D q t 0 ≠ 0 ∧ resLocalSmoothing D q t 2 ≠ 2 ∧
      resLocalSmoothing D q t 0 ≠ 2 ∧ resLocalSmoothing D q t 2 ≠ 0 ∧
      resLocalSmoothing D q t 0 ≠ resLocalSmoothing D q t 2 ∧
      ∀ m, m = 0 ∨ m = resLocalSmoothing D q t 0 ∨ m = 2 ∨ m = resLocalSmoothing D q t 2 := by
  rw [resLocalSmoothing]
  generalize (bif t then D.overPair q else !D.overPair q) = b
  refine ⟨slotSmoothing_ne b 0, slotSmoothing_ne b 2, ?_⟩
  cases b <;>
    simp only [slotSmoothing_true, slotSmoothing_false, Perm.mul_apply, swap_apply_def] <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

private theorem ne_of_resLocalSmoothing {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) {t : Bool}
    {a b : Fin 4} (ha : a = 0 ∨ a = resLocalSmoothing D q t 0)
    (hb : b = 2 ∨ b = resLocalSmoothing D q t 2) :
    b ≠ a := by
  revert a b
  rw [resLocalSmoothing]
  generalize (bif t then D.overPair q else !D.overPair q) = c
  cases c <;>
    simp only [slotSmoothing_true, slotSmoothing_false, Perm.mul_apply, swap_apply_def] <;> decide

private theorem resLocalSmoothing_pair {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) {t : Bool}
    {m m' : Fin 4} (h : m' ≠ m) (h' : m' ≠ resLocalSmoothing D q t m) :
    (m = 0 ∨ m = resLocalSmoothing D q t 0) ∧ (m' = 2 ∨ m' = resLocalSmoothing D q t 2) ∨
      (m = 2 ∨ m = resLocalSmoothing D q t 2) ∧ (m' = 0 ∨ m' = resLocalSmoothing D q t 0) := by
  revert m m'
  rw [resLocalSmoothing]
  generalize (bif t then D.overPair q else !D.overPair q) = c
  cases c <;>
    simp only [slotSmoothing_true, slotSmoothing_false, Perm.mul_apply, swap_apply_def] <;> decide

private def resPinchedOnce {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) (t : Bool) :
    PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  (resSlotMatching D q).reconnect (.inr 0) (.inr (resLocalSmoothing D q t 0))

private def resPinchedTwice {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) (t : Bool) :
    PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  (resPinchedOnce D q t).reconnect (.inr 2) (.inr (resLocalSmoothing D q t 2))

private theorem resPinchedTwice_inr {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) (t : Bool)
    (k : Fin 4) :
    (resPinchedTwice D q t).val (.inr k) = .inr (resLocalSmoothing D q t k) := by
  obtain ⟨h0, h2, h02, h20, h22, hm⟩ := resLocalSmoothing_facts D q t
  have hSS := resLocalSmoothing_apply_apply D q t
  set S := resLocalSmoothing D q t
  set M₁ := resPinchedOnce D q t
  have h₀ : M₁.val (.inr 0) = .inr (S 0) :=
    PerfectMatching.reconnect_val_self (by simpa using h0)
  have h₀' : M₁.val (.inr (S 0)) = .inr 0 :=
    PerfectMatching.reconnect_val_right (by simpa using h0)
  have h2' : (Sum.inr (S 2) : Fin (4 * n) ⊕ Fin 4) ≠ .inr 2 := by simpa using h2
  rcases hm k with rfl | rfl | rfl | rfl
  · exact PerfectMatching.reconnect_val_of_val_eq h₀ (by simp) (by simpa using h20.symm)
      (by simpa using h02) (fun h ↦ h22 (Sum.inr_injective h))
  · rw [hSS]
    exact PerfectMatching.reconnect_val_of_val_eq h₀' (by simpa using h02)
      (fun h ↦ h22 (Sum.inr_injective h)) (by simp) (by simpa using h20.symm)
  · exact PerfectMatching.reconnect_val_self h2'
  · rw [hSS]
    exact PerfectMatching.reconnect_val_right h2'

private theorem resPinchedOnce_val_of_val_eq_inr {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1))
    {t : Bool} {x : Fin (4 * n) ⊕ Fin 4} {m : Fin 4}
    (hx : (resSlotMatching D q).val x = .inr m)
    (hm : m = 0 ∨ m = resLocalSmoothing D q t 0) :
    (resPinchedOnce D q t).val x =
      (resSlotMatching D q).val (.inr (resLocalSmoothing D q t m)) := by
  have h0 : (Sum.inr (resLocalSmoothing D q t 0) : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := by
    simpa using (resLocalSmoothing_facts D q t).1
  rw [resPinchedOnce, ← (resSlotMatching D q).apply_eq_of_apply_eq hx]
  rcases hm with rfl | rfl
  · exact PerfectMatching.reconnect_val_val_self h0
  · rw [resLocalSmoothing_apply_apply]
    exact PerfectMatching.reconnect_val_val_right h0

private theorem resPinchedTwice_val_of_val_eq_inr {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1))
    {t : Bool} {x : Fin (4 * n) ⊕ Fin 4} {m : Fin 4}
    (hx : (resPinchedOnce D q t).val x = .inr m)
    (hm : m = 2 ∨ m = resLocalSmoothing D q t 2) :
    (resPinchedTwice D q t).val x =
      (resPinchedOnce D q t).val (.inr (resLocalSmoothing D q t m)) := by
  have h2 : (Sum.inr (resLocalSmoothing D q t 2) : Fin (4 * n) ⊕ Fin 4) ≠ .inr 2 := by
    simpa using (resLocalSmoothing_facts D q t).2.1
  rw [resPinchedTwice, ← (resPinchedOnce D q t).apply_eq_of_apply_eq hx]
  rcases hm with rfl | rfl
  · exact PerfectMatching.reconnect_val_val_self h2
  · rw [resLocalSmoothing_apply_apply]
    exact PerfectMatching.reconnect_val_val_right h2

private theorem resLocalSmoothing_mem_pair {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1))
    {t : Bool} {k m : Fin 4} (hm : m = k ∨ m = resLocalSmoothing D q t k) :
    resLocalSmoothing D q t m = k ∨ resLocalSmoothing D q t m = resLocalSmoothing D q t k := by
  rcases hm with rfl | rfl
  · exact .inr rfl
  · exact .inl (resLocalSmoothing_apply_apply D q t _)

private theorem resPinchedOnce_val_inl_of_val_eq_inr_two {n : ℕ} (D : PDCode (n + 1))
    (q : Fin (n + 1)) {t : Bool} {y : Fin (4 * n)} {m : Fin 4}
    (hx : (resSlotMatching D q).val (.inl y) = .inr m)
    (hm : m = 2 ∨ m = resLocalSmoothing D q t 2) :
    (resPinchedOnce D q t).val (.inl y) = .inr m :=
  PerfectMatching.reconnect_val_of_val_eq hx Sum.inl_ne_inr Sum.inl_ne_inr
    (by simpa using ne_of_resLocalSmoothing D q (.inl rfl) hm)
    (by simpa using ne_of_resLocalSmoothing D q (.inr rfl) hm)

private theorem resPinchedOnce_val_inr_of_val_eq_inl_two {n : ℕ} (D : PDCode (n + 1))
    (q : Fin (n + 1)) {t : Bool} {y : Fin (4 * n)} {m : Fin 4}
    (hx : (resSlotMatching D q).val (.inr m) = .inl y)
    (hm : m = 2 ∨ m = resLocalSmoothing D q t 2) :
    (resPinchedOnce D q t).val (.inr m) = .inl y :=
  (resPinchedOnce D q t).apply_eq_of_apply_eq
    (resPinchedOnce_val_inl_of_val_eq_inr_two D q
      ((resSlotMatching D q).apply_eq_of_apply_eq hx) hm)

private theorem resPinchedTwice_inl {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) (t : Bool)
    (y : Fin (4 * n)) :
    (resPinchedTwice D q t).val (.inl y) = .inl ((D.resolveCrossing q t).edgePair.val y) := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  set M := resSlotMatching D q
  set S := resLocalSmoothing D q t
  cases hM1 : M.val (.inl (crossingSlotEquiv n (i, k))) with
  | inl y' =>
      obtain ⟨⟨j, l⟩, rfl⟩ := (crossingSlotEquiv n).surjective y'
      have hep : D.edgePair.val (D.crossing (q.succAbove i) k) =
          D.crossing (q.succAbove j) l := by
        rw [resSlotMatching_val_inl_eq_iff, resSlotEquiv_inl] at hM1
        exact hM1
      rw [D.resolveCrossing_edgePair_val_of_edgePair_val_eq q t hep, resPinchedTwice,
        resPinchedOnce]
      exact PerfectMatching.reconnect_val_of_val_eq
        (PerfectMatching.reconnect_val_of_val_eq hM1 Sum.inl_ne_inr Sum.inl_ne_inr
          Sum.inl_ne_inr Sum.inl_ne_inr)
        Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
  | inr m₀ =>
      have hep1 : D.edgePair.val (D.crossing (q.succAbove i) k) = D.crossing q m₀ := by
        rw [resSlotMatching_val_inl_eq_iff, resSlotEquiv_inr] at hM1
        exact hM1
      cases hM2 : M.val (.inr (S m₀)) with
      | inl y' =>
          obtain ⟨⟨j, l⟩, rfl⟩ := (crossingSlotEquiv n).surjective y'
          have hep2 : D.edgePair.val (D.crossing q (S m₀)) = D.crossing (q.succAbove j) l := by
            rw [resSlotMatching_val_inr_eq_iff, resSlotEquiv_inl] at hM2
            exact hM2
          rw [D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing q t hep1 hep2]
          obtain ⟨-, -, -, -, -, hm⟩ := resLocalSmoothing_facts D q t
          obtain hA | hB : (m₀ = 0 ∨ m₀ = S 0) ∨ (m₀ = 2 ∨ m₀ = S 2) := by
            simpa only [or_assoc] using hm m₀
          · rw [resPinchedTwice]
            exact PerfectMatching.reconnect_val_of_val_eq
              ((resPinchedOnce_val_of_val_eq_inr D q hM1 hA).trans hM2) Sum.inl_ne_inr
              Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
          · rw [resPinchedTwice_val_of_val_eq_inr D q
              (resPinchedOnce_val_inl_of_val_eq_inr_two D q hM1 hB) hB]
            exact resPinchedOnce_val_inr_of_val_eq_inl_two D q hM2
              (resLocalSmoothing_mem_pair D q hB)
      | inr m₁ =>
          have hm1_m0 : m₁ ≠ m₀ := by
            rintro rfl
            have hs := (M.apply_eq_of_apply_eq hM1).symm.trans (M.apply_eq_of_apply_eq hM2)
            simp at hs
          have hm1_Sm0 : m₁ ≠ S m₀ := fun h ↦ M.apply_ne _ (by rw [hM2, h])
          have hep2 : D.edgePair.val (D.crossing q (S m₀)) = D.crossing q m₁ := by
            rw [resSlotMatching_val_inr_eq_iff, resSlotEquiv_inr] at hM2
            exact hM2
          have hexh : ∀ w : Fin 4, w = m₀ ∨ w = S m₀ ∨ w = m₁ ∨ w = S m₁ := by
            have hS_inj : Function.Injective S := fun a b h ↦ by
              have h' := congrArg S h
              rwa [resLocalSmoothing_apply_apply, resLocalSmoothing_apply_apply] at h'
            have hSm1_ne1 : S m₁ ≠ m₁ := slotSmoothing_ne _ m₁
            have hSm1_ne0 : S m₁ ≠ m₀ :=
              fun h ↦ hm1_Sm0 (by rw [← h, resLocalSmoothing_apply_apply])
            have hSm1_neS0 : S m₁ ≠ S m₀ := fun h ↦ hm1_m0 (hS_inj h)
            have hSm0_ne0 : S m₀ ≠ m₀ := slotSmoothing_ne _ m₀
            have hset : ({m₀, S m₀, m₁, S m₁} : Finset (Fin 4)).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · exact mt Finset.mem_singleton.mp hSm1_ne1.symm
              · simp [hm1_Sm0.symm, hSm1_neS0.symm]
              · simp [hSm0_ne0.symm, hm1_m0.symm, hSm1_ne0.symm]
            have huniv : ({m₀, S m₀, m₁, S m₁} : Finset (Fin 4)) = Finset.univ :=
              Finset.eq_univ_of_card _ (by simpa using hset)
            intro w
            have hw : w ∈ ({m₀, S m₀, m₁, S m₁} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ w
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
          cases hM3 : M.val (.inr (S m₁)) with
          | inr m₂ =>
              exfalso
              rcases hexh m₂ with hm2 | hm2 | hm2 | hm2 <;> rw [hm2] at hM3
              · have hs := (M.apply_eq_of_apply_eq hM1).symm.trans (M.apply_eq_of_apply_eq hM3)
                simp at hs
              · have hEq : S m₁ = m₁ := Sum.inr_injective
                  (M.val.injective (hM3.trans (M.apply_eq_of_apply_eq hM2).symm))
                exact slotSmoothing_ne _ _ hEq
              · have hEq : S m₁ = S m₀ := Sum.inr_injective (M.val.injective (hM3.trans hM2.symm))
                have h' := congrArg S hEq
                rw [resLocalSmoothing_apply_apply, resLocalSmoothing_apply_apply] at h'
                exact hm1_m0 h'
              · exact M.apply_ne _ hM3
          | inl y' =>
              obtain ⟨⟨j, l⟩, rfl⟩ := (crossingSlotEquiv n).surjective y'
              have hep3 : D.edgePair.val (D.crossing q (S m₁)) =
                  D.crossing (q.succAbove j) l := by
                rw [resSlotMatching_val_inr_eq_iff, resSlotEquiv_inl] at hM3
                exact hM3
              rw [D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice q t
                hep1 hep2 hep3]
              rcases resLocalSmoothing_pair D q hm1_m0 hm1_Sm0 with ⟨hA, hB⟩ | ⟨hB, hA⟩
              · rw [resPinchedTwice_val_of_val_eq_inr D q
                  ((resPinchedOnce_val_of_val_eq_inr D q hM1 hA).trans hM2) hB]
                exact resPinchedOnce_val_inr_of_val_eq_inl_two D q hM3
                  (resLocalSmoothing_mem_pair D q hB)
              · rw [resPinchedTwice_val_of_val_eq_inr D q
                  (resPinchedOnce_val_inl_of_val_eq_inr_two D q hM1 hB) hB,
                  resPinchedOnce_val_of_val_eq_inr D q hM2 hA, hM3]

private theorem resPinchedTwice_val {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) (t : Bool) :
    (resPinchedTwice D q t).val =
      Perm.sumCongr (D.resolveCrossing q t).edgePair.val (resLocalSmoothing D q t) := by
  ext x : 1
  rcases x with y | k
  · rw [Perm.sumCongr_apply, Sum.map_inl, resPinchedTwice_inl]
  · rw [Perm.sumCongr_apply, Sum.map_inr, resPinchedTwice_inr]

private theorem resPinchedOnce_val_inr_two_eq_iff {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1))
    (t : Bool) :
    (resPinchedOnce D q t).val (.inr 2) = .inr (resLocalSmoothing D q t 2) ↔
      (resSlotMatching D q).val (.inr 2) = .inr (resLocalSmoothing D q t 2) ∨
        (resSlotMatching D q).val (.inr 2) = .inr 0 ∧
          (resSlotMatching D q).val (.inr (resLocalSmoothing D q t 0)) =
            .inr (resLocalSmoothing D q t 2) ∨
        (resSlotMatching D q).val (.inr 2) = .inr (resLocalSmoothing D q t 0) ∧
          (resSlotMatching D q).val (.inr 0) = .inr (resLocalSmoothing D q t 2) := by
  obtain ⟨h0, -, h02, h20, -, -⟩ := resLocalSmoothing_facts D q t
  set S := resLocalSmoothing D q t
  set M := resSlotMatching D q
  have h0' : (Sum.inr (S 0) : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := by simpa using h0
  by_cases hA : M.val (.inr 2) = .inr 0
  · have hP : (resPinchedOnce D q t).val (M.val (.inr 0)) = M.val (.inr (S 0)) :=
      PerfectMatching.reconnect_val_val_self h0'
    rw [M.apply_eq_of_apply_eq hA] at hP
    simp [hP, hA, h20.symm, h0.symm]
  by_cases hB : M.val (.inr 2) = .inr (S 0)
  · have hP : (resPinchedOnce D q t).val (M.val (.inr (S 0))) = M.val (.inr 0) :=
      PerfectMatching.reconnect_val_val_right h0'
    rw [M.apply_eq_of_apply_eq hB] at hP
    simp [hP, hB, h0]
  rw [resPinchedOnce, PerfectMatching.reconnect_val_of_ne (by simp) (by simpa using h02.symm)
    (fun h ↦ hA (M.apply_eq_of_apply_eq h.symm)) (fun h ↦ hB (M.apply_eq_of_apply_eq h.symm))]
  simp [hA, hB]

private theorem resDetachedCount_eq {n : ℕ} (D : PDCode (n + 1)) (q : Fin (n + 1)) (t : Bool) :
    D.detachedCircleCount q t =
      (if (resSlotMatching D q).val (.inr 0) = .inr (resLocalSmoothing D q t 0) then 1 else 0) +
        if (resPinchedOnce D q t).val (.inr 2) = .inr (resLocalSmoothing D q t 2) then 1
        else 0 := by
  rw [D.detachedCircleCount_eq q t]
  have hmatch (k l : Fin 4) :
      (D.edgePair.val (D.crossing q k) = D.crossing q l) ↔
        (resSlotMatching D q).val (.inr k) = .inr l := by
    rw [resSlotMatching_val_inr_eq_iff, resSlotEquiv_inr]
  simp_rw [resPinchedOnce_val_inr_two_eq_iff, hmatch, resLocalSmoothing]
  congr 1

private theorem permCongr_virtSmoothingTurn_res {n : ℕ} (D' : PDCode (n + 2)) (q : Fin (n + 2))
    (p' : Fin (n + 1)) (t : Bool) (u : Fin (n + 1) → Bool) :
    (resSlotEquiv D' q).symm.permCongr
        (virtSmoothingTurn D' (q.succAbove p') (q.insertNth (α := fun _ ↦ Bool) t u)) =
      Perm.sumCongr
        (virtSmoothingTurn (D'.resolveCrossing q t) p' u)
        (resLocalSmoothing D' q t) := by
  set R := D'.resolveCrossing q t
  set s' : Fin (n + 2) → Bool := q.insertNth (α := fun _ ↦ Bool) t u
  have hturnD' (i : Fin (n + 2)) (k : Fin 4) :
      virtSmoothingTurn D' (q.succAbove p') s' (D'.crossing i k) =
        D'.crossing i (if i = q.succAbove p' then oppositeCrossingSlot k
          else slotSmoothing (D'.smoothingChoice s' i) k) := by
    by_cases hi : i = q.succAbove p'
    · subst hi; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, virtSmoothingTurn_crossing_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, virtSmoothingTurn_crossing_ne D' _ _ hi]
  have hturnR (i : Fin (n + 1)) (k : Fin 4) :
      virtSmoothingTurn R p' u (crossingSlotEquiv (n + 1) (i, k)) =
        crossingSlotEquiv (n + 1)
          (i, if i = p' then oppositeCrossingSlot k
            else slotSmoothing (R.smoothingChoice u i) k) := by
    rw [← D'.crossing_resolveCrossing q t i k]
    by_cases hi : i = p'
    · subst hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, virtSmoothingTurn_crossing_self,
        D'.crossing_resolveCrossing q t]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, virtSmoothingTurn_crossing_ne R _ _ hi,
        D'.crossing_resolveCrossing q t]
  ext x : 1
  rcases x with y | k
  · obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (n + 1)).surjective y
    rw [permCongr_apply, symm_symm, Equiv.symm_apply_eq, Perm.sumCongr_apply, Sum.map_inl,
      hturnR, resSlotEquiv_inl, resSlotEquiv_inl, hturnD']
    by_cases hi : i = p'
    · have hi' : q.succAbove i = q.succAbove p' := congrArg q.succAbove hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi' h]
    · have hi' : q.succAbove i ≠ q.succAbove p' :=
        fun h ↦ hi (Fin.succAbove_right_injective h)
      have hch := D'.smoothingChoice_insertNth_succAbove q t u i
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi',
        show R.smoothingChoice u i = D'.smoothingChoice s' (q.succAbove i) from hch.symm]
  · rw [permCongr_apply, symm_symm, Equiv.symm_apply_eq, Perm.sumCongr_apply, Sum.map_inr,
      resSlotEquiv_inr, resSlotEquiv_inr, hturnD']
    have hqne : q ≠ q.succAbove p' := (Fin.succAbove_ne q p').symm
    have hs'_q : s' q = t := Fin.insertNth_apply_same (α := fun _ ↦ Bool) q t u
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqne]
    congr 1
    cases t <;> simp [hs'_q, resLocalSmoothing]

private theorem orbitCount_mul_reconnect_res {n : ℕ} (D' : PDCode (n + 2)) (q : Fin (n + 2))
    (p' : Fin (n + 1)) (t : Bool) (u : Fin (n + 1) → Bool)
    (M : PerfectMatching (Fin (4 * (n + 1)) ⊕ Fin 4)) (k : Fin 4) :
    orbitCount (Perm.sumCongr (virtSmoothingTurn (D'.resolveCrossing q t) p' u)
        (resLocalSmoothing D' q t) *
        (M.reconnect (.inr k) (.inr (resLocalSmoothing D' q t k))).val) =
      orbitCount (Perm.sumCongr (virtSmoothingTurn (D'.resolveCrossing q t) p' u)
        (resLocalSmoothing D' q t) * M.val) +
        if M.val (.inr k) = .inr (resLocalSmoothing D' q t k) then 0 else 2 := by
  split_ifs with h
  · rw [← h, PerfectMatching.reconnect_partner, add_zero]
  · have hk : resLocalSmoothing D' q t k ≠ k := slotSmoothing_ne _ k
    exact M.orbitCount_mul_reconnect (a := .inr k)
      (by simp [resLocalSmoothing_apply_apply]) (by simpa using hk) h

private theorem virtLoopCount_resolveCrossing_eq {n : ℕ} (D' : PDCode (n + 2)) (q : Fin (n + 2))
    (p' : Fin (n + 1)) (t : Bool) (u : Fin (n + 1) → Bool) :
    virtLoopCount D' (q.succAbove p') (q.insertNth (α := fun _ ↦ Bool) t u) =
      virtLoopCount (D'.resolveCrossing q t) p' u := by
  set R := D'.resolveCrossing q t
  set T := Perm.sumCongr (virtSmoothingTurn R p' u) (resLocalSmoothing D' q t)
  have horb :
      orbitCount
          (virtStatePerm D' (q.succAbove p') (q.insertNth (α := fun _ ↦ Bool) t u)) =
        orbitCount (T * (resSlotMatching D' q).val) := by
    rw [virtStatePerm_def, ← Equiv.orbitCount_permCongr (resSlotEquiv D' q).symm,
      Equiv.permCongr_mul, permCongr_virtSmoothingTurn_res, resSlotMatching_val]
  have h₁ : orbitCount (T * (resPinchedOnce D' q t).val) =
      orbitCount (T * (resSlotMatching D' q).val) +
        if (resSlotMatching D' q).val (.inr 0) = .inr (resLocalSmoothing D' q t 0) then 0 else 2 :=
    orbitCount_mul_reconnect_res D' q p' t u _ 0
  have h₂ : orbitCount (T * (resPinchedTwice D' q t).val) =
      orbitCount (T * (resPinchedOnce D' q t).val) +
        if (resPinchedOnce D' q t).val (.inr 2) = .inr (resLocalSmoothing D' q t 2) then 0 else 2 :=
    orbitCount_mul_reconnect_res D' q p' t u _ 2
  have h₃ : orbitCount (T * (resPinchedTwice D' q t).val) =
      orbitCount (virtStatePerm R p' u) + 4 := by
    rw [resPinchedTwice_val, Perm.sumCongr_mul, resLocalSmoothing_mul_self,
      Perm.orbitCount_sumCongr, virtStatePerm_def, orbitCount_one, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [h₃] at h₂
  have hdet := resDetachedCount_eq D' q t
  have hdiv : ∀ k : ℕ, Even k → 2 * (k / 2) = k := fun k hk ↦ by
    rcases hk with ⟨r, rfl⟩
    omega
  have h1 := hdiv _ (even_orbitCount_virtStatePerm D' (q.succAbove p')
    (q.insertNth (α := fun _ ↦ Bool) t u))
  have h2 := hdiv _ (even_orbitCount_virtStatePerm R p' u)
  rw [virtLoopCount_def, virtLoopCount_def, horb, D'.resolveCrossing_crossinglessComponentCount q t,
    hdet]
  split_ifs at h₁ h₂ ⊢ <;> omega

end VirtResolveInvariance

section PlanarAdmissibility

/-- For any planar PD-code `D'`, virtualizing a crossing `p` never increases the smoothed circle
count relative to `D'` in any smoothing state `s'`. -/
theorem virtLoopCount_le_stateLoopCount_of_isPlanar :
    ∀ {n : ℕ} {D' : PDCode (n + 1)}, D'.IsPlanar →
      ∀ (p : Fin (n + 1)) (s' : Fin (n + 1) → Bool),
        virtLoopCount D' p s' ≤ D'.stateLoopCount s'
  | 0, _, hD', p, s' => virtLoopCount_le_stateLoopCount_of_isPlanar_one hD' p s'
  | n + 1, D', hD', p, s' => by
      let q : Fin (n + 2) := p.succAbove (0 : Fin (n + 1))
      have hqp : q ≠ p := Fin.succAbove_ne p 0
      have hex : ∀ x : Fin (n + 2), q ≠ x → ∃ p' : Fin (n + 1), q.succAbove p' = x := fun x ↦
        Fin.succAboveCases q (fun h ↦ absurd rfl h) (fun i _ ↦ ⟨i, rfl⟩) x
      obtain ⟨p', hp'⟩ := hex p hqp
      let u : Fin (n + 1) → Bool := fun j ↦ s' (q.succAbove j)
      have hins : q.insertNth (α := fun _ ↦ Bool) (s' q) u = s' := by
        funext i
        refine Fin.succAboveCases q ?_ ?_ i
        · simp
        · intro j
          simp [u]
      rw [← hins, ← hp', virtLoopCount_resolveCrossing_eq, D'.stateLoopCount_insertNth]
      exact virtLoopCount_le_stateLoopCount_of_isPlanar
        (PDCode.IsPlanar.resolveCrossing D' q (s' q) hD') p' u

private theorem isAdmissibleArc_virtualizeCrossing_const {n : ℕ} {D' : PDCode (n + 1)}
    (hD' : D'.IsPlanar) (b : Bool) {p : Fin (n + 1)} {c : Fin n}
    (hp : #(D'.circlesAt (fun _ ↦ b) p) = 2)
    (hc : #(D'.circlesAt (fun _ ↦ b) (p.succAbove c)) = 2) :
    IsAdmissibleArc (virtualizeCrossing D' p) (fun _ ↦ b) c := by
  rw [isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le,
    stateLoopCount_virtualizeCrossing_eq D' p b]
  have hins : p.insertNth (α := fun _ ↦ Bool) b (flipCrossingState (fun _ ↦ b) c) =
      flipCrossingState (fun _ ↦ b) (p.succAbove c) := by
    funext i
    refine Fin.succAboveCases p ?_ ?_ i
    · have hne : p ≠ p.succAbove c := (Fin.succAbove_ne p c).symm
      rw [Fin.insertNth_apply_same, flipCrossingState_of_ne _ hne]
    · intro j
      rw [Fin.insertNth_apply_succAbove]
      by_cases hj : j = c
      · subst hj
        rw [flipCrossingState_same, flipCrossingState_same]
      · rw [flipCrossingState_of_ne _ hj,
          flipCrossingState_of_ne _ (fun h ↦ hj (Fin.succAbove_right_injective h))]
  rw [hins]
  have hvirt : virtLoopCount D' p (flipCrossingState (fun _ ↦ b) (p.succAbove c)) ≤
      D'.stateLoopCount (flipCrossingState (fun _ ↦ b) (p.succAbove c)) :=
    virtLoopCount_le_stateLoopCount_of_isPlanar hD' p _
  have hbal := stateLoopCount_add_card_circlesAt_flipCrossingState D' (fun _ ↦ b)
    (p.succAbove c)
  have hfc : #(D'.circlesAt (flipCrossingState (fun _ ↦ b) (p.succAbove c))
      (p.succAbove c)) = 1 :=
    card_circlesAt_flipCrossingState_eq_one_of_eq_two hc
  have hD_const : (virtualizeCrossing D' p).stateLoopCount (fun _ ↦ b) + 1 =
      D'.stateLoopCount (fun _ ↦ b) := by
    have hconst : p.insertNth (α := fun _ ↦ Bool) b (fun _ : Fin n ↦ b) = fun _ ↦ b := by
      funext i
      refine Fin.succAboveCases p ?_ ?_ i <;> simp
    rw [← hconst]
    exact stateLoopCount_virtualizeCrossing_add_one_of_card_circlesAt_eq_two D' p b
      (fun _ ↦ b) (by rw [hconst]; exact hp)
  rw [hc, hfc] at hbal
  omega

/-- For any planar PD-code `D'`, if both the crossed slot `p` and `p.succAbove c` meet two
distinct circles in the all-`A` smoothing `s_A`, then the connecting arc at `c` is admissible in the
all-`A` smoothing of `virtualizeCrossing D' p`. -/
theorem IsPlanar.isAdmissibleArc_virtualizeCrossing_of_card_circlesAt_true {n : ℕ}
    {D' : PDCode (n + 1)} (hD' : D'.IsPlanar) {p : Fin (n + 1)} {c : Fin n}
    (hp : #(D'.circlesAt (fun _ ↦ true) p) = 2)
    (hc : #(D'.circlesAt (fun _ ↦ true) (p.succAbove c)) = 2) :
    IsAdmissibleArc (virtualizeCrossing D' p) (fun _ ↦ true) c :=
  isAdmissibleArc_virtualizeCrossing_const hD' true hp hc

/-- For any planar PD-code `D'`, if both the crossed slot `p` and `p.succAbove c` meet two
distinct circles in the all-`B` smoothing `s_B`, then the connecting arc at `c` is admissible in the
all-`B` smoothing of `virtualizeCrossing D' p`. -/
theorem IsPlanar.isAdmissibleArc_virtualizeCrossing_of_card_circlesAt_false {n : ℕ}
    {D' : PDCode (n + 1)} (hD' : D'.IsPlanar) {p : Fin (n + 1)} {c : Fin n}
    (hp : #(D'.circlesAt (fun _ ↦ false) p) = 2)
    (hc : #(D'.circlesAt (fun _ ↦ false) (p.succAbove c)) = 2) :
    IsAdmissibleArc (virtualizeCrossing D' p) (fun _ ↦ false) c :=
  isAdmissibleArc_virtualizeCrossing_const hD' false hp hc

/-- Every connecting arc in the all-`A` smoothing of a virtualization of a planar plus-adequate
PD-code is admissible. -/
theorem IsPlanar.isAdmissibleArc_virtualizeCrossing_true {n : ℕ} {D' : PDCode (n + 1)}
    (hD' : D'.IsPlanar) (hA : D'.IsPlusAdequate) (p : Fin (n + 1)) (c : Fin n) :
    IsAdmissibleArc (virtualizeCrossing D' p) (fun _ ↦ true) c :=
  IsPlanar.isAdmissibleArc_virtualizeCrossing_of_card_circlesAt_true hD'
    (isPlusAdequate_iff.mp hA p) (isPlusAdequate_iff.mp hA (p.succAbove c))

/-- Every connecting arc in the all-`B` smoothing of a virtualization of a planar minus-adequate
PD-code is admissible. -/
theorem IsPlanar.isAdmissibleArc_virtualizeCrossing_false {n : ℕ} {D' : PDCode (n + 1)}
    (hD' : D'.IsPlanar) (hB : D'.IsMinusAdequate) (p : Fin (n + 1)) (c : Fin n) :
    IsAdmissibleArc (virtualizeCrossing D' p) (fun _ ↦ false) c :=
  IsPlanar.isAdmissibleArc_virtualizeCrossing_of_card_circlesAt_false hD'
    (isMinusAdequate_iff.mp hB p) (isMinusAdequate_iff.mp hB (p.succAbove c))

end PlanarAdmissibility

end Papers.arxiv_2101_05999
